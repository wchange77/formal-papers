module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Circuit
public import Papers.arxiv_2601_12361.AcyclicUpper
public import Papers.arxiv_2601_12361.FixpointAcyclicEM
public import Papers.arxiv_2601_12361.SuccinctDAGPolyTime
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Assembly
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# EXP-Completeness of Fixpoint Hyper²LTL_fp on Acyclic Structures (Section 4)

This module proves **Theorem `proofs:fpexpcomplete:complete`** of Section 4: `MCFixpointAcyclic
phiExpHard` is `EXP`-complete under polynomial-time many-one reductions.

## Main results

* `succinctDAG_models_phiExpHard_iff`: `succinctDAG q r c.code true [] ⊨ phiExpHard` iff the
  3-CNF decoded by `c` has consistent unit propagation `upLfp`.
* `mcFixpointAcyclic_expHard`, `mcFixpointAcyclic_expComplete`: **Theorem
  `proofs:fpexpcomplete:complete`** — `EXP`-hardness and `EXP`-completeness of
  `MCFixpointAcyclic phiExpHard`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open Turing Turing.MultiTapeTM

private theorem list_eq_three {α : Type*} {l : List α} (h : l.length = 3) :
    l = [l[0], l[1], l[2]] := by
  match l, h with
  | [_, _, _], _ => rfl

section CircuitCorrectness

variable {q r : ℕ}

/-- Exact model-checking characterization of `phiExpHard` on `succinctDAG q r c.code true []`:
when `c` decodes a 3-CNF `cnf` whose `2 ^ q` clauses have 3 literals with variable indices
`< 2 ^ r`, `succinctDAG q r c.code true [] ⊨ phiExpHard` holds iff `upLfp cnf` contains no
contradictory literal pair `(v, true)` and `(v, false)` with `v < 2 ^ r`. -/
theorem succinctDAG_models_phiExpHard_iff (hq : 1 ≤ q) (c : Circuit signature q (3 * (r + 1)))
    (cnf : CNF ℕ)
    (hlen_cnf : cnf.length = 2 ^ q)
    (hclause_len : ∀ C ∈ cnf, C.length = 3)
    (hvars_lt : ∀ C ∈ cnf, ∀ l ∈ C, l.1 < 2 ^ r)
    (hdecode : ∀ idx (hidx : idx < 2 ^ q),
      List.ofFn (c.eval interpretation fun i : Fin q ↦ idx.testBit i) =
        (cnf[idx]'(by omega)).flatMap (Tableau.Decoder.litBits r)) :
    phiExpHard.models (succinctDAG q r c.code true []) ↔
      ¬∃ v < 2 ^ r, (v, true) ∈ upLfp cnf ∧ (v, false) ∈ upLfp cnf := by
  set K := succinctDAG q r c.code true []
  have hlit_char : ∀ idx (hidx : idx < 2 ^ q) (j : ℕ) (hj : j < 3) (v : ℕ) (hv : v < 2 ^ r)
      (s : Bool),
      ((∀ m < r, v.testBit m = sdValOf c idx (c.code.2.getD (j * (r + 1) + m) 0)) ∧
        s = sdValOf c idx (c.code.2.getD (j * (r + 1) + r) 0)) ↔
      (v, s) = (cnf[idx]'(by omega))[j]'(by rw [hclause_len _ (List.getElem_mem _)]; exact hj) := by
    intro idx hidx j hj v hv s
    have hcl3 : (cnf[idx]'(by omega)).length = 3 := hclause_len _ (List.getElem_mem _)
    set L := (cnf[idx]'(by omega))[j]'(by omega)
    have hL_lt : L.1 < 2 ^ r := hvars_lt _ (List.getElem_mem _) L (List.getElem_mem _)
    have hflat_get : ∀ m ≤ r,
        ((cnf[idx]'(by omega)).flatMap (Tableau.Decoder.litBits r))[j * (r + 1) + m]? =
          some (if m < r then L.1.testBit m else L.2) := by
      intro m hm
      have hCeq : cnf[idx]'(by omega) =
          [(cnf[idx]'(by omega))[0]'(by omega),
           (cnf[idx]'(by omega))[1]'(by omega),
           (cnf[idx]'(by omega))[2]'(by omega)] := list_eq_three hcl3
      have hlen_lb : ∀ l : Literal ℕ, (Tableau.Decoder.litBits r l).length = r + 1 := by
        intro l; simp [Tableau.Decoder.litBits]
      have hget_lb := Tableau.Decoder.getElem?_litBits r L (i := m) (by omega)
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rw [hCeq]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rcases hj' with rfl | rfl | rfl
      · have hL0 : L = (cnf[idx]'(by omega))[0]'(by omega) := rfl
        rw [List.getElem?_append_left (by rw [hlen_lb]; omega)]
        simpa [hL0] using hget_lb
      · have hL1 : L = (cnf[idx]'(by omega))[1]'(by omega) := rfl
        rw [List.getElem?_append_right (by rw [hlen_lb]; omega),
          List.getElem?_append_left (by rw [hlen_lb, hlen_lb]; omega)]
        simpa [hL1, hlen_lb, show 1 * (r + 1) + m - (r + 1) = m by omega] using hget_lb
      · have hL2 : L = (cnf[idx]'(by omega))[2]'(by omega) := rfl
        rw [List.getElem?_append_right (by rw [hlen_lb]; omega),
          List.getElem?_append_right (by rw [hlen_lb, hlen_lb]; omega)]
        simpa [hL2, hlen_lb, show 2 * (r + 1) + m - (r + 1) - (r + 1) = m by omega] using hget_lb
    have hbit_eq : ∀ m ≤ r,
        sdValOf c idx (c.code.2.getD (j * (r + 1) + m) 0) =
          if m < r then L.1.testBit m else L.2 := by
      intro m hm
      have ho : j * (r + 1) + m < 3 * (r + 1) := by nlinarith
      rw [sdValOf_output c idx ho]
      have hdec := congrArg (·[j * (r + 1) + m]?) (hdecode idx hidx)
      rw [List.getElem?_ofFn, hflat_get m hm] at hdec
      simp only [ho, ↓reduceDIte] at hdec
      exact Option.some.inj hdec
    constructor
    · rintro ⟨hbits, hs⟩
      have hv_eq : v = L.1 := nat_eq_of_testBit_lt hv hL_lt fun m hm ↦ by
        rw [hbits m hm, hbit_eq m (by omega)]
        simp [hm]
      have hs_eq : s = L.2 := by
        rw [hs, hbit_eq r le_rfl]
        simp
      exact Prod.ext hv_eq hs_eq
    · intro hpair
      have hv_eq : v = L.1 := congrArg Prod.fst hpair
      have hs_eq : s = L.2 := congrArg Prod.snd hpair
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rw [hv_eq, hbit_eq m (by omega)]
        simp [hm]
      · rw [hs_eq, hbit_eq r le_rfl]
        simp
  -- Unfold the 3 fixpoints using exact characterizations.
  have hΔ0 : ∀ Y, Formula.initSetEnv K.traces Y ⊆ K.traces := by
    intro Y; simp only [Formula.initSetEnv_apply]; split_ifs <;> simp
  set ΔE := Function.update (Formula.initSetEnv K.traces) expSetE (sdTargetE c)
  have hΔE : ∀ Y, ΔE Y ⊆ K.traces := by
    intro Y
    dsimp only [ΔE]
    by_cases h : Y = expSetE
    · subst h; rw [Function.update_self]
      rintro t ⟨idx, hidx, w, hw, rfl⟩
      rw [mem_traces_succinctDAG_iff]
      exact Or.inr (Or.inl ⟨idx, hidx, w, hw, sdValOf c idx w, rfl⟩)
    · rw [Function.update_of_ne h]; exact hΔ0 Y
  set ΔM := Function.update ΔE expSetM (sdTargetM c)
  have hΔM : ∀ Y, ΔM Y ⊆ K.traces := by
    intro Y
    dsimp only [ΔM]
    by_cases h : Y = expSetM
    · subst h; rw [Function.update_self]
      rintro t ⟨j, hj, k, hk, idx, hidx, v, hv, s, rfl, _, _⟩
      rw [mem_traces_succinctDAG_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j, hj, k, hk, idx, hidx, v, hv, s, rfl⟩))))
    · rw [Function.update_of_ne h]; exact hΔE Y
  -- Characterize `fixpointLfp ... expSetU expUpRules`.
  set targetU : Set Trace :=
    { t | ∃ v < 2 ^ r, ∃ s : Bool, (v, s) ∈ upLfp cnf ∧ t = sdVarTrace r v s }
  have hU_eq : fixpointLfp K.traces Formula.emptyTraceEnv ΔM expSetU expUpRules = targetU := by
    set LU := fixpointLfp K.traces Formula.emptyTraceEnv ΔM expSetU expUpRules
    have hsubK : targetU ⊆ K.traces := by
      rintro t ⟨v, hv, s, _, rfl⟩
      rw [mem_traces_succinctDAG_iff]
      exact Or.inl ⟨v, hv, s, rfl⟩
    have hdone_char : ∀ {t : Trace} {j : ℕ} (hj : j < 3),
        t ∈ sdTargetM c → sdApDone ∈ t 1 → (sdLitAp j ∈ t 1) →
        ∃ (idx : ℕ) (hidx : idx < 2 ^ q) (v : ℕ) (hv : v < 2 ^ r) (s : Bool),
          t = sdMatchTrace q r j (r + 1) idx v s ∧
          (v, s) = (cnf[idx]'(by omega))[j]'(by
            rw [hclause_len _ (List.getElem_mem _)]; exact hj) := by
      intro t j hj ht hdone hlit
      rcases ht with ⟨j', hj', k', hk', idx, hidx, v, hv, s, rfl, hbits, hsign⟩
      have hk_eq : k' = r + 1 := (sdMatchTrace_at1 _ _ _ _ _ _ _ hj').2.2.2.1.mp hdone
      subst k'
      have hj_eq : j' = j := by
        have h1 := sdMatchTrace_at1 q r j' (r + 1) idx v s hj'
        have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjc with rfl | rfl | rfl
        · exact h1.2.2.2.2.1.mp hlit
        · exact h1.2.2.2.2.2.1.mp hlit
        · exact h1.2.2.2.2.2.2.mp hlit
      subst j'
      exact ⟨idx, hidx, v, hv, s, rfl,
        (hlit_char idx hidx j hj v hv s).mp ⟨fun m hm ↦ hbits m (by omega), hsign rfl⟩⟩
    have hrules_U : rulesHold Formula.emptyTraceEnv ΔM expSetU targetU expUpRules := by
      intro rule hrule ts hts hsat hM
      simp only [expUpRules_eq, List.mem_cons, List.not_mem_nil, or_false] at hrule
      rcases hrule with rfl | rfl
      · let ts' : Fin 4 → Trace := ts
        have ht0 : ts' 0 ∈ K.traces := by
          have h0 : ts' 0 ∈ Function.update ΔM expSetU targetU globalSetVar := hts ⟨0, by decide⟩
          simpa [ΔM, ΔE, Formula.initSetEnv_apply, expSetE_eq, expSetM_eq, expSetU_eq,
            globalSetVar_eq] using h0
        have ht1 : ts' 1 ∈ sdTargetM c := by
          have h1 : ts' 1 ∈ Function.update ΔM expSetU targetU expSetM := hts ⟨1, by decide⟩
          simpa [ΔM, expSetM_eq, expSetU_eq] using h1
        have ht2 : ts' 2 ∈ sdTargetM c := by
          have h2 : ts' 2 ∈ Function.update ΔM expSetU targetU expSetM := hts ⟨2, by decide⟩
          simpa [ΔM, expSetM_eq, expSetU_eq] using h2
        have ht3 : ts' 3 ∈ sdTargetM c := by
          have h3 : ts' 3 ∈ Function.update ΔM expSetU targetU expSetM := hts ⟨3, by decide⟩
          simpa [ΔM, expSetM_eq, expSetU_eq] using h3
        have hsat' : QFFormula.satisfies
            (assignBinders Formula.emptyTraceEnv
              [(0, globalSetVar), (1, expSetM), (2, expSetM), (3, expSetM)] ts')
            expUpUnitRule.step := hsat
        rw [expUpUnitRule_step] at hsat'
        obtain ⟨ha0, ha1, ha2, ha3⟩ := assignBinders_four globalSetVar expSetM expSetM expSetM ts'
        simp only [QFFormula.satisfies_and, satisfies_expUpClauseHeader_iff,
          satisfies_sdEqVar_iff, ha0, ha1, ha2, ha3] at hsat'
        rcases hsat' with ⟨⟨hv0, hd1, hl1, hd2, hl2, hd3, hl3, hidx12, hidx13⟩, heq1, heq2, heq3⟩
        obtain ⟨v, hv, s, ht0eq⟩ := (sd_traces_var_iff ht0).mp hv0
        obtain ⟨idx1, hidx1, v1, hv1, s1, ht1eq, hL1⟩ := hdone_char (j := 0) (by omega) ht1 hd1 hl1
        obtain ⟨idx2, hidx2, v2, hv2, s2, ht2eq, hL2⟩ := hdone_char (j := 1) (by omega) ht2 hd2 hl2
        obtain ⟨idx3, hidx3, v3, hv3, s3, ht3eq, hL3⟩ := hdone_char (j := 2) (by omega) ht3 hd3 hl3
        have h12 : idx2 = idx1 := nat_eq_of_testBit_lt hidx2 hidx1 fun m hm ↦ by
          have h := hidx12 (m + 2)
          rw [ht1eq, ht2eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ (by omega) _).1,
            (sdMatchTrace_mem_aps _ _ _ _ _ _ _ (by omega) _).1] at h
          exact Bool.eq_iff_iff.mpr (by simpa [hm] using h.symm)
        have h13 : idx3 = idx1 := nat_eq_of_testBit_lt hidx3 hidx1 fun m hm ↦ by
          have h := hidx13 (m + 2)
          rw [ht1eq, ht3eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ (by omega) _).1,
            (sdMatchTrace_mem_aps _ _ _ _ _ _ _ (by omega) _).1] at h
          exact Bool.eq_iff_iff.mpr (by simpa [hm] using h.symm)
        subst idx2; subst idx3
        have heqv : ∀ {j' v' s'}, j' < 3 → v' < 2 ^ r →
            (∀ i, sdApBit ∈ sdMatchTrace q r j' (r + 1) idx1 v' s' i ↔
              sdApBit ∈ sdVarTrace r v s i) →
            (sdApSign ∈ sdMatchTrace q r j' (r + 1) idx1 v' s' 1 ↔
              sdApSign ∈ sdVarTrace r v s 1) →
            (v', s') = (v, s) := by
          intro j' v' s' hj' hv' hb hs'
          have hve : v' = v := nat_eq_of_testBit_lt hv' hv fun m hm ↦ by
            have h := hb (m + 2)
            rw [(sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj' _).2.1, sdVarTrace_mem_bit] at h
            exact Bool.eq_iff_iff.mpr (by simpa [hm] using h)
          rw [(sdMatchTrace_at1 _ _ _ _ _ _ _ hj').2.1, (sdVarTrace_sign_at1 _ _ _).2] at hs'
          exact Prod.ext hve (Bool.eq_iff_iff.mpr hs')
        have h1v := heqv (j' := 0) (by omega) hv1 (by simpa [ht1eq, ht0eq] using heq1.1)
          (by simpa [ht1eq, ht0eq] using heq1.2)
        have h2v := heqv (j' := 1) (by omega) hv2 (by simpa [ht2eq, ht0eq] using heq2.1)
          (by simpa [ht2eq, ht0eq] using heq2.2)
        have h3v := heqv (j' := 2) (by omega) hv3 (by simpa [ht3eq, ht0eq] using heq3.1)
          (by simpa [ht3eq, ht0eq] using heq3.2)
        have hmem_up : (v, s) ∈ upLfp cnf := by
          apply upStep_upLfp_subset cnf
          have hcl3 : (cnf[idx1]'(by omega)).length = 3 := hclause_len _ (List.getElem_mem _)
          have hCeq : [(v1, s1), (v2, s2), (v3, s3)] ∈ cnf := by
            rw [hL1, hL2, hL3, ← list_eq_three hcl3]
            exact List.getElem_mem _
          exact ⟨(v1, s1), (v2, s2), (v3, s3), hCeq,
            Or.inl ⟨h1v.symm, Or.inl h2v, Or.inl h3v⟩⟩
        exact ⟨v, hv, s, hmem_up, ht0eq⟩
      · let ts' : Fin 6 → Trace := ts
        have ht0 : ts' 0 ∈ K.traces := by
          have h0 : ts' 0 ∈ Function.update ΔM expSetU targetU globalSetVar := hts ⟨0, by decide⟩
          simpa [ΔM, ΔE, Formula.initSetEnv_apply, expSetE_eq, expSetM_eq, expSetU_eq,
            globalSetVar_eq] using h0
        have ht1 : ts' 1 ∈ sdTargetM c := by
          have h1 : ts' 1 ∈ Function.update ΔM expSetU targetU expSetM := hts ⟨1, by decide⟩
          simpa [ΔM, expSetM_eq, expSetU_eq] using h1
        have ht2 : ts' 2 ∈ sdTargetM c := by
          have h2 : ts' 2 ∈ Function.update ΔM expSetU targetU expSetM := hts ⟨2, by decide⟩
          simpa [ΔM, expSetM_eq, expSetU_eq] using h2
        have ht3 : ts' 3 ∈ sdTargetM c := by
          have h3 : ts' 3 ∈ Function.update ΔM expSetU targetU expSetM := hts ⟨3, by decide⟩
          simpa [ΔM, expSetM_eq, expSetU_eq] using h3
        have ht4 : ts' 4 ∈ targetU := by
          have h4 : ts' 4 ∈ Function.update ΔM expSetU targetU expSetU := hts ⟨4, by decide⟩
          simpa using h4
        have ht5 : ts' 5 ∈ targetU := by
          have h5 : ts' 5 ∈ Function.update ΔM expSetU targetU expSetU := hts ⟨5, by decide⟩
          simpa using h5
        have hsat' : QFFormula.satisfies
            (assignBinders Formula.emptyTraceEnv
              [(0, globalSetVar), (1, expSetM), (2, expSetM), (3, expSetM),
               (4, expSetU), (5, expSetU)] ts')
            expUpPropRule.step := hsat
        rw [expUpPropRule_step] at hsat'
        obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ :=
          assignBinders_six globalSetVar expSetM expSetM expSetM expSetU expSetU ts'
        simp only [QFFormula.satisfies_and, QFFormula.satisfies_or,
          satisfies_expUpClauseHeader_iff, satisfies_sdEqVar_iff, satisfies_sdNegVar_iff,
          ha0, ha1, ha2, ha3, ha4, ha5] at hsat'
        rcases hsat' with ⟨⟨hv0, hd1, hl1, hd2, hl2, hd3, hl3, hidx12, hidx13⟩,
          hsome, hc1, hc2, hc3⟩
        obtain ⟨v, hv, s, ht0eq⟩ := (sd_traces_var_iff ht0).mp hv0
        obtain ⟨idx1, hidx1, v1, hv1, s1, ht1eq, hL1⟩ := hdone_char (j := 0) (by omega) ht1 hd1 hl1
        obtain ⟨idx2, hidx2, v2, hv2, s2, ht2eq, hL2⟩ := hdone_char (j := 1) (by omega) ht2 hd2 hl2
        obtain ⟨idx3, hidx3, v3, hv3, s3, ht3eq, hL3⟩ := hdone_char (j := 2) (by omega) ht3 hd3 hl3
        obtain ⟨v4, hv4, s4, hu4, ht4eq⟩ := ht4
        obtain ⟨v5, hv5, s5, hu5, ht5eq⟩ := ht5
        have h12 : idx2 = idx1 := nat_eq_of_testBit_lt hidx2 hidx1 fun m hm ↦ by
          have h := hidx12 (m + 2)
          rw [ht1eq, ht2eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ (by omega) _).1,
            (sdMatchTrace_mem_aps _ _ _ _ _ _ _ (by omega) _).1] at h
          exact Bool.eq_iff_iff.mpr (by simpa [hm] using h.symm)
        have h13 : idx3 = idx1 := nat_eq_of_testBit_lt hidx3 hidx1 fun m hm ↦ by
          have h := hidx13 (m + 2)
          rw [ht1eq, ht3eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ (by omega) _).1,
            (sdMatchTrace_mem_aps _ _ _ _ _ _ _ (by omega) _).1] at h
          exact Bool.eq_iff_iff.mpr (by simpa [hm] using h.symm)
        subst idx2; subst idx3
        have heqv : ∀ {j' v' s'}, j' < 3 → v' < 2 ^ r →
            (∀ i, sdApBit ∈ sdMatchTrace q r j' (r + 1) idx1 v' s' i ↔
              sdApBit ∈ sdVarTrace r v s i) →
            (sdApSign ∈ sdMatchTrace q r j' (r + 1) idx1 v' s' 1 ↔
              sdApSign ∈ sdVarTrace r v s 1) →
            (v', s') = (v, s) := by
          intro j' v' s' hj' hv' hb hs'
          have hve : v' = v := nat_eq_of_testBit_lt hv' hv fun m hm ↦ by
            have h := hb (m + 2)
            rw [(sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj' _).2.1, sdVarTrace_mem_bit] at h
            exact Bool.eq_iff_iff.mpr (by simpa [hm] using h)
          rw [(sdMatchTrace_at1 _ _ _ _ _ _ _ hj').2.1, (sdVarTrace_sign_at1 _ _ _).2] at hs'
          exact Prod.ext hve (Bool.eq_iff_iff.mpr hs')
        have hnegv : ∀ {j' v' s' vu su}, j' < 3 → v' < 2 ^ r → vu < 2 ^ r →
            (∀ i, sdApBit ∈ sdMatchTrace q r j' (r + 1) idx1 v' s' i ↔
              sdApBit ∈ sdVarTrace r vu su i) →
            (sdApSign ∈ sdMatchTrace q r j' (r + 1) idx1 v' s' 1 ↔
              sdApSign ∉ sdVarTrace r vu su 1) →
            flipLit (v', s') = (vu, su) := by
          intro j' v' s' vu su hj' hv' hvu hb hs'
          have hve : v' = vu := nat_eq_of_testBit_lt hv' hvu fun m hm ↦ by
            have h := hb (m + 2)
            rw [(sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj' _).2.1, sdVarTrace_mem_bit] at h
            exact Bool.eq_iff_iff.mpr (by simpa [hm] using h)
          rw [(sdMatchTrace_at1 _ _ _ _ _ _ _ hj').2.1, (sdVarTrace_sign_at1 _ _ _).2] at hs'
          exact Prod.ext hve (by cases s' <;> cases su <;> simp [flipLit_apply] at hs' ⊢)
        have hmem_up : (v, s) ∈ upLfp cnf := by
          apply upStep_upLfp_subset cnf
          have hcl3 : (cnf[idx1]'(by omega)).length = 3 := hclause_len _ (List.getElem_mem _)
          have hCeq : [(v1, s1), (v2, s2), (v3, s3)] ∈ cnf := by
            rw [hL1, hL2, hL3, ← list_eq_three hcl3]
            exact List.getElem_mem _
          have hok1 : (v1, s1) = (v, s) ∨ flipLit (v1, s1) ∈ upLfp cnf := by
            rcases hc1 with h | h | h
            · exact Or.inl (heqv (j' := 0) (by omega) hv1
                (by simpa [ht1eq, ht0eq] using h.1) (by simpa [ht1eq, ht0eq] using h.2))
            · rw [hnegv (j' := 0) (by omega) hv1 hv4
                (by simpa [ht1eq, ht4eq] using h.1) (by simpa [ht1eq, ht4eq] using h.2)]
              exact Or.inr hu4
            · rw [hnegv (j' := 0) (by omega) hv1 hv5
                (by simpa [ht1eq, ht5eq] using h.1) (by simpa [ht1eq, ht5eq] using h.2)]
              exact Or.inr hu5
          have hok2 : (v2, s2) = (v, s) ∨ flipLit (v2, s2) ∈ upLfp cnf := by
            rcases hc2 with h | h | h
            · exact Or.inl (heqv (j' := 1) (by omega) hv2
                (by simpa [ht2eq, ht0eq] using h.1) (by simpa [ht2eq, ht0eq] using h.2))
            · rw [hnegv (j' := 1) (by omega) hv2 hv4
                (by simpa [ht2eq, ht4eq] using h.1) (by simpa [ht2eq, ht4eq] using h.2)]
              exact Or.inr hu4
            · rw [hnegv (j' := 1) (by omega) hv2 hv5
                (by simpa [ht2eq, ht5eq] using h.1) (by simpa [ht2eq, ht5eq] using h.2)]
              exact Or.inr hu5
          have hok3 : (v3, s3) = (v, s) ∨ flipLit (v3, s3) ∈ upLfp cnf := by
            rcases hc3 with h | h | h
            · exact Or.inl (heqv (j' := 2) (by omega) hv3
                (by simpa [ht3eq, ht0eq] using h.1) (by simpa [ht3eq, ht0eq] using h.2))
            · rw [hnegv (j' := 2) (by omega) hv3 hv4
                (by simpa [ht3eq, ht4eq] using h.1) (by simpa [ht3eq, ht4eq] using h.2)]
              exact Or.inr hu4
            · rw [hnegv (j' := 2) (by omega) hv3 hv5
                (by simpa [ht3eq, ht5eq] using h.1) (by simpa [ht3eq, ht5eq] using h.2)]
              exact Or.inr hu5
          refine ⟨(v1, s1), (v2, s2), (v3, s3), hCeq, ?_⟩
          rcases hsome with h | h | h
          · exact Or.inl ⟨(heqv (j' := 0) (by omega) hv1 (by simpa [ht1eq, ht0eq] using h.1)
              (by simpa [ht1eq, ht0eq] using h.2)).symm, hok2, hok3⟩
          · exact Or.inr (Or.inl ⟨(heqv (j' := 1) (by omega) hv2 (by simpa [ht2eq, ht0eq] using h.1)
              (by simpa [ht2eq, ht0eq] using h.2)).symm, hok1, hok3⟩)
          · exact Or.inr (Or.inr ⟨(heqv (j' := 2) (by omega) hv3 (by simpa [ht3eq, ht0eq] using h.1)
              (by simpa [ht3eq, ht0eq] using h.2)).symm, hok1, hok2⟩)
        exact ⟨v, hv, s, hmem_up, ht0eq⟩
    apply Set.Subset.antisymm
    · exact Set.sInter_subset_of_mem ⟨hsubK, hrules_U⟩
    · have hLU_rules := rulesHold_fixpointLfp K.traces Formula.emptyTraceEnv ΔM expSetU expUpRules
      let S0 : Set (ℕ × Bool) := { l | l.1 < 2 ^ r ∧ sdVarTrace r l.1 l.2 ∈ LU }
      have hS0_closed : upStep cnf S0 ⊆ S0 := by
        rintro l ⟨L0, L1, L2, hC, hcase⟩
        obtain ⟨idx, hidx, hCeq⟩ := List.getElem_of_mem hC
        have hidx_q : idx < 2 ^ q := by omega
        have hcl3 : (cnf[idx]'hidx).length = 3 := hclause_len _ (List.getElem_mem hidx)
        have hL0_eq : (cnf[idx]'hidx)[0]'(by omega) = L0 := by simp [hCeq]
        have hL1_eq : (cnf[idx]'hidx)[1]'(by omega) = L1 := by simp [hCeq]
        have hL2_eq : (cnf[idx]'hidx)[2]'(by omega) = L2 := by simp [hCeq]
        have hmem_l : L0 = l ∨ L1 = l ∨ L2 = l := by
          rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hrest : ∀ x ∈ ([L0, L1, L2] : Clause ℕ), x ≠ l → flipLit x ∈ S0 := by
          intro x hx hne
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
            rcases hx with rfl | rfl | rfl
          · exact absurd h0.symm hne
          · exact h1.resolve_left hne
          · exact h2.resolve_left hne
          · exact h1.resolve_left hne
          · exact absurd h0.symm hne
          · exact h2.resolve_left hne
          · exact h1.resolve_left hne
          · exact h2.resolve_left hne
          · exact absurd h0.symm hne
        have hlC : l ∈ cnf[idx]'hidx := by
          rw [hCeq]; rcases hmem_l with rfl | rfl | rfl <;> simp
        have hl_lt : l.1 < 2 ^ r := hvars_lt _ (List.getElem_mem hidx) l hlC
        have hmemM : ∀ (j : ℕ) (hj : j < 3),
            let Lj := (cnf[idx]'hidx)[j]'(by omega)
            sdMatchTrace q r j (r + 1) idx Lj.1 Lj.2 ∈ sdTargetM c := by
          intro j hj Lj
          have hLj_lt : Lj.1 < 2 ^ r := hvars_lt _ (List.getElem_mem hidx) Lj (List.getElem_mem _)
          have hch := (hlit_char idx hidx_q j hj Lj.1 hLj_lt Lj.2).mpr rfl
          exact ⟨j, hj, r + 1, le_rfl, idx, hidx_q, Lj.1, hLj_lt, Lj.2, rfl,
            fun m hm ↦ hch.1 m (by omega), fun _ ↦ hch.2⟩
        let t0 := sdVarTrace r l.1 l.2
        let t1 := sdMatchTrace q r 0 (r + 1) idx L0.1 L0.2
        let t2 := sdMatchTrace q r 1 (r + 1) idx L1.1 L1.2
        let t3 := sdMatchTrace q r 2 (r + 1) idx L2.1 L2.2
        have ht0K : t0 ∈ K.traces := by
          rw [mem_traces_succinctDAG_iff]; exact Or.inl ⟨l.1, hl_lt, l.2, rfl⟩
        have ht1M : t1 ∈ sdTargetM c := by simpa only [t1, hL0_eq] using hmemM 0 (by omega)
        have ht2M : t2 ∈ sdTargetM c := by simpa only [t2, hL1_eq] using hmemM 1 (by omega)
        have ht3M : t3 ∈ sdTargetM c := by simpa only [t3, hL2_eq] using hmemM 2 (by omega)
        have heq_sat : ∀ {j : ℕ} (hj : j < 3) {Lj : ℕ × Bool}, Lj = l →
            (∀ i, sdApBit ∈ sdMatchTrace q r j (r + 1) idx Lj.1 Lj.2 i ↔
              sdApBit ∈ sdVarTrace r l.1 l.2 i) ∧
            (sdApSign ∈ sdMatchTrace q r j (r + 1) idx Lj.1 Lj.2 1 ↔
              sdApSign ∈ sdVarTrace r l.1 l.2 1) := by
          intro j hj Lj hEq
          subst hEq
          exact ⟨fun i ↦ by rw [(sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1,
            sdVarTrace_mem_bit],
            by rw [(sdMatchTrace_at1 _ _ _ _ _ _ _ hj).2.1, (sdVarTrace_sign_at1 _ _ _).2]⟩
        have hneg_sat : ∀ {j : ℕ} (hj : j < 3) (Lj : ℕ × Bool),
            (∀ i, sdApBit ∈ sdMatchTrace q r j (r + 1) idx Lj.1 Lj.2 i ↔
              sdApBit ∈ sdVarTrace r Lj.1 (!Lj.2) i) ∧
            (sdApSign ∈ sdMatchTrace q r j (r + 1) idx Lj.1 Lj.2 1 ↔
              sdApSign ∉ sdVarTrace r Lj.1 (!Lj.2) 1) := by
          intro j hj Lj
          refine ⟨fun i ↦ by rw [(sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1,
            sdVarTrace_mem_bit], ?_⟩
          rw [(sdMatchTrace_at1 _ _ _ _ _ _ _ hj).2.1, (sdVarTrace_sign_at1 _ _ _).2]
          cases Lj.2 <;> simp
        refine ⟨hl_lt, ?_⟩
        by_cases hall : L0 = l ∧ L1 = l ∧ L2 = l
        · let ts : Fin 4 → Trace := ![t0, t1, t2, t3]
          exact hLU_rules expUpUnitRule List.mem_cons_self ts
            (fun i ↦ by
              fin_cases i
              · change t0 ∈ Function.update ΔM expSetU LU globalSetVar
                simpa [ΔM, ΔE, Formula.initSetEnv_apply, expSetE_eq, expSetM_eq, expSetU_eq,
                  globalSetVar_eq] using ht0K
              · change t1 ∈ Function.update ΔM expSetU LU expSetM
                simpa [ΔM, expSetM_eq, expSetU_eq] using ht1M
              · change t2 ∈ Function.update ΔM expSetU LU expSetM
                simpa [ΔM, expSetM_eq, expSetU_eq] using ht2M
              · change t3 ∈ Function.update ΔM expSetU LU expSetM
                simpa [ΔM, expSetM_eq, expSetU_eq] using ht3M)
            (by
              change QFFormula.satisfies
                (assignBinders Formula.emptyTraceEnv
                  [(0, globalSetVar), (1, expSetM), (2, expSetM), (3, expSetM)] ts)
                expUpUnitRule.step
              rw [expUpUnitRule_step]
              obtain ⟨ha0, ha1, ha2, ha3⟩ :=
                assignBinders_four globalSetVar expSetM expSetM expSetM ts
              simp only [QFFormula.satisfies_and, satisfies_expUpClauseHeader_iff,
                satisfies_sdEqVar_iff, ha0, ha1, ha2, ha3]
              have hts0 : ts 0 = t0 := rfl
              have hts1 : ts 1 = t1 := rfl
              have hts2 : ts 2 = t2 := rfl
              have hts3 : ts 3 = t3 := rfl
              rw [hts0, hts1, hts2, hts3]
              refine ⟨⟨(sdVarTrace_sign_at1 _ _ _).1,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.2.2.2.mpr rfl,
                fun n ↦ by
                  dsimp only [t1, t2]
                  rw [(sdMatchTrace_mem_aps q r 0 _ _ _ _ (by omega) n).1,
                    (sdMatchTrace_mem_aps q r 1 _ _ _ _ (by omega) n).1],
                fun n ↦ by
                  dsimp only [t1, t3]
                  rw [(sdMatchTrace_mem_aps q r 0 _ _ _ _ (by omega) n).1,
                    (sdMatchTrace_mem_aps q r 2 _ _ _ _ (by omega) n).1]⟩,
                heq_sat (j := 0) (by omega) hall.1, heq_sat (j := 1) (by omega) hall.2.1,
                heq_sat (j := 2) (by omega) hall.2.2⟩)
            (by decide)
        · have hex_pair : ∃ a b : ℕ × Bool,
              flipLit a ∈ S0 ∧ flipLit b ∈ S0 ∧
              (L0 = l ∨ L0 = a ∨ L0 = b) ∧
              (L1 = l ∨ L1 = a ∨ L1 = b) ∧
              (L2 = l ∨ L2 = a ∨ L2 = b) := by
            have h0_in : L0 ∈ ([L0, L1, L2] : Clause ℕ) := by simp
            have h1_in : L1 ∈ ([L0, L1, L2] : Clause ℕ) := by simp
            have h2_in : L2 ∈ ([L0, L1, L2] : Clause ℕ) := by simp
            rcases hmem_l with h0 | h1 | h2
            · by_cases h1' : L1 = l
              · have h2' : L2 ≠ l := fun h ↦ hall ⟨h0, h1', h⟩
                exact ⟨L2, L2, hrest L2 h2_in h2', hrest L2 h2_in h2',
                  Or.inl h0, Or.inl h1', Or.inr (Or.inl rfl)⟩
              · by_cases h2' : L2 = l
                · exact ⟨L1, L1, hrest L1 h1_in h1', hrest L1 h1_in h1',
                    Or.inl h0, Or.inr (Or.inl rfl), Or.inl h2'⟩
                · exact ⟨L1, L2, hrest L1 h1_in h1', hrest L2 h2_in h2',
                    Or.inl h0, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
            · by_cases h0' : L0 = l
              · have h2' : L2 ≠ l := fun h ↦ hall ⟨h0', h1, h⟩
                exact ⟨L2, L2, hrest L2 h2_in h2', hrest L2 h2_in h2',
                  Or.inl h0', Or.inl h1, Or.inr (Or.inl rfl)⟩
              · by_cases h2' : L2 = l
                · exact ⟨L0, L0, hrest L0 h0_in h0', hrest L0 h0_in h0',
                    Or.inr (Or.inl rfl), Or.inl h1, Or.inl h2'⟩
                · exact ⟨L0, L2, hrest L0 h0_in h0', hrest L2 h2_in h2',
                    Or.inr (Or.inl rfl), Or.inl h1, Or.inr (Or.inr rfl)⟩
            · by_cases h0' : L0 = l
              · have h1' : L1 ≠ l := fun h ↦ hall ⟨h0', h, h2⟩
                exact ⟨L1, L1, hrest L1 h1_in h1', hrest L1 h1_in h1',
                  Or.inl h0', Or.inr (Or.inl rfl), Or.inl h2⟩
              · by_cases h1' : L1 = l
                · exact ⟨L0, L0, hrest L0 h0_in h0', hrest L0 h0_in h0',
                    Or.inr (Or.inl rfl), Or.inl h1', Or.inl h2⟩
                · exact ⟨L0, L1, hrest L0 h0_in h0', hrest L1 h1_in h1',
                    Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl h2⟩
          rcases hex_pair with ⟨a, b, haS, hbS, hC0, hC1, hC2⟩
          let t4 := sdVarTrace r a.1 (!a.2)
          let t5 := sdVarTrace r b.1 (!b.2)
          let ts : Fin 6 → Trace := ![t0, t1, t2, t3, t4, t5]
          exact hLU_rules expUpPropRule (List.mem_cons_of_mem _ List.mem_cons_self) ts
            (fun i ↦ by
              fin_cases i
              · change t0 ∈ Function.update ΔM expSetU LU globalSetVar
                simpa [ΔM, ΔE, Formula.initSetEnv_apply, expSetE_eq, expSetM_eq, expSetU_eq,
                  globalSetVar_eq] using ht0K
              · change t1 ∈ Function.update ΔM expSetU LU expSetM
                simpa [ΔM, expSetM_eq, expSetU_eq] using ht1M
              · change t2 ∈ Function.update ΔM expSetU LU expSetM
                simpa [ΔM, expSetM_eq, expSetU_eq] using ht2M
              · change t3 ∈ Function.update ΔM expSetU LU expSetM
                simpa [ΔM, expSetM_eq, expSetU_eq] using ht3M
              · change t4 ∈ Function.update ΔM expSetU LU expSetU
                simpa [S0, flipLit_apply] using haS.2
              · change t5 ∈ Function.update ΔM expSetU LU expSetU
                simpa [S0, flipLit_apply] using hbS.2)
            (by
              change QFFormula.satisfies
                (assignBinders Formula.emptyTraceEnv
                  [(0, globalSetVar), (1, expSetM), (2, expSetM), (3, expSetM),
                   (4, expSetU), (5, expSetU)] ts)
                expUpPropRule.step
              rw [expUpPropRule_step]
              obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ :=
                assignBinders_six globalSetVar expSetM expSetM expSetM expSetU expSetU ts
              simp only [QFFormula.satisfies_and, QFFormula.satisfies_or,
                satisfies_expUpClauseHeader_iff, satisfies_sdEqVar_iff, satisfies_sdNegVar_iff,
                ha0, ha1, ha2, ha3, ha4, ha5]
              have hts0 : ts 0 = t0 := rfl
              have hts1 : ts 1 = t1 := rfl
              have hts2 : ts 2 = t2 := rfl
              have hts3 : ts 3 = t3 := rfl
              have hts4 : ts 4 = t4 := rfl
              have hts5 : ts 5 = t5 := rfl
              rw [hts0, hts1, hts2, hts3, hts4, hts5]
              refine ⟨⟨(sdVarTrace_sign_at1 _ _ _).1,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.1.mpr rfl,
                (sdMatchTrace_at1 _ _ _ _ _ _ _ (by omega)).2.2.2.2.2.2.mpr rfl,
                fun n ↦ by
                  dsimp only [t1, t2]
                  rw [(sdMatchTrace_mem_aps q r 0 _ _ _ _ (by omega) n).1,
                    (sdMatchTrace_mem_aps q r 1 _ _ _ _ (by omega) n).1],
                fun n ↦ by
                  dsimp only [t1, t3]
                  rw [(sdMatchTrace_mem_aps q r 0 _ _ _ _ (by omega) n).1,
                    (sdMatchTrace_mem_aps q r 2 _ _ _ _ (by omega) n).1]⟩,
                ?_, ?_, ?_, ?_⟩
              · rcases hmem_l with h | h | h
                · exact Or.inl (heq_sat (j := 0) (by omega) h)
                · exact Or.inr (Or.inl (heq_sat (j := 1) (by omega) h))
                · exact Or.inr (Or.inr (heq_sat (j := 2) (by omega) h))
              · rcases hC0 with h | h | h
                · exact Or.inl (heq_sat (j := 0) (by omega) h)
                · exact Or.inr (Or.inl (by
                    dsimp only [t1, t4]; rw [h]; exact hneg_sat (j := 0) (by omega) a))
                · exact Or.inr (Or.inr (by
                    dsimp only [t1, t5]; rw [h]; exact hneg_sat (j := 0) (by omega) b))
              · rcases hC1 with h | h | h
                · exact Or.inl (heq_sat (j := 1) (by omega) h)
                · exact Or.inr (Or.inl (by
                    dsimp only [t2, t4]; rw [h]; exact hneg_sat (j := 1) (by omega) a))
                · exact Or.inr (Or.inr (by
                    dsimp only [t2, t5]; rw [h]; exact hneg_sat (j := 1) (by omega) b))
              · rcases hC2 with h | h | h
                · exact Or.inl (heq_sat (j := 2) (by omega) h)
                · exact Or.inr (Or.inl (by
                    dsimp only [t3, t4]; rw [h]; exact hneg_sat (j := 2) (by omega) a))
                · exact Or.inr (Or.inr (by
                    dsimp only [t3, t5]; rw [h]; exact hneg_sat (j := 2) (by omega) b)))
            (by decide)
      have hup_sub : upLfp cnf ⊆ S0 := by
        refine Set.iUnion_subset fun n ↦ ?_
        induction n with
        | zero => exact Set.empty_subset _
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact (upStep_mono cnf ih).trans hS0_closed
      rintro t ⟨v, hv, s, hmem, rfl⟩
      exact (hup_sub hmem).2
  -- Evaluate the outer formula using `hU_eq`.
  have hE_eq := fixpointLfp_expSetE_eq hq c
  have hM_eq := fixpointLfp_expSetM_eq c
  dsimp only at hE_eq hM_eq
  simp only [FpFormula.models_iff, phiExpHard_eq]
  rw [FpFormula.satisfies_fixpoint_iff hΔ0]
  change FpFormula.satisfies K.traces Formula.emptyTraceEnv
    (Function.update (Formula.initSetEnv K.traces) expSetE
      (fixpointLfp K.traces Formula.emptyTraceEnv (Formula.initSetEnv K.traces)
        expSetE expEvalRules)) _ ↔ _
  rw [hE_eq, FpFormula.satisfies_fixpoint_iff hΔE]
  rw [hM_eq, FpFormula.satisfies_fixpoint_iff hΔM, hU_eq]
  simp only [FpFormula.satisfies_forallTrace, FpFormula.satisfies_qf, Function.update_self,
    QFFormula.satisfies_neg, QFFormula.satisfies_and, QFFormula.satisfies_iff,
    satisfies_sdSameBit_iff, satisfies_sdAt1_iff,
    Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega)]
  constructor
  · rintro hall ⟨v, hv, ht, hf⟩
    have hcontra := hall (sdVarTrace r v true) ⟨v, hv, true, ht, rfl⟩
      (sdVarTrace r v false) ⟨v, hv, false, hf, rfl⟩
    refine hcontra ⟨fun n ↦ ?_, ?_⟩
    · simp only [sdVarTrace_mem_bit]
    · simp [(sdVarTrace_sign_at1 _ _ _).2]
  · intro hcons t1 ht1 t2 ht2 hbad
    rcases ht1 with ⟨v1, hv1, s1, hu1, rfl⟩
    rcases ht2 with ⟨v2, hv2, s2, hu2, rfl⟩
    have hv_eq : v1 = v2 := nat_eq_of_testBit_lt hv1 hv2 fun m hm ↦ by
      have h := hbad.1 (m + 2)
      rw [sdVarTrace_mem_bit, sdVarTrace_mem_bit] at h
      exact Bool.eq_iff_iff.mpr (by simpa [hm] using h)
    subst v2
    have hs_ne : s1 ≠ s2 := by
      have h := hbad.2
      rw [(sdVarTrace_sign_at1 _ _ _).2, (sdVarTrace_sign_at1 _ _ _).2] at h
      cases s1 <;> cases s2 <;> simp at h ⊢
    cases s1 <;> cases s2
    · exact hs_ne rfl
    · exact hcons ⟨v1, hv1, hu2, hu1⟩
    · exact hcons ⟨v1, hv1, hu1, hu2⟩
    · exact hs_ne rfl

end CircuitCorrectness

/-! ### Theorem `proofs:fpexpcomplete:complete`: EXP-Hardness and EXP-Completeness -/

/-- **Theorem `proofs:fpexpcomplete:complete` (hardness)**: `MCFixpointAcyclic phiExpHard` is
`EXP`-hard under polynomial-time many-one reductions. -/
theorem mcFixpointAcyclic_expHard :
    PolyTimeHard @EXP encKripke (MCFixpointAcyclic phiExpHard) := by
  intro α enc A hA
  rw [mem_EXP_iff] at hA
  obtain ⟨d, c₁, c₂, s, hdec⟩ := hA
  obtain ⟨k, State, hfin, tm, htm⟩ := hdec
  let _ : Fintype State := Fintype.ofFinite State
  classical
  let T (a : α) : ℕ := c₁ * 2 ^ (enc a).length ^ d + c₂ + (enc a).length + 1
  let q (a : α) : ℕ := Tableau.clauseBits k State (T a)
  let r (a : α) : ℕ := Tableau.labelBits k State (T a)
  let inp (a : α) : SuccinctDAGInput :=
    (((q a, r a), Tableau.Decoder.decoderCode tm (enc a, (enc a).length, T a)), (true, []))
  let red : α → KripkeStructure :=
    (fun p : SuccinctDAGInput ↦ succinctDAG p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) ∘ inp
  refine ⟨red, ?_, fun a ↦ ?_⟩
  · -- Polynomial-time computability of `red`.
    have hEncBits : ComputableInPolyTime (fun a : α ↦ enc a) enc encBits :=
      ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
    have hLenU : ComputableInPolyTime (fun a : α ↦ (enc a).length) enc encUnary :=
      ComputableInPolyTime.encoding_length enc
    have hLenB : ComputableInPolyTime (fun a : α ↦ (enc a).length) enc encNat :=
      ComputableInPolyTime.unary_to_binary.comp hLenU
    have hPow2 : ComputableInPolyTime (fun a : α ↦ 2 ^ (enc a).length ^ d) enc encNat :=
      ComputableInPolyTime.binary_two_pow.comp
        ((ComputableInPolyTime.unary_pow d).comp hLenU)
    have hT : ComputableInPolyTime T enc encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c₁) hPow2)
            (ComputableInPolyTime.const c₂))
          hLenB)
        (ComputableInPolyTime.const 1)
    have hTSize : ComputableInPolyTime (fun a : α ↦ (T a).size) enc encUnary :=
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.natBits.comp hT)).of_enc_eq
        fun a ↦ congrArg encUnary (by simp [Nat.size_eq_bits_len])
    have h2T : ComputableInPolyTime (fun a : α ↦ 2 * T a) enc encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hT
    have hColBits : ComputableInPolyTime (fun a : α ↦ Tableau.colBits (T a)) enc encUnary :=
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.natBits.comp h2T)).of_enc_eq
        fun a ↦ congrArg encUnary (by
          change Tableau.colBits (T a) = (2 * T a).bits.length
          rw [Tableau.colBits, Nat.size_eq_bits_len])
    have hTimeBits : ComputableInPolyTime (fun a : α ↦ Tableau.timeBits (T a)) enc encUnary :=
      hTSize.of_enc_eq fun a ↦ congrArg encUnary (by simp [Tableau.timeBits])
    have hSumBits := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.const (Tableau.slotBits k State)) hColBits) hTimeBits
    have hQ : ComputableInPolyTime q enc encUnary :=
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 4) hSumBits).of_enc_eq
        fun _ ↦ rfl
    have hR : ComputableInPolyTime r enc encUnary :=
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hSumBits).of_enc_eq
        fun _ ↦ rfl
    have hCode := (MIP.computableInPolyTime_decoderCode tm).comp
      (hEncBits.prod (hLenB.prod hT))
    have hInp : ComputableInPolyTime inp enc encSuccinctDAGInput :=
      ((hQ.prod hR).prod hCode).prod
        ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.const []))
    exact computableInPolyTime_succinctDAG.comp hInp
  · -- Correctness: `a ∈ A ↔ red a ∈ MCFixpointAcyclic phiExpHard`.
    have hnT : (enc a).length < 2 * T a := by dsimp [T]; omega
    obtain ⟨c, hcode, _, heval⟩ :=
      Tableau.Decoder.exists_decoder tm (enc a) (n := (enc a).length) (T := T a) hnT le_rfl
    have hq_pos : 1 ≤ q a := by dsimp [q, Tableau.clauseBits]; omega
    have hred_eq : red a = succinctDAG (q a) (r a) c.code true [] := by
      simp [red, inp, hcode]
    have hacyc : (red a).IsAcyclic := by rw [hred_eq]; exact succinctDAG_isAcyclic _ _ _ _ _
    simp only [mem_mcFixpointAcyclic_iff, hacyc, true_and]
    rw [hred_eq, succinctDAG_models_phiExpHard_iff hq_pos c
      (Tableau.succinctCNF tm (enc a) (enc a).length (T a))
      (Tableau.length_succinctCNF tm (enc a) (enc a).length (T a))
      (fun C hC ↦ Tableau.length_of_mem_succinctCNF tm hC)
      (fun C hC l hl ↦ Tableau.lt_two_pow_labelBits_of_mem_vars tm hnT le_rfl
        (CNF.mem_vars.mpr ⟨C, hC, l.2, hl⟩))
      (fun idx hidx ↦ by
        have hget : (Tableau.succinctCNF tm (enc a) (enc a).length (T a))[idx]'(by
            rw [Tableau.length_succinctCNF]; exact hidx) =
            Tableau.clauseAt tm (enc a) (enc a).length (T a) idx := by
          simp [Tableau.succinctCNF]
        rw [hget]
        exact heval idx hidx)]
    rw [← satisfiable_succinctCNF_iff_upLfp_consistent tm hnT,
      Tableau.satisfiable_succinctCNF_iff tm hnT le_rfl]
    have hrun := (htm a).runFrom_of_le (J := T a) (by dsimp [T]; omega)
    constructor
    · intro ha
      refine ⟨enc a, rfl, List.prefix_refl _, ?_⟩
      rw [hrun.2]
      simp only [MultiTapeTM.indicator, ha, ↓reduceIte]
      rfl
    · rintro ⟨y, hylen, hpref, hout⟩
      have hy : y = enc a := (hpref.eq_of_length hylen.symm).symm
      subst hy
      rw [hrun.2] at hout
      by_contra hna
      simp only [MultiTapeTM.indicator, hna, ↓reduceIte] at hout
      cases hout

/-- **Theorem `proofs:fpexpcomplete:complete`**: `MCFixpointAcyclic phiExpHard` is `EXP`-complete
under polynomial-time many-one reductions. -/
theorem mcFixpointAcyclic_expComplete :
    PolyTimeComplete @EXP encKripke (MCFixpointAcyclic phiExpHard) :=
  ⟨mcFixpointAcyclic_mem_EXP phiExpHard, mcFixpointAcyclic_expHard⟩

end Papers.arxiv_2601_12361
