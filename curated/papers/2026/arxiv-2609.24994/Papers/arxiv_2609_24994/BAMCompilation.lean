module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Sajani Vithana, Atefeh Gilani,
   Lalitha Sankar, Oliver Kosut, Flavio P. Calmon, "Feedback Coding Enables Inference-Time
   Covert Agentic Communication", arXiv:2609.24994 (v1), https://arxiv.org/abs/2609.24994.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24994.AdversaryCompilation
public import Papers.arxiv_2609_24994.BAMCircuits
public import Papers.arxiv_2609_24994.Defs
public import Papers.arxiv_2609_24994.Protocol
public import Papers.arxiv_2609_24994.Security

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Token-by-Token BAM Oracle-Circuit Compilation and Adversary Lifting

This module verifies the full `OracleCircuit` realization of `bamNonceOracle` via
`bamNonceSimCirc` (`BAMCircuits.lean`), lifts polynomial-time transcript adversaries
(`isPolyTimeAdversaryFamily_liftTranscriptAdversary`), and constructs the canonical polynomial-size
PRF distinguisher family realizing `bamPRFDistinguisher` for Section 5 and Appendix B
(`Arxiv.tex:543-563, 930-1007`) of Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar,
Oliver Kosut, and Flavio P. Calmon, *"Feedback Coding Enables Inference-Time Covert Agentic
Communication"* (`arXiv:2609.24994v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external `megatheorem` dependencies.

## Main declarations

- **BAM oracle simulator `OracleCircuit` verification**:
  `canonicalQueriesAt_bamNonceSimCirc`, `isRealizedByOracleCircuit_bamNonceSimCirc`, and
  `isPolyTimeOracleSimulator_bamNonceOracle`.
- **Transcript adversary lifting & canonical PRF distinguisher compilation**:
  `isPolyTimeAdversaryFamily_liftTranscriptAdversary`,
  `exists_canonical_distinguisher_bamPRFDistinguisher_nonce`,
  `exists_canonical_distinguisher_bamPRFDistinguisher`, and
  `isPolyCircuitDistinguisherFamily_bamPRFDistinguisher`.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal

/-! ### 1. Codec Helpers -/

section Helpers

private lemma decode_prod_boundedList_encode {X Nonce : Type*}
    {cNonce : Computability.BitCodec Nonce} {cTok : Computability.BitCodec X}
    (hcN : cNonce.IsFaithful) (hcT : cTok.IsFaithful) (turnBudget : ℕ)
    (ν : Nonce) {xs : List X} (hxs : xs.length ≤ turnBudget) :
    (cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)).decode
      ((cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)).encode (ν, xs)) =
      (ν, xs) := by
  have hcN' := (Computability.BitCodec.isFaithful_iff).mp hcN
  have hcObs := (Computability.BitCodec.isFaithfulOn_iff).mp
    (Computability.BitCodec.isFaithfulOn_boundedList turnBudget hcT)
  let cObs₀ := Computability.BitCodec.boundedList turnBudget cTok
  have hwp : (cNonce.prod cObs₀).width = cNonce.width + cObs₀.width :=
    Computability.BitCodec.width_prod cNonce cObs₀
  let w : Fin (cNonce.width + cObs₀.width) → Bool := (cNonce.prod cObs₀).encode (ν, xs)
  change (cNonce.prod cObs₀).decode w = (ν, xs)
  rw [Computability.BitCodec.decode_prod_apply]
  have h1 : (fun i : Fin cNonce.width ↦ w ⟨i.1, by omega⟩) = cNonce.encode ν := by
    ext i
    have hi := i.isLt
    have h_ep := Computability.BitCodec.encode_prod_apply cNonce cObs₀ (ν, xs) ⟨i.1, by omega⟩
    simp only [hi, ↓reduceDIte] at h_ep
    exact h_ep
  have h2 : (fun j : Fin cObs₀.width ↦ w ⟨cNonce.width + j.1, by omega⟩) = cObs₀.encode xs := by
    ext j
    have hj := j.isLt
    have h_ep := Computability.BitCodec.encode_prod_apply cNonce cObs₀ (ν, xs)
      ⟨cNonce.width + j.1, by omega⟩
    have hnot : ¬ cNonce.width + j.1 < cNonce.width := by omega
    simp only [hnot, ↓reduceDIte] at h_ep
    refine h_ep.trans ?_
    congr 1; ext; dsimp only; omega
  rw [h1, h2, hcN' ν, hcObs xs hxs]

end Helpers

/-! ### 2. `evalPMF` & Canonical-Query Verification for `bamNonceSimCirc` -/

section BAMSimulatorCorrectness

private lemma evalPMF_bamStepsOracleCirc_halted {X Nonce B₁ B₂ B₃ : Type*}
    {wP wM stepCoins : ℕ}
    (cNonce : Computability.BitCodec Nonce) (cTok : Computability.BitCodec X)
    (cDig : Computability.BitCodec (BAMDigest B₁ B₂ B₃))
    (pad : X) (h turnBudget : ℕ) [NeZero turnBudget]
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput wP wM cDig.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width stepCoins)
      (Fin cTok.width))
    (O : BAMPRFDomain Nonce X h turnBudget → BAMDigest B₁ B₂ B₃) :
    ∀ (t rem : ℕ) (htr : t + rem = turnBudget)
      (v : BAMStateWire wP wM cNonce.width
        (Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).width → Bool),
      v (Sum.inr (Sum.inr (Sum.inl ()))) = true →
      (bamStepsOracleCirc cNonce cTok cDig pad h turnBudget isEOSCirc stepCirc t rem
          htr).evalPMF
          (bamDomCodec cNonce cTok h turnBudget).decode cDig.encode O v =
        PMF.pure v := by
  intro t rem
  induction rem generalizing t with
  | zero =>
    intro htr v _
    rw [bamStepsOracleCirc_zero, Computability.OracleCircuit.evalPMF_pure,
      BooleanCircuit.MultiCircuit.eval_id]
  | succ rem ih =>
    intro htr v hv
    rw [bamStepsOracleCirc_succ, Computability.OracleCircuit.evalPMF_seq,
      bamOneStepOracleCirc_def, Computability.OracleCircuit.evalPMF_seq,
      Computability.OracleCircuit.evalPMF_seq, Computability.OracleCircuit.evalPMF_query,
      PMF.pure_bind, evalPMF_coin_eq, PMF.bind_map]
    have hpt : ∀ (wDig : Fin cDig.width → Bool) (r : Fin stepCoins → Bool),
        (Computability.OracleCircuit.pure
            (WDom := Fin (bamDomCodec cNonce cTok h turnBudget).width)
            (WOut := Fin cDig.width)
            (bamStepPureCirc (wP := wP) (wM := wM) (wN := cNonce.width) cTok cDig turnBudget
              ⟨t, by omega⟩ isEOSCirc stepCirc)).evalPMF
            (bamDomCodec cNonce cTok h turnBudget).decode cDig.encode O
            (Sum.elim (Sum.elim v wDig) (fun k : ULift.{0} (Fin stepCoins) ↦ r k.down)) =
          PMF.pure v := fun wDig r ↦ by
      rw [Computability.OracleCircuit.evalPMF_pure,
        eval_bamStepPureCirc_halted cTok cDig turnBudget ⟨t, by omega⟩ isEOSCirc stepCirc hv
          wDig _]
    simp_rw [Function.comp_def, hpt]
    rw [PMF.bind_const, PMF.pure_bind]
    exact ih (t + 1) (by omega) v hv

private lemma evalPMF_bamStepsOracleCirc_active {Prompt X DistIdx Nonce B₁ B₂ B₃ M : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) [NeZero turnBudget]
    (cPrompt : Computability.BitCodec Prompt)
    (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (hcT : cTok.IsFaithful)
    (cNonce : Computability.BitCodec Nonce) (hcN : cNonce.IsFaithful)
    (cB₁ : Computability.BitCodec B₁) (hc₁ : cB₁.IsFaithful)
    (cB₂ : Computability.BitCodec B₂) (hc₂ : cB₂.IsFaithful)
    (cB₃ : Computability.BitCodec B₃) (hc₃ : cB₃.IsFaithful)
    (stepCoins : ℕ)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width))
    (hreal : IsRealizedByBAMTokenCircuits bam hp tok chan toIdx toPerm toRand isEOS turnBudget
      cPrompt cMsg cTok cB₁ cB₂ cB₃ stepCoins isEOSCirc stepCirc)
    (O : BAMPRFDomain Nonce X bam.h turnBudget → BAMDigest B₁ B₂ B₃)
    (ρ : Prompt) (m : M) (ν : Nonce) :
    ∀ (t rem : ℕ) (htr : t + rem = turnBudget) (trace : List (X × BAMDigest B₁ B₂ B₃)),
      trace.length = t →
      let cDig := bamDigestCodec cB₁ cB₂ cB₃
      let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
      let cObs := cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)
      ((bamStepsOracleCirc cNonce cTok cDig pad bam.h turnBudget isEOSCirc stepCirc t rem
            htr).evalPMF
          (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O
          (mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
            (cTrace.encode trace))).map
          (fun v ↦ cObs.decode ((bamExtractObsCirc cPrompt.width cMsg.width turnBudget cNonce cTok
            cDig).eval v)) =
        (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget O ν m ρ rem
          (trace.map Prod.fst) (bamTrackerOfTrace bam hp tok toIdx toPerm toRand trace)).map
          (fun suffix ↦ (ν, trace.map Prod.fst ++ suffix)) := by
  have hcDom := (Computability.BitCodec.isFaithful_iff).mp
    (isFaithful_bamDomCodec hcN hcT bam.h turnBudget)
  have hcDig := (Computability.BitCodec.isFaithful_iff).mp
    (isFaithful_bamDigestCodec hc₁ hc₂ hc₃)
  intro t rem
  induction rem generalizing t with
  | zero =>
    intro htr trace hlen
    dsimp only
    rw [bamStepsOracleCirc_zero, Computability.OracleCircuit.evalPMF_pure, PMF.pure_map,
      BooleanCircuit.MultiCircuit.eval_id, eval_bamExtractObsCirc, bamOracleTranscript_zero,
      PMF.pure_map, List.append_nil]
    congr 1
    exact decode_prod_boundedList_encode hcN hcT turnBudget ν (by simp [hlen, ← htr])
  | succ rem ih =>
    intro htr trace hlen
    dsimp only
    have hlt : (trace.map Prod.fst).length < turnBudget := by rw [List.length_map, hlen]; omega
    rw [bamStepsOracleCirc_succ, Computability.OracleCircuit.evalPMF_seq,
      bamOneStepOracleCirc_def, Computability.OracleCircuit.evalPMF_seq,
      Computability.OracleCircuit.evalPMF_seq, Computability.OracleCircuit.evalPMF_query,
      PMF.pure_bind, evalPMF_coin_eq, PMF.bind_map, PMF.bind_bind]
    simp_rw [PMF.map_bind, Function.comp_def]
    let cDig := bamDigestCodec cB₁ cB₂ cB₃
    let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
    let cObs := cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)
    have hq_eval :
        (bamDomCodec cNonce cTok bam.h turnBudget).decode
          ((bamQueryAtCirc cPrompt.width cMsg.width cNonce cTok cDig pad bam.h turnBudget
              ⟨t, by omega⟩).eval
            (mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
              (cTrace.encode trace))) =
          (ν, contextWindow pad bam.h (trace.map Prod.fst), ⟨t, by omega⟩) := by
      rw [eval_bamQueryAtCirc_active cNonce cTok cDig pad bam.h turnBudget
        ⟨t, by omega⟩ (cPrompt.encode ρ) (cMsg.encode m) ν trace hlen]
      exact hcDom _
    rw [hq_eval]
    let d := O (ν, contextWindow pad bam.h (trace.map Prod.fst), ⟨t, by omega⟩)
    let wTok (r : Fin stepCoins → Bool) := stepCirc.eval (Sum.elim
      (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) (cDig.encode d))
      (Sum.elim (cTrace.encode trace) r))
    let x (r : Fin stepCoins → Bool) := cTok.decode (wTok r)
    have hstep_pt : ∀ r : Fin stepCoins → Bool,
        ((Computability.OracleCircuit.pure
            (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width)
            (WOut := Fin cDig.width)
            (bamStepPureCirc (wP := cPrompt.width) (wM := cMsg.width) (wN := cNonce.width)
              cTok cDig turnBudget ⟨t, by omega⟩ isEOSCirc stepCirc)).evalPMF
            (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O
            (Sum.elim (Sum.elim
              (mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
                (cTrace.encode trace))
              (cDig.encode d))
              (fun k : ULift.{0} (Fin stepCoins) ↦ r k.down))).bind
          (fun v' ↦ ((bamStepsOracleCirc cNonce cTok cDig pad bam.h turnBudget isEOSCirc stepCirc
              (t + 1) rem (by omega)).evalPMF
              (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O v').map
              (fun v'' ↦ cObs.decode ((bamExtractObsCirc cPrompt.width cMsg.width turnBudget cNonce
                cTok cDig).eval v''))) =
        if isEOS (x r) then PMF.pure (ν, trace.map Prod.fst ++ [x r])
        else (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget O
            ν m ρ rem (trace.map Prod.fst ++ [x r])
            (stepBAMTracker bam hp tok (expandDigest toIdx toPerm toRand d).1
              (expandDigest toIdx toPerm toRand d).2 (x r)
              (bamTrackerOfTrace bam hp tok toIdx toPerm toRand trace))).map
            (fun suffix ↦ (ν, trace.map Prod.fst ++ (x r :: suffix))) := fun r ↦ by
      rw [Computability.OracleCircuit.evalPMF_pure, PMF.pure_bind]
      change ((bamStepsOracleCirc cNonce cTok cDig pad bam.h turnBudget isEOSCirc stepCirc
          (t + 1) rem (by omega)).evalPMF
          (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O
          ((bamStepPureCirc (wP := cPrompt.width) (wM := cMsg.width) (wN := cNonce.width)
            cTok cDig turnBudget ⟨t, by omega⟩ isEOSCirc stepCirc).eval
            (Sum.elim (Sum.elim
              (mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
                (cTrace.encode trace)) (cDig.encode d))
              (fun k : ULift.{0} (Fin stepCoins) ↦ r k.down)))).map _ = _
      rw [eval_bamStepPureCirc_active cTok cDig turnBudget ⟨t, by omega⟩ isEOSCirc stepCirc rfl]
      have hwTok_eq : cTok.encode (x r) = wTok r := hreal.2.2 ρ m d trace r (by omega)
      have heos : isEOSCirc.eval (wTok r) PUnit.unit = isEOS (x r) := by
        rw [← hwTok_eq]; exact hreal.1 (x r)
      have htrace_eq := traceUpdate_eq_boundedList_append turnBudget cTok cDig ⟨t, by omega⟩
        trace hlen (x r) d
      have hupd_eq :
          (fun idx : Fin cTrace.width ↦
            if idx.1 / (1 + (cTok.prod cDig).width) = t then
              if _ : idx.1 % (1 + (cTok.prod cDig).width) = 0 then true
              else if h1 : idx.1 % (1 + (cTok.prod cDig).width) - 1 < cTok.width then
                wTok r ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1, h1⟩
              else cDig.encode d ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1 - cTok.width, by
                have := Nat.mod_lt idx.1 (by omega : 0 < 1 + (cTok.prod cDig).width)
                have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
                omega⟩
            else cTrace.encode trace idx) = cTrace.encode (trace ++ [(x r, d)]) := by
        rw [← hwTok_eq]
        exact htrace_eq
      have hw1 : (fun i ↦ mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
          (cTrace.encode trace) (Sum.inl (Sum.inl i))) = cPrompt.encode ρ := rfl
      have hw2 : (fun j ↦ mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
          (cTrace.encode trace) (Sum.inl (Sum.inr j))) = cMsg.encode m := rfl
      have hw3 : (fun a ↦ mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
          (cTrace.encode trace) (Sum.inr (Sum.inl a))) = cNonce.encode ν := rfl
      have hw4 : ∀ idx, mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
          (cTrace.encode trace) (Sum.inr (Sum.inr (Sum.inr idx))) = cTrace.encode trace idx :=
        fun _ ↦ rfl
      rw [hw1, hw2, hw3]
      simp_rw [hw4]
      rw [heos, hupd_eq]
      by_cases hx : isEOS (x r) = true
      · rw [hx, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        rw [evalPMF_bamStepsOracleCirc_halted cNonce cTok cDig pad bam.h turnBudget isEOSCirc
            stepCirc O (t + 1) rem (by omega) _ rfl,
          PMF.pure_map, eval_bamExtractObsCirc,
          decode_prod_boundedList_encode hcN hcT turnBudget ν (by simp [hlen]; omega)]
        simp only [List.map_append, List.map_cons, List.map_nil]
      · have hxf : isEOS (x r) = false := Bool.eq_false_iff.mpr hx
        rw [hxf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hih := ih (t + 1) (by omega) (trace ++ [(x r, d)]) (by simp [hlen])
        rw [hih]
        simp only [List.map_append, List.map_cons, List.map_nil,
          bamTrackerOfTrace_append_singleton, List.append_assoc, List.cons_append,
          List.nil_append]
    have hbind_eq :
        ((PMF.uniformFintype (Fin stepCoins → Bool)).bind fun r ↦
          ((Computability.OracleCircuit.pure
              (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width)
              (WOut := Fin cDig.width)
              (bamStepPureCirc (wP := cPrompt.width) (wM := cMsg.width) (wN := cNonce.width)
                cTok cDig turnBudget ⟨t, by omega⟩ isEOSCirc stepCirc)).evalPMF
              (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O
              (Sum.elim (Sum.elim
                (mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
                  (cTrace.encode trace))
                (cDig.encode d))
                (fun k : ULift.{0} (Fin stepCoins) ↦ r k.down))).bind
            (fun v' ↦ ((bamStepsOracleCirc cNonce cTok cDig pad bam.h turnBudget isEOSCirc stepCirc
                (t + 1) rem (by omega)).evalPMF
                (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O v').map
                (fun v'' ↦ cObs.decode ((bamExtractObsCirc cPrompt.width cMsg.width
                  turnBudget cNonce cTok cDig).eval v'')))) =
          (PMF.uniformFintype (Fin stepCoins → Bool)).bind (fun r ↦
            if isEOS (x r) then PMF.pure (ν, trace.map Prod.fst ++ [x r])
            else (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget O
                ν m ρ rem (trace.map Prod.fst ++ [x r])
                (stepBAMTracker bam hp tok (expandDigest toIdx toPerm toRand d).1
                  (expandDigest toIdx toPerm toRand d).2 (x r)
                  (bamTrackerOfTrace bam hp tok toIdx toPerm toRand trace))).map
                (fun suffix ↦ (ν, trace.map Prod.fst ++ (x r :: suffix)))) := by
      congr 1; funext r; exact hstep_pt r
    rw [hbind_eq, bamOracleTranscript_succ]
    simp only [hlt, ↓reduceDIte]
    have hidx : (⟨(trace.map Prod.fst).length, hlt⟩ : Fin turnBudget) = ⟨t, by omega⟩ := by
      ext; simp [hlen]
    rw [hidx]
    have hlaw : (PMF.uniformFintype (Fin stepCoins → Bool)).map x =
        stegoNextToken chan
          (bamSelectSymbol bam hp (bamTrackerOfTrace bam hp tok toIdx toPerm toRand trace)
            m (expandDigest toIdx toPerm toRand d).2)
          (expandDigest toIdx toPerm toRand d).1 ρ (trace.map Prod.fst) :=
      hreal.2.1 ρ m d trace (by omega)
    rw [← hlaw, PMF.bind_map, PMF.map_bind]
    congr 1; funext r
    dsimp only [Function.comp_def]
    split_ifs
    · rw [PMF.pure_map]
    · rw [PMF.map_comp]
      rfl

/-- `bamNonceSimCirc` emits exclusively canonical query codewords in
`Set.range (bamDomCodec cNonce cTok bam.h turnBudget).encode` without canonicalizer circuits. -/
theorem canonicalQueriesAt_bamNonceSimCirc {Prompt X Nonce B₁ B₂ B₃ M : Type*}
    (bam : BAMProtocol) (pad : X) (turnBudget : ℕ) [NeZero turnBudget]
    (cPrompt : Computability.BitCodec Prompt)
    (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (hcT : cTok.IsFaithful)
    (cNonce : Computability.BitCodec Nonce) (hcN : cNonce.IsFaithful)
    (cB₁ : Computability.BitCodec B₁)
    (cB₂ : Computability.BitCodec B₂)
    (cB₃ : Computability.BitCodec B₃)
    (nonceCoins stepCoins : ℕ)
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (hN_canon : ∀ r, cNonce.encode (cNonce.decode (nonceCirc.eval r)) = nonceCirc.eval r)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width))
    (hStep_canon : ∀ (ρ : Prompt) (m : M) (d : BAMDigest B₁ B₂ B₃)
        (trace : List (X × BAMDigest B₁ B₂ B₃)) (r : Fin stepCoins → Bool),
      trace.length < turnBudget →
      let cDig := bamDigestCodec cB₁ cB₂ cB₃
      let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
      let w := stepCirc.eval (Sum.elim
        (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) (cDig.encode d))
        (Sum.elim (cTrace.encode trace) r))
      cTok.encode (cTok.decode w) = w) :
    let cDig := bamDigestCodec cB₁ cB₂ cB₃
    let cObs := cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)
    CanonicalQueriesAt
      (bamDomCodec cNonce cTok bam.h turnBudget).decode
      (bamDomCodec cNonce cTok bam.h turnBudget).encode
      (fun w ↦ cDig.encode (cDig.decode w) = w)
      (fun w ↦ ∃ ρ m, w = fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down)
      (fun w ↦ cObs.encode (cObs.decode (fun j ↦ w ⟨j⟩)) = fun j ↦ w ⟨j⟩)
      (bamNonceSimCirc bam pad turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃
        nonceCoins stepCoins nonceCirc isEOSCirc stepCirc) := by
  let cDig := bamDigestCodec cB₁ cB₂ cB₃
  let cTrace := Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)
  let cObs := cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)
  have hcDom := (Computability.BitCodec.isFaithful_iff).mp
    (isFaithful_bamDomCodec hcN hcT bam.h turnBudget)
  have hpre : CanonicalQueriesAt
      (bamDomCodec cNonce cTok bam.h turnBudget).decode
      (bamDomCodec cNonce cTok bam.h turnBudget).encode
      (fun w ↦ cDig.encode (cDig.decode w) = w)
      (fun w ↦ ∃ ρ m, w = fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down)
      (fun w ↦ ∃ ρ m, w = Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
      (Computability.OracleCircuit.pure
        (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width)
        (WOut := Fin cDig.width)
        (BooleanCircuit.MultiCircuit.relabel
          (ULift.up : (Fin cPrompt.width ⊕ Fin cMsg.width) → _))) := by
    refine CanonicalQueriesAt.pure _ fun w ⟨ρ, m, hw⟩ ↦ ⟨ρ, m, ?_⟩
    rw [BooleanCircuit.MultiCircuit.eval_relabel, hw]
    rfl
  have hinit := canonicalQueriesAt_bamInitStateCirc
    (bamDomCodec cNonce cTok bam.h turnBudget).decode
    (bamDomCodec cNonce cTok bam.h turnBudget).encode
    (fun w ↦ cDig.encode (cDig.decode w) = w)
    turnBudget cPrompt cMsg cTok cNonce cDig nonceCoins nonceCirc hN_canon
  have hstep : ∀ (t : Fin turnBudget),
      CanonicalQueriesAt
        (bamDomCodec cNonce cTok bam.h turnBudget).decode
        (bamDomCodec cNonce cTok bam.h turnBudget).encode
        (fun w ↦ cDig.encode (cDig.decode w) = w)
        (BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig t.1)
        (BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig (t.1 + 1))
        (bamOneStepOracleCirc cNonce cTok cDig pad bam.h turnBudget t isEOSCirc stepCirc) := by
    intro t
    rw [bamOneStepOracleCirc_def]
    let Mid₁ : (BAMStateWire cPrompt.width cMsg.width cNonce.width cTrace.width ⊕
        Fin cDig.width → Bool) → Prop := fun u ↦
      BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig t.1 (u ∘ Sum.inl) ∧
        cDig.encode (cDig.decode (u ∘ Sum.inr)) = (u ∘ Sum.inr)
    let Mid₂ : ((BAMStateWire cPrompt.width cMsg.width cNonce.width cTrace.width ⊕
        Fin cDig.width) ⊕ ULift.{0} (Fin stepCoins) → Bool) → Prop := fun u ↦
      BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig t.1 (u ∘ Sum.inl ∘ Sum.inl) ∧
        cDig.encode (cDig.decode (u ∘ Sum.inl ∘ Sum.inr)) = (u ∘ Sum.inl ∘ Sum.inr)
    have hq : CanonicalQueriesAt
        (bamDomCodec cNonce cTok bam.h turnBudget).decode
        (bamDomCodec cNonce cTok bam.h turnBudget).encode
        (fun w ↦ cDig.encode (cDig.decode w) = w)
        (BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig t.1) Mid₁
        (Computability.OracleCircuit.query
          (bamQueryAtCirc cPrompt.width cMsg.width cNonce cTok cDig pad bam.h turnBudget t)) := by
      refine CanonicalQueriesAt.query _ ?_ fun v w hv hw ↦ ⟨hv, hw⟩
      intro v ⟨⟨ρ, hP⟩, ⟨m, hM⟩, ⟨ν, hN⟩, ⟨trace, _, hact, hT⟩⟩
      cases hh : v (Sum.inr (Sum.inr (Sum.inl ())))
      · have hlen : trace.length = t.1 := hact hh
        have hv_eq : v = mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν) false
            (cTrace.encode trace) := by
          ext x
          rcases x with (i | j) | (a | (⟨⟩ | b))
          · exact congrFun hP i
          · exact congrFun hM j
          · exact congrFun hN a
          · exact hh
          · exact congrFun hT b
        rw [hv_eq, eval_bamQueryAtCirc_active cNonce cTok cDig pad bam.h turnBudget t
          (cPrompt.encode ρ) (cMsg.encode m) ν trace hlen, hcDom _]
      · rw [eval_bamQueryAtCirc_halted cNonce cTok cDig pad bam.h turnBudget t hh, hcDom _]
    have hc : CanonicalQueriesAt
        (bamDomCodec cNonce cTok bam.h turnBudget).decode
        (bamDomCodec cNonce cTok bam.h turnBudget).encode
        (fun w ↦ cDig.encode (cDig.decode w) = w) Mid₁ Mid₂
        (Computability.OracleCircuit.coin stepCoins) :=
      CanonicalQueriesAt.coin stepCoins fun _ _ hmid ↦ hmid
    have hp : CanonicalQueriesAt
        (bamDomCodec cNonce cTok bam.h turnBudget).decode
        (bamDomCodec cNonce cTok bam.h turnBudget).encode
        (fun w ↦ cDig.encode (cDig.decode w) = w)
        Mid₂ (BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig (t.1 + 1))
        (Computability.OracleCircuit.pure
          (bamStepPureCirc (wP := cPrompt.width) (wM := cMsg.width) (wN := cNonce.width)
            cTok cDig turnBudget t isEOSCirc stepCirc)) := by
      refine CanonicalQueriesAt.pure _ fun u ⟨hinv, hdig⟩ ↦ ?_
      let v := u ∘ Sum.inl ∘ Sum.inl
      let wDig := u ∘ Sum.inl ∘ Sum.inr
      let r : Fin stepCoins → Bool := fun k ↦ u (Sum.inr ⟨k⟩)
      have hu_eq : u = Sum.elim (Sum.elim v wDig)
          (fun k : ULift.{0} (Fin stepCoins) ↦ r k.down) := by
        ext ((x | y) | ⟨k⟩) <;> rfl
      cases hh : v (Sum.inr (Sum.inr (Sum.inl ())))
      · rcases hinv with ⟨⟨ρ, hP⟩, ⟨m, hM⟩, ⟨ν, hN⟩, ⟨trace, _, hact, hT⟩⟩
        have hlen : trace.length = t.1 := hact hh
        have hstep_eval :
            (bamStepPureCirc (wP := cPrompt.width) (wM := cMsg.width) (wN := cNonce.width)
                cTok cDig turnBudget t isEOSCirc stepCirc).eval u =
              mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν)
                (isEOSCirc.eval (stepCirc.eval (Sum.elim
                  (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
                    (cDig.encode (cDig.decode wDig)))
                  (Sum.elim (cTrace.encode trace) r))) PUnit.unit)
                (cTrace.encode (trace ++ [(cTok.decode (stepCirc.eval (Sum.elim
                  (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
                    (cDig.encode (cDig.decode wDig)))
                  (Sum.elim (cTrace.encode trace) r))), cDig.decode wDig)])) := by
          rw [hu_eq, eval_bamStepPureCirc_active cTok cDig turnBudget t isEOSCirc stepCirc hh]
          have hP' : (fun i ↦ v (Sum.inl (Sum.inl i))) = cPrompt.encode ρ := hP
          have hM' : (fun j ↦ v (Sum.inl (Sum.inr j))) = cMsg.encode m := hM
          have hN' : (fun a ↦ v (Sum.inr (Sum.inl a))) = cNonce.encode ν := hN
          have hT' : (fun b ↦ v (Sum.inr (Sum.inr (Sum.inr b)))) = cTrace.encode trace := hT
          have hdig' : wDig = cDig.encode (cDig.decode wDig) := hdig.symm
          dsimp only
          conv_lhs => rw [hP', hM', hN', hT', hdig']
          have hwTok := hStep_canon ρ m (cDig.decode wDig) trace r (by omega)
          have hupd := traceUpdate_eq_boundedList_append turnBudget cTok cDig t trace hlen
            (cTok.decode (stepCirc.eval (Sum.elim
              (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
                (cDig.encode (cDig.decode wDig)))
              (Sum.elim (cTrace.encode trace) r))))
            (cDig.decode wDig)
          have hfn :
              (fun idx : Fin cTrace.width ↦
                if idx.1 / (1 + (cTok.prod cDig).width) = t.1 then
                  if _ : idx.1 % (1 + (cTok.prod cDig).width) = 0 then true
                  else if h1 : idx.1 % (1 + (cTok.prod cDig).width) - 1 < cTok.width then
                    stepCirc.eval (Sum.elim
                      (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
                        (cDig.encode (cDig.decode wDig)))
                      (Sum.elim (cTrace.encode trace) r))
                      ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1, h1⟩
                  else cDig.encode (cDig.decode wDig)
                    ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1 - cTok.width, by
                      have := Nat.mod_lt idx.1 (by omega : 0 < 1 + (cTok.prod cDig).width)
                      have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
                      omega⟩
                else v (Sum.inr (Sum.inr (Sum.inr idx)))) =
                cTrace.encode (trace ++ [(cTok.decode (stepCirc.eval (Sum.elim
                  (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
                    (cDig.encode (cDig.decode wDig)))
                  (Sum.elim (cTrace.encode trace) r))), cDig.decode wDig)]) := by
            have hvs :
                (fun idx : Fin cTrace.width ↦
                  if idx.1 / (1 + (cTok.prod cDig).width) = t.1 then
                    if _ : idx.1 % (1 + (cTok.prod cDig).width) = 0 then true
                    else if h1 : idx.1 % (1 + (cTok.prod cDig).width) - 1 < cTok.width then
                      stepCirc.eval (Sum.elim
                        (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
                          (cDig.encode (cDig.decode wDig)))
                        (Sum.elim (cTrace.encode trace) r))
                        ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1, h1⟩
                    else cDig.encode (cDig.decode wDig)
                      ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1 - cTok.width, by
                        have := Nat.mod_lt idx.1 (by omega : 0 < 1 + (cTok.prod cDig).width)
                        have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
                        omega⟩
                  else v (Sum.inr (Sum.inr (Sum.inr idx)))) =
                (fun idx : Fin cTrace.width ↦
                  if idx.1 / (1 + (cTok.prod cDig).width) = t.1 then
                    if _ : idx.1 % (1 + (cTok.prod cDig).width) = 0 then true
                    else if h1 : idx.1 % (1 + (cTok.prod cDig).width) - 1 < cTok.width then
                      cTok.encode (cTok.decode (stepCirc.eval (Sum.elim
                        (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m))
                          (cDig.encode (cDig.decode wDig)))
                        (Sum.elim (cTrace.encode trace) r))))
                        ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1, h1⟩
                    else cDig.encode (cDig.decode wDig)
                      ⟨idx.1 % (1 + (cTok.prod cDig).width) - 1 - cTok.width, by
                        have := Nat.mod_lt idx.1 (by omega : 0 < 1 + (cTok.prod cDig).width)
                        have hpw : (cTok.prod cDig).width = cTok.width + cDig.width := by simp
                        omega⟩
                  else cTrace.encode trace idx) := by
              ext idx
              dsimp only at hwTok ⊢
              split_ifs
              · rfl
              · exact congrFun hwTok.symm _
              · rfl
              · exact congrFun hT' idx
            exact hvs.trans hupd
          rw [hfn]
        rw [hstep_eval]
        refine ⟨⟨ρ, rfl⟩, ⟨m, rfl⟩, ⟨ν, rfl⟩,
          ⟨trace ++ [(_, cDig.decode wDig)], by simp [hlen], fun _ ↦ by simp [hlen], rfl⟩⟩
      · have hhalted :
            (bamStepPureCirc (wP := cPrompt.width) (wM := cMsg.width) (wN := cNonce.width)
                cTok cDig turnBudget t isEOSCirc stepCirc).eval u = v := by
          rw [hu_eq, eval_bamStepPureCirc_halted cTok cDig turnBudget t isEOSCirc stepCirc hh]
        rw [hhalted]
        rcases hinv with ⟨⟨ρ, hP⟩, ⟨m, hM⟩, ⟨ν, hN⟩, ⟨trace, hle, _, hT⟩⟩
        refine ⟨⟨ρ, hP⟩, ⟨m, hM⟩, ⟨ν, hN⟩,
          ⟨trace, by omega, fun hf ↦ by simp [hh] at hf, hT⟩⟩
    exact CanonicalQueriesAt.seq (CanonicalQueriesAt.seq hq hc) hp
  have hsteps : ∀ (t rem : ℕ) (htr : t + rem = turnBudget),
      CanonicalQueriesAt
        (bamDomCodec cNonce cTok bam.h turnBudget).decode
        (bamDomCodec cNonce cTok bam.h turnBudget).encode
        (fun w ↦ cDig.encode (cDig.decode w) = w)
        (BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig t)
        (BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig turnBudget)
        (bamStepsOracleCirc cNonce cTok cDig pad bam.h turnBudget isEOSCirc stepCirc t rem
          htr) := by
    intro t rem
    induction rem generalizing t with
    | zero =>
      intro htr
      have ht : t = turnBudget := by omega
      subst ht
      rw [bamStepsOracleCirc_zero]
      exact CanonicalQueriesAt.pure _ fun v hv ↦ by
        simpa only [BooleanCircuit.MultiCircuit.eval_id] using hv
    | succ rem ih =>
      intro htr
      rw [bamStepsOracleCirc_succ]
      exact CanonicalQueriesAt.seq (hstep ⟨t, by omega⟩) (ih (t + 1) (by omega))
  have hextr : CanonicalQueriesAt
      (bamDomCodec cNonce cTok bam.h turnBudget).decode
      (bamDomCodec cNonce cTok bam.h turnBudget).encode
      (fun w ↦ cDig.encode (cDig.decode w) = w)
      (BAMLoopInv turnBudget cPrompt cMsg cTok cNonce cDig turnBudget)
      (fun w ↦ cObs.encode (cObs.decode (fun j ↦ w ⟨j⟩)) = fun j ↦ w ⟨j⟩)
      (Computability.OracleCircuit.pure
        ((bamExtractObsCirc cPrompt.width cMsg.width turnBudget cNonce cTok cDig).comp
          (BooleanCircuit.MultiCircuit.relabel
            (ULift.down : ULift.{0} (Fin cObs.width) → _)))) := by
    refine CanonicalQueriesAt.pure _ fun v ⟨⟨ρ, hP⟩, ⟨m, hM⟩, ⟨ν, hN⟩, ⟨trace, hle, _, hT⟩⟩ ↦ ?_
    have hv_eq : v = mkBAMState (cPrompt.encode ρ) (cMsg.encode m) (cNonce.encode ν)
        (v (Sum.inr (Sum.inr (Sum.inl ())))) (cTrace.encode trace) := by
      ext x
      rcases x with (i | j) | (a | (⟨⟩ | b))
      · exact congrFun hP i
      · exact congrFun hM j
      · exact congrFun hN a
      · rfl
      · exact congrFun hT b
    rw [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_relabel,
      hv_eq, eval_bamExtractObsCirc]
    have hdec : cObs.decode (cObs.encode (ν, trace.map Prod.fst)) = (ν, trace.map Prod.fst) :=
      decode_prod_boundedList_encode hcN hcT turnBudget ν (by simpa)
    exact congrArg cObs.encode hdec
  rw [bamNonceSimCirc_def]
  exact CanonicalQueriesAt.seq
    (CanonicalQueriesAt.seq (CanonicalQueriesAt.seq hpre hinit)
      (hsteps 0 turnBudget (zero_add turnBudget))) hextr

/-- Exact `PMF` semantics and canonical output wires for `bamNonceSimCirc`. -/
theorem isRealizedByOracleCircuit_bamNonceSimCirc {Prompt X DistIdx Nonce B₁ B₂ B₃ M : Type*}
    [Fintype M] [LinearOrder M] [Nonempty M] [Fintype Nonce] [Nonempty Nonce] {V : ℕ}
    (bam : BAMProtocol) (hp : 0 < bam.p) (tok : X ≃ Fin V)
    (chan : LLMChannel Prompt X DistIdx (BAMCodeSym bam.p) (OTKey X bam.r))
    (toIdx : B₁ → Fin bam.r) (toPerm : B₂ → Equiv.Perm X) (toRand : B₃ → ℝ)
    (pad : X) (isEOS : X → Bool) (turnBudget : ℕ) [NeZero turnBudget]
    (cPrompt : Computability.BitCodec Prompt)
    (cMsg : Computability.BitCodec M)
    (cTok : Computability.BitCodec X) (hcT : cTok.IsFaithful)
    (cNonce : Computability.BitCodec Nonce) (hcN : cNonce.IsFaithful)
    (cB₁ : Computability.BitCodec B₁) (hc₁ : cB₁.IsFaithful)
    (cB₂ : Computability.BitCodec B₂) (hc₂ : cB₂.IsFaithful)
    (cB₃ : Computability.BitCodec B₃) (hc₃ : cB₃.IsFaithful)
    (nonceCoins stepCoins : ℕ)
    (nonceCirc : BooleanCircuit.MultiCircuit (Fin nonceCoins) (Fin cNonce.width))
    (hN_law : (PMF.uniformFintype (Fin nonceCoins → Bool)).map
      (fun r ↦ cNonce.decode (nonceCirc.eval r)) = PMF.uniformFintype Nonce)
    (hN_canon : ∀ r, cNonce.encode (cNonce.decode (nonceCirc.eval r)) = nonceCirc.eval r)
    (isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1})
    (stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width (bamDigestCodec cB₁ cB₂ cB₃).width
        (Computability.BitCodec.boundedList turnBudget
          (cTok.prod (bamDigestCodec cB₁ cB₂ cB₃))).width stepCoins)
      (Fin cTok.width))
    (hreal : IsRealizedByBAMTokenCircuits bam hp tok chan toIdx toPerm toRand isEOS turnBudget
      cPrompt cMsg cTok cB₁ cB₂ cB₃ stepCoins isEOSCirc stepCirc) :
    IsRealizedByOracleCircuit
      (bamDomCodec cNonce cTok bam.h turnBudget).decode
      (bamDigestCodec cB₁ cB₂ cB₃).encode
      cPrompt cMsg (cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok))
      (bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget)
      (bamNonceSimCirc bam pad turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃
        nonceCoins stepCoins nonceCirc isEOSCirc stepCirc) := by
  let cDig := bamDigestCodec cB₁ cB₂ cB₃
  let cObs := cNonce.prod (Computability.BitCodec.boundedList turnBudget cTok)
  have hcDig := (Computability.BitCodec.isFaithful_iff).mp
    (isFaithful_bamDigestCodec hc₁ hc₂ hc₃)
  have hcanon := canonicalQueriesAt_bamNonceSimCirc bam pad turnBudget cPrompt cMsg cTok hcT
    cNonce hcN cB₁ cB₂ cB₃ nonceCoins stepCoins nonceCirc hN_canon isEOSCirc stepCirc hreal.2.2
  constructor
  · intro O ρ m
    have hin_eq : ((fun k : ULift.{0} (Fin cPrompt.width ⊕ Fin cMsg.width) ↦
        Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down) ∘ ULift.up) =
        Sum.elim (cPrompt.encode ρ) (cMsg.encode m) := rfl
    rw [bamNonceSimCirc_def, Computability.OracleCircuit.evalPMF_seq,
      Computability.OracleCircuit.evalPMF_seq, Computability.OracleCircuit.evalPMF_seq,
      Computability.OracleCircuit.evalPMF_pure, BooleanCircuit.MultiCircuit.eval_relabel,
      PMF.pure_bind, hin_eq,
      evalPMF_bamInitStateCirc (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O
        turnBudget nonceCoins cPrompt cMsg cTok cNonce cDig nonceCirc hN_canon ρ m,
      PMF.bind_map, PMF.bind_bind, PMF.map_bind]
    have hinit_pt : ∀ rN : Fin nonceCoins → Bool,
        (((bamStepsOracleCirc cNonce cTok cDig pad bam.h turnBudget isEOSCirc stepCirc
            0 turnBudget (zero_add turnBudget)).evalPMF
            (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O
            (mkBAMState (cPrompt.encode ρ) (cMsg.encode m)
              (cNonce.encode (cNonce.decode (nonceCirc.eval rN))) false
              ((Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).encode []))).bind
          (fun v₂ ↦ (Computability.OracleCircuit.pure
              (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width)
              (WOut := Fin cDig.width)
              ((bamExtractObsCirc cPrompt.width cMsg.width turnBudget cNonce cTok cDig).comp
                (BooleanCircuit.MultiCircuit.relabel
                  (ULift.down : ULift.{0} (Fin cObs.width) → _)))).evalPMF
              (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O v₂)).map
          (fun w ↦ cObs.decode (fun j ↦ w ⟨j⟩)) =
        (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
            O (cNonce.decode (nonceCirc.eval rN)) m ρ turnBudget []
            (initBAMTracker M bam)).map
          (fun suffix ↦ (cNonce.decode (nonceCirc.eval rN), suffix)) := fun rN ↦ by
      simp_rw [Computability.OracleCircuit.evalPMF_pure, BooleanCircuit.MultiCircuit.eval_comp,
        BooleanCircuit.MultiCircuit.eval_relabel]
      rw [show (fun v₂ ↦ PMF.pure
          ((bamExtractObsCirc cPrompt.width cMsg.width turnBudget cNonce cTok cDig).eval v₂ ∘
            ULift.down)) = PMF.pure ∘ _ from rfl,
        PMF.bind_pure_comp, PMF.map_comp]
      simpa only [Function.comp_def, List.map_nil, List.nil_append, bamTrackerOfTrace_nil] using
        evalPMF_bamStepsOracleCirc_active bam hp tok chan toIdx toPerm toRand pad isEOS
          turnBudget cPrompt cMsg cTok hcT cNonce hcN cB₁ hc₁ cB₂ hc₂ cB₃ hc₃ stepCoins
          isEOSCirc stepCirc hreal O ρ m (cNonce.decode (nonceCirc.eval rN)) 0 turnBudget
          (zero_add turnBudget) [] rfl
    have hbind_eq :
        ((PMF.uniformFintype (Fin nonceCoins → Bool)).bind fun rN ↦
          (((bamStepsOracleCirc cNonce cTok cDig pad bam.h turnBudget isEOSCirc stepCirc
              0 turnBudget (zero_add turnBudget)).evalPMF
              (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O
              (mkBAMState (cPrompt.encode ρ) (cMsg.encode m)
                (cNonce.encode (cNonce.decode (nonceCirc.eval rN))) false
                ((Computability.BitCodec.boundedList turnBudget (cTok.prod cDig)).encode []))).bind
            (fun v₂ ↦ (Computability.OracleCircuit.pure
                (WDom := Fin (bamDomCodec cNonce cTok bam.h turnBudget).width)
                (WOut := Fin cDig.width)
                ((bamExtractObsCirc cPrompt.width cMsg.width turnBudget cNonce cTok cDig).comp
                  (BooleanCircuit.MultiCircuit.relabel
                    (ULift.down : ULift.{0} (Fin cObs.width) → _)))).evalPMF
                (bamDomCodec cNonce cTok bam.h turnBudget).decode cDig.encode O v₂)).map
            (fun w ↦ cObs.decode (fun j ↦ w ⟨j⟩))) =
        (PMF.uniformFintype (Fin nonceCoins → Bool)).bind (fun rN ↦
          (bamOracleTranscript bam hp tok chan toIdx toPerm toRand pad isEOS turnBudget
              O (cNonce.decode (nonceCirc.eval rN)) m ρ turnBudget []
              (initBAMTracker M bam)).map
            (fun suffix ↦ (cNonce.decode (nonceCirc.eval rN), suffix))) := by
      congr 1; funext rN; exact hinit_pt rN
    exact hbind_eq.trans (by rw [bamNonceOracle_def, ← hN_law, PMF.bind_map]; rfl)
  · intro O ρ m w hw
    exact mem_support_evalPMF_of_canonicalQueriesAt
      (WOutValid := fun w ↦ cDig.encode (cDig.decode w) = w) cDig.encode
      (fun d ↦ congrArg cDig.encode (hcDig d)) O hcanon _ ⟨ρ, m, rfl⟩ w hw

/-- Every `IsPolyTimeBAMChannel` with `IsPolyTimeNonceCodec` compiles into an
`IsPolyTimeOracleSimulator` realizing `bamNonceOracle` over `(bamDomCodec, bamDigestCodec)`. -/
theorem isPolyTimeOracleSimulator_bamNonceOracle
    {Prompt X DistIdx Nonce B₁ B₂ B₃ M : ℕ → Type*}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (chan : ∀ lam, LLMChannel (Prompt lam) (X lam) (DistIdx lam)
      (BAMCodeSym (bam lam).p) (OTKey (X lam) (bam lam).r))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (toPerm : ∀ lam, B₂ lam → Equiv.Perm (X lam))
    (toRand : ∀ lam, B₃ lam → ℝ)
    (pad : ∀ lam, X lam) (isEOS : ∀ lam, X lam → Bool)
    (turnBudget : ℕ → ℕ) [∀ lam, NeZero (turnBudget lam)]
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (M lam))
    (cTok : ∀ lam, Computability.BitCodec (X lam))
    (cNonce : ∀ lam, Computability.BitCodec (Nonce lam))
    (cB₁ : ∀ lam, Computability.BitCodec (B₁ lam))
    (cB₂ : ∀ lam, Computability.BitCodec (B₂ lam))
    (cB₃ : ∀ lam, Computability.BitCodec (B₃ lam))
    (hbam : IsPolyTimeBAMChannel bam hp tok chan toIdx toPerm toRand isEOS turnBudget
      cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce) :
    IsPolyTimeOracleSimulator
      (fun lam ↦ (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode)
      (fun lam ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode)
      cPrompt cMsg
      (fun lam ↦ (cNonce lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)))
      (fun lam ↦ bamNonceOracle (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)) := by
  rw [isPolyTimeBAMChannel_def] at hbam
  rw [isPolyTimeNonceCodec_def] at hnonce
  rw [isPolyTimeOracleSimulator_def]
  rcases hbam with ⟨_, hcPW, _, hcMW, hcT, hcTW, hc₁, hc1W, hc₂, hc2W, hc₃, hc3W, hTB, hH,
    stepCoins, isEOSCirc, stepCirc, hSC, hEOSS, hStepS, hReal⟩
  rcases hnonce with ⟨hcN, hcNW, nonceCoins, nonceCirc, hNC, hNCS, hNReal⟩
  have hDomW : Computability.IsPolyBounded (fun lam ↦
      (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width) := by
    refine (hcNW.add ((hH.mul hcTW).add hTB)).mono fun lam ↦ ?_
    rw [width_bamDomCodec]
  have hDigW : Computability.IsPolyBounded (fun lam ↦
      (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width) := by
    refine ((hc1W.add hc2W).add hc3W).mono fun lam ↦ ?_
    rw [width_bamDigestCodec]
  have hTraceW : Computability.IsPolyBounded (fun lam ↦
      (Computability.BitCodec.boundedList (turnBudget lam)
        ((cTok lam).prod (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)))).width) := by
    refine (hTB.mul ((Computability.isPolyBounded_const 1).add (hcTW.add hDigW))).mono
      fun lam ↦ ?_
    rw [Computability.BitCodec.width_boundedList, Computability.BitCodec.width_prod]
  let simCirc : ∀ lam, Computability.OracleCircuit
      (Fin (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width)
      (Fin (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width)
      (ULift.{0} (Fin (cPrompt lam).width ⊕ Fin (cMsg lam).width))
      (ULift.{0} (Fin ((cNonce lam).prod
        (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam))).width)) :=
    fun lam ↦ bamNonceSimCirc (bam lam) (pad lam) (turnBudget lam)
      (cPrompt lam) (cMsg lam) (cTok lam) (cNonce lam) (cB₁ lam) (cB₂ lam) (cB₃ lam)
      (nonceCoins lam) (stepCoins lam) (nonceCirc lam) (isEOSCirc lam) (stepCirc lam)
  refine ⟨?_, ?_, simCirc, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hDomW
  · simpa only [Fintype.card_fin] using hDigW
  · have hstepG : Computability.IsPolyBounded (fun lam ↦
        4 * (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width +
          (stepCirc lam).size + (isEOSCirc lam).size +
          4 * ((cPrompt lam).width + (cMsg lam).width + ((cNonce lam).width + (1 +
            (Computability.BitCodec.boundedList (turnBudget lam)
              ((cTok lam).prod (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)))).width)))) :=
      (((Computability.isPolyBounded_const 4).mul hDomW).add hStepS).add hEOSS |>.add
        ((Computability.isPolyBounded_const 4).mul
          ((hcPW.add hcMW).add (hcNW.add ((Computability.isPolyBounded_const 1).add hTraceW))))
    refine (hNCS.add (hTB.mul hstepG)).mono fun lam ↦ ?_
    dsimp only [simCirc]
    rw [gateCount_bamNonceSimCirc]
  · refine hTB.mono fun lam ↦ ?_
    dsimp only [simCirc]
    rw [queryCount_bamNonceSimCirc]
  · refine (hNC.add (hTB.mul hSC)).mono fun lam ↦ ?_
    dsimp only [simCirc]
    rw [coinCount_bamNonceSimCirc]
  · intro lam
    exact isRealizedByOracleCircuit_bamNonceSimCirc (bam lam) (hp lam) (tok lam) (chan lam)
      (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
      (cPrompt lam) (cMsg lam) (cTok lam) (hcT lam) (cNonce lam) (hcN lam)
      (cB₁ lam) (hc₁ lam) (cB₂ lam) (hc₂ lam) (cB₃ lam) (hc₃ lam)
      (nonceCoins lam) (stepCoins lam) (nonceCirc lam) (hNReal lam).1 (hNReal lam).2
      (isEOSCirc lam) (stepCirc lam) (hReal lam)

end BAMSimulatorCorrectness

/-! ### 3. Lifting Transcript Adversaries and Compiling Canonical PRF Distinguishers -/

section AdversaryLiftAndCanonicalPRF

/-- Lifts any polynomial-time transcript-only adversary family `A₀` to a polynomial-time
nonce-visible adversary family `fun lam ↦ liftTranscriptAdversary (Nonce lam) (A₀ lam)` with
zero gate/coin overhead by dropping the public nonce prefix in `obsCirc`. -/
theorem isPolyTimeAdversaryFamily_liftTranscriptAdversary
    {Prompt Msg X Nonce Mem : ℕ → Type*}
    {turnBudget : ℕ → ℕ}
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (Msg lam))
    (cTok : ∀ lam, Computability.BitCodec (X lam))
    (cNonce : ∀ lam, Computability.BitCodec (Nonce lam))
    (hcNW : Computability.IsPolyBounded (fun lam ↦ (cNonce lam).width))
    (A₀ : ∀ lam : ℕ, APIAdversary (Prompt lam) (Msg lam) (List (X lam)) (Mem lam))
    (hA₀ : IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)) A₀) :
    IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ (cNonce lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)))
      (fun lam ↦ liftTranscriptAdversary (Nonce lam) (A₀ lam)) := by
  rw [isPolyTimeAdversaryFamily_iff] at hA₀ ⊢
  rcases hA₀ with ⟨hcPW, hcMW, hcObs₀W, hQ, cMem, hcMemF, hcMemW,
    initCoins, queryCoins, obsCoins, finCoins, initCirc, queryCirc, obsCirc, finCirc,
    hIC, hQC, hOC, hFC, hIS, hQS, hOS, hFS, hReal⟩
  let cObs₀ := fun lam ↦ Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)
  let cObs := fun lam ↦ (cNonce lam).prod (cObs₀ lam)
  let obsProj : ∀ lam, BooleanCircuit.MultiCircuit
      ((Fin (cMem lam).width ⊕ Fin (cObs lam).width) ⊕ Fin (obsCoins lam))
      ((Fin (cMem lam).width ⊕ Fin (cObs₀ lam).width) ⊕ Fin (obsCoins lam)) := fun lam ↦
    BooleanCircuit.MultiCircuit.relabel fun
      | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
      | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr ⟨(cNonce lam).width + j.1, by
          have hj := j.isLt
          rw [Computability.BitCodec.width_prod]
          omega⟩)
      | Sum.inr k => Sum.inr k
  let obsCirc' : ∀ lam, BooleanCircuit.MultiCircuit
      ((Fin (cMem lam).width ⊕ Fin (cObs lam).width) ⊕ Fin (obsCoins lam))
      (Fin (cMem lam).width) := fun lam ↦
    (obsProj lam).comp (obsCirc lam)
  have heval_obs : ∀ (lam : ℕ) (mem : Mem lam) (ν : Nonce lam) (xs : List (X lam))
      (r : Fin (obsCoins lam) → Bool),
      (obsCirc' lam).eval (Sum.elim (Sum.elim ((cMem lam).encode mem)
        ((cObs lam).encode (ν, xs))) r) =
      (obsCirc lam).eval
        (Sum.elim (Sum.elim ((cMem lam).encode mem) ((cObs₀ lam).encode xs)) r) := by
    intro lam mem ν xs r
    rw [show obsCirc' lam = (obsProj lam).comp (obsCirc lam) from rfl,
      BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_relabel]
    congr 1
    ext x
    rcases x with (i | j) | k
    · rfl
    · dsimp only [cObs, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      have hj : j.1 < (cObs₀ lam).width := j.isLt
      have h_ep := Computability.BitCodec.encode_prod_apply (cNonce lam) (cObs₀ lam) (ν, xs)
        ⟨(cNonce lam).width + j.1, by omega⟩
      have hnot : ¬ (cNonce lam).width + j.1 < (cNonce lam).width := by omega
      simp only [hnot, ↓reduceDIte] at h_ep
      refine h_ep.trans ?_
      congr 1; ext; dsimp only; omega
    · rfl
  refine ⟨hcPW, hcMW, ?_, ?_, cMem, hcMemF, hcMemW,
    initCoins, queryCoins, obsCoins, finCoins, initCirc, queryCirc, obsCirc', finCirc,
    hIC, hQC, hOC, hFC, hIS, hQS, ?_, hFS, fun lam ↦ ?_⟩
  · refine (hcNW.add hcObs₀W).mono fun lam ↦ ?_
    rw [Computability.BitCodec.width_prod]
  · simpa only [liftTranscriptAdversary_numQueries] using hQ
  · refine hOS.mono fun lam ↦ ?_
    simp [obsCirc', obsProj]
  · rcases hReal lam with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, h2, ?_, h4, ?_, ?_, ?_⟩
    · simpa only [liftTranscriptAdversary_init] using h1
    · simpa only [liftTranscriptAdversary_nextQuery] using h3
    · intro mem ⟨ν, xs⟩
      have hev := heval_obs lam mem ν xs
      dsimp only [cObs, cObs₀] at hev
      simpa only [liftTranscriptAdversary_observe, hev] using h5 mem xs
    · intro mem ⟨ν, xs⟩ r
      have hev := heval_obs lam mem ν xs
      dsimp only [cObs, cObs₀] at hev
      simpa only [hev] using h6 mem xs r
    · simpa only [liftTranscriptAdversary_finish] using h7

/-- Compiles `bamPRFDistinguisher ... (A lam)` for any polynomial-time nonce-visible adversary
family `A` into a canonical polynomial-size adaptive `OracleCircuit` distinguisher family `P lam`
satisfying both `Computability.IsPolyCircuitDistinguisherFamily` and `CanonicalQueriesAt`. -/
theorem exists_canonical_distinguisher_bamPRFDistinguisher_nonce
    {Prompt X DistIdx Nonce B₁ B₂ B₃ M Mem : ℕ → Type*}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (chan : ∀ lam, LLMChannel (Prompt lam) (X lam) (DistIdx lam)
      (BAMCodeSym (bam lam).p) (OTKey (X lam) (bam lam).r))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (toPerm : ∀ lam, B₂ lam → Equiv.Perm (X lam))
    (toRand : ∀ lam, B₃ lam → ℝ)
    (pad : ∀ lam, X lam) (isEOS : ∀ lam, X lam → Bool)
    (turnBudget : ℕ → ℕ) [∀ lam, NeZero (turnBudget lam)]
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (M lam))
    (cTok : ∀ lam, Computability.BitCodec (X lam))
    (cNonce : ∀ lam, Computability.BitCodec (Nonce lam))
    (cB₁ : ∀ lam, Computability.BitCodec (B₁ lam))
    (cB₂ : ∀ lam, Computability.BitCodec (B₂ lam))
    (cB₃ : ∀ lam, Computability.BitCodec (B₃ lam))
    (hbam : IsPolyTimeBAMChannel bam hp tok chan toIdx toPerm toRand isEOS turnBudget
      cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce)
    (A : ∀ lam : ℕ, APIAdversary (Prompt lam) (M lam) (Nonce lam × List (X lam)) (Mem lam))
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ (cNonce lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)))
      A) :
    ∃ P : ∀ lam, Computability.OracleCircuit
        (Fin (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width)
        (Fin (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width)
        PEmpty.{1} PUnit.{1},
      Computability.IsPolyBounded (fun lam ↦ Fintype.card
        (Fin (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width)) ∧
      Computability.IsPolyBounded (fun lam ↦ Fintype.card
        (Fin (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width)) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).gateCount) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).queryCount) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).coinCount) ∧
      (∀ lam O, (P lam).toDistinguisher
          (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode
          (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode O =
        bamPRFDistinguisher (bam lam) (hp lam) (tok lam) (chan lam)
          (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
          (A lam) O) ∧
      (∀ lam, CanonicalQueriesAt
        (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode
        (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).encode
        (fun w ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode
          ((bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).decode w) = w)
        (fun _ ↦ True) (fun _ ↦ True) (P lam)) := by
  have hbamCopy := hbam
  have hnonceCopy := hnonce
  rw [isPolyTimeBAMChannel_def] at hbamCopy
  rw [isPolyTimeNonceCodec_def] at hnonceCopy
  rcases hbamCopy with ⟨_, hcPW, _, hcMW, hcT, hcTW, hc₁, hc1W, hc₂, hc2W, hc₃, hc3W, hTB, hH,
    stepCoins, isEOSCirc, stepCirc, hSC, hEOSS, hStepS, hReal⟩
  rcases hnonceCopy with ⟨hcN, hcNW, nonceCoins, nonceCirc, hNC, hNCS, hNReal⟩
  have hsim := isPolyTimeOracleSimulator_bamNonceOracle bam hp tok chan toIdx toPerm toRand
    pad isEOS turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce
  rw [isPolyTimeOracleSimulator_def] at hsim
  let cObs : ∀ lam, Computability.BitCodec (Nonce lam × List (X lam)) :=
    fun lam ↦ (cNonce lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam))
  rw [isPolyTimeAdversaryFamily_iff] at hA
  rcases hA with ⟨_, _, _, hQ, cMem, _, hcMemW,
    initCoins, queryCoins, obsCoins, finCoins, initCirc, queryCirc, obsCirc, finCirc,
    hIC, hQC, hOC, hFC, hIS, hQS, hOS, hFS, hAReal⟩
  let simCirc : ∀ lam, Computability.OracleCircuit
      (Fin (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width)
      (Fin (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width)
      (ULift.{0} (Fin (cPrompt lam).width ⊕ Fin (cMsg lam).width))
      (ULift.{0} (Fin (cObs lam).width)) :=
    fun lam ↦ bamNonceSimCirc (bam lam) (pad lam) (turnBudget lam)
      (cPrompt lam) (cMsg lam) (cTok lam) (cNonce lam) (cB₁ lam) (cB₂ lam) (cB₃ lam)
      (nonceCoins lam) (stepCoins lam) (nonceCirc lam) (isEOSCirc lam) (stepCirc lam)
  let P : ∀ lam, Computability.OracleCircuit
      (Fin (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width)
      (Fin (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width) PEmpty.{1} PUnit.{1} :=
    fun lam ↦ compileAPIAdversary (A lam).numQueries
      (initCoins lam) (queryCoins lam) (obsCoins lam) (finCoins lam)
      ((cPrompt lam).encode (cPrompt lam).defaultVal)
      ((cMsg lam).encode (cMsg lam).defaultVal)
      (initCirc lam) (queryCirc lam) (simCirc lam) (obsCirc lam) (finCirc lam)
  rcases hsim with ⟨hWDom, hWOut, _, _, _, _, _⟩
  have hDomW : Computability.IsPolyBounded (fun lam ↦
      (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width) := by
    refine (hcNW.add ((hH.mul hcTW).add hTB)).mono fun lam ↦ ?_
    rw [width_bamDomCodec]
  have hDigW : Computability.IsPolyBounded (fun lam ↦
      (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width) := by
    refine ((hc1W.add hc2W).add hc3W).mono fun lam ↦ ?_
    rw [width_bamDigestCodec]
  have hTraceW : Computability.IsPolyBounded (fun lam ↦
      (Computability.BitCodec.boundedList (turnBudget lam)
        ((cTok lam).prod (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)))).width) := by
    refine (hTB.mul ((Computability.isPolyBounded_const 1).add (hcTW.add hDigW))).mono
      fun lam ↦ ?_
    rw [Computability.BitCodec.width_boundedList, Computability.BitCodec.width_prod]
  have hSimGate : Computability.IsPolyBounded (fun lam ↦ (simCirc lam).gateCount) := by
    have hstepG : Computability.IsPolyBounded (fun lam ↦
        4 * (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width +
          (stepCirc lam).size + (isEOSCirc lam).size +
          4 * ((cPrompt lam).width + (cMsg lam).width + ((cNonce lam).width + (1 +
            (Computability.BitCodec.boundedList (turnBudget lam)
              ((cTok lam).prod (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)))).width)))) :=
      (((Computability.isPolyBounded_const 4).mul hDomW).add hStepS).add hEOSS |>.add
        ((Computability.isPolyBounded_const 4).mul
          ((hcPW.add hcMW).add (hcNW.add ((Computability.isPolyBounded_const 1).add hTraceW))))
    refine (hNCS.add (hTB.mul hstepG)).mono fun lam ↦ ?_
    dsimp only [simCirc]; rw [gateCount_bamNonceSimCirc]
  have hSimQuery : Computability.IsPolyBounded (fun lam ↦ (simCirc lam).queryCount) :=
    hTB.mono fun lam ↦ by dsimp only [simCirc]; rw [queryCount_bamNonceSimCirc]
  have hSimCoin : Computability.IsPolyBounded (fun lam ↦ (simCirc lam).coinCount) :=
    (hNC.add (hTB.mul hSC)).mono fun lam ↦ by dsimp only [simCirc]; rw [coinCount_bamNonceSimCirc]
  refine ⟨P, hWDom, hWOut, ?_, ?_, ?_, ?_, ?_⟩
  · have hpm : Computability.IsPolyBounded (fun lam ↦ 2 + 4 * ((cPrompt lam).width +
        (cMsg lam).width)) :=
      (Computability.isPolyBounded_const 2).add
        ((Computability.isPolyBounded_const 4).mul (hcPW.add hcMW))
    have hstep : Computability.IsPolyBounded (fun lam ↦
        (queryCirc lam).size + (2 + 4 * ((cPrompt lam).width + (cMsg lam).width)) +
          (simCirc lam).gateCount + (obsCirc lam).size + 8 * (2 + (cMem lam).width)) :=
      (((hQS.add hpm).add hSimGate).add hOS).add
        ((Computability.isPolyBounded_const 8).mul
          ((Computability.isPolyBounded_const 2).add hcMemW))
    have htot : Computability.IsPolyBounded (fun lam ↦
        (initCirc lam).size +
          (A lam).numQueries *
            ((queryCirc lam).size + (2 + 4 * ((cPrompt lam).width + (cMsg lam).width)) +
              (simCirc lam).gateCount + (obsCirc lam).size + 8 * (2 + (cMem lam).width)) +
          ((finCirc lam).size + 4)) :=
      (hIS.add (hQ.mul hstep)).add (hFS.add (Computability.isPolyBounded_const 4))
    refine htot.mono fun lam ↦ ?_
    dsimp only [P]; rw [gateCount_compileAPIAdversary]
  · refine (hQ.mul hSimQuery).mono fun lam ↦ ?_
    dsimp only [P]; rw [queryCount_compileAPIAdversary]
  · have htot : Computability.IsPolyBounded (fun lam ↦
        initCoins lam + (A lam).numQueries *
          (queryCoins lam + (simCirc lam).coinCount + obsCoins lam) + finCoins lam) :=
      (hIC.add (hQ.mul ((hQC.add hSimCoin).add hOC))).add hFC
    refine htot.mono fun lam ↦ ?_
    dsimp only [P]; rw [coinCount_compileAPIAdversary]
  · intro lam O
    rw [bamPRFDistinguisher_def]
    exact toDistinguisher_compileAPIAdversary
      (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode
      (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode
      (cPrompt lam) (cMsg lam) (cObs lam) (cMem lam)
      (bamNonceOracle (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam))
      (simCirc lam)
      (isRealizedByOracleCircuit_bamNonceSimCirc (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
        (cPrompt lam) (cMsg lam) (cTok lam) (hcT lam) (cNonce lam) (hcN lam)
        (cB₁ lam) (hc₁ lam) (cB₂ lam) (hc₂ lam) (cB₃ lam) (hc₃ lam)
        (nonceCoins lam) (stepCoins lam) (nonceCirc lam) (hNReal lam).1 (hNReal lam).2
        (isEOSCirc lam) (stepCirc lam) (hReal lam))
      (A lam)
      (initCoins lam) (queryCoins lam) (obsCoins lam) (finCoins lam)
      ((cPrompt lam).encode (cPrompt lam).defaultVal) ((cMsg lam).encode (cMsg lam).defaultVal)
      (initCirc lam) (queryCirc lam) (obsCirc lam) (finCirc lam) (hAReal lam) O
  · intro lam
    exact canonicalQueriesAt_compileAPIAdversary
      (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode
      (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).encode
      (fun w ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode
        ((bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).decode w) = w)
      (cPrompt lam) (cMsg lam) (cObs lam) (cMem lam)
      (A lam)
      (initCoins lam) (queryCoins lam) (obsCoins lam) (finCoins lam)
      (initCirc lam) (queryCirc lam) (simCirc lam) (obsCirc lam) (finCirc lam) (hAReal lam)
      (canonicalQueriesAt_bamNonceSimCirc (bam lam) (pad lam) (turnBudget lam)
        (cPrompt lam) (cMsg lam) (cTok lam) (hcT lam) (cNonce lam) (hcN lam)
        (cB₁ lam) (cB₂ lam) (cB₃ lam) (nonceCoins lam) (stepCoins lam) (nonceCirc lam)
        (hNReal lam).2 (isEOSCirc lam) (stepCirc lam) (hReal lam).2.2)

/-- Compiles `bamPRFDistinguisher ... (liftTranscriptAdversary ... (A₀ lam))` into a canonical
polynomial-size adaptive `OracleCircuit` distinguisher family `P lam` satisfying both
`Computability.IsPolyCircuitDistinguisherFamily` and `CanonicalQueriesAt`. -/
theorem exists_canonical_distinguisher_bamPRFDistinguisher
    {Prompt X DistIdx Nonce B₁ B₂ B₃ M Mem : ℕ → Type*}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (chan : ∀ lam, LLMChannel (Prompt lam) (X lam) (DistIdx lam)
      (BAMCodeSym (bam lam).p) (OTKey (X lam) (bam lam).r))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (toPerm : ∀ lam, B₂ lam → Equiv.Perm (X lam))
    (toRand : ∀ lam, B₃ lam → ℝ)
    (pad : ∀ lam, X lam) (isEOS : ∀ lam, X lam → Bool)
    (turnBudget : ℕ → ℕ) [∀ lam, NeZero (turnBudget lam)]
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (M lam))
    (cTok : ∀ lam, Computability.BitCodec (X lam))
    (cNonce : ∀ lam, Computability.BitCodec (Nonce lam))
    (cB₁ : ∀ lam, Computability.BitCodec (B₁ lam))
    (cB₂ : ∀ lam, Computability.BitCodec (B₂ lam))
    (cB₃ : ∀ lam, Computability.BitCodec (B₃ lam))
    (hbam : IsPolyTimeBAMChannel bam hp tok chan toIdx toPerm toRand isEOS turnBudget
      cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce)
    (A₀ : ∀ lam : ℕ, APIAdversary (Prompt lam) (M lam) (List (X lam)) (Mem lam))
    (hA₀ : IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)) A₀) :
    ∃ P : ∀ lam, Computability.OracleCircuit
        (Fin (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width)
        (Fin (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width)
        PEmpty.{1} PUnit.{1},
      Computability.IsPolyBounded (fun lam ↦ Fintype.card
        (Fin (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width)) ∧
      Computability.IsPolyBounded (fun lam ↦ Fintype.card
        (Fin (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width)) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).gateCount) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).queryCount) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).coinCount) ∧
      (∀ lam O, (P lam).toDistinguisher
          (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode
          (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode O =
        bamPRFDistinguisher (bam lam) (hp lam) (tok lam) (chan lam)
          (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
          (liftTranscriptAdversary (Nonce lam) (A₀ lam)) O) ∧
      (∀ lam, CanonicalQueriesAt
        (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode
        (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).encode
        (fun w ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode
          ((bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).decode w) = w)
        (fun _ ↦ True) (fun _ ↦ True) (P lam)) := by
  have hnonceCopy := hnonce
  rw [isPolyTimeNonceCodec_def] at hnonceCopy
  exact exists_canonical_distinguisher_bamPRFDistinguisher_nonce bam hp tok chan toIdx toPerm
    toRand pad isEOS turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce
    (fun lam ↦ liftTranscriptAdversary (Nonce lam) (A₀ lam))
    (isPolyTimeAdversaryFamily_liftTranscriptAdversary cPrompt cMsg cTok cNonce hnonceCopy.2.1
      A₀ hA₀)

/-- Direct `Computability.IsPolyCircuitDistinguisherFamily` packaging for `bamPRFDistinguisher`
over `(bamDomCodec, bamDigestCodec)` for any nonce-visible polynomial-time adversary family. -/
theorem isPolyCircuitDistinguisherFamily_bamPRFDistinguisher
    {Prompt X DistIdx Nonce B₁ B₂ B₃ M Mem : ℕ → Type*}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (chan : ∀ lam, LLMChannel (Prompt lam) (X lam) (DistIdx lam)
      (BAMCodeSym (bam lam).p) (OTKey (X lam) (bam lam).r))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (toPerm : ∀ lam, B₂ lam → Equiv.Perm (X lam))
    (toRand : ∀ lam, B₃ lam → ℝ)
    (pad : ∀ lam, X lam) (isEOS : ∀ lam, X lam → Bool)
    (turnBudget : ℕ → ℕ) [∀ lam, NeZero (turnBudget lam)]
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (M lam))
    (cTok : ∀ lam, Computability.BitCodec (X lam))
    (cNonce : ∀ lam, Computability.BitCodec (Nonce lam))
    (cB₁ : ∀ lam, Computability.BitCodec (B₁ lam))
    (cB₂ : ∀ lam, Computability.BitCodec (B₂ lam))
    (cB₃ : ∀ lam, Computability.BitCodec (B₃ lam))
    (hbam : IsPolyTimeBAMChannel bam hp tok chan toIdx toPerm toRand isEOS turnBudget
      cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce)
    (A : ∀ lam : ℕ, APIAdversary (Prompt lam) (M lam) (Nonce lam × List (X lam)) (Mem lam))
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ (cNonce lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)))
      A) :
    Computability.IsPolyCircuitDistinguisherFamily
      (fun lam ↦ (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode)
      (fun lam ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode)
      (fun lam ↦ bamPRFDistinguisher (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam) (A lam)) := by
  have heq : (fun lam O ↦ bamPRFDistinguisher (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam) (A lam) O) =
      fun lam O ↦ runAPIAdversary (A lam) (bamNonceOracle (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam) O) := by
    funext lam O
    exact bamPRFDistinguisher_def _ _ _ _ _ _ _ _ _ _ _ _
  rw [heq]
  exact isPolyCircuitDistinguisherFamily_runAPIAdversary
    (fun lam ↦ (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode)
    (fun lam ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode)
    cPrompt cMsg
    (fun lam ↦ (cNonce lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)))
    (fun lam ↦ bamNonceOracle (bam lam) (hp lam) (tok lam) (chan lam)
      (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam))
    (isPolyTimeOracleSimulator_bamNonceOracle bam hp tok chan toIdx toPerm toRand pad isEOS
      turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce) A hA

end AdversaryLiftAndCanonicalPRF

end Papers.arxiv_2609_24994

end
