module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Honda, Kimio Kuramitsu, "Implementing
   a Small Parsing Virtual Machine on Embedded Systems", arXiv:1511.03406,
   https://arxiv.org/abs/1511.03406. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1511_03406.PEG
public import Papers.arxiv_1511_03406.CoreVM
public import Papers.arxiv_1511_03406.Compiler
public import Papers.arxiv_1511_03406.MiniNez
public import Papers.arxiv_1511_03406.Optimizations

/-!
# Concrete Grammar Examples & Non-Degenerate Joint-Hypothesis Witnesses

Provides concrete intended-domain witnesses and end-to-end compiled VM instantiations for
the paper's example grammars and headline theorems from Honda and Kuramitsu, *Implementing a
Small Parsing Virtual Machine on Embedded Systems* (`arXiv:1511.03406`):

- CSV grammar (`fig:csv`, `main.tex:119-129`) compiled to `CompiledGrammar` with positive and
  negative full-string recognition witnesses.
- Non-context-free `{a^n b^n c^n | n > 0}` grammar (`main.tex:153`) compiled to the Parsing
  Virtual Machine, proving the VM recognizes `{a^n b^n c^n | n > 0}` with concrete positive
  (`aabbcc`) and negative (`aabcc`) witnesses.
- Section 2.3 recursive `'aaaaa'` witness (`main.tex:218`) contrasting linear VM stack depth
  against 0-stack `rcmap` execution.
- Concrete joint-hypothesis non-vacuity witnesses for complement closure (`PEGGrammar.IsTotal`),
  cost-based inlining, repaired static flow analysis on `('a' / 'b')*`, and 2-byte instruction
  encoding.
-/

public section

namespace Papers.arxiv_1511_03406

/-! ### Compiled `{a^n b^n c^n | n > 0}` VM Witness (`main.tex:153`) -/

/-- Constructive compiled Parsing Virtual Machine program for `anbncnGrammar` (`main.tex:153`). -/
def compiledAnBnCnGrammar : CompiledGrammar anbncnGrammar :=
  compileGrammarList [.ntA, .ntB, .ntAs]
    (fun A => by cases A <;> simp)
    (by decide)
    anbncnGrammar

/-- End-to-end VM expressiveness theorem: the compiled Parsing Virtual Machine for
`anbncnGrammar` recognizes precisely the non-context-free language `{a^n b^n c^n | n > 0}`
(`main.tex:153`, `fig:convert`). -/
theorem compiledAnBnCn_exactLanguage :
    compiledAnBnCnGrammar.exactLanguage =
      ({ w : List ABC | ∃ n > 0, w = List.replicate n .a ++ List.replicate n .b ++
        List.replicate n .c } : Set (List ABC)) := by
  rw [CompiledGrammar.exactLanguage_eq, anbncn_exactLanguage]

/-- Positive intended-domain witness: `aabbcc` (`n = 2`) is accepted by the compiled Parsing VM
for `anbncnGrammar`. -/
theorem compiledAnBnCn_accepts_aabbcc :
    [ABC.a, .a, .b, .b, .c, .c] ∈ compiledAnBnCnGrammar.exactLanguage := by
  rw [compiledAnBnCn_exactLanguage]
  exact ⟨2, by omega, rfl⟩

/-- Negative intended-domain witness: `aabcc` is rejected by the compiled Parsing VM for
`anbncnGrammar`. -/
theorem compiledAnBnCn_rejects_aabcc :
    [ABC.a, .a, .b, .c, .c] ∉ compiledAnBnCnGrammar.exactLanguage := by
  rw [compiledAnBnCn_exactLanguage]
  rintro ⟨n, hn, heq⟩
  have hlen := congrArg List.length heq
  simp at hlen
  omega

/-! ### CSV Grammar (`fig:csv`, `main.tex:119-129`) -/

/-- Nonterminals for the CSV grammar of Figure `fig:csv` (`main.tex:119-129`):
`File = CSV*`, `CSV = Value (',' Value)* '\n'`, `Value = (![,\n] .)*`. -/
inductive CSVNT : Type
  /-- `File = CSV File / ε`. -/
  | file
  /-- `CSV = Value Rest '\n'`. -/
  | csv
  /-- `Rest = (',' Value) Rest / ε`. -/
  | rest
  /-- `Value = (![,\n] .) Value / ε`. -/
  | value
  deriving DecidableEq, Repr

/-- PEG grammar for CSV from Figure `fig:csv` (`main.tex:119-129`). -/
def csvGrammar : PEGGrammar Char CSVNT where
  rules
    | .file => .choice (.seq (.nonterm .csv) (.nonterm .file)) .empty
    | .csv => .seq (.nonterm .value) (.seq (.nonterm .rest) (.char '\n'))
    | .rest => .choice (.seq (.seq (.char ',') (.nonterm .value)) (.nonterm .rest)) .empty
    | .value =>
      .choice (.seq (.seq (.notPred (.charClass [',', '\n'])) .any) (.nonterm .value)) .empty
  start := .nonterm .file

/-- Constructive compiled Parsing Virtual Machine program for `csvGrammar` (`fig:csv`). -/
def compiledCsvGrammar : CompiledGrammar csvGrammar :=
  compileGrammarList [.file, .csv, .rest, .value]
    (fun A => by cases A <;> simp)
    (by decide)
    csvGrammar

private theorem csv_eval_value_single {w : List Char} {pos : ℕ} {c : Char}
    (hc : w[pos]? = some c) (hnc : c ≠ ',') (hnn : c ≠ '\n')
    (hnext : w[pos + 1]? = some ',' ∨ w[pos + 1]? = some '\n') :
    PEGEval csvGrammar w (.nonterm .value) pos (some (pos + 1)) := by
  have hnot_cur : PEGEval csvGrammar w (.notPred (.charClass [',', '\n'])) pos (some pos) := by
    refine .notPred_ok (pegEval_charClass_none_iff.mpr fun a ha hget => ?_)
    rw [hc] at hget
    have heq : c = a := Option.some.inj hget
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hnc rfl
    · exact hnn rfl
  have hstop : PEGEval csvGrammar w (.nonterm .value) (pos + 1) (some (pos + 1)) := by
    have hfail : PEGEval csvGrammar w (.notPred (.charClass [',', '\n'])) (pos + 1) none := by
      rcases hnext with h1 | h2
      · exact .notPred_fail (pegEval_charClass_some_iff.mpr ⟨⟨',', by simp, h1⟩, rfl⟩)
      · exact .notPred_fail (pegEval_charClass_some_iff.mpr ⟨⟨'\n', by simp, h2⟩, rfl⟩)
    exact .nonterm (.choice_right (.seq_fail (.seq_fail hfail)) .empty)
  exact .nonterm (.choice_left (.seq_ok (.seq_ok hnot_cur (.any_ok hc)) hstop))

/-- Positive witness for `fig:csv` (`main.tex:119-129`): the compiled Parsing VM for
`csvGrammar` accepts the two-row CSV input `"a,b\nc,d\n"`. -/
theorem compiledCsvGrammar_accepts_two_rows :
    ['a', ',', 'b', '\n', 'c', ',', 'd', '\n'] ∈ compiledCsvGrammar.exactLanguage := by
  rw [CompiledGrammar.exactLanguage_eq, PEGGrammar.mem_exactLanguage_iff]
  set w : List Char := ['a', ',', 'b', '\n', 'c', ',', 'd', '\n']
  have hv0 : PEGEval csvGrammar w (.nonterm .value) 0 (some 1) :=
    csv_eval_value_single rfl (by decide) (by decide) (Or.inl rfl)
  have hv2 : PEGEval csvGrammar w (.nonterm .value) 2 (some 3) :=
    csv_eval_value_single rfl (by decide) (by decide) (Or.inr rfl)
  have hrest3 : PEGEval csvGrammar w (.nonterm .rest) 3 (some 3) :=
    .nonterm (.choice_right (.seq_fail (.seq_fail (.char_fail (by decide)))) .empty)
  have hrest1 : PEGEval csvGrammar w (.nonterm .rest) 1 (some 3) :=
    .nonterm (.choice_left (.seq_ok (.seq_ok (.char_ok rfl) hv2) hrest3))
  have hcsv0 : PEGEval csvGrammar w (.nonterm .csv) 0 (some 4) :=
    .nonterm (.seq_ok hv0 (.seq_ok hrest1 (.char_ok rfl)))
  have hv4 : PEGEval csvGrammar w (.nonterm .value) 4 (some 5) :=
    csv_eval_value_single rfl (by decide) (by decide) (Or.inl rfl)
  have hv6 : PEGEval csvGrammar w (.nonterm .value) 6 (some 7) :=
    csv_eval_value_single rfl (by decide) (by decide) (Or.inr rfl)
  have hrest7 : PEGEval csvGrammar w (.nonterm .rest) 7 (some 7) :=
    .nonterm (.choice_right (.seq_fail (.seq_fail (.char_fail (by decide)))) .empty)
  have hrest5 : PEGEval csvGrammar w (.nonterm .rest) 5 (some 7) :=
    .nonterm (.choice_left (.seq_ok (.seq_ok (.char_ok rfl) hv6) hrest7))
  have hcsv4 : PEGEval csvGrammar w (.nonterm .csv) 4 (some 8) :=
    .nonterm (.seq_ok hv4 (.seq_ok hrest5 (.char_ok rfl)))
  have hfile8 : PEGEval csvGrammar w (.nonterm .file) 8 (some 8) := by
    have hv8 : PEGEval csvGrammar w (.nonterm .value) 8 (some 8) :=
      .nonterm (.choice_right (.seq_fail (.seq_ok (.notPred_ok (pegEval_charClass_none_iff.mpr
        fun _ _ h => by simp [w] at h)) (.any_fail (by simp [w])))) .empty)
    have hrest8 : PEGEval csvGrammar w (.nonterm .rest) 8 (some 8) :=
      .nonterm (.choice_right (.seq_fail (.seq_fail (.char_fail (by simp [w])))) .empty)
    have hcsv8 : PEGEval csvGrammar w (.nonterm .csv) 8 none :=
      .nonterm (.seq_ok hv8 (.seq_ok hrest8 (.char_fail (by simp [w]))))
    exact .nonterm (.choice_right (.seq_fail hcsv8) .empty)
  exact .nonterm (.choice_left (.seq_ok hcsv0 (.nonterm (.choice_left (.seq_ok hcsv4 hfile8)))))

/-- Negative witness for `fig:csv`: a row `"a,b"` missing its terminating newline is not in
`compiledCsvGrammar.exactLanguage`. -/
theorem compiledCsvGrammar_rejects_missing_newline :
    ['a', ',', 'b'] ∉ compiledCsvGrammar.exactLanguage := by
  rw [CompiledGrammar.exactLanguage_eq, PEGGrammar.mem_exactLanguage_iff]
  intro h
  set w : List Char := ['a', ',', 'b']
  have hv0 : PEGEval csvGrammar w (.nonterm .value) 0 (some 1) :=
    csv_eval_value_single rfl (by decide) (by decide) (Or.inl rfl)
  have hv2 : PEGEval csvGrammar w (.nonterm .value) 2 (some 3) := by
    have hnot : PEGEval csvGrammar w (.notPred (.charClass [',', '\n'])) 2 (some 2) := by
      refine .notPred_ok (pegEval_charClass_none_iff.mpr fun a ha hget => ?_)
      simp only [w, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp at ha
    have hv3 : PEGEval csvGrammar w (.nonterm .value) 3 (some 3) :=
      .nonterm (.choice_right (.seq_fail (.seq_ok (.notPred_ok (pegEval_charClass_none_iff.mpr
        fun _ _ h => by simp [w] at h)) (.any_fail (by simp [w])))) .empty)
    exact .nonterm (.choice_left (.seq_ok (.seq_ok hnot (.any_ok rfl)) hv3))
  have hrest3 : PEGEval csvGrammar w (.nonterm .rest) 3 (some 3) :=
    .nonterm (.choice_right (.seq_fail (.seq_fail (.char_fail (by simp [w])))) .empty)
  have hrest1 : PEGEval csvGrammar w (.nonterm .rest) 1 (some 3) :=
    .nonterm (.choice_left (.seq_ok (.seq_ok (.char_ok rfl) hv2) hrest3))
  have hcsv0 : PEGEval csvGrammar w (.nonterm .csv) 0 none :=
    .nonterm (.seq_ok hv0 (.seq_ok hrest1 (.char_fail (by simp [w]))))
  have hfile0 : PEGEval csvGrammar w (.nonterm .file) 0 (some 0) :=
    .nonterm (.choice_right (.seq_fail hcsv0) .empty)
  have heq := h.deterministic hfile0
  cases heq

/-! ### Section 2.3 `'aaaaa'` Stack-Depth Witness vs. Zero-Stack `rcmap` (`main.tex:218`) -/

/-- Concrete Section 2.3 witness (`main.tex:218`): on `"aaaaa"`, the compiled recursive
`A = 'a' A / ''` grammar reaches stack depth `12` (`5` recursive calls beyond the initial
call), whereas the specialized MiniNez `rcmap {'a'}` matches `"aaaaa"` in 1 step with stack
depth `0`. -/
theorem five_a_recursive_vs_rcmap_witness :
    let prog := compileGrammarUnit (recAGrammar 'a')
    let input := List.replicate 5 'a'
    (∃ s_peak,
      (coreLTS prog.code input).CanReach ⟨prog.startEntry, 0, [], true⟩ s_peak ∧
      (coreLTS prog.code input).CanReach s_peak ⟨prog.haltPC, 5, [], true⟩ ∧
      s_peak.stack.length = 12) ∧
    (miniNezLTS [.rcmap {'a'}] input).Tr ⟨0, 0, [], true⟩ (.rcmap {'a'}) ⟨1, 5, [], true⟩ := by
  refine ⟨recAGrammar_compiled_stack_linear 'a' 5, ?_⟩
  have hstar : PEGStarEval (recAGrammar 'a') (List.replicate 5 'a') (.charClass ['a']) 0 5 := by
    have hstep : ∀ i < 5, PEGEval (recAGrammar 'a') (List.replicate 5 'a')
        (.charClass ['a']) i (some (i + 1)) := fun i hi =>
      pegEval_charClass_some_iff.mpr
        ⟨⟨'a', List.mem_singleton_self _,
          by rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]⟩, rfl⟩
    refine .step (hstep 0 (by omega)) (.step (hstep 1 (by omega)) (.step (hstep 2 (by omega))
      (.step (hstep 3 (by omega)) (.step (hstep 4 (by omega)) (.done ?_)))))
    exact pegEval_charClass_none_iff.mpr fun c _ hget => by simp at hget
  have htr := (rcmap_correct (recAGrammar 'a') (code := [.rcmap ['a'].toFinset])
    (input := List.replicate 5 'a') (base := 0) (pos := 0) (pos' := 5) (stk := [])
    (cs := ['a']) (codeContains_self _)).mp hstar
  simpa using htr

/-! ### Joint-Hypothesis Witnesses for Complement, Inlining, Static Flow & Encoding -/

/-- Concrete non-degenerate witness for `PEGGrammar.IsTotal` and `peg_closed_compl`:
the grammar matching `"ab"` is total, accepts `"ab"`, and its complement accepts `"ac"`. -/
theorem total_and_compl_witness :
    let G : PEGGrammar ABC Unit := ⟨fun _ => .empty, PEGExpr.str [.a, .b]⟩
    G.IsTotal ∧
    [ABC.a, .b] ∈ G.exactLanguage ∧
    [ABC.a, .c] ∈ G.compl.exactLanguage := by
  intro G
  have htot : G.IsTotal := by
    rw [PEGGrammar.isTotal_iff]
    intro w
    by_cases h : [ABC.a, .b] <+: w.drop 0
    · exact ⟨some (0 + 2), pegEval_str_some_iff.mpr ⟨h, rfl⟩⟩
    · exact ⟨none, pegEval_str_none_iff.mpr h⟩
  refine ⟨htot, ?_, ?_⟩
  · rw [PEGGrammar.mem_exactLanguage_iff]
    exact pegEval_str_some_iff.mpr ⟨List.prefix_rfl, rfl⟩
  · rw [PEGGrammar.peg_closed_compl G htot]
    change [ABC.a, .c] ∉ G.exactLanguage
    rw [PEGGrammar.mem_exactLanguage_iff, pegEval_str_some_iff]
    rintro ⟨hpref, _⟩
    obtain ⟨t, ht⟩ := hpref
    simp at ht

/-- Concrete non-degenerate witness for Section 4.2.2 cost-based inlining (`main.tex:498-507`):
inlining a uniquely referenced nonterminal `A = 'a' 'b'` preserves exact language recognition
and strictly reduces compiled instruction count. -/
theorem costBasedInlining_witness :
    let G : PEGGrammar ABC Unit :=
      ⟨fun _ => .seq (.char .a) (.char .b), .seq (.nonterm ()) (.char .c)⟩
    (G.inlineNT ()).exactLanguage = G.exactLanguage ∧
    compileLen (G.start.substNT () (G.rules ())) <
      compileLen G.start + (compileLen (G.rules ()) + 1) := by
  intro G
  have hnonrec : ¬ (G.rules ()).usesNT () :=
    PEGExpr.countNT_eq_zero_iff.mp (by simp [G])
  have hcount : G.start.countNT () = 1 := by simp [G]
  exact ⟨inlineNT_exactLanguage_eq G () hnonrec,
    costBasedInlining_reduces_compiled_size () (G.rules ()) G.start (Or.inr hcount)⟩

/-- Concrete non-degenerate witness for the repaired static-flow `(e₁ / e₂)*` loop on
`('a' / 'b')*` over input `[a, b, a, c]`: terminates cleanly at position `3` with stack depth
bounded by `1` throughout. -/
theorem staticFlow_repaired_witness :
    let code := compileChoiceStarRepaired (fun (_ : Unit) => 0) 0 (.char ABC.a) (.char ABC.b)
    let input := [ABC.a, .b, .a, .c]
    ∃ μs, CoreMTrWithin code input 1 ⟨0, 0, [], true⟩ μs ⟨code.length, 3, [], true⟩ := by
  intro code input
  let G : PEGGrammar ABC Unit := ⟨fun _ => .empty, .empty⟩
  have hstar : PEGStarEval G input (.choice (.char .a) (.char .b)) 0 3 :=
    .step (.choice_left (.char_ok rfl))
      (.step (.choice_right (.char_fail (by decide)) (.char_ok rfl))
        (.step (.choice_left (.char_ok rfl))
          (.done (.choice_right (.char_fail (by decide)) (.char_fail (by decide))))))
  have h := compileChoiceStarRepaired_callFree_stack_bound (G := G) (code := code)
    (ntEntry := fun _ => 0) (base := 0) (stk := []) (by simp) (by simp)
    (codeContains_self code) hstar
  simpa [code] using h

/-- Concrete 2-byte fixed-length instruction round-trip witness (`main.tex:539`). -/
theorem encodeWord_decodeWord_witness :
    decodeWord (encodeWord .rcmap 42#11) = some (.rcmap, 42#11) :=
  decodeWord_encodeWord .rcmap 42#11

end Papers.arxiv_1511_03406
