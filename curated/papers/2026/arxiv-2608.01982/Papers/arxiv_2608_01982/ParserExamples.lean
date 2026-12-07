module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jort van Leenen, Tobias Kappé, "Octopus:
   Practical Equivalence Checking of P4 Packet Parsers", arXiv:2608.01982,
   https://arxiv.org/abs/2608.01982, DOI: https://doi.org/10.1007/978-3-032-32519-8_11. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2608_01982.AutomataModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Concrete P4 Packet Parsers, External Filtering, and Synthetic Parser Families

This module formalizes the concrete P4 packet parser examples, uninitialized-store sensitivity
witness, downstream store-filtering equivalence pair, and parameterized Whippersnapper synthetic
parser families under standard Lean axioms, following Jort van Leenen and Tobias Kappé, *Octopus:
Practical Equivalence Checking of P4 Packet Parsers* (`arXiv:2608.01982`).

We construct the 128-bit IP/UDP/TCP packet parser `exampleParser` over a 192-bit header store,
prove its 64-bit operation-block size, exact configuration count $(3 \cdot (2^{64} - 1) + 2) \cdot
2^{3 \times 64}$, accepted packet language, UDP length byte-swapping semantics, and universal
initial-store equivalence with a structurally refactored parser `refactoredExampleParser`. We then
formalize uninitialized-store dependence (`uninitDependentParser`), strict inclusion vs. filtered
equivalence for external store filtering (`strictFilterParser`, `lenientFilterParser`,
`lenientValidFilter`), and the parameterized Whippersnapper synthetic families (`parseFieldParser`,
`parseHeaderParser`, `parseComplexFanoutOneParser`) together with the `parse-complex` geometric
state-count identity.

## Main declarations

- `Papers.«arxiv-2608.01982».ExampleField`, `Papers.«arxiv-2608.01982».ExampleState`,
  `Papers.«arxiv-2608.01982».exampleParser`: IP/UDP/TCP packet parser with
  `exampleParser_op_bitSize`, `card_exampleParser_config`, `card_exampleParser_config_gt`,
  `mem_accepts_exampleParser_iff`, and `exampleParser_udp_swaps_length`.
- `Papers.«arxiv-2608.01982».refactoredExampleParser`,
  `Papers.«arxiv-2608.01982».forall_init_accepts_eq_exampleParser_refactored`: refactored IP/UDP/TCP
  parser and universal initial-store equivalence with `exampleParser`.
- `Papers.«arxiv-2608.01982».uninitDependentParser`,
  `Papers.«arxiv-2608.01982».exists_stores_accepts_ne_uninitDependentParser`: parser whose accepted
  packet language depends on an uninitialized store field.
- `Papers.«arxiv-2608.01982».strictFilterParser`, `Papers.«arxiv-2608.01982».lenientFilterParser`,
  `Papers.«arxiv-2608.01982».lenientValidFilter`,
  `Papers.«arxiv-2608.01982».acceptedByAnyStore_strictFilter_lt_lenientFilter`,
  `Papers.«arxiv-2608.01982».acceptsFrom_strictFilter_eq_filtered_lenientFilter`: external store
  filtering strict-inclusion and filtered-equivalence pair.
- `Papers.«arxiv-2608.01982».parseComplexStateCount`,
  `Papers.«arxiv-2608.01982».one_le_pow_succ_of_pos`,
  `Papers.«arxiv-2608.01982».mul_parseComplexStateCount`,
  `Papers.«arxiv-2608.01982».parseComplexStateCount_eq_div`: geometric tree state count
  $\sum_{i=0}^d f^i = (f^{d+1} - 1) / (f - 1)$ for depth $d$ and fan-out $f > 1$.
- `Papers.«arxiv-2608.01982».parseFieldParser`, `Papers.«arxiv-2608.01982».parseHeaderParser`,
  `Papers.«arxiv-2608.01982».parseComplexFanoutOneParser`,
  `Papers.«arxiv-2608.01982».forall_init_accepts_eq_parseHeader_parseField`,
  `Papers.«arxiv-2608.01982».forall_init_accepts_eq_parseComplexFanoutOne_parseHeader`:
  parameterized Whippersnapper synthetic parser families and cross-family equivalences.

## Source correspondence

- IP/UDP/TCP P4 headers, `Parser` state machine, byte-swapping assignment, 64-bit operation blocks,
  and configuration space size estimate: Section 2 (Listing 1.3, pp. 3–5), Section 3 (p. 5), and
  Section 4 (p. 6) of `arXiv:2608.01982`.
- External filtering strict-subset relation and equivalence modulo store predicates: Section 5
  (p. 11) of `arXiv:2608.01982`.
- Uninitialized store sensitivity under self-comparison and Whippersnapper synthetic parser
  families (`parse-field`, `parse-header`, `parse-complex`): Section 5 (pp. 11–12) of
  `arXiv:2608.01982`.
-/

@[expose] public section

namespace Papers.arxiv_2608_01982

/-! ### 1. Private multi-bit evaluation helpers for `P4Parser` -/

private theorem initConfig_eq_mk (P : P4Parser) (s : Store P.Header P.headerSize) :
    P.initConfig s = ⟨P.start, s, [], P.bufCap_pos P.start⟩ := by ext <;> simp

private theorem config_mk_congr {P : P4Parser} {q₁ q₂ : P.State} (hq : q₁ = q₂)
    (s : Store P.Header P.headerSize) :
    (⟨q₁, s, [], P.bufCap_pos q₁⟩ : P.Config) = ⟨q₂, s, [], P.bufCap_pos q₂⟩ := by subst hq; rfl

private theorem eval_extract_eq_update {H : Type*} [DecidableEq H] {size : H → ℕ}
    (h : H) (s : Store H size) (buf : List Bool) (hbuf : buf.length = size h) :
    (OpBlock.extract (size := size) h).eval s buf hbuf = s.update h buf hbuf :=
  OpBlock.eval_extract h s buf hbuf

private theorem eval_extract_val_self (P : P4Parser) (h : P.Header)
    (s : Store P.Header P.headerSize) (buf : List Bool) (hbuf : buf.length = P.headerSize h) :
    ((OpBlock.extract (size := P.headerSize) h).eval s buf hbuf).val h = buf := by
  rw [eval_extract_eq_update h s buf hbuf, Store.update_val_self]

private theorem eval_extract_val_of_ne (P : P4Parser) {h h' : P.Header} (hne : h' ≠ h)
    (s : Store P.Header P.headerSize) (buf : List Bool) (hbuf : buf.length = P.headerSize h) :
    ((OpBlock.extract (size := P.headerSize) h).eval s buf hbuf).val h' = s.val h' := by
  rw [eval_extract_eq_update h s buf hbuf, Store.update_val_of_ne _ _ _ hne]

private theorem mem_toDFA_accepts_iff (P : P4Parser) (s : Store P.Header P.headerSize)
    (pkt : List Bool) :
    pkt ∈ (P.toDFA s).accepts ↔
      (P.toDetAutomaton.evalFrom (P.initConfig s) pkt).state = P.accept := by
  change pkt ∈ P.toDetAutomaton.acceptsFrom (P.initConfig s) ↔ _
  rw [DetAutomaton.mem_acceptsFrom_iff, P4Parser.toDetAutomaton_accept,
    P4Parser.mem_acceptConfigs_iff]

private theorem evalFrom_emptyBuf_of_lt (P : P4Parser) (q : P.State)
    (s : Store P.Header P.headerSize) (pkt : List Bool) (hq : q ≠ P.accept ∧ q ≠ P.reject)
    (hlt : pkt.length < (P.op q hq).bitSize) :
    P.toDetAutomaton.evalFrom ⟨q, s, [], P.bufCap_pos q⟩ pkt =
      ⟨q, s, pkt, by rw [P.bufCap_of_nonTerminal hq]; exact hlt⟩ := by
  let c : P.Config := ⟨q, s, [], P.bufCap_pos q⟩
  have hlt' : c.buf.length + pkt.length < (P.op c.state hq).bitSize := by
    change 0 + pkt.length < (P.op q hq).bitSize; omega
  simpa [c] using P.evalFrom_lt_bufCap c pkt hq hlt'

private theorem evalFrom_emptyBuf_of_eq (P : P4Parser) (q : P.State)
    (s : Store P.Header P.headerSize) (pkt : List Bool) (hq : q ≠ P.accept ∧ q ≠ P.reject)
    (heq : pkt.length = (P.op q hq).bitSize) :
    P.toDetAutomaton.evalFrom ⟨q, s, [], P.bufCap_pos q⟩ pkt =
      let s' := (P.op q hq).eval s pkt heq
      ⟨(P.tz q hq).eval s', s', [], P.bufCap_pos _⟩ := by
  let c : P.Config := ⟨q, s, [], P.bufCap_pos q⟩
  have heq' : (c.buf ++ pkt).length = (P.op c.state hq).bitSize := by
    change ([] ++ pkt).length = (P.op q hq).bitSize; simpa using heq
  rw [P.evalFrom_eq_bufCap c pkt hq heq']
  have hs : (P.op q hq).eval s ([] ++ pkt) heq' = (P.op q hq).eval s pkt heq :=
    OpBlock.eval_congr (P.op q hq) rfl (List.nil_append pkt) heq' heq
  simp only [c, hs]

private theorem evalFrom_emptyBuf_of_le (P : P4Parser) (q : P.State)
    (s : Store P.Header P.headerSize) (pkt : List Bool) (hq : q ≠ P.accept ∧ q ≠ P.reject)
    (k : ℕ) (htake : (pkt.take k).length = (P.op q hq).bitSize) :
    P.toDetAutomaton.evalFrom ⟨q, s, [], P.bufCap_pos q⟩ pkt =
      let s' := (P.op q hq).eval s (pkt.take k) htake
      let q' := (P.tz q hq).eval s'
      P.toDetAutomaton.evalFrom ⟨q', s', [], P.bufCap_pos q'⟩ (pkt.drop k) := by
  have hsplit : pkt = pkt.take k ++ pkt.drop k := (List.take_append_drop k pkt).symm
  conv_lhs => rw [hsplit]
  rw [DetAutomaton.evalFrom_append, evalFrom_emptyBuf_of_eq P q s (pkt.take k) hq htake]

private theorem evalFrom_accept_state_iff (P : P4Parser) (s : Store P.Header P.headerSize)
    (pkt : List Bool) :
    (P.toDetAutomaton.evalFrom ⟨P.accept, s, [], P.bufCap_pos P.accept⟩ pkt).state = P.accept ↔
      pkt = [] := by
  rcases pkt with _ | ⟨b, rest⟩
  · simp
  · rw [P.evalFrom_terminal_of_nonempty _ (Or.inl rfl) (List.cons_ne_nil b rest)]
    exact iff_of_false P.accept_ne_reject.symm (List.cons_ne_nil b rest)

private theorem evalFrom_reject_state_ne_accept (P : P4Parser) (s : Store P.Header P.headerSize)
    (pkt : List Bool) :
    (P.toDetAutomaton.evalFrom ⟨P.reject, s, [], P.bufCap_pos P.reject⟩ pkt).state ≠ P.accept := by
  rcases pkt with _ | ⟨b, rest⟩
  · exact P.accept_ne_reject.symm
  · rw [P.evalFrom_terminal_of_nonempty _ (Or.inr rfl) (List.cons_ne_nil b rest)]
    exact P.accept_ne_reject.symm

private theorem evalFrom_oneShot_state_eq_accept_iff (P : P4Parser) (q : P.State)
    (s : Store P.Header P.headerSize) (pkt : List Bool) (hq : q ≠ P.accept ∧ q ≠ P.reject)
    (hterm : ∀ (u : List Bool) (hu : u.length = (P.op q hq).bitSize),
      (P.tz q hq).eval ((P.op q hq).eval s u hu) = P.accept ∨
        (P.tz q hq).eval ((P.op q hq).eval s u hu) = P.reject) :
    (P.toDetAutomaton.evalFrom ⟨q, s, [], P.bufCap_pos q⟩ pkt).state = P.accept ↔
      ∃ hpkt : pkt.length = (P.op q hq).bitSize,
        (P.tz q hq).eval ((P.op q hq).eval s pkt hpkt) = P.accept := by
  rcases lt_or_ge pkt.length (P.op q hq).bitSize with hlt | hle
  · rw [evalFrom_emptyBuf_of_lt P q s pkt hq hlt]
    exact iff_of_false hq.1 (fun ⟨hpkt, _⟩ ↦ by omega)
  · have htake : (pkt.take (P.op q hq).bitSize).length = (P.op q hq).bitSize := by simp; omega
    rw [evalFrom_emptyBuf_of_le P q s pkt hq (P.op q hq).bitSize htake]
    dsimp only
    rcases hterm (pkt.take (P.op q hq).bitSize) htake with hacc | hrej
    · rw [config_mk_congr hacc, evalFrom_accept_state_iff]
      constructor
      · intro hdrop
        have hlen_drop : (pkt.drop (P.op q hq).bitSize).length = 0 := by
          simpa using congrArg List.length hdrop
        rw [List.length_drop] at hlen_drop
        have hpkt : pkt.length = (P.op q hq).bitSize := by omega
        refine ⟨hpkt, ?_⟩
        have hs_eq : (P.op q hq).eval s (pkt.take (P.op q hq).bitSize) htake =
            (P.op q hq).eval s pkt hpkt :=
          OpBlock.eval_congr (P.op q hq) rfl (List.take_of_length_le hpkt.le) htake hpkt
        rwa [← hs_eq]
      · exact fun ⟨hpkt, _⟩ ↦ List.drop_eq_nil_of_le hpkt.le
    · rw [config_mk_congr hrej]
      refine iff_of_false (evalFrom_reject_state_ne_accept P _ _) fun ⟨hpkt, hacc⟩ ↦ ?_
      have hs_eq : (P.op q hq).eval s (pkt.take (P.op q hq).bitSize) htake =
          (P.op q hq).eval s pkt hpkt :=
        OpBlock.eval_congr (P.op q hq) rfl (List.take_of_length_le hpkt.le) htake hpkt
      rw [← hs_eq] at hacc
      exact P.accept_ne_reject (hacc.symm.trans hrej)

private theorem evalFrom_gotoAccept_eq_accept_iff (P : P4Parser) (q : P.State)
    (s : Store P.Header P.headerSize) (pkt : List Bool) (hq : q ≠ P.accept ∧ q ≠ P.reject)
    (k : ℕ) (hbit : (P.op q hq).bitSize = k)
    (htz : ∀ (u : List Bool) (hu : u.length = (P.op q hq).bitSize),
      (P.tz q hq).eval ((P.op q hq).eval s u hu) = P.accept) :
    (P.toDetAutomaton.evalFrom ⟨q, s, [], P.bufCap_pos q⟩ pkt).state = P.accept ↔
      pkt.length = k := by
  rw [evalFrom_oneShot_state_eq_accept_iff P q s pkt hq (fun u hu ↦ Or.inl (htz u hu))]
  exact ⟨fun ⟨hpkt, _⟩ ↦ hpkt.trans hbit, fun hpkt ↦ ⟨hpkt.trans hbit.symm, htz pkt _⟩⟩

/-! ### 2. IP/UDP/TCP packet parser (`exampleParser`) and refactored variant -/

/-- Header field identifiers of the IP/UDP/TCP packet parser, flattening `headers_t` into the
64-bit `ip` field, four 16-bit `udp` fields, and 64-bit `tcp` field. -/
inductive ExampleField : Type where
  | ipData | udpSrcPort | udpDstPort | udpLength | udpChecksum | tcpData
  deriving DecidableEq

instance ExampleField.instFintype : Fintype ExampleField where
  elems := {.ipData, .udpSrcPort, .udpDstPort, .udpLength, .udpChecksum, .tcpData}
  complete h := by cases h <;> simp

/-- Bit width of each header field in `ExampleField`: 64 bits for `ipData` and `tcpData`, and 16
bits for each of the four UDP fields. -/
def exampleFieldSize : ExampleField → ℕ
  | .ipData => 64
  | .udpSrcPort | .udpDstPort | .udpLength | .udpChecksum => 16
  | .tcpData => 64

theorem exampleFieldSize_def (h : ExampleField) :
    exampleFieldSize h =
      match h with
      | .ipData => 64
      | .udpSrcPort | .udpDstPort | .udpLength | .udpChecksum => 16
      | .tcpData => 64 := rfl

@[simp, grind =] theorem exampleFieldSize_ipData : exampleFieldSize .ipData = 64 := rfl
@[simp, grind =] theorem exampleFieldSize_udpSrcPort : exampleFieldSize .udpSrcPort = 16 := rfl
@[simp, grind =] theorem exampleFieldSize_udpDstPort : exampleFieldSize .udpDstPort = 16 := rfl
@[simp, grind =] theorem exampleFieldSize_udpLength : exampleFieldSize .udpLength = 16 := rfl
@[simp, grind =] theorem exampleFieldSize_udpChecksum : exampleFieldSize .udpChecksum = 16 := rfl
@[simp, grind =] theorem exampleFieldSize_tcpData : exampleFieldSize .tcpData = 64 := rfl

/-- Every header field in `ExampleField` has positive bit width. -/
theorem exampleFieldSize_pos (h : ExampleField) : 0 < exampleFieldSize h := by cases h <;> decide

/-- Total store width across all six fields of `ExampleField` equals $3 \times 64 = 192$ bits. -/
theorem sum_exampleFieldSize : (∑ h : ExampleField, exampleFieldSize h) = 3 * 64 := by decide

/-- Control states of the IP/UDP/TCP packet parser `exampleParser`. -/
inductive ExampleState : Type where
  | start | parseUdp | parseTcp | accept | reject
  deriving DecidableEq

instance ExampleState.instFintype : Fintype ExampleState where
  elems := {.start, .parseUdp, .parseTcp, .accept, .reject}
  complete q := by cases q <;> simp

/-- P4 packet parser for IP packets encapsulating TCP (`hdr.ip.data[23:20] == 0`) or UDP
(`hdr.ip.data[23:20] == 1`) payloads, byte-swapping `hdr.udp.length` in `parseUdp`. -/
def exampleParser : P4Parser where
  Header := ExampleField
  State := ExampleState
  headerSize := exampleFieldSize
  headerSize_pos := exampleFieldSize_pos
  start := .start
  accept := .accept
  reject := .reject
  start_ne_accept := by decide
  start_ne_reject := by decide
  accept_ne_reject := by decide
  op q hq :=
    match q with
    | .start => OpBlock.extract .ipData
    | .parseUdp =>
        OpBlock.seq (OpBlock.extract .udpSrcPort)
          (OpBlock.seq (OpBlock.extract .udpDstPort)
            (OpBlock.seq (OpBlock.extract .udpLength)
              (OpBlock.seq (OpBlock.extract .udpChecksum)
                (OpBlock.assign .udpLength
                  (Expr.concat
                    (Expr.slice 7 0 (by decide) (by decide) (Expr.field .udpLength))
                    (Expr.slice 15 8 (by decide) (by decide) (Expr.field .udpLength)))))))
    | .parseTcp => OpBlock.extract .tcpData
    | .accept => absurd rfl hq.1
    | .reject => absurd rfl hq.2
  op_bitSize_pos q hq := by
    cases q with
    | start | parseUdp | parseTcp => exact Nat.succ_pos _
    | accept => exact absurd rfl hq.1
    | reject => exact absurd rfl hq.2
  tz q hq :=
    match q with
    | .start =>
        TransBlock.select (Expr.slice 23 20 (by decide) (by decide) (Expr.field .ipData))
          [(⟨[false, false, false, false], rfl⟩, .parseTcp),
            (⟨[false, false, false, true], rfl⟩, .parseUdp)] .reject
    | .parseUdp | .parseTcp => TransBlock.goto .accept
    | .accept => absurd rfl hq.1
    | .reject => absurd rfl hq.2

theorem exampleParser_def :
    exampleParser.Header = ExampleField ∧ exampleParser.State = ExampleState ∧
      exampleParser.start = ExampleState.start ∧ exampleParser.accept = ExampleState.accept ∧
      exampleParser.reject = ExampleState.reject := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every non-terminal state (`start`, `parseUdp`, `parseTcp`) of `exampleParser` has an operation
block consuming exactly 64 bits. -/
@[simp, grind =]
theorem exampleParser_op_bitSize (q : exampleParser.State)
    (hq : q ≠ exampleParser.accept ∧ q ≠ exampleParser.reject) :
    (exampleParser.op q hq).bitSize = 64 := by
  cases q with
  | start | parseUdp | parseTcp => rfl
  | accept => exact absurd rfl hq.1
  | reject => exact absurd rfl hq.2

/-- Exact number of configurations of `exampleParser`: three non-terminal states of buffer capacity
64 plus two terminal states (`accept`, `reject`) of buffer capacity 1, tensored with $2^{3 \cdot
64}$ stores. -/
theorem card_exampleParser_config :
    Fintype.card exampleParser.Config = (3 * (2 ^ 64 - 1) + 2) * 2 ^ (3 * 64) := by
  rw [exampleParser.card_config]
  have hsum_hdr : (∑ h : exampleParser.Header, exampleParser.headerSize h) = 3 * 64 :=
    sum_exampleFieldSize
  let cap : ExampleState → ℕ
    | .start | .parseUdp | .parseTcp => 64
    | .accept | .reject => 1
  have hcap : ∀ q : ExampleState, exampleParser.bufCap q = cap q := fun q ↦ by
    cases q with
    | start => exact exampleParser.bufCap_of_nonTerminal (q := ExampleState.start) ⟨nofun, nofun⟩
    | parseUdp =>
        exact exampleParser.bufCap_of_nonTerminal (q := ExampleState.parseUdp) ⟨nofun, nofun⟩
    | parseTcp =>
        exact exampleParser.bufCap_of_nonTerminal (q := ExampleState.parseTcp) ⟨nofun, nofun⟩
    | accept => exact exampleParser.bufCap_accept
    | reject => exact exampleParser.bufCap_reject
  have hsum_st : (∑ q : exampleParser.State, (2 ^ exampleParser.bufCap q - 1)) =
      3 * (2 ^ 64 - 1) + 2 := by
    change (∑ q : ExampleState, (2 ^ exampleParser.bufCap q - 1)) = 3 * (2 ^ 64 - 1) + 2
    rw [Finset.sum_congr rfl (fun q _ ↦ by rw [hcap q])]
    change (∑ q ∈ ({ExampleState.start, .parseUdp, .parseTcp, .accept, .reject} :
      Finset ExampleState), (2 ^ cap q - 1)) = 3 * (2 ^ 64 - 1) + 2
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, cap]
    generalize 2 ^ 64 = K; omega
  rw [hsum_hdr, hsum_st]

/-- The configuration space of `exampleParser` strictly exceeds $3 \times 2^{63} \times 2^{3 \times
64}$. -/
theorem card_exampleParser_config_gt :
    3 * 2 ^ 63 * 2 ^ (3 * 64) < Fintype.card exampleParser.Config := by
  rw [card_exampleParser_config]
  refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.two_pow_pos (3 * 64))
  have h64 : 2 ^ 64 = 2 ^ 63 * 2 := pow_succ 2 63
  have hpos : 1 ≤ 2 ^ 63 := Nat.one_le_two_pow
  rw [h64]; generalize 2 ^ 63 = M at hpos ⊢; omega

/-- Characterization of packets accepted by `exampleParser` from any initial store `s`: `pkt` is
accepted if and only if `pkt` is 128 bits long and bits `[23:20]` of its first 64-bit IP header
equal `0000` (TCP) or `0001` (UDP). -/
@[simp, grind =]
theorem mem_accepts_exampleParser_iff
    (s : Store exampleParser.Header exampleParser.headerSize) (pkt : List Bool) :
    pkt ∈ (exampleParser.toDFA s).accepts ↔
      pkt.length = 128 ∧
        (sliceBits 64 23 20 (pkt.take 64) = [false, false, false, false] ∨
          sliceBits 64 23 20 (pkt.take 64) = [false, false, false, true]) := by
  rw [mem_toDFA_accepts_iff, initConfig_eq_mk]
  have hqStart : exampleParser.start ≠ exampleParser.accept ∧
      exampleParser.start ≠ exampleParser.reject :=
    ⟨exampleParser.start_ne_accept, exampleParser.start_ne_reject⟩
  have hbitStart : (exampleParser.op exampleParser.start hqStart).bitSize = 64 := rfl
  rcases lt_or_ge pkt.length 64 with hlt | hle
  · rw [evalFrom_emptyBuf_of_lt exampleParser exampleParser.start s pkt hqStart (by omega)]
    exact iff_of_false hqStart.1 (fun ⟨hlen, _⟩ ↦ by omega)
  · have htake64 : (pkt.take 64).length = (exampleParser.op exampleParser.start hqStart).bitSize :=
      by rw [hbitStart]; simp; omega
    rw [evalFrom_emptyBuf_of_le exampleParser exampleParser.start s pkt hqStart 64 htake64]
    dsimp only
    let s₁ := (exampleParser.op exampleParser.start hqStart).eval s (pkt.take 64) htake64
    have hs₁ : s₁.val (ExampleField.ipData : exampleParser.Header) = pkt.take 64 :=
      eval_extract_val_self exampleParser ExampleField.ipData s (pkt.take 64) htake64
    by_cases h0 : sliceBits 64 23 20 (pkt.take 64) = [false, false, false, false]
    · have htz : (exampleParser.tz exampleParser.start hqStart).eval s₁ =
          (ExampleState.parseTcp : exampleParser.State) := by
        change evalSelectCases (sliceBits 64 23 20
          (s₁.val (ExampleField.ipData : exampleParser.Header))) _ _ = ExampleState.parseTcp
        rw [hs₁, h0]; rfl
      rw [config_mk_congr htz, evalFrom_gotoAccept_eq_accept_iff exampleParser
        ExampleState.parseTcp s₁ (pkt.drop 64) ⟨nofun, nofun⟩ 64 rfl (fun _ _ ↦ rfl)]
      simp only [List.length_drop, h0, true_or, and_true]; omega
    · by_cases h1 : sliceBits 64 23 20 (pkt.take 64) = [false, false, false, true]
      · have htz : (exampleParser.tz exampleParser.start hqStart).eval s₁ =
            (ExampleState.parseUdp : exampleParser.State) := by
          change evalSelectCases (sliceBits 64 23 20
            (s₁.val (ExampleField.ipData : exampleParser.Header))) _ _ = ExampleState.parseUdp
          rw [hs₁, h1]; rfl
        rw [config_mk_congr htz, evalFrom_gotoAccept_eq_accept_iff exampleParser
          ExampleState.parseUdp s₁ (pkt.drop 64) ⟨nofun, nofun⟩ 64 rfl (fun _ _ ↦ rfl)]
        simp only [List.length_drop, h1, or_true, and_true]; omega
      · have htz : (exampleParser.tz exampleParser.start hqStart).eval s₁ =
            exampleParser.reject := by
          change (if [false, false, false, false] =
              sliceBits 64 23 20 (s₁.val (ExampleField.ipData : exampleParser.Header)) then
              ExampleState.parseTcp
            else if [false, false, false, true] =
              sliceBits 64 23 20 (s₁.val (ExampleField.ipData : exampleParser.Header)) then
              ExampleState.parseUdp
            else ExampleState.reject) = ExampleState.reject
          rw [hs₁, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h0)]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h1)
        rw [config_mk_congr htz]
        exact iff_of_false (evalFrom_reject_state_ne_accept exampleParser s₁ (pkt.drop 64))
          (fun ⟨_, h⟩ ↦ h.elim h0 h1)

private theorem eval_exampleUdpOp_udpLength (s₁ : Store ExampleField exampleFieldSize)
    {srcBits dstBits hiLen loLen csumBits : List Bool}
    (hsrc : srcBits.length = 16) (hdst : dstBits.length = 16)
    (hhi : hiLen.length = 8) (hlo : loLen.length = 8) (hcsum : csumBits.length = 16)
    (hudp_len : (srcBits ++ (dstBits ++ ((hiLen ++ loLen) ++ csumBits))).length = 64) :
    ((OpBlock.seq (OpBlock.extract ExampleField.udpSrcPort)
      (OpBlock.seq (OpBlock.extract .udpDstPort)
        (OpBlock.seq (OpBlock.extract .udpLength)
          (OpBlock.seq (OpBlock.extract .udpChecksum)
            (OpBlock.assign .udpLength
              (Expr.concat
                (Expr.slice 7 0 (by decide) (by decide) (Expr.field .udpLength))
                (Expr.slice 15 8 (by decide) (by decide) (Expr.field .udpLength)))))))).eval
      s₁ (srcBits ++ (dstBits ++ ((hiLen ++ loLen) ++ csumBits))) hudp_len).val .udpLength =
      loLen ++ hiLen := by
  let swapExpr : Expr exampleFieldSize 16 :=
    Expr.concat
      (Expr.slice 7 0 (by decide) (by decide) (Expr.field .udpLength))
      (Expr.slice 15 8 (by decide) (by decide) (Expr.field .udpLength))
  let pAssign : OpBlock ExampleField exampleFieldSize := OpBlock.assign .udpLength swapExpr
  let p4 : OpBlock ExampleField exampleFieldSize :=
    OpBlock.seq (OpBlock.extract .udpChecksum) pAssign
  let p3 : OpBlock ExampleField exampleFieldSize := OpBlock.seq (OpBlock.extract .udpLength) p4
  let p2 : OpBlock ExampleField exampleFieldSize := OpBlock.seq (OpBlock.extract .udpDstPort) p3
  let udpOp : OpBlock ExampleField exampleFieldSize := OpBlock.seq (OpBlock.extract .udpSrcPort) p2
  have hudp_split : srcBits ++ (dstBits ++ ((hiLen ++ loLen) ++ csumBits)) =
      srcBits ++ (dstBits ++ ((hiLen ++ loLen) ++ (csumBits ++ []))) := by simp
  have hudp_len' :
      (srcBits ++ (dstBits ++ ((hiLen ++ loLen) ++ (csumBits ++ [])))).length = udpOp.bitSize := by
    rw [← hudp_split]; exact hudp_len
  have hsrc' : srcBits.length = (OpBlock.extract (size := exampleFieldSize) .udpSrcPort).bitSize :=
    hsrc
  have hdst' : dstBits.length = (OpBlock.extract (size := exampleFieldSize) .udpDstPort).bitSize :=
    hdst
  have hlh' : (hiLen ++ loLen).length =
      (OpBlock.extract (size := exampleFieldSize) .udpLength).bitSize := by
    change (hiLen ++ loLen).length = 16; simp [hhi, hlo]
  have hcsum' :
      csumBits.length = (OpBlock.extract (size := exampleFieldSize) .udpChecksum).bitSize := hcsum
  have hlen48 : (dstBits ++ ((hiLen ++ loLen) ++ (csumBits ++ []))).length = p2.bitSize := by
    change (dstBits ++ ((hiLen ++ loLen) ++ (csumBits ++ []))).length = 48
    simp [hdst, hhi, hlo, hcsum]
  have hlen32 : ((hiLen ++ loLen) ++ (csumBits ++ [])).length = p3.bitSize := by
    change ((hiLen ++ loLen) ++ (csumBits ++ [])).length = 32; simp [hhi, hlo, hcsum]
  have hlen16 : (csumBits ++ []).length = p4.bitSize := by
    change (csumBits ++ []).length = 16; simp [hcsum]
  change (udpOp.eval s₁ _ hudp_len).val .udpLength = loLen ++ hiLen
  rw [OpBlock.eval_congr udpOp rfl hudp_split hudp_len hudp_len']
  dsimp only [udpOp]; rw [OpBlock.eval_seq_append _ p2 s₁ hsrc' hlen48]
  dsimp only [p2]; rw [OpBlock.eval_seq_append _ p3 _ hdst' hlen32]
  dsimp only [p3]; rw [OpBlock.eval_seq_append _ p4 _ hlh' hlen16]
  dsimp only [p4]; rw [OpBlock.eval_seq_append _ pAssign _ hcsum' rfl]
  have hassign_eval (st : Store ExampleField exampleFieldSize) :
      (pAssign.eval st [] rfl).val .udpLength = swapExpr.eval st :=
    Store.update_val_self st .udpLength (swapExpr.eval st) (swapExpr.length_eval st)
  rw [hassign_eval]
  dsimp only [swapExpr]
  simp only [OpBlock.eval_extract, Expr.eval_concat, Expr.eval_slice, Expr.eval_field]
  let stFinal : Store ExampleField exampleFieldSize :=
    (((s₁.update .udpSrcPort srcBits hsrc).update .udpDstPort dstBits hdst).update
      .udpLength (hiLen ++ loLen) (by simp [hhi, hlo])).update .udpChecksum csumBits hcsum
  change sliceBits 16 7 0 (stFinal.val .udpLength) ++ sliceBits 16 15 8 (stFinal.val .udpLength) =
    loLen ++ hiLen
  have hval : stFinal.val .udpLength = hiLen ++ loLen :=
    (Store.update_val_of_ne (h := ExampleField.udpChecksum) (h' := ExampleField.udpLength)
      _ csumBits hcsum nofun).trans
      (Store.update_val_self _ ExampleField.udpLength (hiLen ++ loLen) _)
  rw [hval]
  exact sliceBits_swap_bytes hhi hlo

/-- Evaluating `exampleParser` on any 128-bit UDP packet swaps the high and low bytes (`hiLen` and
`loLen`) of the 16-bit `udpLength` store field. -/
theorem exampleParser_udp_swaps_length
    (s : Store exampleParser.Header exampleParser.headerSize)
    {ipBits srcBits dstBits hiLen loLen csumBits : List Bool}
    (hip : ipBits.length = 64) (hsrc : srcBits.length = 16) (hdst : dstBits.length = 16)
    (hhi : hiLen.length = 8) (hlo : loLen.length = 8) (hcsum : csumBits.length = 16)
    (htag : sliceBits 64 23 20 ipBits = [false, false, false, true]) :
    (exampleParser.toDetAutomaton.evalFrom (exampleParser.initConfig s)
      (ipBits ++ srcBits ++ dstBits ++ hiLen ++ loLen ++ csumBits)).store.val
        (ExampleField.udpLength : exampleParser.Header) =
      loLen ++ hiLen := by
  let udpBits := srcBits ++ (dstBits ++ ((hiLen ++ loLen) ++ csumBits))
  have hpkt_eq :
      ipBits ++ srcBits ++ dstBits ++ hiLen ++ loLen ++ csumBits = ipBits ++ udpBits := by
    simp [udpBits, List.append_assoc]
  rw [hpkt_eq, DetAutomaton.evalFrom_append, initConfig_eq_mk]
  have hqStart : exampleParser.start ≠ exampleParser.accept ∧
      exampleParser.start ≠ exampleParser.reject :=
    ⟨exampleParser.start_ne_accept, exampleParser.start_ne_reject⟩
  rw [evalFrom_emptyBuf_of_eq exampleParser exampleParser.start s ipBits hqStart hip]
  dsimp only
  let s₁ := (exampleParser.op exampleParser.start hqStart).eval s ipBits hip
  have htzStart : (exampleParser.tz exampleParser.start hqStart).eval s₁ =
      (ExampleState.parseUdp : exampleParser.State) := by
    have hs₁ : s₁.val (ExampleField.ipData : exampleParser.Header) = ipBits :=
      eval_extract_val_self exampleParser ExampleField.ipData s ipBits hip
    change evalSelectCases (sliceBits 64 23 20
      (s₁.val (ExampleField.ipData : exampleParser.Header))) _ _ = ExampleState.parseUdp
    rw [hs₁, htag]; rfl
  rw [config_mk_congr htzStart]
  have hudp_len : udpBits.length = 64 := by simp [udpBits, hsrc, hdst, hhi, hlo, hcsum]
  rw [evalFrom_emptyBuf_of_eq exampleParser ExampleState.parseUdp s₁ udpBits ⟨nofun, nofun⟩
    hudp_len]
  exact eval_exampleUdpOp_udpLength s₁ hsrc hdst hhi hlo hcsum hudp_len

/-- Control states of `refactoredExampleParser`, splitting UDP parsing into two 32-bit stages
(`parseUdpPorts` and `parseUdpMeta`). -/
inductive RefactoredExampleState : Type where
  | start | parseUdpPorts | parseUdpMeta | parseTcp | accept | reject
  deriving DecidableEq

instance RefactoredExampleState.instFintype : Fintype RefactoredExampleState where
  elems := {.start, .parseUdpPorts, .parseUdpMeta, .parseTcp, .accept, .reject}
  complete q := by cases q <;> simp

/-- Structurally refactored variant of `exampleParser` that swaps the `select` branch order in
`start` (`0001 => parseUdpPorts`, `0000 => parseTcp`) and decomposes UDP extraction into two
32-bit states (`parseUdpPorts` and `parseUdpMeta`). -/
def refactoredExampleParser : P4Parser where
  Header := ExampleField
  State := RefactoredExampleState
  headerSize := exampleFieldSize
  headerSize_pos := exampleFieldSize_pos
  start := .start
  accept := .accept
  reject := .reject
  start_ne_accept := by decide
  start_ne_reject := by decide
  accept_ne_reject := by decide
  op q hq :=
    match q with
    | .start => OpBlock.extract .ipData
    | .parseUdpPorts => OpBlock.seq (OpBlock.extract .udpSrcPort) (OpBlock.extract .udpDstPort)
    | .parseUdpMeta =>
        OpBlock.seq (OpBlock.extract .udpLength)
          (OpBlock.seq (OpBlock.extract .udpChecksum)
            (OpBlock.assign .udpLength
              (Expr.concat
                (Expr.slice 7 0 (by decide) (by decide) (Expr.field .udpLength))
                (Expr.slice 15 8 (by decide) (by decide) (Expr.field .udpLength)))))
    | .parseTcp => OpBlock.extract .tcpData
    | .accept => absurd rfl hq.1
    | .reject => absurd rfl hq.2
  op_bitSize_pos q hq := by
    cases q with
    | start | parseUdpPorts | parseUdpMeta | parseTcp => exact Nat.succ_pos _
    | accept => exact absurd rfl hq.1
    | reject => exact absurd rfl hq.2
  tz q hq :=
    match q with
    | .start =>
        TransBlock.select (Expr.slice 23 20 (by decide) (by decide) (Expr.field .ipData))
          [(⟨[false, false, false, true], rfl⟩, .parseUdpPorts),
            (⟨[false, false, false, false], rfl⟩, .parseTcp)] .reject
    | .parseUdpPorts => TransBlock.goto .parseUdpMeta
    | .parseUdpMeta | .parseTcp => TransBlock.goto .accept
    | .accept => absurd rfl hq.1
    | .reject => absurd rfl hq.2

theorem refactoredExampleParser_def :
    refactoredExampleParser.Header = ExampleField ∧
      refactoredExampleParser.State = RefactoredExampleState ∧
      refactoredExampleParser.start = RefactoredExampleState.start ∧
      refactoredExampleParser.accept = RefactoredExampleState.accept ∧
      refactoredExampleParser.reject = RefactoredExampleState.reject := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Packet acceptance characterization for `refactoredExampleParser` from any initial store `s`. -/
@[simp, grind =]
theorem mem_accepts_refactoredExampleParser_iff
    (s : Store refactoredExampleParser.Header refactoredExampleParser.headerSize)
    (pkt : List Bool) :
    pkt ∈ (refactoredExampleParser.toDFA s).accepts ↔
      pkt.length = 128 ∧
        (sliceBits 64 23 20 (pkt.take 64) = [false, false, false, false] ∨
          sliceBits 64 23 20 (pkt.take 64) = [false, false, false, true]) := by
  rw [mem_toDFA_accepts_iff, initConfig_eq_mk]
  have hqStart : refactoredExampleParser.start ≠ refactoredExampleParser.accept ∧
      refactoredExampleParser.start ≠ refactoredExampleParser.reject :=
    ⟨refactoredExampleParser.start_ne_accept, refactoredExampleParser.start_ne_reject⟩
  have hbitStart : (refactoredExampleParser.op refactoredExampleParser.start hqStart).bitSize =
      64 := rfl
  rcases lt_or_ge pkt.length 64 with hlt | hle
  · rw [evalFrom_emptyBuf_of_lt refactoredExampleParser refactoredExampleParser.start s pkt
      hqStart (by omega)]
    exact iff_of_false hqStart.1 (fun ⟨hlen, _⟩ ↦ by omega)
  · have htake64 : (pkt.take 64).length =
        (refactoredExampleParser.op refactoredExampleParser.start hqStart).bitSize := by
      rw [hbitStart]; simp; omega
    rw [evalFrom_emptyBuf_of_le refactoredExampleParser refactoredExampleParser.start s pkt
      hqStart 64 htake64]
    dsimp only
    let s₁ := (refactoredExampleParser.op refactoredExampleParser.start hqStart).eval s
      (pkt.take 64) htake64
    have hs₁ : s₁.val (ExampleField.ipData : refactoredExampleParser.Header) = pkt.take 64 :=
      eval_extract_val_self refactoredExampleParser ExampleField.ipData s (pkt.take 64) htake64
    by_cases h1 : sliceBits 64 23 20 (pkt.take 64) = [false, false, false, true]
    · have htz : (refactoredExampleParser.tz refactoredExampleParser.start hqStart).eval s₁ =
          (RefactoredExampleState.parseUdpPorts : refactoredExampleParser.State) := by
        change evalSelectCases (sliceBits 64 23 20
          (s₁.val (ExampleField.ipData : refactoredExampleParser.Header))) _ _ =
          RefactoredExampleState.parseUdpPorts
        rw [hs₁, h1]; rfl
      have hqPorts : (RefactoredExampleState.parseUdpPorts : refactoredExampleParser.State) ≠
          refactoredExampleParser.accept ∧
        (RefactoredExampleState.parseUdpPorts : refactoredExampleParser.State) ≠
          refactoredExampleParser.reject := ⟨nofun, nofun⟩
      have hbitPorts :
          (refactoredExampleParser.op RefactoredExampleState.parseUdpPorts hqPorts).bitSize = 32 :=
        rfl
      rw [config_mk_congr htz]
      simp only [h1, or_true, and_true]
      rcases lt_or_ge (pkt.drop 64).length 32 with hlt32 | hle32
      · rw [evalFrom_emptyBuf_of_lt refactoredExampleParser RefactoredExampleState.parseUdpPorts
          s₁ (pkt.drop 64) hqPorts (by omega)]
        simp only [List.length_drop] at hlt32; exact iff_of_false nofun (by omega)
      · have htake32 : ((pkt.drop 64).take 32).length =
            (refactoredExampleParser.op RefactoredExampleState.parseUdpPorts hqPorts).bitSize := by
          rw [hbitPorts]; simp [List.length_drop] at hle32 ⊢; omega
        rw [evalFrom_emptyBuf_of_le refactoredExampleParser RefactoredExampleState.parseUdpPorts
          s₁ (pkt.drop 64) hqPorts 32 htake32]
        dsimp only
        let s₂ := (refactoredExampleParser.op RefactoredExampleState.parseUdpPorts hqPorts).eval
          s₁ ((pkt.drop 64).take 32) htake32
        have htzPorts : (refactoredExampleParser.tz RefactoredExampleState.parseUdpPorts
            hqPorts).eval s₂ =
            (RefactoredExampleState.parseUdpMeta : refactoredExampleParser.State) := rfl
        rw [config_mk_congr htzPorts, evalFrom_gotoAccept_eq_accept_iff refactoredExampleParser
          RefactoredExampleState.parseUdpMeta s₂ ((pkt.drop 64).drop 32) ⟨nofun, nofun⟩ 32 rfl
          (fun _ _ ↦ rfl)]
        simp only [List.length_drop] at hle32 ⊢; omega
    · by_cases h0 : sliceBits 64 23 20 (pkt.take 64) = [false, false, false, false]
      · have htz : (refactoredExampleParser.tz refactoredExampleParser.start hqStart).eval s₁ =
            (RefactoredExampleState.parseTcp : refactoredExampleParser.State) := by
          change evalSelectCases (sliceBits 64 23 20
            (s₁.val (ExampleField.ipData : refactoredExampleParser.Header))) _ _ =
            RefactoredExampleState.parseTcp
          rw [hs₁, h0]; rfl
        rw [config_mk_congr htz, evalFrom_gotoAccept_eq_accept_iff refactoredExampleParser
          RefactoredExampleState.parseTcp s₁ (pkt.drop 64) ⟨nofun, nofun⟩ 64 rfl (fun _ _ ↦ rfl)]
        simp only [List.length_drop, h0, true_or, and_true]; omega
      · have htz : (refactoredExampleParser.tz refactoredExampleParser.start hqStart).eval s₁ =
            refactoredExampleParser.reject := by
          change (if [false, false, false, true] =
              sliceBits 64 23 20 (s₁.val (ExampleField.ipData : refactoredExampleParser.Header))
              then RefactoredExampleState.parseUdpPorts
            else if [false, false, false, false] =
              sliceBits 64 23 20 (s₁.val (ExampleField.ipData : refactoredExampleParser.Header))
              then RefactoredExampleState.parseTcp
            else RefactoredExampleState.reject) = RefactoredExampleState.reject
          rw [hs₁, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h1)]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm h0)
        rw [config_mk_congr htz]
        exact iff_of_false
          (evalFrom_reject_state_ne_accept refactoredExampleParser s₁ (pkt.drop 64))
          (fun ⟨_, h⟩ ↦ h.elim h0 h1)

/-- Universal initial-store equivalence between `exampleParser` and `refactoredExampleParser`:
for every pair of initial stores `s₁` and `s₂`, their induced pointed DFAs accept the exact same
packet language. -/
theorem forall_init_accepts_eq_exampleParser_refactored
    (s₁ : Store exampleParser.Header exampleParser.headerSize)
    (s₂ : Store refactoredExampleParser.Header refactoredExampleParser.headerSize) :
    (exampleParser.toDFA s₁).accepts = (refactoredExampleParser.toDFA s₂).accepts := by
  ext pkt; rw [mem_accepts_exampleParser_iff, mem_accepts_refactoredExampleParser_iff]

/-! ### 3. Uninitialized store dependence (`uninitDependentParser`) -/

/-- Minimal three-state parser control space (`start`, `accept`, `reject`) for single-stage
parsers. -/
inductive SimpleParserState : Type where
  | start | accept | reject
  deriving DecidableEq

instance SimpleParserState.instFintype : Fintype SimpleParserState where
  elems := {.start, .accept, .reject}
  complete q := by cases q <;> simp

/-- Header fields of `uninitDependentParser`: an 8-bit `extractedField` populated from the input
packet and an 8-bit `uninitTag` left uninitialized before `select`. -/
inductive UninitField : Type where
  | extractedField | uninitTag
  deriving DecidableEq

instance UninitField.instFintype : Fintype UninitField where
  elems := {.extractedField, .uninitTag}
  complete h := by cases h <;> simp

/-- Field width assignment giving both fields of `UninitField` width 8. -/
def uninitFieldSize : UninitField → ℕ
  | .extractedField | .uninitTag => 8

theorem uninitFieldSize_def (h : UninitField) :
    uninitFieldSize h = match h with | .extractedField | .uninitTag => 8 := rfl

@[simp, grind =]
theorem uninitFieldSize_apply (h : UninitField) : uninitFieldSize h = 8 := by cases h <;> rfl

/-- P4 parser extracting an 8-bit `extractedField` while branching on the uninitialized 8-bit store
field `uninitTag` (`0 => accept`, `_ => reject`). -/
def uninitDependentParser : P4Parser where
  Header := UninitField
  State := SimpleParserState
  headerSize := uninitFieldSize
  headerSize_pos _ := by simp
  start := .start
  accept := .accept
  reject := .reject
  start_ne_accept := by decide
  start_ne_reject := by decide
  accept_ne_reject := by decide
  op _ _ := OpBlock.extract .extractedField
  op_bitSize_pos _ _ := Nat.succ_pos _
  tz _ _ :=
    TransBlock.select (Expr.field .uninitTag)
      [(⟨List.replicate 8 false, by simp⟩, .accept)] .reject

theorem uninitDependentParser_def :
    uninitDependentParser.Header = UninitField ∧
      uninitDependentParser.State = SimpleParserState ∧
      uninitDependentParser.start = SimpleParserState.start ∧
      uninitDependentParser.accept = SimpleParserState.accept ∧
      uninitDependentParser.reject = SimpleParserState.reject := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- From initial store `s`, `uninitDependentParser` accepts `pkt` if and only if `pkt` has length 8
and the initial uninitialized field `s.val .uninitTag` happens to be all zeros. -/
@[simp, grind =]
theorem mem_accepts_uninitDependentParser_iff
    (s : Store uninitDependentParser.Header uninitDependentParser.headerSize) (pkt : List Bool) :
    pkt ∈ (uninitDependentParser.toDFA s).accepts ↔
      pkt.length = 8 ∧
        s.val (UninitField.uninitTag : uninitDependentParser.Header) = List.replicate 8 false := by
  rw [mem_toDFA_accepts_iff, initConfig_eq_mk]
  have hq : uninitDependentParser.start ≠ uninitDependentParser.accept ∧
      uninitDependentParser.start ≠ uninitDependentParser.reject :=
    ⟨uninitDependentParser.start_ne_accept, uninitDependentParser.start_ne_reject⟩
  rw [evalFrom_oneShot_state_eq_accept_iff uninitDependentParser uninitDependentParser.start s
    pkt hq]
  · constructor
    · rintro ⟨hpkt, htz⟩
      have hpres : ((uninitDependentParser.op uninitDependentParser.start hq).eval s pkt hpkt).val
          (UninitField.uninitTag : uninitDependentParser.Header) =
          s.val (UninitField.uninitTag : uninitDependentParser.Header) :=
        eval_extract_val_of_ne uninitDependentParser (h := UninitField.extractedField)
          (h' := UninitField.uninitTag) nofun s pkt hpkt
      change (if List.replicate 8 false =
          ((uninitDependentParser.op uninitDependentParser.start hq).eval s pkt hpkt).val
            (UninitField.uninitTag : uninitDependentParser.Header) then
          SimpleParserState.accept else SimpleParserState.reject) = SimpleParserState.accept at htz
      rw [hpres] at htz
      split_ifs at htz with heq
      exact ⟨hpkt, heq.symm⟩
    · rintro ⟨hpkt, hzero⟩
      refine ⟨hpkt, ?_⟩
      have hpres : ((uninitDependentParser.op uninitDependentParser.start hq).eval s pkt hpkt).val
          (UninitField.uninitTag : uninitDependentParser.Header) =
          s.val (UninitField.uninitTag : uninitDependentParser.Header) :=
        eval_extract_val_of_ne uninitDependentParser (h := UninitField.extractedField)
          (h' := UninitField.uninitTag) nofun s pkt hpkt
      change (if List.replicate 8 false =
          ((uninitDependentParser.op uninitDependentParser.start hq).eval s pkt hpkt).val
            (UninitField.uninitTag : uninitDependentParser.Header) then
          SimpleParserState.accept else SimpleParserState.reject) = SimpleParserState.accept
      rw [hpres, hzero]; simp
  · intro u hu
    let s' := (uninitDependentParser.op uninitDependentParser.start hq).eval s u hu
    change (if List.replicate 8 false =
        s'.val (UninitField.uninitTag : uninitDependentParser.Header) then
        uninitDependentParser.accept else uninitDependentParser.reject) =
          uninitDependentParser.accept ∨
      (if List.replicate 8 false =
        s'.val (UninitField.uninitTag : uninitDependentParser.Header) then
        uninitDependentParser.accept else uninitDependentParser.reject) =
          uninitDependentParser.reject
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Distinct initial values for the uninitialized `uninitTag` field yield distinct accepted packet
languages for `uninitDependentParser`. -/
theorem exists_stores_accepts_ne_uninitDependentParser :
    ∃ s₁ s₂ : Store uninitDependentParser.Header uninitDependentParser.headerSize,
      (uninitDependentParser.toDFA s₁).accepts ≠ (uninitDependentParser.toDFA s₂).accepts := by
  let s₁ : Store uninitDependentParser.Header uninitDependentParser.headerSize := Store.default _ _
  let s₂ : Store uninitDependentParser.Header uninitDependentParser.headerSize :=
    s₁.update (UninitField.uninitTag : uninitDependentParser.Header) (List.replicate 8 true) rfl
  refine ⟨s₁, s₂, fun heq ↦ ?_⟩
  have hmem : List.replicate 8 false ∈ (uninitDependentParser.toDFA s₁).accepts := by
    rw [mem_accepts_uninitDependentParser_iff]; exact ⟨by simp, Store.default_val _ _ _⟩
  rw [heq, mem_accepts_uninitDependentParser_iff] at hmem
  have hval : s₂.val (UninitField.uninitTag : uninitDependentParser.Header) =
      List.replicate 8 true := Store.update_val_self _ _ _ _
  exact absurd (congrArg List.head? (hval.symm.trans hmem.2)) (by decide)

/-! ### 4. External filtering parser pair (`strictFilterParser` & `lenientFilterParser`) -/

/-- Header fields shared by `strictFilterParser` and `lenientFilterParser`: an 8-bit protocol `tag`
followed by an 8-bit `payload`. -/
inductive FilterField : Type where
  | tag | payload
  deriving DecidableEq

instance FilterField.instFintype : Fintype FilterField where
  elems := {.tag, .payload}
  complete h := by cases h <;> simp

/-- Both `tag` and `payload` in `FilterField` have width 8 bits. -/
def filterFieldSize : FilterField → ℕ
  | .tag | .payload => 8

theorem filterFieldSize_def (h : FilterField) :
    filterFieldSize h = match h with | .tag | .payload => 8 := rfl

@[simp, grind =]
theorem filterFieldSize_apply (h : FilterField) : filterFieldSize h = 8 := by cases h <;> rfl

/-- Control states of `strictFilterParser`, validating `tag == 0` in `start` before extracting
`payload` in `parsePayload`. -/
inductive StrictFilterState : Type where
  | start | parsePayload | accept | reject
  deriving DecidableEq

instance StrictFilterState.instFintype : Fintype StrictFilterState where
  elems := {.start, .parsePayload, .accept, .reject}
  complete q := by cases q <;> simp

/-- Strict 16-bit protocol-tag parser: extracts an 8-bit `tag` in `start`, rejects immediately if
`tag ≠ 0`, and otherwise extracts the 8-bit `payload` in `parsePayload` and accepts. -/
def strictFilterParser : P4Parser where
  Header := FilterField
  State := StrictFilterState
  headerSize := filterFieldSize
  headerSize_pos _ := by simp
  start := .start
  accept := .accept
  reject := .reject
  start_ne_accept := by decide
  start_ne_reject := by decide
  accept_ne_reject := by decide
  op q hq :=
    match q with
    | .start => OpBlock.extract .tag
    | .parsePayload => OpBlock.extract .payload
    | .accept => absurd rfl hq.1
    | .reject => absurd rfl hq.2
  op_bitSize_pos q hq := by
    cases q with
    | start | parsePayload => exact Nat.succ_pos _
    | accept => exact absurd rfl hq.1
    | reject => exact absurd rfl hq.2
  tz q hq :=
    match q with
    | .start =>
        TransBlock.select (Expr.field .tag)
          [(⟨List.replicate 8 false, by simp⟩, .parsePayload)] .reject
    | .parsePayload => TransBlock.goto .accept
    | .accept => absurd rfl hq.1
    | .reject => absurd rfl hq.2

theorem strictFilterParser_def :
    strictFilterParser.Header = FilterField ∧ strictFilterParser.State = StrictFilterState ∧
      strictFilterParser.start = StrictFilterState.start ∧
      strictFilterParser.accept = StrictFilterState.accept ∧
      strictFilterParser.reject = StrictFilterState.reject := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Lenient 16-bit parser: extracts the 8-bit `tag` and 8-bit `payload` sequentially in `start` and
transitions unconditionally to `accept`, deferring protocol-tag validation to a later pipeline
stage. -/
def lenientFilterParser : P4Parser where
  Header := FilterField
  State := SimpleParserState
  headerSize := filterFieldSize
  headerSize_pos _ := by simp
  start := .start
  accept := .accept
  reject := .reject
  start_ne_accept := by decide
  start_ne_reject := by decide
  accept_ne_reject := by decide
  op _ _ := OpBlock.seq (OpBlock.extract .tag) (OpBlock.extract .payload)
  op_bitSize_pos _ _ := Nat.succ_pos _
  tz _ _ := TransBlock.goto .accept

theorem lenientFilterParser_def :
    lenientFilterParser.Header = FilterField ∧ lenientFilterParser.State = SimpleParserState ∧
      lenientFilterParser.start = SimpleParserState.start ∧
      lenientFilterParser.accept = SimpleParserState.accept ∧
      lenientFilterParser.reject = SimpleParserState.reject := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Downstream validity filter discarding leniently parsed stores whose 8-bit `tag` is nonzero. -/
def lenientValidFilter (s : Store FilterField filterFieldSize) : Prop :=
  s.val .tag = List.replicate 8 false

theorem lenientValidFilter_def (s : Store FilterField filterFieldSize) :
    lenientValidFilter s = (s.val .tag = List.replicate 8 false) := rfl

@[simp, grind =]
theorem lenientValidFilter_iff (s : Store FilterField filterFieldSize) :
    lenientValidFilter s ↔ s.val .tag = List.replicate 8 false := Iff.rfl

/-- From any initial store `s`, `strictFilterParser` accepts `pkt` if and only if `pkt` has length
16 and its leading 8-bit tag equals `0`. -/
@[simp, grind =]
theorem mem_accepts_strictFilterParser_iff
    (s : Store strictFilterParser.Header strictFilterParser.headerSize) (pkt : List Bool) :
    pkt ∈ (strictFilterParser.toDFA s).accepts ↔
      pkt.length = 16 ∧ pkt.take 8 = List.replicate 8 false := by
  rw [mem_toDFA_accepts_iff, initConfig_eq_mk]
  have hqStart : strictFilterParser.start ≠ strictFilterParser.accept ∧
      strictFilterParser.start ≠ strictFilterParser.reject :=
    ⟨strictFilterParser.start_ne_accept, strictFilterParser.start_ne_reject⟩
  have hbitStart : (strictFilterParser.op strictFilterParser.start hqStart).bitSize = 8 := rfl
  rcases lt_or_ge pkt.length 8 with hlt | hle
  · rw [evalFrom_emptyBuf_of_lt strictFilterParser strictFilterParser.start s pkt hqStart
      (by omega)]
    exact iff_of_false hqStart.1 (fun ⟨hlen, _⟩ ↦ by omega)
  · have htake8 :
        (pkt.take 8).length = (strictFilterParser.op strictFilterParser.start hqStart).bitSize :=
      by rw [hbitStart]; simp; omega
    rw [evalFrom_emptyBuf_of_le strictFilterParser strictFilterParser.start s pkt hqStart 8 htake8]
    dsimp only
    let s₁ := (strictFilterParser.op strictFilterParser.start hqStart).eval s (pkt.take 8) htake8
    have hs₁ : s₁.val (FilterField.tag : strictFilterParser.Header) = pkt.take 8 :=
      eval_extract_val_self strictFilterParser FilterField.tag s (pkt.take 8) htake8
    by_cases htag : pkt.take 8 = List.replicate 8 false
    · have htz : (strictFilterParser.tz strictFilterParser.start hqStart).eval s₁ =
          (StrictFilterState.parsePayload : strictFilterParser.State) := by
        change (if List.replicate 8 false = s₁.val (FilterField.tag : strictFilterParser.Header)
          then StrictFilterState.parsePayload else StrictFilterState.reject) =
          StrictFilterState.parsePayload
        rw [hs₁, htag]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
      rw [config_mk_congr htz, evalFrom_gotoAccept_eq_accept_iff strictFilterParser
        StrictFilterState.parsePayload s₁ (pkt.drop 8) ⟨nofun, nofun⟩ 8 rfl (fun _ _ ↦ rfl)]
      simp only [List.length_drop, htag, and_true]; omega
    · have htz : (strictFilterParser.tz strictFilterParser.start hqStart).eval s₁ =
          strictFilterParser.reject := by
        change (if List.replicate 8 false = s₁.val (FilterField.tag : strictFilterParser.Header)
          then StrictFilterState.parsePayload else StrictFilterState.reject) =
          StrictFilterState.reject
        rw [hs₁]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm htag)
      rw [config_mk_congr htz]
      exact iff_of_false (evalFrom_reject_state_ne_accept strictFilterParser s₁ (pkt.drop 8))
        (fun ⟨_, hzero⟩ ↦ htag hzero)

/-- Without external filtering, `lenientFilterParser` accepts every 16-bit packet from any initial
store `s`. -/
@[simp, grind =]
theorem mem_accepts_lenientFilterParser_iff
    (s : Store lenientFilterParser.Header lenientFilterParser.headerSize) (pkt : List Bool) :
    pkt ∈ (lenientFilterParser.toDFA s).accepts ↔ pkt.length = 16 := by
  rw [mem_toDFA_accepts_iff, initConfig_eq_mk]
  exact evalFrom_gotoAccept_eq_accept_iff lenientFilterParser lenientFilterParser.start s pkt
    ⟨lenientFilterParser.start_ne_accept, lenientFilterParser.start_ne_reject⟩ 16 rfl
    (fun _ _ ↦ rfl)

/-- Without external filtering, `strictFilterParser` accepts a strict subset of the packets
accepted by `lenientFilterParser`. -/
theorem acceptedByAnyStore_strictFilter_lt_lenientFilter :
    strictFilterParser.acceptedByAnyStore < lenientFilterParser.acceptedByAnyStore := by
  rw [lt_iff_le_not_ge]
  constructor
  · intro pkt hpkt
    obtain ⟨s, hs⟩ := (strictFilterParser.mem_acceptedByAnyStore_iff pkt).mp hpkt
    rw [mem_accepts_strictFilterParser_iff] at hs
    refine (lenientFilterParser.mem_acceptedByAnyStore_iff pkt).mpr ⟨Store.default _ _, ?_⟩
    rw [mem_accepts_lenientFilterParser_iff]; exact hs.1
  · intro hge
    let badPkt : List Bool := List.replicate 16 true
    have hmem_lenient : badPkt ∈ lenientFilterParser.acceptedByAnyStore := by
      refine (lenientFilterParser.mem_acceptedByAnyStore_iff badPkt).mpr ⟨Store.default _ _, ?_⟩
      rw [mem_accepts_lenientFilterParser_iff]; simp [badPkt]
    obtain ⟨s, hs⟩ := (strictFilterParser.mem_acceptedByAnyStore_iff badPkt).mp (hge hmem_lenient)
    rw [mem_accepts_strictFilterParser_iff] at hs
    have htake : badPkt.take 8 = List.replicate 8 true := by simp [badPkt]
    exact absurd (congrArg List.head? (htake.symm.trans hs.2)) (by decide)

private theorem lenientFilterOp_eval_tag (s : Store FilterField filterFieldSize)
    {pkt : List Bool} (hpkt : pkt.length = 16) :
    ((OpBlock.seq (OpBlock.extract FilterField.tag)
      (OpBlock.extract FilterField.payload)).eval s pkt hpkt).val .tag = pkt.take 8 := by
  let pSeq : OpBlock FilterField filterFieldSize :=
    OpBlock.seq (OpBlock.extract .tag) (OpBlock.extract .payload)
  have hsplit : pkt = pkt.take 8 ++ pkt.drop 8 := (List.take_append_drop 8 pkt).symm
  have htake8 : (pkt.take 8).length = (OpBlock.extract (size := filterFieldSize) .tag).bitSize :=
    by change (pkt.take 8).length = 8; simp [hpkt]
  have hdrop8 :
      (pkt.drop 8).length = (OpBlock.extract (size := filterFieldSize) .payload).bitSize := by
    change (pkt.drop 8).length = 8; simp [hpkt]
  have hlen' : (pkt.take 8 ++ pkt.drop 8).length = pSeq.bitSize := by rw [← hsplit]; exact hpkt
  change (pSeq.eval s pkt hpkt).val .tag = pkt.take 8
  rw [OpBlock.eval_congr pSeq rfl hsplit hpkt hlen']
  dsimp only [pSeq]
  rw [OpBlock.eval_seq_append _ _ s htake8 hdrop8]
  simp only [OpBlock.eval_extract]
  change ((s.update .tag (pkt.take 8) (by simp [hpkt])).update .payload (pkt.drop 8)
    (by simp [hpkt])).val .tag = pkt.take 8
  rw [Store.update_val_of_ne _ _ _ (by decide), Store.update_val_self]

/-- Under the downstream validity predicate `lenientValidFilter`, `lenientFilterParser` accepts
`pkt` from initial store `s` if and only if `pkt` has length 16 and leading 8-bit tag `0`. -/
theorem mem_filtered_acceptsFrom_lenientFilterParser_iff
    (s : Store lenientFilterParser.Header lenientFilterParser.headerSize) (pkt : List Bool) :
    pkt ∈ (lenientFilterParser.toDetAutomatonWith
        (lenientFilterParser.filteredAcceptConfigs lenientValidFilter)).acceptsFrom
          (lenientFilterParser.initConfig s) ↔
      pkt.length = 16 ∧ pkt.take 8 = List.replicate 8 false := by
  rw [DetAutomaton.mem_acceptsFrom_iff, P4Parser.toDetAutomatonWith_accept,
    P4Parser.toDetAutomatonWith_evalFrom]
  have hq : lenientFilterParser.start ≠ lenientFilterParser.accept ∧
      lenientFilterParser.start ≠ lenientFilterParser.reject :=
    ⟨lenientFilterParser.start_ne_accept, lenientFilterParser.start_ne_reject⟩
  exact (lenientFilterParser.mem_filteredAcceptConfigs_iff lenientValidFilter _).trans <| by
    constructor
    · rintro ⟨hstate, hflt⟩
      have hpkt16 : pkt.length = 16 := by
        rw [← mem_accepts_lenientFilterParser_iff s, mem_toDFA_accepts_iff]; exact hstate
      rw [initConfig_eq_mk, evalFrom_emptyBuf_of_eq lenientFilterParser lenientFilterParser.start
        s pkt hq hpkt16] at hflt
      have htag : ((lenientFilterParser.op lenientFilterParser.start hq).eval s pkt hpkt16).val
          FilterField.tag = pkt.take 8 := lenientFilterOp_eval_tag s hpkt16
      exact ⟨hpkt16, htag.symm.trans ((lenientValidFilter_iff _).mp hflt)⟩
    · rintro ⟨hpkt16, hzero⟩
      rw [initConfig_eq_mk, evalFrom_emptyBuf_of_eq lenientFilterParser lenientFilterParser.start
        s pkt hq hpkt16]
      have htag : ((lenientFilterParser.op lenientFilterParser.start hq).eval s pkt hpkt16).val
          FilterField.tag = pkt.take 8 := lenientFilterOp_eval_tag s hpkt16
      exact ⟨rfl, (lenientValidFilter_iff _).mpr (htag.trans hzero)⟩

/-- Exact equivalence modulo downstream filtering: across every pair of initial stores `s₁` and
`s₂`, `strictFilterParser` accepts the exact same packet language as `lenientFilterParser` filtered
by `lenientValidFilter`. -/
theorem acceptsFrom_strictFilter_eq_filtered_lenientFilter
    (s₁ : Store strictFilterParser.Header strictFilterParser.headerSize)
    (s₂ : Store lenientFilterParser.Header lenientFilterParser.headerSize) :
    strictFilterParser.toDetAutomaton.acceptsFrom (strictFilterParser.initConfig s₁) =
      (lenientFilterParser.toDetAutomatonWith
        (lenientFilterParser.filteredAcceptConfigs lenientValidFilter)).acceptsFrom
          (lenientFilterParser.initConfig s₂) := by
  ext pkt
  have hleft : pkt ∈ strictFilterParser.toDetAutomaton.acceptsFrom
      (strictFilterParser.initConfig s₁) ↔ pkt ∈ (strictFilterParser.toDFA s₁).accepts := Iff.rfl
  rw [hleft, mem_accepts_strictFilterParser_iff, mem_filtered_acceptsFrom_lenientFilterParser_iff]

/-! ### 5. Whippersnapper synthetic parser families -/

/-- Number of non-terminal parser states $\sum_{i=0}^d f^i$ in a complete `parse-complex` tree of
depth `d` and fan-out `f`. -/
def parseComplexStateCount (f d : ℕ) : ℕ := ∑ i ∈ Finset.range (d + 1), f ^ i

theorem parseComplexStateCount_def (f d : ℕ) :
    parseComplexStateCount f d = ∑ i ∈ Finset.range (d + 1), f ^ i := rfl

@[simp, grind =]
theorem parseComplexStateCount_zero (f : ℕ) : parseComplexStateCount f 0 = 1 := by
  simp [parseComplexStateCount_def]

@[simp, grind =]
theorem parseComplexStateCount_succ (f d : ℕ) :
    parseComplexStateCount f (d + 1) = parseComplexStateCount f d + f ^ (d + 1) := by
  rw [parseComplexStateCount_def, parseComplexStateCount_def, Finset.sum_range_succ]

@[simp, grind =]
theorem parseComplexStateCount_one_left (d : ℕ) : parseComplexStateCount 1 d = d + 1 := by
  simp [parseComplexStateCount_def]

/-- Positive fan-out `0 < f` ensures $1 \le f^{d + 1}$ for every depth `d`. -/
theorem one_le_pow_succ_of_pos {f : ℕ} (hf : 0 < f) (d : ℕ) : 1 ≤ f ^ (d + 1) :=
  Nat.one_le_pow (d + 1) f hf

/-- Telescoping identity $(f - 1) \sum_{i=0}^d f^i = f^{d + 1} - 1$ for every $f \ge 1$ and depth
$d$. -/
theorem mul_parseComplexStateCount {f : ℕ} (hf : 1 ≤ f) (d : ℕ) :
    (f - 1) * parseComplexStateCount f d = f ^ (d + 1) - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [parseComplexStateCount_succ, Nat.mul_add, ih, Nat.sub_mul, one_mul]
    have hpow_pos : 1 ≤ f ^ (d + 1) := one_le_pow_succ_of_pos (by omega) d
    have hpow_succ : f ^ (d + 2) = f * f ^ (d + 1) := by ring
    have hpow_le : f ^ (d + 1) ≤ f * f ^ (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [hpow_succ]; omega

/-- Closed-form geometric formula $\sum_{i=0}^d f^i = \frac{f^{d + 1} - 1}{f - 1}$ for the number
of states in `parse-complex` whenever fan-out satisfies `1 < f`. -/
theorem parseComplexStateCount_eq_div {f : ℕ} (hf : 1 < f) (d : ℕ) :
    parseComplexStateCount f d = (f ^ (d + 1) - 1) / (f - 1) := by
  rw [← mul_parseComplexStateCount (Nat.le_of_lt hf) d]
  exact (Nat.mul_div_right (parseComplexStateCount f d) (by omega)).symm

/-- Sequential operation block extracting the first `k` fields `0, 1, ..., k - 1` of `Fin n`, each
of fixed bit width `w`. -/
def extractFieldsPrefix (n w : ℕ) : (k : ℕ) → 0 < k → k ≤ n → OpBlock (Fin n) (fun _ ↦ w)
  | 1, _, hk => OpBlock.extract ⟨0, hk⟩
  | k + 2, _, hk =>
      OpBlock.seq
        (extractFieldsPrefix n w (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hk))
        (OpBlock.extract ⟨k + 1, hk⟩)

theorem extractFieldsPrefix_def (n w : ℕ) (hk : 1 ≤ n) :
    extractFieldsPrefix n w 1 Nat.one_pos hk = OpBlock.extract ⟨0, hk⟩ := rfl

@[simp, grind =]
theorem extractFieldsPrefix_one (n w : ℕ) (hk₀ : 0 < 1) (hk : 1 ≤ n) :
    extractFieldsPrefix n w 1 hk₀ hk = OpBlock.extract ⟨0, hk⟩ := rfl

@[simp, grind =]
theorem extractFieldsPrefix_succ_succ (n w k : ℕ) (hk₀ : 0 < k + 2) (hk : k + 2 ≤ n) :
    extractFieldsPrefix n w (k + 2) hk₀ hk =
      OpBlock.seq
        (extractFieldsPrefix n w (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hk))
        (OpBlock.extract ⟨k + 1, hk⟩) := rfl

/-- Extracting `k` fields of width `w` via `extractFieldsPrefix` consumes `k * w` bits. -/
@[simp, grind =]
theorem bitSize_extractFieldsPrefix (n w : ℕ) :
    ∀ (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n),
      (extractFieldsPrefix n w k hk₀ hk).bitSize = k * w
  | 1, _, _ => by simp
  | k + 2, _, hk => by
      simp only [extractFieldsPrefix_succ_succ, OpBlock.bitSize_seq,
        bitSize_extractFieldsPrefix n w (k + 1) (Nat.succ_pos k) (Nat.le_of_succ_le hk),
        OpBlock.bitSize_extract]; ring

/-- Whippersnapper `parse-field` parser with `n` fields (`Fin n`), each of width `w` bits,
extracted sequentially inside a single `start` state before transitioning to `accept`. -/
def parseFieldParser (n w : ℕ) (hn : 0 < n) (hw : 0 < w) : P4Parser where
  Header := Fin n
  State := SimpleParserState
  headerSize _ := w
  headerSize_pos _ := hw
  start := .start
  accept := .accept
  reject := .reject
  start_ne_accept := by decide
  start_ne_reject := by decide
  accept_ne_reject := by decide
  op _ _ := extractFieldsPrefix n w n hn le_rfl
  op_bitSize_pos _ _ := by rw [bitSize_extractFieldsPrefix]; exact Nat.mul_pos hn hw
  tz _ _ := TransBlock.goto .accept

theorem parseFieldParser_def (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    (parseFieldParser n w hn hw).Header = Fin n ∧
      (parseFieldParser n w hn hw).State = SimpleParserState ∧
      (parseFieldParser n w hn hw).start = SimpleParserState.start ∧
      (parseFieldParser n w hn hw).accept = SimpleParserState.accept ∧
      (parseFieldParser n w hn hw).reject = SimpleParserState.reject := ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =]
theorem parseFieldParser_op_bitSize (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (q : (parseFieldParser n w hn hw).State)
    (hq : q ≠ (parseFieldParser n w hn hw).accept ∧ q ≠ (parseFieldParser n w hn hw).reject) :
    ((parseFieldParser n w hn hw).op q hq).bitSize = n * w :=
  bitSize_extractFieldsPrefix n w n hn le_rfl

/-- Successor state after stage `i : Fin n` in an `n`-stage linear parser chain (`Fin n ⊕ Bool`,
where `Sum.inr true` is `accept` and `Sum.inr false` is `reject`). -/
def chainNextState {n : ℕ} (i : Fin n) : Fin n ⊕ Bool :=
  if h : i.1 + 1 < n then Sum.inl ⟨i.1 + 1, h⟩ else Sum.inr true

theorem chainNextState_def {n : ℕ} (i : Fin n) :
    chainNextState i = if h : i.1 + 1 < n then Sum.inl ⟨i.1 + 1, h⟩ else Sum.inr true := rfl

@[simp, grind =]
theorem chainNextState_of_lt {n : ℕ} (i : Fin n) (h : i.1 + 1 < n) :
    chainNextState i = Sum.inl ⟨i.1 + 1, h⟩ := by rw [chainNextState_def]; split_ifs; rfl

@[simp, grind =]
theorem chainNextState_of_not_lt {n : ℕ} (i : Fin n) (h : ¬ i.1 + 1 < n) :
    chainNextState i = Sum.inr true := by rw [chainNextState_def]; split_ifs; rfl

/-- Whippersnapper `parse-header` parser with `n` single-field headers (`Fin n`), each of width `w`
bits, parsed across `n` sequential states `Sum.inl i` transitioning unconditionally via `goto` to
`i + 1` (or `accept = Sum.inr true` at `i = n - 1`). -/
def parseHeaderParser (n w : ℕ) (hn : 0 < n) (hw : 0 < w) : P4Parser where
  Header := Fin n
  State := Fin n ⊕ Bool
  headerSize _ := w
  headerSize_pos _ := hw
  start := Sum.inl ⟨0, hn⟩
  accept := Sum.inr true
  reject := Sum.inr false
  start_ne_accept := nofun
  start_ne_reject := nofun
  accept_ne_reject := nofun
  op q hq :=
    match q with
    | .inl i => OpBlock.extract i
    | .inr true => absurd rfl hq.1
    | .inr false => absurd rfl hq.2
  op_bitSize_pos q hq := by
    cases q with
    | inl _ => exact hw
    | inr b => cases b with | false => exact absurd rfl hq.2 | true => exact absurd rfl hq.1
  tz q hq :=
    match q with
    | .inl i => TransBlock.goto (chainNextState i)
    | .inr true => absurd rfl hq.1
    | .inr false => absurd rfl hq.2

theorem parseHeaderParser_def (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    (parseHeaderParser n w hn hw).Header = Fin n ∧
      (parseHeaderParser n w hn hw).State = (Fin n ⊕ Bool) ∧
      (parseHeaderParser n w hn hw).start = Sum.inl ⟨0, hn⟩ ∧
      (parseHeaderParser n w hn hw).accept = Sum.inr true ∧
      (parseHeaderParser n w hn hw).reject = Sum.inr false := ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =]
theorem parseHeaderParser_op_bitSize (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (q : (parseHeaderParser n w hn hw).State)
    (hq : q ≠ (parseHeaderParser n w hn hw).accept ∧ q ≠ (parseHeaderParser n w hn hw).reject) :
    ((parseHeaderParser n w hn hw).op q hq).bitSize = w := by
  cases q with
  | inl _ => rfl
  | inr b => cases b with | false => exact absurd rfl hq.2 | true => exact absurd rfl hq.1

/-- Whippersnapper `parse-complex` parser of depth `n` and fan-out `1`: each state `Sum.inl i`
(`i : Fin n`) extracts header `i` of width `w` and executes a `select` on header `i` with explicit
branch and catch-all default both advancing to the unique child `i + 1` (or `accept` at
`i = n - 1`). -/
def parseComplexFanoutOneParser (n w : ℕ) (hn : 0 < n) (hw : 0 < w) : P4Parser where
  Header := Fin n
  State := Fin n ⊕ Bool
  headerSize _ := w
  headerSize_pos _ := hw
  start := Sum.inl ⟨0, hn⟩
  accept := Sum.inr true
  reject := Sum.inr false
  start_ne_accept := nofun
  start_ne_reject := nofun
  accept_ne_reject := nofun
  op q hq :=
    match q with
    | .inl i => OpBlock.extract i
    | .inr true => absurd rfl hq.1
    | .inr false => absurd rfl hq.2
  op_bitSize_pos q hq := by
    cases q with
    | inl _ => exact hw
    | inr b => cases b with | false => exact absurd rfl hq.2 | true => exact absurd rfl hq.1
  tz q hq :=
    match q with
    | .inl i =>
        TransBlock.select (Expr.field i)
          [(⟨List.replicate w false, by simp⟩, chainNextState i)] (chainNextState i)
    | .inr true => absurd rfl hq.1
    | .inr false => absurd rfl hq.2

theorem parseComplexFanoutOneParser_def (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    (parseComplexFanoutOneParser n w hn hw).Header = Fin n ∧
      (parseComplexFanoutOneParser n w hn hw).State = (Fin n ⊕ Bool) ∧
      (parseComplexFanoutOneParser n w hn hw).start = Sum.inl ⟨0, hn⟩ ∧
      (parseComplexFanoutOneParser n w hn hw).accept = Sum.inr true ∧
      (parseComplexFanoutOneParser n w hn hw).reject = Sum.inr false := ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =]
theorem parseComplexFanoutOneParser_op_bitSize (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (q : (parseComplexFanoutOneParser n w hn hw).State)
    (hq : q ≠ (parseComplexFanoutOneParser n w hn hw).accept ∧
      q ≠ (parseComplexFanoutOneParser n w hn hw).reject) :
    ((parseComplexFanoutOneParser n w hn hw).op q hq).bitSize = w := by
  cases q with
  | inl _ => rfl
  | inr b => cases b with | false => exact absurd rfl hq.2 | true => exact absurd rfl hq.1

/-- For every `n > 0`, `w > 0`, and initial store `s`, `parseFieldParser n w hn hw` accepts the
exact language of bit-vectors of length `n * w`. -/
@[simp, grind =]
theorem accepts_parseFieldParser (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (s : Store (parseFieldParser n w hn hw).Header (parseFieldParser n w hn hw).headerSize) :
    ((parseFieldParser n w hn hw).toDFA s).accepts = { pkt : List Bool | pkt.length = n * w } := by
  ext pkt
  change pkt ∈ ((parseFieldParser n w hn hw).toDFA s).accepts ↔ pkt.length = n * w
  rw [mem_toDFA_accepts_iff, initConfig_eq_mk]
  exact evalFrom_gotoAccept_eq_accept_iff (parseFieldParser n w hn hw)
    (parseFieldParser n w hn hw).start s pkt
    ⟨(parseFieldParser n w hn hw).start_ne_accept, (parseFieldParser n w hn hw).start_ne_reject⟩
    (n * w) (parseFieldParser_op_bitSize n w hn hw _ _) (fun _ _ ↦ rfl)

private theorem evalFrom_indexedChain_eq_accept_iff {n w : ℕ} (P : P4Parser) (st : Fin n → P.State)
    (hst_ne : ∀ i : Fin n, st i ≠ P.accept ∧ st i ≠ P.reject)
    (hbit : ∀ i : Fin n, (P.op (st i) (hst_ne i)).bitSize = w)
    (htz_lt : ∀ (i : Fin n) (h : i.1 + 1 < n) (s' : Store P.Header P.headerSize),
      (P.tz (st i) (hst_ne i)).eval s' = st ⟨i.1 + 1, h⟩)
    (htz_ge : ∀ (i : Fin n), ¬ (i.1 + 1 < n) → ∀ (s' : Store P.Header P.headerSize),
      (P.tz (st i) (hst_ne i)).eval s' = P.accept) :
    ∀ (rem : ℕ) (i : Fin n),
      n - i.1 = rem →
        ∀ (s : Store P.Header P.headerSize) (pkt : List Bool),
          (P.toDetAutomaton.evalFrom ⟨st i, s, [], P.bufCap_pos (st i)⟩ pkt).state = P.accept ↔
            pkt.length = rem * w
  | 0, i, hrem, _, _ => absurd hrem (by have := i.2; omega)
  | k + 1, i, hrem, s, pkt => by
      have hbiti : (P.op (st i) (hst_ne i)).bitSize = w := hbit i
      rcases lt_or_ge pkt.length w with hlt | hle
      · rw [evalFrom_emptyBuf_of_lt P (st i) s pkt (hst_ne i) (by omega)]
        have hw_le : w ≤ (k + 1) * w := by
          calc w = 1 * w := (one_mul w).symm
            _ ≤ (k + 1) * w := Nat.mul_le_mul_right w (Nat.succ_le_succ (Nat.zero_le k))
        exact iff_of_false (hst_ne i).1 (by omega)
      · have htakew : (pkt.take w).length = (P.op (st i) (hst_ne i)).bitSize := by
          rw [hbiti]; simp; omega
        rw [evalFrom_emptyBuf_of_le P (st i) s pkt (hst_ne i) w htakew]
        dsimp only
        by_cases hnext : i.1 + 1 < n
        · have hrem' : n - (⟨i.1 + 1, hnext⟩ : Fin n).1 = k := by
            change n - (i.1 + 1) = k; omega
          rw [config_mk_congr (htz_lt i hnext _),
            evalFrom_indexedChain_eq_accept_iff P st hst_ne hbit htz_lt htz_ge k ⟨i.1 + 1, hnext⟩
              hrem' _ (pkt.drop w), List.length_drop]
          have hmul : (k + 1) * w = k * w + w := by ring
          omega
        · have hk0 : k = 0 := by have := i.2; omega
          subst hk0
          rw [config_mk_congr (htz_ge i hnext _), evalFrom_accept_state_iff, Nat.zero_add, one_mul]
          constructor
          · intro hdrop
            have hlen_drop : (pkt.drop w).length = 0 := by simpa using congrArg List.length hdrop
            rw [List.length_drop] at hlen_drop; omega
          · exact fun hpkt ↦ List.drop_eq_nil_of_le hpkt.le

/-- For every `n > 0`, `w > 0`, and initial store `s`, `parseHeaderParser n w hn hw` accepts the
exact language of bit-vectors of length `n * w`. -/
@[simp, grind =]
theorem accepts_parseHeaderParser (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (s : Store (parseHeaderParser n w hn hw).Header (parseHeaderParser n w hn hw).headerSize) :
    ((parseHeaderParser n w hn hw).toDFA s).accepts =
      { pkt : List Bool | pkt.length = n * w } := by
  ext pkt
  change pkt ∈ ((parseHeaderParser n w hn hw).toDFA s).accepts ↔ pkt.length = n * w
  rw [mem_toDFA_accepts_iff, initConfig_eq_mk]
  exact evalFrom_indexedChain_eq_accept_iff (parseHeaderParser n w hn hw) Sum.inl
    (hst_ne := fun _ ↦ ⟨nofun, nofun⟩) (fun _ ↦ rfl)
    (fun i h _ ↦ chainNextState_of_lt i h) (fun i h _ ↦ chainNextState_of_not_lt i h)
    n ⟨0, hn⟩ (Nat.sub_zero n) s pkt

/-- For every `n > 0`, `w > 0`, and initial store `s`, `parseComplexFanoutOneParser n w hn hw`
accepts the exact language of bit-vectors of length `n * w`. -/
@[simp, grind =]
theorem accepts_parseComplexFanoutOneParser (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (s : Store (parseComplexFanoutOneParser n w hn hw).Header
      (parseComplexFanoutOneParser n w hn hw).headerSize) :
    ((parseComplexFanoutOneParser n w hn hw).toDFA s).accepts =
      { pkt : List Bool | pkt.length = n * w } := by
  ext pkt
  change pkt ∈ ((parseComplexFanoutOneParser n w hn hw).toDFA s).accepts ↔ pkt.length = n * w
  rw [mem_toDFA_accepts_iff, initConfig_eq_mk]
  refine evalFrom_indexedChain_eq_accept_iff (parseComplexFanoutOneParser n w hn hw) Sum.inl
    (hst_ne := fun _ ↦ ⟨nofun, nofun⟩) (fun _ ↦ rfl)
    (fun i h s' ↦ ?_) (fun i h s' ↦ ?_) n ⟨0, hn⟩ (Nat.sub_zero n) s pkt
  · change (if List.replicate w false = s'.val i then chainNextState i else chainNextState i) =
      Sum.inl ⟨i.1 + 1, h⟩
    rw [ite_self, chainNextState_of_lt i h]
  · change (if List.replicate w false = s'.val i then chainNextState i else chainNextState i) =
      Sum.inr true
    rw [ite_self, chainNextState_of_not_lt i h]

/-- Universal initial-store equivalence between an `n`-header `parse-header` parser and a
single-header `n`-field `parse-field` parser of matching field width `w`. -/
theorem forall_init_accepts_eq_parseHeader_parseField (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    ∀ (s₁ : Store (parseHeaderParser n w hn hw).Header (parseHeaderParser n w hn hw).headerSize)
      (s₂ : Store (parseFieldParser n w hn hw).Header (parseFieldParser n w hn hw).headerSize),
      ((parseHeaderParser n w hn hw).toDFA s₁).accepts =
        ((parseFieldParser n w hn hw).toDFA s₂).accepts := by
  intro s₁ s₂; rw [accepts_parseHeaderParser, accepts_parseFieldParser]

/-- Universal initial-store equivalence between a depth-`n`, fan-out-`1` `parse-complex` parser
and an `n`-header `parse-header` parser of matching field width `w`. -/
theorem forall_init_accepts_eq_parseComplexFanoutOne_parseHeader (n w : ℕ) (hn : 0 < n)
    (hw : 0 < w) :
    ∀ (s₁ : Store (parseComplexFanoutOneParser n w hn hw).Header
        (parseComplexFanoutOneParser n w hn hw).headerSize)
      (s₂ : Store (parseHeaderParser n w hn hw).Header (parseHeaderParser n w hn hw).headerSize),
      ((parseComplexFanoutOneParser n w hn hw).toDFA s₁).accepts =
        ((parseHeaderParser n w hn hw).toDFA s₂).accepts := by
  intro s₁ s₂; rw [accepts_parseComplexFanoutOneParser, accepts_parseHeaderParser]

end Papers.arxiv_2608_01982
