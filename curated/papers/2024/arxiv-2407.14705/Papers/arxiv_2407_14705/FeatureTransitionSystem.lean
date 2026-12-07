module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Tinoco, Alexandre Madeira, Manuel A.
   Martins, José Proença, "Reactive graphs in action (extended version)", arXiv:2407.14705,
   https://arxiv.org/abs/2407.14705, DOI: https://doi.org/10.1007/978-3-031-71261-6_6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2407_14705.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Common
import Mathlib.Tactic.IntervalCases

/-!
# Appendix A: Feature Transition System (FTS) Example in MARGe

This module formalizes the reactive-graph encoding of the Feature Transition System (FTS) adapted
from Cordy et al. (`cordy2013model`, Fig. 1) presented in Appendix A (`appendix: FTS`,
`fig: FM tikz`, `main.tex:980-1060`) and referenced in Section 1 (`main.tex:554`) of
*Reactive graphs in action (extended version)* (`arXiv:2407.14705`).

## Main definitions

- `FTSState`, `FTSAction`, `FTSEdge`, `ftsGraph`: the 7-state, 14-ground-edge, 8-hyperedge
  reactive graph of Figure 5 (`fig: FM tikz`, `main.tex:987-1031`).
- `RoutingMode`, `EncryptMode`, `ftsActiveSet`, `ftsModeConfig`, `ftsIsReachableMode`:
  exact finite-mode parametrization of the 51 reachable configurations of `ftsGraph`.

## Main results

- `ftsGraph_state_count`, `ftsGraph_ground_edge_count`, `ftsGraph_hyper_edge_count`: verifies the
  reactive graph has 7 states, 14 ground edges, and 8 hyperedges (`main.tex:1044`).
- `ftsGraph_reachable_card`: the encoded LTS has exactly 51 reachable states (`main.tex:1044`).
- `ftsGraph_reachable_transitions_card`: the encoded LTS has exactly 101 transitions
  (`main.tex:1044`).
- `ftsGraph_no_deadlock`: the FTS reactive graph has no deadlocks (`main.tex:1045-1046`).
- `ftsGraph_no_contradictory_effects`: the FTS reactive graph has no contradictory effects
  (`main.tex:1045-1046`).
- `ftsGraph_all_states_reachable` and `ftsGraph_all_edges_reachable`: every state and every
  (ground and hyper) edge is reachable.
-/

public section

namespace Papers.arxiv_2407_14705

/-- The 7 states of the FTS reactive graph (`fig: FM tikz`, `main.tex:993-999`). -/
inductive FTSState : Type where
  /-- Initial configuration state `setup`. -/
  | setup
  /-- `ready` state. -/
  | ready
  /-- `received` state. -/
  | received
  /-- `routed-safe` state. -/
  | routedSafe
  /-- `routed-unsafe` state. -/
  | routedUnsafe
  /-- `sent` state. -/
  | sent
  /-- `sent-encrypt` state. -/
  | sentEncrypt
  deriving DecidableEq

/-- The 9 action labels of the FTS reactive graph (`fig: FM tikz`, `main.tex:1001-1014`). -/
inductive FTSAction : Type where
  /-- Feature selection `safe`. -/
  | safe
  /-- Feature selection `unsafe`. -/
  | unsafeAct
  /-- Feature selection `encrypt`. -/
  | encrypt
  /-- Feature selection `dencrypt`. -/
  | dencrypt
  /-- Silent setup/ready transition `-`. -/
  | dash
  /-- `receive` action. -/
  | receive
  /-- `route` action. -/
  | route
  /-- `send` action. -/
  | send
  /-- `ready` return action. -/
  | ready
  deriving DecidableEq

/-- The 22 edges (14 ground edges and 8 hyperedges) of the FTS reactive graph
(`fig: FM tikz`, `main.tex:1001-1025`). -/
inductive FTSEdge : Type where
  /-- Ground edge `setup --safe--> setup`. -/
  | gSafe
  /-- Ground edge `setup --unsafe--> setup`. -/
  | gUnsafe
  /-- Ground edge `setup --encrypt--> setup`. -/
  | gEncrypt
  /-- Ground edge `setup --dencrypt--> setup`. -/
  | gDencrypt
  /-- Ground edge `setup --dash--> ready`. -/
  | gToReady
  /-- Ground edge `ready --dash--> setup`. -/
  | gToSetup
  /-- Ground edge `ready --receive--> received`. -/
  | gReceive
  /-- Ground edge `received --route--> routed-safe`. -/
  | gRSafe
  /-- Ground edge `received --route--> routed-unsafe`. -/
  | gRUnsafe
  /-- Ground edge `routed-safe --send--> sent`. -/
  | gSendSafe
  /-- Ground edge `routed-unsafe --send--> sent-encrypt`. -/
  | gSEncrypt
  /-- Ground edge `routed-unsafe --send--> sent`. -/
  | gSDencrypt
  /-- Ground edge `sent --ready--> ready`. -/
  | gReadySent
  /-- Ground edge `sent-encrypt --ready--> ready`. -/
  | gReadySentEnc
  /-- Activating hyperedge `(gSafe, gRSafe)` (`main.tex:1018`). -/
  | hSafeOnRSafe
  /-- Deactivating hyperedge `(gSafe, gRUnsafe)` (`main.tex:1019`). -/
  | hSafeOffRUnsafe
  /-- Deactivating hyperedge `(gUnsafe, gRSafe)` (`main.tex:1020`). -/
  | hUnsafeOffRSafe
  /-- Activating hyperedge `(gUnsafe, gRUnsafe)` (`main.tex:1021`). -/
  | hUnsafeOnRUnsafe
  /-- Activating hyperedge `(gEncrypt, gSEncrypt)` (`main.tex:1022`). -/
  | hEncOnSEnc
  /-- Deactivating hyperedge `(gEncrypt, gSDencrypt)` (`main.tex:1023`). -/
  | hEncOffSDenc
  /-- Deactivating hyperedge `(gDencrypt, gSEncrypt)` (`main.tex:1024`). -/
  | hDencOffSEnc
  /-- Activating hyperedge `(gDencrypt, gSDencrypt)` (`main.tex:1025`). -/
  | hDencOnSDenc
  deriving DecidableEq

/-- Detail map `overline(·)` for the FTS reactive graph (`fig: FM tikz`). -/
def ftsDetail : FTSEdge → (FTSState × FTSAction × FTSState) ⊕ (FTSEdge × FTSEdge)
  | .gSafe => Sum.inl (.setup, .safe, .setup)
  | .gUnsafe => Sum.inl (.setup, .unsafeAct, .setup)
  | .gEncrypt => Sum.inl (.setup, .encrypt, .setup)
  | .gDencrypt => Sum.inl (.setup, .dencrypt, .setup)
  | .gToReady => Sum.inl (.setup, .dash, .ready)
  | .gToSetup => Sum.inl (.ready, .dash, .setup)
  | .gReceive => Sum.inl (.ready, .receive, .received)
  | .gRSafe => Sum.inl (.received, .route, .routedSafe)
  | .gRUnsafe => Sum.inl (.received, .route, .routedUnsafe)
  | .gSendSafe => Sum.inl (.routedSafe, .send, .sent)
  | .gSEncrypt => Sum.inl (.routedUnsafe, .send, .sentEncrypt)
  | .gSDencrypt => Sum.inl (.routedUnsafe, .send, .sent)
  | .gReadySent => Sum.inl (.sent, .ready, .ready)
  | .gReadySentEnc => Sum.inl (.sentEncrypt, .ready, .ready)
  | .hSafeOnRSafe => Sum.inr (.gSafe, .gRSafe)
  | .hSafeOffRUnsafe => Sum.inr (.gSafe, .gRUnsafe)
  | .hUnsafeOffRSafe => Sum.inr (.gUnsafe, .gRSafe)
  | .hUnsafeOnRUnsafe => Sum.inr (.gUnsafe, .gRUnsafe)
  | .hEncOnSEnc => Sum.inr (.gEncrypt, .gSEncrypt)
  | .hEncOffSDenc => Sum.inr (.gEncrypt, .gSDencrypt)
  | .hDencOffSEnc => Sum.inr (.gDencrypt, .gSEncrypt)
  | .hDencOnSDenc => Sum.inr (.gDencrypt, .gSDencrypt)

private def ftsDetailInv :
    (FTSState × FTSAction × FTSState) ⊕ (FTSEdge × FTSEdge) → FTSEdge
  | Sum.inl (.setup, .safe, .setup) => .gSafe
  | Sum.inl (.setup, .unsafeAct, .setup) => .gUnsafe
  | Sum.inl (.setup, .encrypt, .setup) => .gEncrypt
  | Sum.inl (.setup, .dencrypt, .setup) => .gDencrypt
  | Sum.inl (.setup, .dash, .ready) => .gToReady
  | Sum.inl (.ready, .dash, .setup) => .gToSetup
  | Sum.inl (.ready, .receive, .received) => .gReceive
  | Sum.inl (.received, .route, .routedSafe) => .gRSafe
  | Sum.inl (.received, .route, .routedUnsafe) => .gRUnsafe
  | Sum.inl (.routedSafe, .send, .sent) => .gSendSafe
  | Sum.inl (.routedUnsafe, .send, .sentEncrypt) => .gSEncrypt
  | Sum.inl (.routedUnsafe, .send, .sent) => .gSDencrypt
  | Sum.inl (.sent, .ready, .ready) => .gReadySent
  | Sum.inl (.sentEncrypt, .ready, .ready) => .gReadySentEnc
  | Sum.inr (.gSafe, .gRSafe) => .hSafeOnRSafe
  | Sum.inr (.gSafe, .gRUnsafe) => .hSafeOffRUnsafe
  | Sum.inr (.gUnsafe, .gRSafe) => .hUnsafeOffRSafe
  | Sum.inr (.gUnsafe, .gRUnsafe) => .hUnsafeOnRUnsafe
  | Sum.inr (.gEncrypt, .gSEncrypt) => .hEncOnSEnc
  | Sum.inr (.gEncrypt, .gSDencrypt) => .hEncOffSDenc
  | Sum.inr (.gDencrypt, .gSEncrypt) => .hDencOffSEnc
  | Sum.inr (.gDencrypt, .gSDencrypt) => .hDencOnSDenc
  | _ => .gSafe

/-- The reactive graph encoding of the Feature Transition System (`fig: FM tikz`,
`main.tex:987-1031`), with all 22 edges initially active and initial state `setup`. -/
def ftsGraph : ReactiveGraph FTSState FTSAction FTSEdge where
  groundEdges :=
    { (.setup, .safe, .setup), (.setup, .unsafeAct, .setup),
      (.setup, .encrypt, .setup), (.setup, .dencrypt, .setup),
      (.setup, .dash, .ready), (.ready, .dash, .setup),
      (.ready, .receive, .received),
      (.received, .route, .routedSafe), (.received, .route, .routedUnsafe),
      (.routedSafe, .send, .sent),
      (.routedUnsafe, .send, .sentEncrypt), (.routedUnsafe, .send, .sent),
      (.sent, .ready, .ready), (.sentEncrypt, .ready, .ready) }
  onEdges :=
    { (.gSafe, .gRSafe), (.gUnsafe, .gRUnsafe),
      (.gEncrypt, .gSEncrypt), (.gDencrypt, .gSDencrypt) }
  offEdges :=
    { (.gSafe, .gRUnsafe), (.gUnsafe, .gRSafe),
      (.gEncrypt, .gSDencrypt), (.gDencrypt, .gSEncrypt) }
  detail := ftsDetail
  detail_injective :=
    Function.LeftInverse.injective (g := ftsDetailInv) (fun e => by cases e <;> rfl)
  detail_mem := by
    intro e
    cases e <;> simp [ftsDetail]
  initState := .setup
  initActive := Set.univ

private def ftsStateEquivFin : FTSState ≃ Fin 7 where
  toFun
    | .setup => 0
    | .ready => 1
    | .received => 2
    | .routedSafe => 3
    | .routedUnsafe => 4
    | .sent => 5
    | .sentEncrypt => 6
  invFun i := match i.1 with
    | 0 => .setup
    | 1 => .ready
    | 2 => .received
    | 3 => .routedSafe
    | 4 => .routedUnsafe
    | 5 => .sent
    | _ => .sentEncrypt
  left_inv s := by cases s <;> rfl
  right_inv := by rintro ⟨i, hi⟩; interval_cases i <;> rfl

private def ftsEdgeEquivFin : FTSEdge ≃ Fin 22 where
  toFun
    | .gSafe => 0
    | .gUnsafe => 1
    | .gEncrypt => 2
    | .gDencrypt => 3
    | .gToReady => 4
    | .gToSetup => 5
    | .gReceive => 6
    | .gRSafe => 7
    | .gRUnsafe => 8
    | .gSendSafe => 9
    | .gSEncrypt => 10
    | .gSDencrypt => 11
    | .gReadySent => 12
    | .gReadySentEnc => 13
    | .hSafeOnRSafe => 14
    | .hSafeOffRUnsafe => 15
    | .hUnsafeOffRSafe => 16
    | .hUnsafeOnRUnsafe => 17
    | .hEncOnSEnc => 18
    | .hEncOffSDenc => 19
    | .hDencOffSEnc => 20
    | .hDencOnSDenc => 21
  invFun i := match i.1 with
    | 0 => .gSafe
    | 1 => .gUnsafe
    | 2 => .gEncrypt
    | 3 => .gDencrypt
    | 4 => .gToReady
    | 5 => .gToSetup
    | 6 => .gReceive
    | 7 => .gRSafe
    | 8 => .gRUnsafe
    | 9 => .gSendSafe
    | 10 => .gSEncrypt
    | 11 => .gSDencrypt
    | 12 => .gReadySent
    | 13 => .gReadySentEnc
    | 14 => .hSafeOnRSafe
    | 15 => .hSafeOffRUnsafe
    | 16 => .hUnsafeOffRSafe
    | 17 => .hUnsafeOnRUnsafe
    | 18 => .hEncOnSEnc
    | 19 => .hEncOffSDenc
    | 20 => .hDencOffSEnc
    | _ => .hDencOnSDenc
  left_inv e := by cases e <;> rfl
  right_inv := by rintro ⟨i, hi⟩; interval_cases i <;> rfl

private local instance instFintypeFTSState : Fintype FTSState :=
  Fintype.ofEquiv (Fin 7) ftsStateEquivFin.symm

private local instance instFintypeFTSEdge : Fintype FTSEdge :=
  Fintype.ofEquiv (Fin 22) ftsEdgeEquivFin.symm

/-- The FTS reactive graph has 7 states (`main.tex:1044`). -/
theorem ftsGraph_state_count : Nat.card FTSState = 7 := by
  rw [Nat.card_congr ftsStateEquivFin, Nat.card_fin]

/-- The FTS reactive graph has 14 ground edges (`main.tex:1044`). -/
theorem ftsGraph_ground_edge_count :
    Nat.card { e : FTSEdge // (ftsGraph.detail e).isLeft = true } = 14 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- The FTS reactive graph has 8 hyperedges (`main.tex:1044`). -/
theorem ftsGraph_hyper_edge_count :
    Nat.card { e : FTSEdge // (ftsGraph.detail e).isRight = true } = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-! ### Exact mode parametrization of the reachable LTS (`main.tex:1043-1047`) -/

/-- Active-status mode of the routing feature edges (`gRSafe`, `gRUnsafe`). -/
inductive RoutingMode : Type where
  /-- Both `gRSafe` and `gRUnsafe` are active (initial). -/
  | both
  /-- Only `gRSafe` is active (after `safe`). -/
  | safeOnly
  /-- Only `gRUnsafe` is active (after `unsafe`). -/
  | unsafeOnly
  deriving DecidableEq

/-- Active-status mode of the encryption feature edges (`gSEncrypt`, `gSDencrypt`). -/
inductive EncryptMode : Type where
  /-- Both `gSEncrypt` and `gSDencrypt` are active (initial). -/
  | both
  /-- Only `gSEncrypt` is active (after `encrypt`). -/
  | encOnly
  /-- Only `gSDencrypt` is active (after `dencrypt`). -/
  | dencOnly
  deriving DecidableEq

private def routingModeEquivFin : RoutingMode ≃ Fin 3 where
  toFun
    | .both => 0
    | .safeOnly => 1
    | .unsafeOnly => 2
  invFun i := match i.1 with
    | 0 => .both
    | 1 => .safeOnly
    | _ => .unsafeOnly
  left_inv r := by cases r <;> rfl
  right_inv := by rintro ⟨i, hi⟩; interval_cases i <;> rfl

private def encryptModeEquivFin : EncryptMode ≃ Fin 3 where
  toFun
    | .both => 0
    | .encOnly => 1
    | .dencOnly => 2
  invFun i := match i.1 with
    | 0 => .both
    | 1 => .encOnly
    | _ => .dencOnly
  left_inv c := by cases c <;> rfl
  right_inv := by rintro ⟨i, hi⟩; interval_cases i <;> rfl

private local instance instFintypeRoutingMode : Fintype RoutingMode :=
  Fintype.ofEquiv (Fin 3) routingModeEquivFin.symm

private local instance instFintypeEncryptMode : Fintype EncryptMode :=
  Fintype.ofEquiv (Fin 3) encryptModeEquivFin.symm

/-- Boolean membership test for the active edge set in feature mode `(r, c)`. -/
def ftsActiveBool (r : RoutingMode) (c : EncryptMode) : FTSEdge → Bool
  | .gRSafe => decide (r ≠ .unsafeOnly)
  | .gRUnsafe => decide (r ≠ .safeOnly)
  | .gSEncrypt => decide (c ≠ .dencOnly)
  | .gSDencrypt => decide (c ≠ .encOnly)
  | _ => true

/-- The active edge set of `ftsGraph` in feature mode `(r, c)`. -/
def ftsActiveSet (r : RoutingMode) (c : EncryptMode) : Set FTSEdge :=
  { e | ftsActiveBool r c e = true }

/-- Configuration of `ftsGraph` determined by state `w` and feature mode `(r, c)`. -/
def ftsModeConfig (p : FTSState × RoutingMode × EncryptMode) : Config FTSState FTSEdge :=
  ⟨p.1, ftsActiveSet p.2.1 p.2.2⟩

/-- `ftsModeConfig` is injective: distinct triples `(w, r, c)` yield distinct configurations. -/
theorem ftsModeConfig_injective : Function.Injective ftsModeConfig := by
  rintro ⟨w₁, r₁, c₁⟩ ⟨w₂, r₂, c₂⟩ h
  have hw : w₁ = w₂ := congrArg Config.state h
  subst hw
  have ha : ftsActiveSet r₁ c₁ = ftsActiveSet r₂ c₂ := congrArg Config.active h
  have hr : r₁ = r₂ := by
    have h1 : (FTSEdge.gRSafe ∈ ftsActiveSet r₁ c₁) ↔ (FTSEdge.gRSafe ∈ ftsActiveSet r₂ c₂) :=
      by rw [ha]
    have h2 : (FTSEdge.gRUnsafe ∈ ftsActiveSet r₁ c₁) ↔ (FTSEdge.gRUnsafe ∈ ftsActiveSet r₂ c₂) :=
      by rw [ha]
    cases r₁ <;> cases r₂ <;> simp [ftsActiveSet, ftsActiveBool] at h1 h2 ⊢
  have hc : c₁ = c₂ := by
    have h1 :
        (FTSEdge.gSEncrypt ∈ ftsActiveSet r₁ c₁) ↔ (FTSEdge.gSEncrypt ∈ ftsActiveSet r₂ c₂) :=
      by rw [ha]
    have h2 :
        (FTSEdge.gSDencrypt ∈ ftsActiveSet r₁ c₁) ↔ (FTSEdge.gSDencrypt ∈ ftsActiveSet r₂ c₂) :=
      by rw [ha]
    cases c₁ <;> cases c₂ <;> simp [ftsActiveSet, ftsActiveBool] at h1 h2 ⊢
  subst hr; subst hc; rfl

/-- Updated feature mode after firing edge `e` in mode `(r, c)`. -/
def ftsNextMode (e : FTSEdge) (r : RoutingMode) (c : EncryptMode) : RoutingMode × EncryptMode :=
  match e with
  | .gSafe => (.safeOnly, c)
  | .gUnsafe => (.unsafeOnly, c)
  | .gEncrypt => (r, .encOnly)
  | .gDencrypt => (r, .dencOnly)
  | _ => (r, c)

/-- Ground-edge source/action/target lookup (`none` on hyperedges). -/
def ftsGroundDetail : FTSEdge → Option (FTSState × FTSAction × FTSState)
  | e => match ftsDetail e with
    | Sum.inl g => some g
    | Sum.inr _ => none

/-- Decidable predicate indicating whether ground edge `e` can fire at mode configuration `p`. -/
def ftsFiresAt (p : FTSState × RoutingMode × EncryptMode) (e : FTSEdge) : Bool :=
  match ftsGroundDetail e with
  | some (w, _, _) => decide (w = p.1) && ftsActiveBool p.2.1 p.2.2 e
  | none => false

/-- Exact Boolean characterization of which `(w, r, c)` configurations are reachable from
`(.setup, .both, .both)`. -/
def ftsIsReachableMode (p : FTSState × RoutingMode × EncryptMode) : Bool :=
  match p.1 with
  | .setup => true
  | .ready => true
  | .received => true
  | .routedSafe => decide (p.2.1 ≠ .unsafeOnly)
  | .routedUnsafe => decide (p.2.1 ≠ .safeOnly)
  | .sent => decide (p.2.1 ≠ .unsafeOnly ∨ p.2.2 ≠ .encOnly)
  | .sentEncrypt => decide (p.2.1 ≠ .safeOnly ∧ p.2.2 ≠ .dencOnly)

private lemma ftsGraph_fromEdges_eq (e : FTSEdge) :
    ftsGraph.fromEdges e =
      match e with
      | .gSafe => {.hSafeOnRSafe, .hSafeOffRUnsafe}
      | .gUnsafe => {.hUnsafeOffRSafe, .hUnsafeOnRUnsafe}
      | .gEncrypt => {.hEncOnSEnc, .hEncOffSDenc}
      | .gDencrypt => {.hDencOffSEnc, .hDencOnSDenc}
      | _ => ∅ := by
  ext x
  simp only [ReactiveGraph.mem_fromEdges_iff]
  have h1 : (∃ eₜ, ftsGraph.detail x = Sum.inr (e, eₜ)) ↔
      match x with
      | .hSafeOnRSafe => e = .gSafe
      | .hSafeOffRUnsafe => e = .gSafe
      | .hUnsafeOffRSafe => e = .gUnsafe
      | .hUnsafeOnRUnsafe => e = .gUnsafe
      | .hEncOnSEnc => e = .gEncrypt
      | .hEncOffSDenc => e = .gEncrypt
      | .hDencOffSEnc => e = .gDencrypt
      | .hDencOnSDenc => e = .gDencrypt
      | _ => False := by
    cases x <;> simp [ftsGraph, ftsDetail, eq_comm]
  rw [h1]
  cases e <;> cases x <;> simp

private lemma ftsGraph_fromStar_eq (e : FTSEdge) (α : Set FTSEdge) :
    ftsGraph.fromStar e α = ftsGraph.fromEdges e ∩ α := by
  apply ReactiveGraph.fromStar_eq_fromEdges_inter_of_no_chain
  intro r hr
  rw [ftsGraph_fromEdges_eq] at hr
  cases e with
  | gSafe =>
    rcases hr with rfl | rfl <;> simp [ftsGraph_fromEdges_eq]
  | gUnsafe =>
    rcases hr with rfl | rfl <;> simp [ftsGraph_fromEdges_eq]
  | gEncrypt =>
    rcases hr with rfl | rfl <;> simp [ftsGraph_fromEdges_eq]
  | gDencrypt =>
    rcases hr with rfl | rfl <;> simp [ftsGraph_fromEdges_eq]
  | _ => exact False.elim hr

private lemma ftsGraph_on_eq (e : FTSEdge) (α : Set FTSEdge) :
    ftsGraph.on e α =
      match e with
      | .gSafe => { x | x = .gRSafe ∧ FTSEdge.hSafeOnRSafe ∈ α }
      | .gUnsafe => { x | x = .gRUnsafe ∧ FTSEdge.hUnsafeOnRUnsafe ∈ α }
      | .gEncrypt => { x | x = .gSEncrypt ∧ FTSEdge.hEncOnSEnc ∈ α }
      | .gDencrypt => { x | x = .gSDencrypt ∧ FTSEdge.hDencOnSDenc ∈ α }
      | _ => ∅ := by
  ext t
  simp only [ReactiveGraph.mem_on_iff, ftsGraph_fromStar_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨r, ⟨hrfrom, hract⟩, eₛ, hdet, hon⟩
    rw [ftsGraph_fromEdges_eq] at hrfrom
    cases e with
    | gSafe =>
      rcases hrfrom with rfl | rfl <;> simp only [ftsGraph, ftsDetail, Sum.inr.injEq,
        Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hdet hon
      · rcases hdet with ⟨rfl, rfl⟩; exact ⟨rfl, hract⟩
      · rcases hdet with ⟨rfl, rfl⟩; simp at hon
    | gUnsafe =>
      rcases hrfrom with rfl | rfl <;> simp only [ftsGraph, ftsDetail, Sum.inr.injEq,
        Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hdet hon
      · rcases hdet with ⟨rfl, rfl⟩; simp at hon
      · rcases hdet with ⟨rfl, rfl⟩; exact ⟨rfl, hract⟩
    | gEncrypt =>
      rcases hrfrom with rfl | rfl <;> simp only [ftsGraph, ftsDetail, Sum.inr.injEq,
        Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hdet hon
      · rcases hdet with ⟨rfl, rfl⟩; exact ⟨rfl, hract⟩
      · rcases hdet with ⟨rfl, rfl⟩; simp at hon
    | gDencrypt =>
      rcases hrfrom with rfl | rfl <;> simp only [ftsGraph, ftsDetail, Sum.inr.injEq,
        Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hdet hon
      · rcases hdet with ⟨rfl, rfl⟩; simp at hon
      · rcases hdet with ⟨rfl, rfl⟩; exact ⟨rfl, hract⟩
    | _ => exact False.elim hrfrom
  · intro ht
    cases e with
    | gSafe =>
      rcases ht with ⟨rfl, hact⟩
      exact ⟨.hSafeOnRSafe, ⟨by simp [ftsGraph_fromEdges_eq], hact⟩, .gSafe, rfl,
        by simp [ftsGraph]⟩
    | gUnsafe =>
      rcases ht with ⟨rfl, hact⟩
      exact ⟨.hUnsafeOnRUnsafe, ⟨by simp [ftsGraph_fromEdges_eq], hact⟩, .gUnsafe, rfl,
        by simp [ftsGraph]⟩
    | gEncrypt =>
      rcases ht with ⟨rfl, hact⟩
      exact ⟨.hEncOnSEnc, ⟨by simp [ftsGraph_fromEdges_eq], hact⟩, .gEncrypt, rfl,
        by simp [ftsGraph]⟩
    | gDencrypt =>
      rcases ht with ⟨rfl, hact⟩
      exact ⟨.hDencOnSDenc, ⟨by simp [ftsGraph_fromEdges_eq], hact⟩, .gDencrypt, rfl,
        by simp [ftsGraph]⟩
    | _ => exact False.elim ht

private lemma ftsGraph_off_eq (e : FTSEdge) (α : Set FTSEdge) :
    ftsGraph.off e α =
      match e with
      | .gSafe => { x | x = .gRUnsafe ∧ FTSEdge.hSafeOffRUnsafe ∈ α }
      | .gUnsafe => { x | x = .gRSafe ∧ FTSEdge.hUnsafeOffRSafe ∈ α }
      | .gEncrypt => { x | x = .gSDencrypt ∧ FTSEdge.hEncOffSDenc ∈ α }
      | .gDencrypt => { x | x = .gSEncrypt ∧ FTSEdge.hDencOffSEnc ∈ α }
      | _ => ∅ := by
  ext t
  simp only [ReactiveGraph.mem_off_iff, ftsGraph_fromStar_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨r, ⟨hrfrom, hract⟩, eₛ, hdet, hoff⟩
    rw [ftsGraph_fromEdges_eq] at hrfrom
    cases e with
    | gSafe =>
      rcases hrfrom with rfl | rfl <;> simp only [ftsGraph, ftsDetail, Sum.inr.injEq,
        Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hdet hoff
      · rcases hdet with ⟨rfl, rfl⟩; simp at hoff
      · rcases hdet with ⟨rfl, rfl⟩; exact ⟨rfl, hract⟩
    | gUnsafe =>
      rcases hrfrom with rfl | rfl <;> simp only [ftsGraph, ftsDetail, Sum.inr.injEq,
        Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hdet hoff
      · rcases hdet with ⟨rfl, rfl⟩; exact ⟨rfl, hract⟩
      · rcases hdet with ⟨rfl, rfl⟩; simp at hoff
    | gEncrypt =>
      rcases hrfrom with rfl | rfl <;> simp only [ftsGraph, ftsDetail, Sum.inr.injEq,
        Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hdet hoff
      · rcases hdet with ⟨rfl, rfl⟩; simp at hoff
      · rcases hdet with ⟨rfl, rfl⟩; exact ⟨rfl, hract⟩
    | gDencrypt =>
      rcases hrfrom with rfl | rfl <;> simp only [ftsGraph, ftsDetail, Sum.inr.injEq,
        Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff] at hdet hoff
      · rcases hdet with ⟨rfl, rfl⟩; exact ⟨rfl, hract⟩
      · rcases hdet with ⟨rfl, rfl⟩; simp at hoff
    | _ => exact False.elim hrfrom
  · intro ht
    cases e with
    | gSafe =>
      rcases ht with ⟨rfl, hact⟩
      exact ⟨.hSafeOffRUnsafe, ⟨by simp [ftsGraph_fromEdges_eq], hact⟩, .gSafe, rfl,
        by simp [ftsGraph]⟩
    | gUnsafe =>
      rcases ht with ⟨rfl, hact⟩
      exact ⟨.hUnsafeOffRSafe, ⟨by simp [ftsGraph_fromEdges_eq], hact⟩, .gUnsafe, rfl,
        by simp [ftsGraph]⟩
    | gEncrypt =>
      rcases ht with ⟨rfl, hact⟩
      exact ⟨.hEncOffSDenc, ⟨by simp [ftsGraph_fromEdges_eq], hact⟩, .gEncrypt, rfl,
        by simp [ftsGraph]⟩
    | gDencrypt =>
      rcases ht with ⟨rfl, hact⟩
      exact ⟨.hDencOffSEnc, ⟨by simp [ftsGraph_fromEdges_eq], hact⟩, .gDencrypt, rfl,
        by simp [ftsGraph]⟩
    | _ => exact False.elim ht

private lemma ftsGraph_updateActive_mode (e : FTSEdge) (r : RoutingMode) (c : EncryptMode) :
    ftsGraph.updateActive e (ftsActiveSet r c) =
      ftsActiveSet (ftsNextMode e r c).1 (ftsNextMode e r c).2 := by
  ext x
  simp only [ReactiveGraph.mem_updateActive_iff, ftsGraph_on_eq, ftsGraph_off_eq]
  cases e with
  | gSafe =>
    cases x <;> cases c <;> simp [ftsNextMode, ftsActiveSet, ftsActiveBool]
  | gUnsafe =>
    cases x <;> cases c <;> simp [ftsNextMode, ftsActiveSet, ftsActiveBool]
  | gEncrypt =>
    cases x <;> cases r <;> simp [ftsNextMode, ftsActiveSet, ftsActiveBool]
  | gDencrypt =>
    cases x <;> cases r <;> simp [ftsNextMode, ftsActiveSet, ftsActiveBool]
  | _ =>
    simp [ftsNextMode]

/-- Exact characterization of transitions out of any mode configuration `ftsModeConfig p`. -/
theorem ftsGraph_tr_mode_iff (p : FTSState × RoutingMode × EncryptMode) (a : FTSAction)
    (c' : Config FTSState FTSEdge) :
    ftsGraph.toLTS.Tr (ftsModeConfig p) a c' ↔
      ∃ e : FTSEdge, ∃ w' : FTSState,
        ftsFiresAt p e = true ∧
        ftsGroundDetail e = some (p.1, a, w') ∧
        c' = ftsModeConfig (w', ftsNextMode e p.2.1 p.2.2) := by
  simp only [ReactiveGraph.toLTS_tr_iff, ReactiveGraph.step_iff]
  constructor
  · rintro ⟨e, hact, hdet, hupd⟩
    have hgdet : ftsGroundDetail e = some (p.1, a, c'.state) := by
      simp only [ftsGroundDetail]
      change (match ftsGraph.detail e with | Sum.inl g => some g | Sum.inr _ => none) = _
      rw [hdet]
      rfl
    refine ⟨e, c'.state, ?_, hgdet, ?_⟩
    · simp only [ftsFiresAt, hgdet, decide_true, Bool.true_and]
      exact hact
    · apply Config.ext
      · rfl
      · rw [hupd]
        exact ftsGraph_updateActive_mode e p.2.1 p.2.2
  · rintro ⟨e, w', hfires, hgdet, rfl⟩
    refine ⟨e, ?_, ?_, ?_⟩
    · simp only [ftsFiresAt, hgdet, decide_true, Bool.true_and] at hfires
      exact hfires
    · cases h : ftsDetail e with
      | inl g =>
        simp only [ftsGroundDetail, h, Option.some.injEq] at hgdet
        change ftsDetail e = _
        rw [h, hgdet]
        rfl
      | inr _ => simp [ftsGroundDetail, h] at hgdet
    · exact (ftsGraph_updateActive_mode e p.2.1 p.2.2).symm

private lemma ftsIsReachableMode_step (p : FTSState × RoutingMode × EncryptMode) (e : FTSEdge)
    (w' : FTSState) (a : FTSAction)
    (hr : ftsIsReachableMode p = true)
    (hf : ftsFiresAt p e = true)
    (hg : ftsGroundDetail e = some (p.1, a, w')) :
    ftsIsReachableMode (w', ftsNextMode e p.2.1 p.2.2) = true := by
  rcases p with ⟨w, r, c⟩
  cases e <;> simp only [ftsGroundDetail, ftsDetail, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hg
  all_goals
    rcases hg with ⟨hw, _, hw'⟩
    subst hw; subst hw'
    simp only [ftsFiresAt, ftsGroundDetail, ftsDetail, ftsActiveBool, ftsIsReachableMode,
      ftsNextMode, decide_true, Bool.true_and] at hr hf ⊢
  · cases r <;> simp_all
  · cases r <;> simp_all
  · cases r <;> simp_all
  · cases r <;> cases c <;> simp_all
  · cases r <;> cases c <;> simp_all

private lemma ftsGraph_step_of_edge {p : FTSState × RoutingMode × EncryptMode} {e : FTSEdge}
    {a : FTSAction} {w' : FTSState}
    (hf : ftsFiresAt p e = true) (hg : ftsGroundDetail e = some (p.1, a, w')) :
    ftsGraph.toLTS.Tr (ftsModeConfig p) a (ftsModeConfig (w', ftsNextMode e p.2.1 p.2.2)) :=
  (ftsGraph_tr_mode_iff p a _).mpr ⟨e, w', hf, hg, rfl⟩

private lemma ftsGraph_canReach_setup (r : RoutingMode) (c : EncryptMode) :
    ftsGraph.toLTS.CanReach ftsGraph.initConfig (ftsModeConfig (.setup, r, c)) := by
  have hinit : ftsGraph.initConfig = ftsModeConfig (.setup, .both, .both) := by
    apply Config.ext
    · exact ReactiveGraph.initConfig_state _
    · rw [ReactiveGraph.initConfig_active]
      ext e
      cases e <;> simp [ftsGraph, ftsModeConfig, ftsActiveSet, ftsActiveBool]
  rw [hinit]
  have hreach_r : ftsGraph.toLTS.CanReach (ftsModeConfig (.setup, .both, .both))
      (ftsModeConfig (.setup, r, .both)) := by
    cases r with
    | both => exact Cslib.LTS.CanReach.refl _ _
    | safeOnly =>
      exact ⟨[.safe], Cslib.LTS.MTr.single _
        (ftsGraph_step_of_edge (e := .gSafe) rfl rfl)⟩
    | unsafeOnly =>
      exact ⟨[.unsafeAct], Cslib.LTS.MTr.single _
        (ftsGraph_step_of_edge (e := .gUnsafe) rfl rfl)⟩
  obtain ⟨μs₁, h₁⟩ := hreach_r
  cases c with
  | both => exact ⟨μs₁, h₁⟩
  | encOnly =>
    exact ⟨μs₁ ++ [.encrypt], h₁.stepR _ (ftsGraph_step_of_edge (e := .gEncrypt) rfl rfl)⟩
  | dencOnly =>
    exact ⟨μs₁ ++ [.dencrypt], h₁.stepR _ (ftsGraph_step_of_edge (e := .gDencrypt) rfl rfl)⟩

/-- Exact characterization of all reachable configurations of `ftsGraph`: they are precisely the
`ftsModeConfig p` with `ftsIsReachableMode p = true`. -/
theorem ftsGraph_canReach_iff (cfg : Config FTSState FTSEdge) :
    ftsGraph.toLTS.CanReach ftsGraph.initConfig cfg ↔
      ∃ p : FTSState × RoutingMode × EncryptMode,
        ftsIsReachableMode p = true ∧ cfg = ftsModeConfig p := by
  have hinit : ftsGraph.initConfig = ftsModeConfig (.setup, .both, .both) := by
    apply Config.ext
    · exact ReactiveGraph.initConfig_state _
    · rw [ReactiveGraph.initConfig_active]
      ext e
      cases e <;> simp [ftsGraph, ftsModeConfig, ftsActiveSet, ftsActiveBool]
  constructor
  · rintro ⟨μs, hmtr⟩
    rw [hinit] at hmtr
    have hgo : ∀ (l : List FTSAction) (p : FTSState × RoutingMode × EncryptMode)
        (cfg' : Config FTSState FTSEdge), ftsIsReachableMode p = true →
        ftsGraph.toLTS.MTr (ftsModeConfig p) l cfg' →
        ∃ q, ftsIsReachableMode q = true ∧ cfg' = ftsModeConfig q := by
      intro l
      induction l with
      | nil =>
        intro p cfg' hp h
        exact ⟨p, hp, (Cslib.LTS.MTr.nil_eq ftsGraph.toLTS h).symm⟩
      | cons a as ih =>
        intro p cfg' hp h
        rw [Cslib.LTS.MTr.cons_iff] at h
        obtain ⟨cmid, htr, hrest⟩ := h
        rw [ftsGraph_tr_mode_iff] at htr
        obtain ⟨e, w', hf, hg, rfl⟩ := htr
        exact ih (w', ftsNextMode e p.2.1 p.2.2) cfg'
          (ftsIsReachableMode_step p e w' a hp hf hg) hrest
    exact hgo μs (.setup, .both, .both) cfg rfl hmtr
  · rintro ⟨⟨w, r, c⟩, hr, rfl⟩
    obtain ⟨μs, hsetup⟩ := ftsGraph_canReach_setup r c
    have hready : ftsGraph.toLTS.MTr ftsGraph.initConfig (μs ++ [.dash])
        (ftsModeConfig (.ready, r, c)) :=
      hsetup.stepR _ (ftsGraph_step_of_edge (e := .gToReady) rfl rfl)
    have hrecv : ftsGraph.toLTS.MTr ftsGraph.initConfig (μs ++ [.dash] ++ [.receive])
        (ftsModeConfig (.received, r, c)) :=
      hready.stepR _ (ftsGraph_step_of_edge (e := .gReceive) rfl rfl)
    cases w with
    | setup => exact ⟨μs, hsetup⟩
    | ready => exact ⟨_, hready⟩
    | received => exact ⟨_, hrecv⟩
    | routedSafe =>
      have hf : ftsFiresAt (.received, r, c) .gRSafe = true := by
        simpa [ftsIsReachableMode, ftsFiresAt, ftsGroundDetail, ftsDetail, ftsActiveBool] using hr
      exact ⟨_, hrecv.stepR _ (ftsGraph_step_of_edge hf rfl)⟩
    | routedUnsafe =>
      have hf : ftsFiresAt (.received, r, c) .gRUnsafe = true := by
        simpa [ftsIsReachableMode, ftsFiresAt, ftsGroundDetail, ftsDetail, ftsActiveBool] using hr
      exact ⟨_, hrecv.stepR _ (ftsGraph_step_of_edge hf rfl)⟩
    | sent =>
      cases r with
      | both =>
        have h1 := hrecv.stepR _ (ftsGraph_step_of_edge (e := .gRSafe) rfl rfl)
        exact ⟨_, h1.stepR _ (ftsGraph_step_of_edge (e := .gSendSafe) rfl rfl)⟩
      | safeOnly =>
        have h1 := hrecv.stepR _ (ftsGraph_step_of_edge (e := .gRSafe) rfl rfl)
        exact ⟨_, h1.stepR _ (ftsGraph_step_of_edge (e := .gSendSafe) rfl rfl)⟩
      | unsafeOnly =>
        have h1 := hrecv.stepR _ (ftsGraph_step_of_edge (e := .gRUnsafe) rfl rfl)
        have hf : ftsFiresAt (.routedUnsafe, .unsafeOnly, c) .gSDencrypt = true := by
          cases c <;> simp [ftsIsReachableMode, ftsFiresAt, ftsGroundDetail, ftsDetail,
            ftsActiveBool] at hr ⊢
        exact ⟨_, h1.stepR _ (ftsGraph_step_of_edge hf rfl)⟩
    | sentEncrypt =>
      have hf1 : ftsFiresAt (.received, r, c) .gRUnsafe = true := by
        cases r <;> cases c <;> simp [ftsIsReachableMode, ftsFiresAt, ftsGroundDetail, ftsDetail,
          ftsActiveBool] at hr ⊢
      have hf2 : ftsFiresAt (.routedUnsafe, r, c) .gSEncrypt = true := by
        cases r <;> cases c <;> simp [ftsIsReachableMode, ftsFiresAt, ftsGroundDetail, ftsDetail,
          ftsActiveBool] at hr ⊢
      have h1 := hrecv.stepR _ (ftsGraph_step_of_edge hf1 rfl)
      exact ⟨_, h1.stepR _ (ftsGraph_step_of_edge hf2 rfl)⟩

/-- The encoded LTS of the Appendix A FTS reactive graph has exactly 51 reachable states
(`main.tex:1044`). -/
theorem ftsGraph_reachable_card :
    Nat.card { cfg // ftsGraph.toLTS.CanReach ftsGraph.initConfig cfg } = 51 := by
  let enc : { p : FTSState × RoutingMode × EncryptMode // ftsIsReachableMode p = true } →
      { cfg // ftsGraph.toLTS.CanReach ftsGraph.initConfig cfg } :=
    fun p => ⟨ftsModeConfig p.1, (ftsGraph_canReach_iff _).mpr ⟨p.1, p.2, rfl⟩⟩
  have hbij : Function.Bijective enc := by
    constructor
    · intro p₁ p₂ h
      exact Subtype.ext (ftsModeConfig_injective (congrArg Subtype.val h))
    · rintro ⟨cfg, hcfg⟩
      obtain ⟨p, hp, rfl⟩ := (ftsGraph_canReach_iff cfg).mp hcfg
      exact ⟨⟨p, hp⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective enc hbij), Nat.card_eq_fintype_card]
  decide

private def ftsOutDegree (p : FTSState × RoutingMode × EncryptMode) : ℕ :=
  match p.1 with
  | .setup => 5
  | .ready => 2
  | .received => if p.2.1 = .both then 2 else 1
  | .routedSafe => 1
  | .routedUnsafe => if p.2.2 = .both then 2 else 1
  | .sent => 1
  | .sentEncrypt => 1

private lemma ftsFiresAt_card_eq (p : FTSState × RoutingMode × EncryptMode) :
    Fintype.card { e : FTSEdge // ftsFiresAt p e = true } = ftsOutDegree p := by
  rcases p with ⟨w, r, c⟩
  cases w <;> cases r <;> cases c <;> decide

/-- The encoded LTS of the Appendix A FTS reactive graph has exactly 101 transitions among its 51
reachable states (`main.tex:1044`). -/
theorem ftsGraph_reachable_transitions_card :
    Nat.card { t : Config FTSState FTSEdge × FTSAction × Config FTSState FTSEdge //
      ftsGraph.toLTS.CanReach ftsGraph.initConfig t.1 ∧ ftsGraph.toLTS.Tr t.1 t.2.1 t.2.2 } =
      101 := by
  let Dom := Σ p : { p : FTSState × RoutingMode × EncryptMode // ftsIsReachableMode p = true },
    { e : FTSEdge // ftsFiresAt p.1 e = true }
  have hground : ∀ (p : FTSState × RoutingMode × EncryptMode) (e : FTSEdge),
      ftsFiresAt p e = true → ∃ a w', ftsGroundDetail e = some (p.1, a, w') := by
    intro p e hf
    cases e <;> simp only [ftsFiresAt, ftsGroundDetail, ftsDetail, Bool.and_eq_true,
      decide_eq_true_eq, reduceCtorEq] at hf
    all_goals exact ⟨_, _, by rw [← hf.1]; rfl⟩
  let getAct : ∀ (e : FTSEdge), FTSAction := fun e =>
    match ftsGroundDetail e with | some (_, a, _) => a | none => .dash
  let getTrg : ∀ (e : FTSEdge), FTSState := fun e =>
    match ftsGroundDetail e with | some (_, _, w') => w' | none => .setup
  have hget : ∀ (p : FTSState × RoutingMode × EncryptMode) (e : FTSEdge),
      ftsFiresAt p e = true → ftsGroundDetail e = some (p.1, getAct e, getTrg e) := by
    intro p e hf
    obtain ⟨a, w', h⟩ := hground p e hf
    simp [getAct, getTrg, h]
  have hdetail_of_ground : ∀ (e : FTSEdge) (g : FTSState × FTSAction × FTSState),
      ftsGroundDetail e = some g → ftsGraph.detail e = Sum.inl g := by
    intro e g hg
    cases h : ftsDetail e with
    | inl g' =>
      simp only [ftsGroundDetail, h, Option.some.injEq] at hg
      change ftsDetail e = _
      rw [h, hg]
    | inr _ => simp [ftsGroundDetail, h] at hg
  let enc : Dom → { t : Config FTSState FTSEdge × FTSAction × Config FTSState FTSEdge //
      ftsGraph.toLTS.CanReach ftsGraph.initConfig t.1 ∧ ftsGraph.toLTS.Tr t.1 t.2.1 t.2.2 } :=
    fun ⟨⟨p, hp⟩, ⟨e, he⟩⟩ =>
      ⟨(ftsModeConfig p, getAct e, ftsModeConfig (getTrg e, ftsNextMode e p.2.1 p.2.2)),
        (ftsGraph_canReach_iff _).mpr ⟨p, hp, rfl⟩,
        (ftsGraph_tr_mode_iff p _ _).mpr ⟨e, getTrg e, he, hget p e he, rfl⟩⟩
  have hbij : Function.Bijective enc := by
    constructor
    · rintro ⟨⟨p₁, hp₁⟩, ⟨e₁, he₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨e₂, he₂⟩⟩ h
      have hv := congrArg Subtype.val h
      have hp_eq : p₁ = p₂ := ftsModeConfig_injective (congrArg Prod.fst hv)
      subst hp_eq
      have ha_eq : getAct e₁ = getAct e₂ := congrArg (fun x => x.2.1) hv
      have htrg_eq : getTrg e₁ = getTrg e₂ :=
        congrArg Prod.fst (ftsModeConfig_injective (congrArg (fun x => x.2.2) hv))
      have hd1 := hdetail_of_ground e₁ _ (hget p₁ e₁ he₁)
      have hd2 := hdetail_of_ground e₂ _ (hget p₁ e₂ he₂)
      have he_eq : e₁ = e₂ := ftsGraph.detail_injective (by rw [hd1, hd2, ha_eq, htrg_eq])
      subst he_eq
      rfl
    · rintro ⟨⟨c₁, a, c₂⟩, hreach, htr⟩
      obtain ⟨p, hp, rfl⟩ := (ftsGraph_canReach_iff c₁).mp hreach
      obtain ⟨e, w', hf, hg, rfl⟩ := (ftsGraph_tr_mode_iff p a c₂).mp htr
      refine ⟨⟨⟨p, hp⟩, ⟨e, hf⟩⟩, ?_⟩
      apply Subtype.ext
      have hga : getAct e = a := by simp [getAct, hg]
      have hgt : getTrg e = w' := by simp [getTrg, hg]
      simp [enc, hga, hgt]
  rw [← Nat.card_congr (Equiv.ofBijective enc hbij), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum : (∑ p : { p : FTSState × RoutingMode × EncryptMode // ftsIsReachableMode p = true },
      Fintype.card { e : FTSEdge // ftsFiresAt p.1 e = true }) =
      ∑ p : { p : FTSState × RoutingMode × EncryptMode // ftsIsReachableMode p = true },
        ftsOutDegree p.1 :=
    Finset.sum_congr rfl fun p _ => ftsFiresAt_card_eq p.1
  rw [hsum]
  decide

/-- The FTS reactive graph has no reachable deadlocks (`main.tex:1045-1046`): every reachable
configuration has at least one active outgoing transition. -/
theorem ftsGraph_no_deadlock : ¬ ftsGraph.HasDeadlock := by
  rw [ReactiveGraph.hasDeadlock_iff]
  rintro ⟨cfg, hreach, hd⟩
  obtain ⟨p, hp, rfl⟩ := (ftsGraph_canReach_iff cfg).mp hreach
  rw [ReactiveGraph.isDeadlock_iff] at hd
  have hex : ∃ e : FTSEdge, ftsFiresAt p e = true := by
    have hpos : 0 < Fintype.card { e : FTSEdge // ftsFiresAt p e = true } := by
      rw [ftsFiresAt_card_eq]
      rcases p with ⟨w, r, c⟩
      cases w <;> simp only [ftsOutDegree]
      all_goals first | decide | (split_ifs <;> decide)
    obtain ⟨⟨e, he⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨e, he⟩
  obtain ⟨e, he⟩ := hex
  have hdet : ∃ a w', ftsGroundDetail e = some (p.1, a, w') := by
    cases e <;> simp only [ftsFiresAt, ftsGroundDetail, ftsDetail, Bool.and_eq_true,
      decide_eq_true_eq, reduceCtorEq] at he
    all_goals exact ⟨_, _, by rw [← he.1]; rfl⟩
  obtain ⟨a, w', hg⟩ := hdet
  exact hd a (ftsModeConfig (w', ftsNextMode e p.2.1 p.2.2))
    (ftsGraph_step_of_edge he hg)

/-- The FTS reactive graph has no contradictory effects at any edge or active set
(`main.tex:1045-1046`). -/
theorem ftsGraph_no_contradictory_effects : ¬ ftsGraph.HasReachableContradictoryEffect := by
  rw [ReactiveGraph.hasReachableContradictoryEffect_iff]
  rintro ⟨_, e, _, _, _, _, _, hcon⟩
  rw [ReactiveGraph.hasContradictoryEffectAt_iff] at hcon
  rcases hcon with ⟨x, hxon, hxoff⟩
  rw [ftsGraph_on_eq] at hxon
  rw [ftsGraph_off_eq] at hxoff
  cases e <;> simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false] at hxon hxoff
  · exact absurd (hxon.1.symm.trans hxoff.1) (by decide)
  · exact absurd (hxon.1.symm.trans hxoff.1) (by decide)
  · exact absurd (hxon.1.symm.trans hxoff.1) (by decide)
  · exact absurd (hxon.1.symm.trans hxoff.1) (by decide)

/-- All 7 states of the FTS reactive graph are reachable from `setup`. -/
theorem ftsGraph_all_states_reachable (w : FTSState) : ftsGraph.IsReachableState w := by
  rw [ReactiveGraph.isReachableState_iff]
  refine ⟨ftsActiveSet .both .both, (ftsGraph_canReach_iff _).mpr ⟨(w, .both, .both), ?_, rfl⟩⟩
  cases w <;> rfl

/-- All 22 edges (all 14 ground edges and all 8 hyperedges) of the FTS reactive graph are
reachable (firable). -/
theorem ftsGraph_all_edges_reachable (e : FTSEdge) : ftsGraph.IsReachableEdge e := by
  rw [ReactiveGraph.isReachableEdge_iff]
  have hsetup :
      ftsGraph.toLTS.CanReach ftsGraph.initConfig (ftsModeConfig (.setup, .both, .both)) :=
    (ftsGraph_canReach_iff _).mpr ⟨(.setup, .both, .both), rfl, rfl⟩
  have hready :
      ftsGraph.toLTS.CanReach ftsGraph.initConfig (ftsModeConfig (.ready, .both, .both)) :=
    (ftsGraph_canReach_iff _).mpr ⟨(.ready, .both, .both), rfl, rfl⟩
  have hrecv :
      ftsGraph.toLTS.CanReach ftsGraph.initConfig (ftsModeConfig (.received, .both, .both)) :=
    (ftsGraph_canReach_iff _).mpr ⟨(.received, .both, .both), rfl, rfl⟩
  have hrsafe :
      ftsGraph.toLTS.CanReach ftsGraph.initConfig (ftsModeConfig (.routedSafe, .both, .both)) :=
    (ftsGraph_canReach_iff _).mpr ⟨(.routedSafe, .both, .both), rfl, rfl⟩
  have hrunsafe :
      ftsGraph.toLTS.CanReach ftsGraph.initConfig (ftsModeConfig (.routedUnsafe, .both, .both)) :=
    (ftsGraph_canReach_iff _).mpr ⟨(.routedUnsafe, .both, .both), rfl, rfl⟩
  have hsent : ftsGraph.toLTS.CanReach ftsGraph.initConfig (ftsModeConfig (.sent, .both, .both)) :=
    (ftsGraph_canReach_iff _).mpr ⟨(.sent, .both, .both), rfl, rfl⟩
  have hsentEnc :
      ftsGraph.toLTS.CanReach ftsGraph.initConfig (ftsModeConfig (.sentEncrypt, .both, .both)) :=
    (ftsGraph_canReach_iff _).mpr ⟨(.sentEncrypt, .both, .both), rfl, rfl⟩
  cases e with
  | gSafe =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gSafe, .safe, .setup, hsetup, rfl, rfl,
      Or.inl rfl⟩
  | gUnsafe =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gUnsafe, .unsafeAct, .setup, hsetup, rfl, rfl,
      Or.inl rfl⟩
  | gEncrypt =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gEncrypt, .encrypt, .setup, hsetup, rfl, rfl,
      Or.inl rfl⟩
  | gDencrypt =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gDencrypt, .dencrypt, .setup, hsetup, rfl, rfl,
      Or.inl rfl⟩
  | gToReady =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gToReady, .dash, .ready, hsetup, rfl, rfl,
      Or.inl rfl⟩
  | gToSetup =>
    exact ⟨ftsModeConfig (.ready, .both, .both), .gToSetup, .dash, .setup, hready, rfl, rfl,
      Or.inl rfl⟩
  | gReceive =>
    exact ⟨ftsModeConfig (.ready, .both, .both), .gReceive, .receive, .received, hready, rfl, rfl,
      Or.inl rfl⟩
  | gRSafe =>
    exact ⟨ftsModeConfig (.received, .both, .both), .gRSafe, .route, .routedSafe, hrecv, rfl, rfl,
      Or.inl rfl⟩
  | gRUnsafe =>
    exact ⟨ftsModeConfig (.received, .both, .both), .gRUnsafe, .route, .routedUnsafe, hrecv, rfl,
      rfl, Or.inl rfl⟩
  | gSendSafe =>
    exact ⟨ftsModeConfig (.routedSafe, .both, .both), .gSendSafe, .send, .sent, hrsafe, rfl, rfl,
      Or.inl rfl⟩
  | gSEncrypt =>
    exact ⟨ftsModeConfig (.routedUnsafe, .both, .both), .gSEncrypt, .send, .sentEncrypt, hrunsafe,
      rfl, rfl, Or.inl rfl⟩
  | gSDencrypt =>
    exact ⟨ftsModeConfig (.routedUnsafe, .both, .both), .gSDencrypt, .send, .sent, hrunsafe, rfl,
      rfl, Or.inl rfl⟩
  | gReadySent =>
    exact ⟨ftsModeConfig (.sent, .both, .both), .gReadySent, .ready, .ready, hsent, rfl, rfl,
      Or.inl rfl⟩
  | gReadySentEnc =>
    exact ⟨ftsModeConfig (.sentEncrypt, .both, .both), .gReadySentEnc, .ready, .ready, hsentEnc,
      rfl, rfl, Or.inl rfl⟩
  | hSafeOnRSafe =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gSafe, .safe, .setup, hsetup, rfl, rfl,
      Or.inr (by simp [ftsGraph_fromStar_eq, ftsGraph_fromEdges_eq, ftsModeConfig, ftsActiveSet,
        ftsActiveBool])⟩
  | hSafeOffRUnsafe =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gSafe, .safe, .setup, hsetup, rfl, rfl,
      Or.inr (by simp [ftsGraph_fromStar_eq, ftsGraph_fromEdges_eq, ftsModeConfig, ftsActiveSet,
        ftsActiveBool])⟩
  | hUnsafeOffRSafe =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gUnsafe, .unsafeAct, .setup, hsetup, rfl, rfl,
      Or.inr (by simp [ftsGraph_fromStar_eq, ftsGraph_fromEdges_eq, ftsModeConfig, ftsActiveSet,
        ftsActiveBool])⟩
  | hUnsafeOnRUnsafe =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gUnsafe, .unsafeAct, .setup, hsetup, rfl, rfl,
      Or.inr (by simp [ftsGraph_fromStar_eq, ftsGraph_fromEdges_eq, ftsModeConfig, ftsActiveSet,
        ftsActiveBool])⟩
  | hEncOnSEnc =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gEncrypt, .encrypt, .setup, hsetup, rfl, rfl,
      Or.inr (by simp [ftsGraph_fromStar_eq, ftsGraph_fromEdges_eq, ftsModeConfig, ftsActiveSet,
        ftsActiveBool])⟩
  | hEncOffSDenc =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gEncrypt, .encrypt, .setup, hsetup, rfl, rfl,
      Or.inr (by simp [ftsGraph_fromStar_eq, ftsGraph_fromEdges_eq, ftsModeConfig, ftsActiveSet,
        ftsActiveBool])⟩
  | hDencOffSEnc =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gDencrypt, .dencrypt, .setup, hsetup, rfl, rfl,
      Or.inr (by simp [ftsGraph_fromStar_eq, ftsGraph_fromEdges_eq, ftsModeConfig, ftsActiveSet,
        ftsActiveBool])⟩
  | hDencOnSDenc =>
    exact ⟨ftsModeConfig (.setup, .both, .both), .gDencrypt, .dencrypt, .setup, hsetup, rfl, rfl,
      Or.inr (by simp [ftsGraph_fromStar_eq, ftsGraph_fromEdges_eq, ftsModeConfig, ftsActiveSet,
        ftsActiveBool])⟩

/-- Quantitative expansion ratios noted in Section 1 (`main.tex:554`): the encoded LTS of the
Appendix A FTS has more than 7x as many states (`51 > 7 * 7`) and approximately 4.6x as many edges
(`101 * 10 > 45 * 22`) as the reactive graph (7 states, 22 edges including hyperedges). -/
theorem ftsGraph_expansion_ratios :
    Nat.card { cfg // ftsGraph.toLTS.CanReach ftsGraph.initConfig cfg } > 7 * Nat.card FTSState ∧
    10 * Nat.card { t : Config FTSState FTSEdge × FTSAction × Config FTSState FTSEdge //
      ftsGraph.toLTS.CanReach ftsGraph.initConfig t.1 ∧ ftsGraph.toLTS.Tr t.1 t.2.1 t.2.2 } >
      45 * Nat.card FTSEdge := by
  have hedge : Nat.card FTSEdge = 22 := by
    rw [Nat.card_congr ftsEdgeEquivFin, Nat.card_fin]
  rw [ftsGraph_reachable_card, ftsGraph_state_count, ftsGraph_reachable_transitions_card, hedge]
  decide

end Papers.arxiv_2407_14705
