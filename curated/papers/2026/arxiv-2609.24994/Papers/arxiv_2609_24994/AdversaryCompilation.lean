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

public import Papers.arxiv_2609_24994.Defs
public import Papers.arxiv_2609_24994.Security

import PaperLib.Computability.Circuit.Defs.Combinators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Adaptive Adversary Compilation into `OracleCircuit`

This module defines fixed-width BAM wire codecs (`piFinCodec`, `bamDomCodec`, `bamDigestCodec`),
an inductive canonical-query predicate (`CanonicalQueriesAt`) for transferring bitstring PRF
security without canonicalizer circuits, and compiles arbitrary polynomial-time adaptive API
adversaries (`IsPolyTimeAdversaryFamily`) interacting with any polynomial-time oracle simulator
(`IsPolyTimeOracleSimulator`) into polynomially bounded randomized adaptive Boolean oracle-circuit
distinguishers (`Computability.IsPolyCircuitDistinguisherFamily`), supporting Section 5 and
Appendix B (`Arxiv.tex:543-563, 930-1007`) of Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha
Sankar, Oliver Kosut, and Flavio P. Calmon, *"Feedback Coding Enables Inference-Time Covert Agentic
Communication"* (`arXiv:2609.24994v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external `megatheorem` dependencies.

## Main declarations

- **Coin-stage evaluation and BAM wire codecs**:
  `evalPMF_coin_eq`, `piFinCodec`, `bamDomCodec`, and `bamDigestCodec`.
- **Canonical-query preservation over `OracleCircuit`**:
  `CanonicalQueriesAt`, `evalPMF_congr_of_canonicalQueriesAt`,
  `toDistinguisher_congr_of_canonicalQueriesAt`, `canonicalQueriesAt_liftLeft`, and
  `canonicalQueriesAt_of_queryCount_eq_zero`.
- **General adaptive adversary `OracleCircuit` compilation**:
  `IsRealizedByOracleCircuit`, `IsPolyTimeOracleSimulator`, `APIAdversaryLoopWire`,
  `compileAdversaryStep`, `compileAPIAdversary`, `canonicalQueriesAt_compileAPIAdversary`, and
  `isPolyCircuitDistinguisherFamily_runAPIAdversary`.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal

universe u₁ u₂

/-! ### 1. Coin-Stage Evaluation and Wire Codecs -/

section CodecAndWireHelpers

/-- Evaluating `OracleCircuit.coin n` pushes forward `PMF.uniformFintype (Fin n → Bool)` along
`Sum.elim v` on `ULift.{u₂} (Fin n)`. -/
theorem evalPMF_coin_eq {WDom : Type u₁} {WOut : Type u₂} {Dom Out : Type*}
    (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool)) (O : Dom → Out)
    {α : Type u₂} (n : ℕ) (v : α → Bool) :
    (Computability.OracleCircuit.coin (WDom := WDom) (WOut := WOut) n).evalPMF
        decDom encOut O v =
      (PMF.uniformFintype (Fin n → Bool)).map
        (fun r ↦ Sum.elim v (fun i : ULift.{u₂} (Fin n) ↦ r i.down)) := by
  rw [Computability.OracleCircuit.evalPMF_coin]
  let e : (Fin n → Bool) ≃ (ULift.{u₂} (Fin n) → Bool) :=
    Equiv.piCongrLeft (fun _ ↦ Bool) Equiv.ulift.symm
  have he : (PMF.uniformFintype (Fin n → Bool)).map e =
      PMF.uniformFintype (ULift.{u₂} (Fin n) → Bool) :=
    map_equiv_uniformFintype e
  rw [← he, PMF.map_comp]
  rfl

/-- Fixed-width product codec for fixed-length vector functions `Fin n → α`, concatenating `n`
copies of `c : Computability.BitCodec α` via `finProdFinEquiv`. -/
@[expose] def piFinCodec {α : Type*} (n : ℕ) (c : Computability.BitCodec α) :
    Computability.BitCodec (Fin n → α) where
  width := n * c.width
  encode f idx := c.encode (f (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
  decode w i := c.decode fun j ↦ w (finProdFinEquiv (i, j))

/-- Width of `piFinCodec n c` is `n * c.width`. -/
@[simp]
theorem width_piFinCodec {α : Type*} (n : ℕ) (c : Computability.BitCodec α) :
    (piFinCodec n c).width = n * c.width := by rfl

/-- Pointwise encoding under `piFinCodec n c`. -/
@[simp]
theorem encode_piFinCodec_apply {α : Type*} (n : ℕ) (c : Computability.BitCodec α)
    (f : Fin n → α) (idx : Fin (n * c.width)) :
    (piFinCodec n c).encode f idx =
      c.encode (f (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 := by rfl

/-- `piFinCodec n c` is globally faithful whenever `c` is globally faithful. -/
theorem isFaithful_piFinCodec {α : Type*} (n : ℕ) {c : Computability.BitCodec α}
    (hc : c.IsFaithful) : (piFinCodec n c).IsFaithful := by
  rw [Computability.BitCodec.isFaithful_iff] at hc ⊢
  intro f
  ext i
  dsimp [piFinCodec]
  have heq : (fun j : Fin c.width ↦
      c.encode (f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = c.encode (f i) := by
    ext j
    simp
  rw [heq, hc (f i)]

/-- Canonical wire codec for the finite BAM PRF domain `BAMPRFDomain Nonce X h turnBudget`,
combining `cNonce`, the `h`-token window `piFinCodec h cTok`, and unary position
`Fin turnBudget`. -/
@[expose] def bamDomCodec {Nonce X : Type*} (cNonce : Computability.BitCodec Nonce)
    (cTok : Computability.BitCodec X) (h turnBudget : ℕ) [NeZero turnBudget] :
    Computability.BitCodec (BAMPRFDomain Nonce X h turnBudget) :=
  Computability.BitCodec.prod cNonce
    (Computability.BitCodec.prod (piFinCodec h cTok) (Computability.BitCodec.fin turnBudget))

/-- Width of `bamDomCodec cNonce cTok h turnBudget`. -/
@[simp]
theorem width_bamDomCodec {Nonce X : Type*} (cNonce : Computability.BitCodec Nonce)
    (cTok : Computability.BitCodec X) (h turnBudget : ℕ) [NeZero turnBudget] :
    (bamDomCodec cNonce cTok h turnBudget).width =
      cNonce.width + (h * cTok.width + turnBudget) := by
  simp only [bamDomCodec, Computability.BitCodec.width_prod, width_piFinCodec,
    Computability.BitCodec.width_fin]

/-- `bamDomCodec` is globally faithful whenever `cNonce` and `cTok` are globally faithful. -/
theorem isFaithful_bamDomCodec {Nonce X : Type*} {cNonce : Computability.BitCodec Nonce}
    {cTok : Computability.BitCodec X} (hcN : cNonce.IsFaithful) (hcT : cTok.IsFaithful)
    (h turnBudget : ℕ) [NeZero turnBudget] :
    (bamDomCodec cNonce cTok h turnBudget).IsFaithful :=
  Computability.BitCodec.isFaithful_prod hcN
    (Computability.BitCodec.isFaithful_prod (isFaithful_piFinCodec h hcT)
      (Computability.BitCodec.isFaithful_fin turnBudget))

/-- Canonical wire codec for 3-block BAM PRF digests `(B₁ × B₂) × B₃`. -/
@[expose] def bamDigestCodec {B₁ B₂ B₃ : Type*} (cB₁ : Computability.BitCodec B₁)
    (cB₂ : Computability.BitCodec B₂) (cB₃ : Computability.BitCodec B₃) :
    Computability.BitCodec (BAMDigest B₁ B₂ B₃) :=
  Computability.BitCodec.prod (Computability.BitCodec.prod cB₁ cB₂) cB₃

/-- Width of `bamDigestCodec cB₁ cB₂ cB₃` is `cB₁.width + cB₂.width + cB₃.width`. -/
@[simp]
theorem width_bamDigestCodec {B₁ B₂ B₃ : Type*} (cB₁ : Computability.BitCodec B₁)
    (cB₂ : Computability.BitCodec B₂) (cB₃ : Computability.BitCodec B₃) :
    (bamDigestCodec cB₁ cB₂ cB₃).width = cB₁.width + cB₂.width + cB₃.width := by
  simp only [bamDigestCodec, Computability.BitCodec.width_prod]

/-- `bamDigestCodec` is globally faithful whenever `cB₁`, `cB₂`, and `cB₃` are faithful. -/
theorem isFaithful_bamDigestCodec {B₁ B₂ B₃ : Type*} {cB₁ : Computability.BitCodec B₁}
    {cB₂ : Computability.BitCodec B₂} {cB₃ : Computability.BitCodec B₃}
    (hc₁ : cB₁.IsFaithful) (hc₂ : cB₂.IsFaithful) (hc₃ : cB₃.IsFaithful) :
    (bamDigestCodec cB₁ cB₂ cB₃).IsFaithful :=
  Computability.BitCodec.isFaithful_prod (Computability.BitCodec.isFaithful_prod hc₁ hc₂) hc₃

end CodecAndWireHelpers

/-! ### 2. Canonical-Query Preservation Over `OracleCircuit` -/

section CanonicalQueries

/-- Inductive Hoare-style invariant guaranteeing that every oracle query emitted by
`P : OracleCircuit WDom WOut α β` from any `Pre`-valid input is already a canonical codeword
`encDom (decDom w) = w`, assuming oracle output wires satisfy `WOutValid`. -/
inductive CanonicalQueriesAt {Dom : Type*} {WDom : Type u₁} {WOut : Type u₂}
    (decDom : (WDom → Bool) → Dom) (encDom : Dom → (WDom → Bool))
    (WOutValid : (WOut → Bool) → Prop) :
    ∀ {α β : Type u₂}, ((α → Bool) → Prop) → ((β → Bool) → Prop) →
      Computability.OracleCircuit WDom WOut α β → Prop
  | pure {α β : Type u₂} {Pre : (α → Bool) → Prop} {Post : (β → Bool) → Prop}
      (C : BooleanCircuit.MultiCircuit α β) (hC : ∀ v, Pre v → Post (C.eval v)) :
      CanonicalQueriesAt decDom encDom WOutValid Pre Post (.pure C)
  | coin {α : Type u₂} (n : ℕ) {Pre : (α → Bool) → Prop}
      {Post : (α ⊕ ULift.{u₂} (Fin n) → Bool) → Prop}
      (hcoin : ∀ v r, Pre v → Post (Sum.elim v r)) :
      CanonicalQueriesAt decDom encDom WOutValid Pre Post (.coin n)
  | query {α : Type u₂} {Pre : (α → Bool) → Prop} {Post : (α ⊕ WOut → Bool) → Prop}
      (qCirc : BooleanCircuit.MultiCircuit α WDom)
      (hq : ∀ v, Pre v → encDom (decDom (qCirc.eval v)) = qCirc.eval v)
      (hpost : ∀ v w, Pre v → WOutValid w → Post (Sum.elim v w)) :
      CanonicalQueriesAt decDom encDom WOutValid Pre Post (.query qCirc)
  | seq {α β γ : Type u₂} {Pre : (α → Bool) → Prop} {Mid : (β → Bool) → Prop}
      {Post : (γ → Bool) → Prop}
      {P₁ : Computability.OracleCircuit WDom WOut α β}
      {P₂ : Computability.OracleCircuit WDom WOut β γ}
      (h₁ : CanonicalQueriesAt decDom encDom WOutValid Pre Mid P₁)
      (h₂ : CanonicalQueriesAt decDom encDom WOutValid Mid Post P₂) :
      CanonicalQueriesAt decDom encDom WOutValid Pre Post (.seq P₁ P₂)

private lemma pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private def sumAssocInvLocal {γ α δ : Type*} (t : γ ⊕ (α ⊕ δ)) : (γ ⊕ α) ⊕ δ :=
  t.elim (fun y ↦ Sum.inl (Sum.inl y))
    (fun xz ↦ xz.elim (fun x ↦ Sum.inl (Sum.inr x)) Sum.inr)

private lemma sum_elim_comp_sumAssocInvLocal {γ α δ : Type*}
    (g : γ → Bool) (a : α → Bool) (d : δ → Bool) :
    Sum.elim (Sum.elim g a) d ∘ sumAssocInvLocal = Sum.elim g (Sum.elim a d) := by
  ext t
  rcases t with y | (x | z) <;> rfl

private lemma liftLeft_coin_eq {WDom : Type u₁} {WOut : Type u₂} (γ α : Type u₂) (n : ℕ) :
    (Computability.OracleCircuit.coin (WDom := WDom) (WOut := WOut) (α := α) n).liftLeft γ =
      (Computability.OracleCircuit.coin n).seq
        (.pure (BooleanCircuit.MultiCircuit.relabel sumAssocInvLocal)) := by
  rfl

private lemma liftLeft_query_eq {WDom : Type u₁} {WOut : Type u₂} (γ α : Type u₂)
    (qCirc : BooleanCircuit.MultiCircuit α WDom) :
    (Computability.OracleCircuit.query (WOut := WOut) qCirc).liftLeft γ =
      (Computability.OracleCircuit.query
          ((BooleanCircuit.MultiCircuit.relabel Sum.inr).comp qCirc)).seq
        (.pure (BooleanCircuit.MultiCircuit.relabel sumAssocInvLocal)) := by
  rfl

/-- Every output wire assignment in `(P.evalPMF decDom encOut O v).support` satisfies the
postcondition `Post` whenever `Pre v` holds and `encOut` always produces `WOutValid` wires. -/
theorem mem_support_evalPMF_of_canonicalQueriesAt {Dom Out : Type*}
    {WDom : Type u₁} {WOut : Type u₂}
    {decDom : (WDom → Bool) → Dom} {encDom : Dom → (WDom → Bool)}
    {WOutValid : (WOut → Bool) → Prop} (encOut : Out → (WOut → Bool))
    (hOut : ∀ y, WOutValid (encOut y)) (O : Dom → Out) :
    ∀ {α β : Type u₂} {Pre : (α → Bool) → Prop} {Post : (β → Bool) → Prop}
      {P : Computability.OracleCircuit WDom WOut α β},
      CanonicalQueriesAt decDom encDom WOutValid Pre Post P →
      ∀ v, Pre v → ∀ w ∈ (P.evalPMF decDom encOut O v).support, Post w
  | _, _, _, _, _, .pure C hC, v, hv, w, hw => by
      simp only [Computability.OracleCircuit.evalPMF_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hw
      subst hw
      exact hC v hv
  | _, _, _, _, _, .coin n hcoin, v, hv, w, hw => by
      simp only [Computability.OracleCircuit.evalPMF_coin, PMF.mem_support_map_iff] at hw
      rcases hw with ⟨r, _, rfl⟩
      exact hcoin v r hv
  | _, _, _, _, _, .query qCirc _ hpost, v, hv, w, hw => by
      simp only [Computability.OracleCircuit.evalPMF_query, PMF.support_pure,
        Set.mem_singleton_iff] at hw
      subst hw
      exact hpost v _ hv (hOut _)
  | _, _, _, _, _, .seq h₁ h₂, v, hv, w, hw => by
      simp only [Computability.OracleCircuit.evalPMF_seq, PMF.mem_support_bind_iff] at hw
      rcases hw with ⟨u, hu, hwu⟩
      exact mem_support_evalPMF_of_canonicalQueriesAt encOut hOut O h₂ u
        (mem_support_evalPMF_of_canonicalQueriesAt encOut hOut O h₁ v hv u hu) w hwu

/-- Whenever `P` satisfies `CanonicalQueriesAt decDom encDom WOutValid Pre Post` and `O_bits` agrees
with `encOut (O_dom x)` on canonical inputs `encDom x`, evaluating `P` against `(decDom, encOut,
O_dom)` yields the identical `PMF` as evaluating `P` against raw bitstring `(id, id, O_bits)`. -/
theorem evalPMF_congr_of_canonicalQueriesAt {Dom Out : Type*}
    {WDom : Type u₁} {WOut : Type u₂}
    {decDom : (WDom → Bool) → Dom} {encDom : Dom → (WDom → Bool)}
    {WOutValid : (WOut → Bool) → Prop} (encOut : Out → (WOut → Bool))
    (hOut : ∀ y, WOutValid (encOut y))
    (O_dom : Dom → Out) (O_bits : (WDom → Bool) → (WOut → Bool))
    (hO : ∀ x, encOut (O_dom x) = O_bits (encDom x)) :
    ∀ {α β : Type u₂} {Pre : (α → Bool) → Prop} {Post : (β → Bool) → Prop}
      {P : Computability.OracleCircuit WDom WOut α β},
      CanonicalQueriesAt decDom encDom WOutValid Pre Post P →
      ∀ v, Pre v → P.evalPMF decDom encOut O_dom v = P.evalPMF id id O_bits v
  | _, _, _, _, _, .pure C _, _, _ => by simp only [Computability.OracleCircuit.evalPMF_pure]
  | _, _, _, _, _, .coin n _, _, _ => by simp only [Computability.OracleCircuit.evalPMF_coin]
  | _, _, _, _, _, .query qCirc hq _, v, hv => by
      simp only [Computability.OracleCircuit.evalPMF_query, id_eq]
      rw [hO, hq v hv]
  | _, _, _, _, _, .seq h₁ h₂, v, hv => by
      rw [Computability.OracleCircuit.evalPMF_seq, Computability.OracleCircuit.evalPMF_seq,
        evalPMF_congr_of_canonicalQueriesAt encOut hOut O_dom O_bits hO h₁ v hv]
      refine pmf_bind_congr_support _ fun u hu ↦ ?_
      rw [← evalPMF_congr_of_canonicalQueriesAt encOut hOut O_dom O_bits hO h₁ v hv] at hu
      exact evalPMF_congr_of_canonicalQueriesAt encOut hOut O_dom O_bits hO h₂ u
        (mem_support_evalPMF_of_canonicalQueriesAt encOut hOut O_dom h₁ v hv u hu)

/-- Closed `toDistinguisher` congruence corollary of `evalPMF_congr_of_canonicalQueriesAt`. -/
theorem toDistinguisher_congr_of_canonicalQueriesAt {Dom Out : Type*}
    {WDom : Type u₁} {WOut : Type u₂}
    {decDom : (WDom → Bool) → Dom} {encDom : Dom → (WDom → Bool)}
    {WOutValid : (WOut → Bool) → Prop} (encOut : Out → (WOut → Bool))
    (hOut : ∀ y, WOutValid (encOut y))
    (O_dom : Dom → Out) (O_bits : (WDom → Bool) → (WOut → Bool))
    (hO : ∀ x, encOut (O_dom x) = O_bits (encDom x))
    {Post : (PUnit.{u₂ + 1} → Bool) → Prop}
    {P : Computability.OracleCircuit WDom WOut PEmpty.{u₂ + 1} PUnit.{u₂ + 1}}
    (hP : CanonicalQueriesAt decDom encDom WOutValid (fun _ ↦ True) Post P) :
    P.toDistinguisher decDom encOut O_dom = P.toDistinguisher id id O_bits := by
  rw [Computability.OracleCircuit.toDistinguisher_def,
    Computability.OracleCircuit.toDistinguisher_def,
    evalPMF_congr_of_canonicalQueriesAt encOut hOut O_dom O_bits hO hP PEmpty.elim trivial]

/-- Zero-query `OracleCircuit`s satisfy `CanonicalQueriesAt` whenever `Pre` implies `Post`
for all `True → True`-style invariants. -/
theorem canonicalQueriesAt_of_queryCount_eq_zero {Dom : Type*} {WDom : Type u₁} {WOut : Type u₂}
    (decDom : (WDom → Bool) → Dom) (encDom : Dom → (WDom → Bool))
    (WOutValid : (WOut → Bool) → Prop) :
    ∀ {α β : Type u₂} (P : Computability.OracleCircuit WDom WOut α β),
      P.queryCount = 0 →
      CanonicalQueriesAt decDom encDom WOutValid (fun _ ↦ True) (fun _ ↦ True) P
  | _, _, .pure C, _ => CanonicalQueriesAt.pure C (fun _ _ ↦ trivial)
  | _, _, .coin n, _ => CanonicalQueriesAt.coin n (fun _ _ _ ↦ trivial)
  | _, _, .query _, hq => by
      rw [Computability.OracleCircuit.queryCount_query] at hq
      exact absurd hq Nat.one_ne_zero
  | _, _, .seq P₁ P₂, hq => by
      have h12 := Nat.add_eq_zero_iff.mp (by simpa using hq)
      exact CanonicalQueriesAt.seq
        (canonicalQueriesAt_of_queryCount_eq_zero decDom encDom WOutValid P₁ h12.1)
        (canonicalQueriesAt_of_queryCount_eq_zero decDom encDom WOutValid P₂ h12.2)

/-- `OracleCircuit.liftLeft γ` lifts `CanonicalQueriesAt` while preserving any invariant `G` on the
passive left wires `γ`. -/
theorem canonicalQueriesAt_liftLeft {Dom : Type*} {WDom : Type u₁} {WOut : Type u₂}
    {decDom : (WDom → Bool) → Dom} {encDom : Dom → (WDom → Bool)}
    {WOutValid : (WOut → Bool) → Prop} (γ : Type u₂) (G : (γ → Bool) → Prop)
    {α β : Type u₂} {Pre : (α → Bool) → Prop} {Post : (β → Bool) → Prop}
    {P : Computability.OracleCircuit WDom WOut α β}
    (h : CanonicalQueriesAt decDom encDom WOutValid Pre Post P) :
    CanonicalQueriesAt decDom encDom WOutValid
      (fun v ↦ G (v ∘ Sum.inl) ∧ Pre (v ∘ Sum.inr))
      (fun w ↦ G (w ∘ Sum.inl) ∧ Post (w ∘ Sum.inr)) (P.liftLeft γ) := by
  induction h with
  | @pure α β Pre Post C hC =>
      change CanonicalQueriesAt decDom encDom WOutValid
        (fun v ↦ G (v ∘ Sum.inl) ∧ Pre (v ∘ Sum.inr))
        (fun w ↦ G (w ∘ Sum.inl) ∧ Post (w ∘ Sum.inr))
        (.pure ((BooleanCircuit.MultiCircuit.id γ).par C))
      refine CanonicalQueriesAt.pure _ fun v hv ↦ ?_
      have hv_eq : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (x | y) <;> rfl
      rw [hv_eq, BooleanCircuit.MultiCircuit.eval_par, BooleanCircuit.MultiCircuit.eval_id]
      exact ⟨hv.1, hC _ hv.2⟩
  | @coin α n Pre Post hcoin =>
      rw [liftLeft_coin_eq]
      refine CanonicalQueriesAt.seq (Mid := fun w ↦
          G (w ∘ Sum.inl ∘ Sum.inl) ∧ Pre (w ∘ Sum.inl ∘ Sum.inr))
        (CanonicalQueriesAt.coin n fun v _ hv ↦ hv)
        (CanonicalQueriesAt.pure _ fun w hw ↦ ?_)
      have hw_eq : w = Sum.elim (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr))
          (w ∘ Sum.inr) := by
        ext ((x | y) | z) <;> rfl
      rw [BooleanCircuit.MultiCircuit.eval_relabel]
      change G ((w ∘ sumAssocInvLocal) ∘ Sum.inl) ∧ Post ((w ∘ sumAssocInvLocal) ∘ Sum.inr)
      rw [hw_eq, sum_elim_comp_sumAssocInvLocal]
      exact ⟨hw.1, hcoin _ _ hw.2⟩
  | @query α Pre Post qCirc hq hpost =>
      rw [liftLeft_query_eq]
      refine CanonicalQueriesAt.seq (Mid := fun w ↦
          G (w ∘ Sum.inl ∘ Sum.inl) ∧ Pre (w ∘ Sum.inl ∘ Sum.inr) ∧ WOutValid (w ∘ Sum.inr))
        (CanonicalQueriesAt.query _
          (fun v hv ↦ by
            simp only [BooleanCircuit.MultiCircuit.eval_comp,
              BooleanCircuit.MultiCircuit.eval_relabel]
            exact hq _ hv.2)
          (fun v w hv hw ↦ ⟨hv.1, hv.2, hw⟩))
        (CanonicalQueriesAt.pure _ fun w hw ↦ ?_)
      have hw_eq : w = Sum.elim (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr))
          (w ∘ Sum.inr) := by
        ext ((x | y) | z) <;> rfl
      rw [BooleanCircuit.MultiCircuit.eval_relabel]
      change G ((w ∘ sumAssocInvLocal) ∘ Sum.inl) ∧ Post ((w ∘ sumAssocInvLocal) ∘ Sum.inr)
      rw [hw_eq, sum_elim_comp_sumAssocInvLocal]
      exact ⟨hw.1, hpost _ _ hw.2.1 hw.2.2⟩
  | seq _ _ ih₁ ih₂ =>
      exact CanonicalQueriesAt.seq ih₁ ih₂

end CanonicalQueries

/-! ### 3. General Adaptive Adversary Compilation into `OracleCircuit` -/

section GeneralAdversaryCompilation

/-- Exact `PMF` semantics and canonical-wire invariant for a randomized `OracleCircuit`
implementing a query responder `simOracle : (Dom → Out) → Prompt → Msg → PMF Obs` over wire
codecs `(cPrompt, cMsg, cObs)`. -/
@[expose] def IsRealizedByOracleCircuit {Dom Out Prompt Msg Obs : Type*}
    {WDom : Type u₁} {WOut : Type u₂}
    (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool))
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cObs : Computability.BitCodec Obs)
    (simOracle : (Dom → Out) → Prompt → Msg → PMF Obs)
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin cPrompt.width ⊕ Fin cMsg.width)) (ULift.{u₂} (Fin cObs.width))) : Prop :=
  (∀ (O : Dom → Out) (ρ : Prompt) (m : Msg),
    (simCirc.evalPMF decDom encOut O
      (fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down)).map
        (fun w ↦ cObs.decode (fun j ↦ w ⟨j⟩)) = simOracle O ρ m) ∧
  (∀ (O : Dom → Out) (ρ : Prompt) (m : Msg) (w : ULift.{u₂} (Fin cObs.width) → Bool),
    w ∈ (simCirc.evalPMF decDom encOut O
      (fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down)).support →
      cObs.encode (cObs.decode (fun j ↦ w ⟨j⟩)) = fun j ↦ w ⟨j⟩)

/-- Definitional unfolding of `IsRealizedByOracleCircuit`. -/
theorem isRealizedByOracleCircuit_def {Dom Out Prompt Msg Obs : Type*}
    {WDom : Type u₁} {WOut : Type u₂}
    (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool))
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cObs : Computability.BitCodec Obs)
    (simOracle : (Dom → Out) → Prompt → Msg → PMF Obs)
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin cPrompt.width ⊕ Fin cMsg.width)) (ULift.{u₂} (Fin cObs.width))) :
    IsRealizedByOracleCircuit decDom encOut cPrompt cMsg cObs simOracle simCirc =
      ((∀ (O : Dom → Out) (ρ : Prompt) (m : Msg),
        (simCirc.evalPMF decDom encOut O
          (fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down)).map
            (fun w ↦ cObs.decode (fun j ↦ w ⟨j⟩)) = simOracle O ρ m) ∧
      (∀ (O : Dom → Out) (ρ : Prompt) (m : Msg) (w : ULift.{u₂} (Fin cObs.width) → Bool),
        w ∈ (simCirc.evalPMF decDom encOut O
          (fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down)).support →
          cObs.encode (cObs.decode (fun j ↦ w ⟨j⟩)) = fun j ↦ w ⟨j⟩)) := by rfl

/-- Polynomial-size family of adaptive oracle circuits realizing a query simulator
`simOracle lam O : Prompt lam → Msg lam → PMF (Obs lam)`. -/
def IsPolyTimeOracleSimulator {Dom Out Prompt Msg Obs : ℕ → Type*}
    {WDom : ℕ → Type u₁} {WOut : ℕ → Type u₂}
    [∀ lam, Fintype (WDom lam)] [∀ lam, Fintype (WOut lam)]
    (decDom : ∀ lam, (WDom lam → Bool) → Dom lam)
    (encOut : ∀ lam, Out lam → (WOut lam → Bool))
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (Msg lam))
    (cObs : ∀ lam, Computability.BitCodec (Obs lam))
    (simOracle : ∀ lam, (Dom lam → Out lam) → Prompt lam → Msg lam → PMF (Obs lam)) : Prop :=
  Computability.IsPolyBounded (fun lam ↦ Fintype.card (WDom lam)) ∧
  Computability.IsPolyBounded (fun lam ↦ Fintype.card (WOut lam)) ∧
  ∃ simCirc : ∀ lam, Computability.OracleCircuit (WDom lam) (WOut lam)
      (ULift.{u₂} (Fin (cPrompt lam).width ⊕ Fin (cMsg lam).width))
      (ULift.{u₂} (Fin (cObs lam).width)),
    Computability.IsPolyBounded (fun lam ↦ (simCirc lam).gateCount) ∧
    Computability.IsPolyBounded (fun lam ↦ (simCirc lam).queryCount) ∧
    Computability.IsPolyBounded (fun lam ↦ (simCirc lam).coinCount) ∧
    ∀ lam, IsRealizedByOracleCircuit (decDom lam) (encOut lam)
      (cPrompt lam) (cMsg lam) (cObs lam) (simOracle lam) (simCirc lam)

/-- Definitional unfolding of `IsPolyTimeOracleSimulator`. -/
theorem isPolyTimeOracleSimulator_def {Dom Out Prompt Msg Obs : ℕ → Type*}
    {WDom : ℕ → Type u₁} {WOut : ℕ → Type u₂}
    [∀ lam, Fintype (WDom lam)] [∀ lam, Fintype (WOut lam)]
    (decDom : ∀ lam, (WDom lam → Bool) → Dom lam)
    (encOut : ∀ lam, Out lam → (WOut lam → Bool))
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (Msg lam))
    (cObs : ∀ lam, Computability.BitCodec (Obs lam))
    (simOracle : ∀ lam, (Dom lam → Out lam) → Prompt lam → Msg lam → PMF (Obs lam)) :
    IsPolyTimeOracleSimulator decDom encOut cPrompt cMsg cObs simOracle =
      (Computability.IsPolyBounded (fun lam ↦ Fintype.card (WDom lam)) ∧
      Computability.IsPolyBounded (fun lam ↦ Fintype.card (WOut lam)) ∧
      ∃ simCirc : ∀ lam, Computability.OracleCircuit (WDom lam) (WOut lam)
          (ULift.{u₂} (Fin (cPrompt lam).width ⊕ Fin (cMsg lam).width))
          (ULift.{u₂} (Fin (cObs lam).width)),
        Computability.IsPolyBounded (fun lam ↦ (simCirc lam).gateCount) ∧
        Computability.IsPolyBounded (fun lam ↦ (simCirc lam).queryCount) ∧
        Computability.IsPolyBounded (fun lam ↦ (simCirc lam).coinCount) ∧
        ∀ lam, IsRealizedByOracleCircuit (decDom lam) (encOut lam)
          (cPrompt lam) (cMsg lam) (cObs lam) (simOracle lam) (simCirc lam)) := by rfl

/-- Loop wire alphabet threading `(halted, haltBit, mem)` across adaptive adversary steps. -/
abbrev APIAdversaryLoopWire (wMem : ℕ) : Type u₂ :=
  PUnit.{u₂ + 1} ⊕ (PUnit.{u₂ + 1} ⊕ ULift.{u₂} (Fin wMem))

private def evalQWireCirc {wPrompt wMsg wMem queryCoins : ℕ}
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem)) :
    BooleanCircuit.MultiCircuit
      (APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (Fin queryCoins))
      (APIQueryWire wPrompt wMsg wMem) :=
  (BooleanCircuit.MultiCircuit.ofWireMap fun
    | Sum.inl i => .input (Sum.inl (Sum.inr (Sum.inr ⟨i⟩)))
    | Sum.inr j => .input (Sum.inr ⟨j⟩)).comp queryCirc

private noncomputable def advStage2Circ {wPrompt wMsg wMem queryCoins : ℕ}
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem)) :
    BooleanCircuit.MultiCircuit
      (APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (Fin queryCoins))
      ((APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (APIQueryWire wPrompt wMsg wMem)) ⊕
        ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) :=
  let S₂ := APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (APIQueryWire wPrompt wMsg wMem)
  let lq : BooleanCircuit.MultiCircuit
      (APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (Fin queryCoins)) S₂ :=
    (BooleanCircuit.MultiCircuit.relabel Sum.inl).pair
      ((evalQWireCirc.{u₂} queryCirc).comp (BooleanCircuit.MultiCircuit.relabel ULift.down))
  let rawPM : BooleanCircuit.MultiCircuit S₂ (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) :=
    BooleanCircuit.MultiCircuit.relabel fun
      | ⟨Sum.inl i⟩ => Sum.inr ⟨Sum.inr (Sum.inr (Sum.inl i))⟩
      | ⟨Sum.inr j⟩ => Sum.inr ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))⟩
  let cond : BooleanCircuit.Circuit S₂ :=
    (BooleanCircuit.Circuit.var (Sum.inl (Sum.inl PUnit.unit))).compl.inf
      (BooleanCircuit.Circuit.var (Sum.inr ⟨Sum.inl ()⟩))
  let muxPM := BooleanCircuit.MultiCircuit.mux cond rawPM
    (BooleanCircuit.MultiCircuit.constBool
      (fun k : ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg) ↦ Sum.elim defP defM k.down))
  let copyAndExt := (BooleanCircuit.MultiCircuit.id S₂).pair muxPM
  lq.comp copyAndExt

private lemma size_advStage2Circ {wPrompt wMsg wMem queryCoins : ℕ}
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem)) :
    (advStage2Circ.{u₂} defP defM queryCirc).size =
      queryCirc.size + (2 + 4 * (wPrompt + wMsg)) := by
  have hcard : Fintype.card (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) = wPrompt + wMsg := by
    simp [Fintype.card_ulift, Fintype.card_sum, Fintype.card_fin]
  simp only [advStage2Circ, evalQWireCirc, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_relabel,
    BooleanCircuit.MultiCircuit.size_id, BooleanCircuit.MultiCircuit.size_mux,
    BooleanCircuit.MultiCircuit.size_constBool, BooleanCircuit.MultiCircuit.size_ofWireMap,
    BooleanCircuit.Circuit.size_inf, BooleanCircuit.Circuit.size_compl,
    BooleanCircuit.Circuit.size_var, hcard]
  omega

private noncomputable def advStage5Circ {wPrompt wMsg wObs wMem obsCoins : ℕ}
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem)) :
    BooleanCircuit.MultiCircuit
      (((APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (APIQueryWire wPrompt wMsg wMem)) ⊕
        ULift.{u₂} (Fin wObs)) ⊕ ULift.{u₂} (Fin obsCoins))
      (APIAdversaryLoopWire.{u₂} wMem) :=
  let S := ((APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (APIQueryWire wPrompt wMsg wMem)) ⊕
    ULift.{u₂} (Fin wObs)) ⊕ ULift.{u₂} (Fin obsCoins)
  let oldL : BooleanCircuit.MultiCircuit S (APIAdversaryLoopWire.{u₂} wMem) :=
    BooleanCircuit.MultiCircuit.relabel fun x ↦ Sum.inl (Sum.inl (Sum.inl x))
  let haltL : BooleanCircuit.MultiCircuit S (APIAdversaryLoopWire.{u₂} wMem) :=
    BooleanCircuit.MultiCircuit.ofWireMap fun
      | Sum.inl PUnit.unit => .const true
      | Sum.inr (Sum.inl PUnit.unit) =>
          .input (Sum.inl (Sum.inl (Sum.inr ⟨Sum.inr (Sum.inl ())⟩)))
      | Sum.inr (Sum.inr ⟨i⟩) => .input (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨i⟩)))))
  let obsIn : BooleanCircuit.MultiCircuit S ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) :=
    BooleanCircuit.MultiCircuit.ofWireMap fun
      | Sum.inl (Sum.inl i) =>
          .input (Sum.inl (Sum.inl (Sum.inr ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))⟩)))
      | Sum.inl (Sum.inr j) => .input (Sum.inl (Sum.inr ⟨j⟩))
      | Sum.inr k => .input (Sum.inr ⟨k⟩)
  let newMem := obsIn.comp obsCirc
  let wrapCont : BooleanCircuit.MultiCircuit (S ⊕ Fin wMem) (APIAdversaryLoopWire.{u₂} wMem) :=
    BooleanCircuit.MultiCircuit.ofWireMap fun
      | Sum.inl PUnit.unit => .const false
      | Sum.inr (Sum.inl PUnit.unit) =>
          .input (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl PUnit.unit))))))
      | Sum.inr (Sum.inr ⟨i⟩) => .input (Sum.inr i)
  let contL := ((BooleanCircuit.MultiCircuit.id S).pair newMem).comp wrapCont
  let activeMux := BooleanCircuit.MultiCircuit.mux
    (BooleanCircuit.Circuit.var (Sum.inl (Sum.inl (Sum.inr ⟨Sum.inl ()⟩)))) contL haltL
  BooleanCircuit.MultiCircuit.mux
    (BooleanCircuit.Circuit.var (Sum.inl (Sum.inl (Sum.inl (Sum.inl PUnit.unit)))))
    oldL activeMux

private lemma size_advStage5Circ {wPrompt wMsg wObs wMem obsCoins : ℕ}
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem)) :
    (advStage5Circ.{u₂} (wPrompt := wPrompt) (wMsg := wMsg) obsCirc).size =
      obsCirc.size + 8 * (2 + wMem) := by
  have hcard : Fintype.card (APIAdversaryLoopWire.{u₂} wMem) = 2 + wMem := by
    simp [Fintype.card_sum, Fintype.card_ulift, Fintype.card_fin]; omega
  simp only [advStage5Circ, BooleanCircuit.MultiCircuit.size_mux,
    BooleanCircuit.MultiCircuit.size_relabel, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_id,
    BooleanCircuit.MultiCircuit.size_ofWireMap, BooleanCircuit.Circuit.size_var, hcard]
  omega

/-- Single adaptive adversary query step compiled against an oracle simulator circuit `simCirc`. -/
noncomputable def compileAdversaryStep {WDom : Type u₁} {WOut : Type u₂}
    {wPrompt wMsg wObs wMem : ℕ} (queryCoins obsCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem)) :
    Computability.OracleCircuit WDom WOut
      (APIAdversaryLoopWire.{u₂} wMem) (APIAdversaryLoopWire.{u₂} wMem) :=
  let s1 := Computability.OracleCircuit.coin (WDom := WDom) (WOut := WOut)
    (α := APIAdversaryLoopWire.{u₂} wMem) queryCoins
  let s2 := Computability.OracleCircuit.pure (WDom := WDom) (WOut := WOut)
    (advStage2Circ.{u₂} defP defM queryCirc)
  let s3 := simCirc.liftLeft
    (APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (APIQueryWire wPrompt wMsg wMem))
  let s4 := Computability.OracleCircuit.coin (WDom := WDom) (WOut := WOut)
    (α := (APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (APIQueryWire wPrompt wMsg wMem)) ⊕
      ULift.{u₂} (Fin wObs)) obsCoins
  let s5 := Computability.OracleCircuit.pure (WDom := WDom) (WOut := WOut)
    (advStage5Circ.{u₂} obsCirc)
  (((s1.seq s2).seq s3).seq s4).seq s5

private noncomputable def compileAdversaryFinish {WDom : Type u₁} {WOut : Type u₂} {wMem : ℕ}
    (finCoins : ℕ)
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1}) :
    Computability.OracleCircuit WDom WOut (APIAdversaryLoopWire.{u₂} wMem) PUnit.{u₂ + 1} :=
  let s1 := Computability.OracleCircuit.coin (WDom := WDom) (WOut := WOut)
    (α := APIAdversaryLoopWire.{u₂} wMem) finCoins
  let finIn : BooleanCircuit.MultiCircuit
      (APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (Fin finCoins)) (Fin wMem ⊕ Fin finCoins) :=
    BooleanCircuit.MultiCircuit.ofWireMap fun
      | Sum.inl i => .input (Sum.inl (Sum.inr (Sum.inr ⟨i⟩)))
      | Sum.inr k => .input (Sum.inr ⟨k⟩)
  let finOut : BooleanCircuit.MultiCircuit
      (APIAdversaryLoopWire.{u₂} wMem ⊕ ULift.{u₂} (Fin finCoins)) PUnit.{u₂ + 1} :=
    (finIn.comp finCirc).comp
      (BooleanCircuit.MultiCircuit.relabel fun (_ : PUnit.{u₂ + 1}) ↦ PUnit.unit)
  let outMux := BooleanCircuit.MultiCircuit.mux
    (BooleanCircuit.Circuit.var (Sum.inl (Sum.inl PUnit.unit)))
    (BooleanCircuit.MultiCircuit.relabel
      (fun (_ : PUnit.{u₂ + 1}) ↦ Sum.inl (Sum.inr (Sum.inl PUnit.unit))))
    finOut
  s1.seq (Computability.OracleCircuit.pure outMux)

private noncomputable def compileAdversaryLoop {WDom : Type u₁} {WOut : Type u₂}
    {wPrompt wMsg wObs wMem : ℕ} (queryCoins obsCoins finCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1}) :
    ℕ → Computability.OracleCircuit WDom WOut (APIAdversaryLoopWire.{u₂} wMem) PUnit.{u₂ + 1}
  | 0 => compileAdversaryFinish finCoins finCirc
  | q + 1 =>
      (compileAdversaryStep queryCoins obsCoins defP defM queryCirc simCirc obsCirc).seq
        (compileAdversaryLoop queryCoins obsCoins finCoins defP defM
          queryCirc simCirc obsCirc finCirc q)

private def compileAdversaryInit {WDom : Type u₁} {WOut : Type u₂} {wMem : ℕ} (initCoins : ℕ)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin wMem)) :
    Computability.OracleCircuit WDom WOut PEmpty.{u₂ + 1} (APIAdversaryLoopWire.{u₂} wMem) :=
  let s1 := Computability.OracleCircuit.coin (WDom := WDom) (WOut := WOut)
    (α := PEmpty.{u₂ + 1}) initCoins
  let extInit : BooleanCircuit.MultiCircuit
      (PEmpty.{u₂ + 1} ⊕ ULift.{u₂} (Fin initCoins)) (Fin initCoins) :=
    BooleanCircuit.MultiCircuit.relabel (fun k ↦ Sum.inr ⟨k⟩)
  let wrapInit : BooleanCircuit.MultiCircuit (Fin wMem) (APIAdversaryLoopWire.{u₂} wMem) :=
    BooleanCircuit.MultiCircuit.ofWireMap fun
      | Sum.inl PUnit.unit => .const false
      | Sum.inr (Sum.inl PUnit.unit) => .const false
      | Sum.inr (Sum.inr ⟨i⟩) => .input i
  s1.seq (Computability.OracleCircuit.pure ((extInit.comp initCirc).comp wrapInit))

/-- Compiles a `q`-query circuit-realized `APIAdversary` together with a simulator oracle circuit
`simCirc` into a closed `OracleCircuit WDom WOut PEmpty.{u₂ + 1} PUnit.{u₂ + 1}`. -/
noncomputable def compileAPIAdversary {WDom : Type u₁} {WOut : Type u₂}
    {wPrompt wMsg wObs wMem : ℕ} (q : ℕ) (initCoins queryCoins obsCoins finCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin wMem))
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1}) :
    Computability.OracleCircuit WDom WOut PEmpty.{u₂ + 1} PUnit.{u₂ + 1} :=
  (compileAdversaryInit initCoins initCirc).seq
    (compileAdversaryLoop queryCoins obsCoins finCoins defP defM
      queryCirc simCirc obsCirc finCirc q)

private def mkLoopWire {wMem : ℕ} (halted haltBit : Bool) (memW : Fin wMem → Bool) :
    APIAdversaryLoopWire.{u₂} wMem → Bool
  | Sum.inl PUnit.unit => halted
  | Sum.inr (Sum.inl PUnit.unit) => haltBit
  | Sum.inr (Sum.inr ⟨i⟩) => memW i

@[simp]
private lemma mkLoopWire_halted {wMem : ℕ} (halted haltBit : Bool) (memW : Fin wMem → Bool) :
    mkLoopWire.{u₂} halted haltBit memW (Sum.inl PUnit.unit) = halted := rfl

@[simp]
private lemma mkLoopWire_haltBit {wMem : ℕ} (halted haltBit : Bool) (memW : Fin wMem → Bool) :
    mkLoopWire.{u₂} halted haltBit memW (Sum.inr (Sum.inl PUnit.unit)) = haltBit := rfl

@[simp]
private lemma mkLoopWire_mem {wMem : ℕ} (halted haltBit : Bool) (memW : Fin wMem → Bool)
    (i : Fin wMem) :
    mkLoopWire.{u₂} halted haltBit memW (Sum.inr (Sum.inr ⟨i⟩)) = memW i := rfl

private lemma gateCount_compileAdversaryStep {WDom : Type u₁} {WOut : Type u₂}
    {wPrompt wMsg wObs wMem : ℕ} (queryCoins obsCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem)) :
    (compileAdversaryStep queryCoins obsCoins defP defM queryCirc simCirc obsCirc).gateCount =
      queryCirc.size + (2 + 4 * (wPrompt + wMsg)) + simCirc.gateCount + obsCirc.size +
        8 * (2 + wMem) := by
  simp only [compileAdversaryStep, Computability.OracleCircuit.gateCount_seq,
    Computability.OracleCircuit.gateCount_coin, Computability.OracleCircuit.gateCount_pure,
    Computability.OracleCircuit.gateCount_liftLeft, size_advStage2Circ, size_advStage5Circ]
  omega

private lemma gateCount_compileAdversaryFinish {WDom : Type u₁} {WOut : Type u₂} {wMem : ℕ}
    (finCoins : ℕ)
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1}) :
    (compileAdversaryFinish (WDom := WDom) (WOut := WOut) finCoins finCirc).gateCount =
      finCirc.size + 4 := by
  simp only [compileAdversaryFinish, Computability.OracleCircuit.gateCount_seq,
    Computability.OracleCircuit.gateCount_coin, Computability.OracleCircuit.gateCount_pure,
    BooleanCircuit.MultiCircuit.size_mux, BooleanCircuit.Circuit.size_var,
    BooleanCircuit.MultiCircuit.size_relabel, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofWireMap, Fintype.card_punit]
  omega

/-- De Morgan gate count of `compileAPIAdversary`. -/
theorem gateCount_compileAPIAdversary {WDom : Type u₁} {WOut : Type u₂}
    {wPrompt wMsg wObs wMem : ℕ} (q : ℕ) (initCoins queryCoins obsCoins finCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin wMem))
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1}) :
    (compileAPIAdversary q initCoins queryCoins obsCoins finCoins defP defM
        initCirc queryCirc simCirc obsCirc finCirc).gateCount =
      initCirc.size +
        q * (queryCirc.size + (2 + 4 * (wPrompt + wMsg)) + simCirc.gateCount + obsCirc.size +
          8 * (2 + wMem)) +
        (finCirc.size + 4) := by
  have hinit : (compileAdversaryInit (WDom := WDom) (WOut := WOut)
      initCoins initCirc).gateCount = initCirc.size := by
    rw [compileAdversaryInit]
    simp
  have hloop : ∀ q',
      (compileAdversaryLoop queryCoins obsCoins finCoins defP defM
          queryCirc simCirc obsCirc finCirc q').gateCount =
        q' * (queryCirc.size + (2 + 4 * (wPrompt + wMsg)) + simCirc.gateCount + obsCirc.size +
          8 * (2 + wMem)) + (finCirc.size + 4) := by
    intro q'
    induction q' with
    | zero =>
      rw [compileAdversaryLoop, gateCount_compileAdversaryFinish]
      ring
    | succ q' ih =>
      rw [compileAdversaryLoop, Computability.OracleCircuit.gateCount_seq,
        gateCount_compileAdversaryStep, ih]
      ring
  rw [compileAPIAdversary, Computability.OracleCircuit.gateCount_seq, hinit, hloop]
  ring

/-- Oracle query count of `compileAPIAdversary`. -/
theorem queryCount_compileAPIAdversary {WDom : Type u₁} {WOut : Type u₂}
    {wPrompt wMsg wObs wMem : ℕ} (q : ℕ) (initCoins queryCoins obsCoins finCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin wMem))
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1}) :
    (compileAPIAdversary q initCoins queryCoins obsCoins finCoins defP defM
        initCirc queryCirc simCirc obsCirc finCirc).queryCount =
      q * simCirc.queryCount := by
  have hloop : ∀ q',
      (compileAdversaryLoop queryCoins obsCoins finCoins defP defM
          queryCirc simCirc obsCirc finCirc q').queryCount =
        q' * simCirc.queryCount := by
    intro q'
    induction q' with
    | zero => simp [compileAdversaryLoop, compileAdversaryFinish]
    | succ q' ih =>
      simp only [compileAdversaryLoop, compileAdversaryStep,
        Computability.OracleCircuit.queryCount_seq, Computability.OracleCircuit.queryCount_coin,
        Computability.OracleCircuit.queryCount_pure,
        Computability.OracleCircuit.queryCount_liftLeft, ih]
      ring
  simp [compileAPIAdversary, compileAdversaryInit, hloop]

/-- Coin count of `compileAPIAdversary`. -/
theorem coinCount_compileAPIAdversary {WDom : Type u₁} {WOut : Type u₂}
    {wPrompt wMsg wObs wMem : ℕ} (q : ℕ) (initCoins queryCoins obsCoins finCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin wMem))
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1}) :
    (compileAPIAdversary q initCoins queryCoins obsCoins finCoins defP defM
        initCirc queryCirc simCirc obsCirc finCirc).coinCount =
      initCoins + q * (queryCoins + simCirc.coinCount + obsCoins) + finCoins := by
  have hloop : ∀ q',
      (compileAdversaryLoop queryCoins obsCoins finCoins defP defM
          queryCirc simCirc obsCirc finCirc q').coinCount =
        q' * (queryCoins + simCirc.coinCount + obsCoins) + finCoins := by
    intro q'
    induction q' with
    | zero => simp [compileAdversaryLoop, compileAdversaryFinish]
    | succ q' ih =>
      simp only [compileAdversaryLoop, compileAdversaryStep,
        Computability.OracleCircuit.coinCount_seq, Computability.OracleCircuit.coinCount_coin,
        Computability.OracleCircuit.coinCount_pure,
        Computability.OracleCircuit.coinCount_liftLeft, ih]
      ring
  simp [compileAPIAdversary, compileAdversaryInit, hloop]
  ring

private lemma eval_evalQWireCirc {wPrompt wMsg wMem queryCoins : ℕ}
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (v : APIAdversaryLoopWire.{u₂} wMem → Bool) (r : Fin queryCoins → Bool) :
    (evalQWireCirc.{u₂} queryCirc).eval
        (Sum.elim v (fun k : ULift.{u₂} (Fin queryCoins) ↦ r k.down)) =
      queryCirc.eval (Sum.elim (fun i ↦ v (Sum.inr (Sum.inr ⟨i⟩))) r) := by
  rw [evalQWireCirc, BooleanCircuit.MultiCircuit.eval_comp]
  congr 1
  ext (i | j) <;> simp

private lemma eval_advStage2Circ {wPrompt wMsg wMem queryCoins : ℕ}
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (v : APIAdversaryLoopWire.{u₂} wMem → Bool) (r : Fin queryCoins → Bool) :
    (advStage2Circ.{u₂} defP defM queryCirc).eval
        (Sum.elim v (fun k : ULift.{u₂} (Fin queryCoins) ↦ r k.down)) =
      let qw := queryCirc.eval (Sum.elim (fun i ↦ v (Sum.inr (Sum.inr ⟨i⟩))) r)
      Sum.elim (Sum.elim v (fun k : ULift.{u₂} (APIQueryWire wPrompt wMsg wMem) ↦ qw k.down))
        (fun k : ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg) ↦
          if !v (Sum.inl PUnit.unit) && qw (Sum.inl ()) then
            Sum.elim (fun i ↦ qw (Sum.inr (Sum.inr (Sum.inl i))))
              (fun j ↦ qw (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) k.down
          else Sum.elim defP defM k.down) := by
  have hmin_compl : ∀ a b : Bool, min aᶜ b = (!a && b) := by
    intro a b; cases a <;> cases b <;> rfl
  simp only [advStage2Circ, BooleanCircuit.MultiCircuit.eval_comp,
    BooleanCircuit.MultiCircuit.eval_pair, BooleanCircuit.MultiCircuit.eval_relabel,
    BooleanCircuit.MultiCircuit.eval_id, BooleanCircuit.MultiCircuit.eval_mux,
    BooleanCircuit.MultiCircuit.eval_constBool, BooleanCircuit.Circuit.eval_inf,
    BooleanCircuit.Circuit.eval_compl, BooleanCircuit.Circuit.eval_var, eval_evalQWireCirc,
    hmin_compl]
  ext (x | ⟨x⟩)
  · rcases x with x | ⟨x⟩ <;> rfl
  · cases hv0 : v (Sum.inl PUnit.unit) <;>
      cases hq0 : queryCirc.eval (Sum.elim (fun i ↦ v (Sum.inr (Sum.inr ⟨i⟩))) r) (Sum.inl ())
    · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hv0, Bool.not_false, hq0,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hv0, Bool.not_false, hq0,
        Bool.true_and, ↓reduceIte]
      rcases x with i | j <;> rfl
    · simp only [Function.comp_apply, Sum.elim_inl, hv0, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [Function.comp_apply, Sum.elim_inl, hv0, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      rfl

private lemma eval_advStage5Circ_halted {wPrompt wMsg wObs wMem obsCoins : ℕ}
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    {v : APIAdversaryLoopWire.{u₂} wMem → Bool} (hv : v (Sum.inl PUnit.unit) = true)
    (qw : ULift.{u₂} (APIQueryWire wPrompt wMsg wMem) → Bool)
    (vObs : ULift.{u₂} (Fin wObs) → Bool) (rObs : Fin obsCoins → Bool) :
    (advStage5Circ.{u₂} obsCirc).eval
        (Sum.elim (Sum.elim (Sum.elim v qw) vObs)
          (fun k : ULift.{u₂} (Fin obsCoins) ↦ rObs k.down)) =
      v := by
  rw [advStage5Circ, BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var]
  simp only [Sum.elim_inl, hv, ↓reduceIte, BooleanCircuit.MultiCircuit.eval_relabel]
  rfl

private lemma eval_advStage5Circ_halt {wPrompt wMsg wObs wMem obsCoins : ℕ}
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    {v : APIAdversaryLoopWire.{u₂} wMem → Bool} (hv : v (Sum.inl PUnit.unit) = false)
    {qw : ULift.{u₂} (APIQueryWire wPrompt wMsg wMem) → Bool} (hq : qw ⟨Sum.inl ()⟩ = false)
    (vObs : ULift.{u₂} (Fin wObs) → Bool) (rObs : Fin obsCoins → Bool) :
    (advStage5Circ.{u₂} obsCirc).eval
        (Sum.elim (Sum.elim (Sum.elim v qw) vObs)
          (fun k : ULift.{u₂} (Fin obsCoins) ↦ rObs k.down)) =
      mkLoopWire.{u₂} true (qw ⟨Sum.inr (Sum.inl ())⟩) (fun i ↦ v (Sum.inr (Sum.inr ⟨i⟩))) := by
  rw [advStage5Circ, BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var]
  simp only [Sum.elim_inl, hv, Bool.false_eq_true, ↓reduceIte,
    BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var, Sum.elim_inr, hq]
  ext x
  rcases x with ⟨⟩ | ⟨⟩ | i
  · simp only [BooleanCircuit.MultiCircuit.eval_ofWireMap, BooleanCircuit.Wire.evalVal_const_bool]
    rfl
  · simp only [BooleanCircuit.MultiCircuit.eval_ofWireMap, BooleanCircuit.Wire.evalVal_input]
    rfl
  · rcases i with ⟨i⟩
    simp only [BooleanCircuit.MultiCircuit.eval_ofWireMap, BooleanCircuit.Wire.evalVal_input]
    rfl

private lemma eval_advStage5Circ_cont {wPrompt wMsg wObs wMem obsCoins : ℕ}
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    {v : APIAdversaryLoopWire.{u₂} wMem → Bool} (hv : v (Sum.inl PUnit.unit) = false)
    {qw : ULift.{u₂} (APIQueryWire wPrompt wMsg wMem) → Bool} (hq : qw ⟨Sum.inl ()⟩ = true)
    (vObs : ULift.{u₂} (Fin wObs) → Bool) (rObs : Fin obsCoins → Bool) :
    (advStage5Circ.{u₂} obsCirc).eval
        (Sum.elim (Sum.elim (Sum.elim v qw) vObs)
          (fun k : ULift.{u₂} (Fin obsCoins) ↦ rObs k.down)) =
      mkLoopWire.{u₂} false (v (Sum.inr (Sum.inl PUnit.unit)))
        (obsCirc.eval (Sum.elim
          (Sum.elim (fun i ↦ qw ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))⟩)
            (fun j ↦ vObs ⟨j⟩)) rObs)) := by
  rw [advStage5Circ, BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var]
  simp only [Sum.elim_inl, hv, Bool.false_eq_true, ↓reduceIte,
    BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var, Sum.elim_inr, hq]
  have hobsIn :
      (BooleanCircuit.MultiCircuit.ofWireMap fun
        | Sum.inl (Sum.inl (i : Fin wMem)) =>
            BooleanCircuit.Wire.input
              (Sum.inl (Sum.inl (Sum.inr ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))⟩)))
        | Sum.inl (Sum.inr (j : Fin wObs)) => .input (Sum.inl (Sum.inr ⟨j⟩))
        | Sum.inr (k : Fin obsCoins) => .input (Sum.inr ⟨k⟩)).eval
        (Sum.elim (Sum.elim (Sum.elim v qw) vObs)
          (fun k : ULift.{u₂} (Fin obsCoins) ↦ rObs k.down)) =
      Sum.elim (Sum.elim (fun i ↦ qw ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))⟩)
        (fun j ↦ vObs ⟨j⟩)) rObs := by
    ext x
    rcases x with (i | j) | k <;> simp
  ext x
  rcases x with ⟨⟩ | ⟨⟩ | i
  · simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id, BooleanCircuit.MultiCircuit.eval_ofWireMap,
      BooleanCircuit.Wire.evalVal_const_bool]
    rfl
  · simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id, BooleanCircuit.MultiCircuit.eval_ofWireMap,
      BooleanCircuit.Wire.evalVal_input]
    rfl
  · rcases i with ⟨i⟩
    simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_pair,
      BooleanCircuit.MultiCircuit.eval_id, BooleanCircuit.MultiCircuit.eval_ofWireMap,
      BooleanCircuit.Wire.evalVal_input]
    exact congrFun (congrArg obsCirc.eval hobsIn) i

private lemma evalPMF_compileAdversaryFinish_halted {WDom : Type u₁} {WOut : Type u₂}
    {Dom Out : Type*} (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool))
    (O : Dom → Out) {wMem : ℕ} (finCoins : ℕ)
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1})
    {v : APIAdversaryLoopWire.{u₂} wMem → Bool} (hv : v (Sum.inl PUnit.unit) = true) :
    ((compileAdversaryFinish finCoins finCirc).evalPMF decDom encOut O v).map
        (fun w ↦ w PUnit.unit) =
      PMF.pure (v (Sum.inr (Sum.inl PUnit.unit))) := by
  rw [compileAdversaryFinish, Computability.OracleCircuit.evalPMF_seq, evalPMF_coin_eq,
    PMF.bind_map, PMF.map_bind]
  simp only [Function.comp_def, Computability.OracleCircuit.evalPMF_pure, PMF.pure_map,
    BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var, Sum.elim_inl,
    hv, ↓reduceIte, BooleanCircuit.MultiCircuit.eval_relabel]
  exact PMF.bind_const _ _

private lemma evalPMF_compileAdversaryStep_halted {WDom : Type u₁} {WOut : Type u₂}
    {Dom Out : Type*} (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool))
    (O : Dom → Out) {wPrompt wMsg wObs wMem : ℕ} (queryCoins obsCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    {v : APIAdversaryLoopWire.{u₂} wMem → Bool} (hv : v (Sum.inl PUnit.unit) = true) :
    (compileAdversaryStep queryCoins obsCoins defP defM queryCirc simCirc obsCirc).evalPMF
        decDom encOut O v =
      PMF.pure v := by
  rw [compileAdversaryStep,
    Computability.OracleCircuit.evalPMF_seq, Computability.OracleCircuit.evalPMF_seq,
    Computability.OracleCircuit.evalPMF_seq, Computability.OracleCircuit.evalPMF_seq,
    evalPMF_coin_eq, PMF.bind_map]
  simp only [Function.comp_def, PMF.bind_bind, Computability.OracleCircuit.evalPMF_pure,
    PMF.pure_bind, eval_advStage2Circ, Computability.OracleCircuit.evalPMF_liftLeft, PMF.bind_map,
    evalPMF_coin_eq, eval_advStage5Circ_halted obsCirc hv, PMF.bind_const]

private lemma evalPMF_compileAdversaryLoop_halted {WDom : Type u₁} {WOut : Type u₂}
    {Dom Out : Type*} (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool))
    (O : Dom → Out) {wPrompt wMsg wObs wMem : ℕ} (queryCoins obsCoins finCoins : ℕ)
    (defP : Fin wPrompt → Bool) (defM : Fin wMsg → Bool)
    (queryCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin queryCoins)
      (APIQueryWire wPrompt wMsg wMem))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin wPrompt ⊕ Fin wMsg)) (ULift.{u₂} (Fin wObs)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin wMem ⊕ Fin wObs) ⊕ Fin obsCoins) (Fin wMem))
    (finCirc : BooleanCircuit.MultiCircuit (Fin wMem ⊕ Fin finCoins) PUnit.{1}) :
    ∀ (q : ℕ) (v : APIAdversaryLoopWire.{u₂} wMem → Bool), v (Sum.inl PUnit.unit) = true →
      ((compileAdversaryLoop queryCoins obsCoins finCoins defP defM
          queryCirc simCirc obsCirc finCirc q).evalPMF decDom encOut O v).map
          (fun w ↦ w PUnit.unit) =
        PMF.pure (v (Sum.inr (Sum.inl PUnit.unit)))
  | 0, _, hv => evalPMF_compileAdversaryFinish_halted decDom encOut O finCoins finCirc hv
  | q + 1, v, hv => by
    rw [compileAdversaryLoop, Computability.OracleCircuit.evalPMF_seq,
      evalPMF_compileAdversaryStep_halted decDom encOut O queryCoins obsCoins defP defM queryCirc
        simCirc obsCirc hv,
      PMF.pure_bind]
    exact evalPMF_compileAdversaryLoop_halted decDom encOut O queryCoins obsCoins finCoins
      defP defM queryCirc simCirc obsCirc finCirc q v hv

private lemma evalPMF_compileAdversaryLoop_active
    {WDom : Type u₁} {WOut : Type u₂} {Dom Out Prompt Msg Obs Mem : Type*}
    (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool))
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cObs : Computability.BitCodec Obs) (cMem : Computability.BitCodec Mem)
    (simOracle : (Dom → Out) → Prompt → Msg → PMF Obs)
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin cPrompt.width ⊕ Fin cMsg.width)) (ULift.{u₂} (Fin cObs.width)))
    (hsim : IsRealizedByOracleCircuit decDom encOut cPrompt cMsg cObs simOracle simCirc)
    (A : APIAdversary Prompt Msg Obs Mem)
    (initCoins queryCoins obsCoins finCoins : ℕ)
    (defP : Fin cPrompt.width → Bool) (defM : Fin cMsg.width → Bool)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin cMem.width))
    (queryCirc : BooleanCircuit.MultiCircuit (Fin cMem.width ⊕ Fin queryCoins)
      (APIQueryWire cPrompt.width cMsg.width cMem.width))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin cMem.width ⊕ Fin cObs.width) ⊕ Fin obsCoins)
      (Fin cMem.width))
    (finCirc : BooleanCircuit.MultiCircuit (Fin cMem.width ⊕ Fin finCoins) PUnit.{1})
    (hA : IsRealizedByAdversaryCircuits cPrompt cMsg cObs cMem A
      initCoins queryCoins obsCoins finCoins initCirc queryCirc obsCirc finCirc)
    (O : Dom → Out) :
    ∀ (q : ℕ) (hb : Bool) (mem : Mem),
      ((compileAdversaryLoop queryCoins obsCoins finCoins defP defM
          queryCirc simCirc obsCirc finCirc q).evalPMF decDom encOut O
          (mkLoopWire.{u₂} false hb (cMem.encode mem))).map (fun w ↦ w PUnit.unit) =
        runAPIAdversaryLoop A (simOracle O) q mem
  | 0, hb, mem => by
    rw [compileAdversaryLoop, compileAdversaryFinish, Computability.OracleCircuit.evalPMF_seq,
      evalPMF_coin_eq, PMF.bind_map, PMF.map_bind, runAPIAdversaryLoop_zero]
    simp only [Function.comp_def, Computability.OracleCircuit.evalPMF_pure, PMF.pure_map,
      BooleanCircuit.MultiCircuit.eval_mux, BooleanCircuit.Circuit.eval_var, Sum.elim_inl,
      mkLoopWire_halted, Bool.false_eq_true, ↓reduceIte, BooleanCircuit.MultiCircuit.eval_comp,
      BooleanCircuit.MultiCircuit.eval_relabel]
    rw [← hA.2.2.2.2.2.2 mem]
    congr 1; funext r; congr 2
    ext (i | j) <;> simp
  | q + 1, hb, mem => by
    rw [compileAdversaryLoop, Computability.OracleCircuit.evalPMF_seq, PMF.map_bind,
      runAPIAdversaryLoop_succ, ← hA.2.2.1 mem, PMF.bind_map]
    rw [compileAdversaryStep,
      Computability.OracleCircuit.evalPMF_seq, Computability.OracleCircuit.evalPMF_seq,
      Computability.OracleCircuit.evalPMF_seq, Computability.OracleCircuit.evalPMF_seq,
      evalPMF_coin_eq, PMF.bind_map]
    simp only [PMF.bind_bind, Function.comp_def]
    congr 1
    funext rQ
    rw [Computability.OracleCircuit.evalPMF_pure, PMF.pure_bind, eval_advStage2Circ,
      Computability.OracleCircuit.evalPMF_liftLeft, PMF.bind_map]
    dsimp only [Function.comp_def]
    let qw := queryCirc.eval (Sum.elim (cMem.encode mem) rQ)
    change ((simCirc.evalPMF decDom encOut O _).bind fun wObs ↦
        ((Computability.OracleCircuit.coin obsCoins).evalPMF decDom encOut O
          (Sum.elim (Sum.elim (mkLoopWire.{u₂} false hb (cMem.encode mem))
            (fun k ↦ qw k.down)) wObs)).bind
        (fun w₄ ↦ ((Computability.OracleCircuit.pure (advStage5Circ.{u₂} obsCirc)).evalPMF
            decDom encOut O w₄).bind
          (fun v' ↦ ((compileAdversaryLoop queryCoins obsCoins finCoins defP defM
              queryCirc simCirc obsCirc finCirc q).evalPMF decDom encOut O v').map
            (fun w ↦ w PUnit.unit)))) = _
    have hmem_fn : (fun i ↦ mkLoopWire.{u₂} false hb (cMem.encode mem) (Sum.inr (Sum.inr ⟨i⟩))) =
        cMem.encode mem := rfl
    simp only [hmem_fn, mkLoopWire_halted, Bool.not_false, Bool.true_and]
    by_cases hq : qw (Sum.inl ()) = true
    · have hcanon := hA.2.2.2.1 mem rQ
      rw [hasCanonicalQueryCodewords_def] at hcanon
      obtain ⟨hP, hM, hMem'⟩ := hcanon hq
      let ρ := cPrompt.decode (fun i ↦ qw (Sum.inr (Sum.inr (Sum.inl i))))
      let m := cMsg.decode (fun j ↦ qw (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
      let mem' := cMem.decode (fun i ↦ qw (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
      have hstep : decodeAPIQueryStep cPrompt cMsg cMem qw = Sum.inr (ρ, m, mem') := by
        rw [decodeAPIQueryStep_def]; simp only [hq, ↓reduceIte]; rfl
      have hin :
          (fun k : ULift.{u₂} (Fin cPrompt.width ⊕ Fin cMsg.width) ↦
            if qw (Sum.inl ()) then
              Sum.elim (fun i ↦ qw (Sum.inr (Sum.inr (Sum.inl i))))
                (fun j ↦ qw (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) k.down
            else Sum.elim defP defM k.down) =
          fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down := by
        ext ⟨k⟩
        simp only [hq, ↓reduceIte]
        rw [← hP, ← hM]
      rw [hstep]
      dsimp only
      change ((simCirc.evalPMF decDom encOut O
        (fun k ↦ if qw (Sum.inl ()) then _ else _)).bind _) = _
      rw [hin, ← hsim.1 O ρ m, PMF.bind_map]
      refine pmf_bind_congr_support _ fun wObs hwObs ↦ ?_
      rw [evalPMF_coin_eq, PMF.bind_map]
      have hobs_canon : cObs.encode (cObs.decode (fun j ↦ wObs ⟨j⟩)) = fun j ↦ wObs ⟨j⟩ :=
        hsim.2 O ρ m wObs hwObs
      have hmem_post : ∀ rO : Fin obsCoins → Bool,
          ((Computability.OracleCircuit.pure (WDom := WDom) (WOut := WOut)
            (advStage5Circ.{u₂} obsCirc)).evalPMF decDom encOut O
              (Sum.elim (Sum.elim (Sum.elim (mkLoopWire.{u₂} false hb (cMem.encode mem))
                (fun k ↦ qw k.down)) wObs) (fun k : ULift.{u₂} (Fin obsCoins) ↦ rO k.down))).bind
            (fun v' ↦ ((compileAdversaryLoop queryCoins obsCoins finCoins defP defM
                queryCirc simCirc obsCirc finCirc q).evalPMF decDom encOut O v').map
              (fun w ↦ w PUnit.unit)) =
          runAPIAdversaryLoop A (simOracle O) q
            (cMem.decode (obsCirc.eval (Sum.elim
              (Sum.elim (cMem.encode mem') (cObs.encode (cObs.decode (fun j ↦ wObs ⟨j⟩))))
              rO))) := by
        intro rO
        rw [Computability.OracleCircuit.evalPMF_pure, PMF.pure_bind,
          eval_advStage5Circ_cont obsCirc rfl hq]
        have hrew :
            Sum.elim (Sum.elim (fun i ↦ qw (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
              (fun j ↦ wObs ⟨j⟩)) rO =
              Sum.elim (Sum.elim (cMem.encode mem')
                (cObs.encode (cObs.decode (fun j ↦ wObs ⟨j⟩)))) rO := by
          rw [← hMem', hobs_canon]
        rw [hrew, mkLoopWire_haltBit]
        have hcanonObs := hA.2.2.2.2.2.1 mem' (cObs.decode (fun j ↦ wObs ⟨j⟩)) rO
        conv_lhs => rw [← hcanonObs]
        exact evalPMF_compileAdversaryLoop_active decDom encOut cPrompt cMsg cObs cMem simOracle
          simCirc hsim A initCoins queryCoins obsCoins finCoins defP defM initCirc queryCirc obsCirc
          finCirc hA O q hb _
      simp_rw [Function.comp_def, hmem_post]
      rw [← hA.2.2.2.2.1 mem' (cObs.decode (fun j ↦ wObs ⟨j⟩)), PMF.bind_map]
      rfl
    · have hqf : qw (Sum.inl ()) = false := Bool.eq_false_iff.mpr hq
      have hstep :
          decodeAPIQueryStep cPrompt cMsg cMem qw = Sum.inl (qw (Sum.inr (Sum.inl ()))) := by
        rw [decodeAPIQueryStep_def]
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      dsimp only
      have hconst : ∀ wObs : ULift.{u₂} (Fin cObs.width) → Bool,
          (((Computability.OracleCircuit.coin (WDom := WDom) (WOut := WOut) obsCoins).evalPMF
              decDom encOut O (Sum.elim (Sum.elim (mkLoopWire.{u₂} false hb (cMem.encode mem))
                (fun k ↦ qw k.down)) wObs)).bind
            (fun w₄ ↦ ((Computability.OracleCircuit.pure (advStage5Circ.{u₂} obsCirc)).evalPMF
                decDom encOut O w₄).bind
              (fun v' ↦ ((compileAdversaryLoop queryCoins obsCoins finCoins defP defM
                  queryCirc simCirc obsCirc finCirc q).evalPMF decDom encOut O v').map
                (fun w ↦ w PUnit.unit)))) =
            PMF.pure (qw (Sum.inr (Sum.inl ()))) := fun wObs ↦ by
        rw [evalPMF_coin_eq, PMF.bind_map]
        have hrO : ∀ rO : Fin obsCoins → Bool,
            ((Computability.OracleCircuit.pure (WDom := WDom) (WOut := WOut)
              (advStage5Circ.{u₂} obsCirc)).evalPMF decDom encOut O
                (Sum.elim (Sum.elim (Sum.elim (mkLoopWire.{u₂} false hb (cMem.encode mem))
                  (fun k ↦ qw k.down)) wObs)
                  (fun k : ULift.{u₂} (Fin obsCoins) ↦ rO k.down))).bind
              (fun v' ↦ ((compileAdversaryLoop queryCoins obsCoins finCoins defP defM
                  queryCirc simCirc obsCirc finCirc q).evalPMF decDom encOut O v').map
                (fun w ↦ w PUnit.unit)) =
              PMF.pure (qw (Sum.inr (Sum.inl ()))) := fun rO ↦ by
          rw [Computability.OracleCircuit.evalPMF_pure, PMF.pure_bind,
            eval_advStage5Circ_halt obsCirc rfl hqf]
          exact evalPMF_compileAdversaryLoop_halted decDom encOut O queryCoins obsCoins finCoins
            defP defM queryCirc simCirc obsCirc finCirc q _ rfl
        simp_rw [Function.comp_def, hrO]
        exact PMF.bind_const _ _
      simp_rw [hconst]
      exact PMF.bind_const _ _

/-- Exact `PMF` output equality between `compileAPIAdversary.toDistinguisher` and
`runAPIAdversary A (simOracle O)`. -/
theorem toDistinguisher_compileAPIAdversary
    {WDom : Type u₁} {WOut : Type u₂} {Dom Out Prompt Msg Obs Mem : Type*}
    (decDom : (WDom → Bool) → Dom) (encOut : Out → (WOut → Bool))
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cObs : Computability.BitCodec Obs) (cMem : Computability.BitCodec Mem)
    (simOracle : (Dom → Out) → Prompt → Msg → PMF Obs)
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin cPrompt.width ⊕ Fin cMsg.width)) (ULift.{u₂} (Fin cObs.width)))
    (hsim : IsRealizedByOracleCircuit decDom encOut cPrompt cMsg cObs simOracle simCirc)
    (A : APIAdversary Prompt Msg Obs Mem)
    (initCoins queryCoins obsCoins finCoins : ℕ)
    (defP : Fin cPrompt.width → Bool) (defM : Fin cMsg.width → Bool)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin cMem.width))
    (queryCirc : BooleanCircuit.MultiCircuit (Fin cMem.width ⊕ Fin queryCoins)
      (APIQueryWire cPrompt.width cMsg.width cMem.width))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin cMem.width ⊕ Fin cObs.width) ⊕ Fin obsCoins)
      (Fin cMem.width))
    (finCirc : BooleanCircuit.MultiCircuit (Fin cMem.width ⊕ Fin finCoins) PUnit.{1})
    (hA : IsRealizedByAdversaryCircuits cPrompt cMsg cObs cMem A
      initCoins queryCoins obsCoins finCoins initCirc queryCirc obsCirc finCirc)
    (O : Dom → Out) :
    (compileAPIAdversary A.numQueries initCoins queryCoins obsCoins finCoins defP defM
        initCirc queryCirc simCirc obsCirc finCirc).toDistinguisher decDom encOut O =
      runAPIAdversary A (simOracle O) := by
  rw [Computability.OracleCircuit.toDistinguisher_def, compileAPIAdversary,
    Computability.OracleCircuit.evalPMF_seq, PMF.map_bind, runAPIAdversary_def, ← hA.1,
    PMF.bind_map]
  rw [compileAdversaryInit, Computability.OracleCircuit.evalPMF_seq, evalPMF_coin_eq,
    PMF.bind_map, PMF.bind_bind]
  congr 1
  funext rI
  dsimp only [Function.comp_apply]
  rw [Computability.OracleCircuit.evalPMF_pure, PMF.pure_bind]
  refine Eq.trans
    (congr_arg (PMF.map fun w ↦ w PUnit.unit)
      (congr_arg (Computability.OracleCircuit.evalPMF decDom encOut O _) ?_))
    (evalPMF_compileAdversaryLoop_active decDom encOut cPrompt cMsg cObs cMem simOracle simCirc
      hsim A initCoins queryCoins obsCoins finCoins defP defM initCirc queryCirc obsCirc
      finCirc hA O A.numQueries false (cMem.decode (initCirc.eval rI)))
  rw [hA.2.1 rI]
  ext x
  rcases x with ⟨⟩ | (⟨⟩ | ⟨i⟩) <;>
    simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_relabel,
      BooleanCircuit.MultiCircuit.eval_ofWireMap, BooleanCircuit.Wire.evalVal_const_bool,
      BooleanCircuit.Wire.evalVal_input] <;> rfl

/-- Preserves `CanonicalQueriesAt` across `compileAPIAdversary` whenever `simCirc` emits canonical
queries on canonical `(Prompt, Msg)` wire pairs and returns canonical `Obs` wires on `WOutValid`
oracle outputs. -/
theorem canonicalQueriesAt_compileAPIAdversary
    {Dom Prompt Msg Obs Mem : Type*} {WDom : Type u₁} {WOut : Type u₂}
    (decDom : (WDom → Bool) → Dom) (encDom : Dom → (WDom → Bool))
    (WOutValid : (WOut → Bool) → Prop)
    (cPrompt : Computability.BitCodec Prompt) (cMsg : Computability.BitCodec Msg)
    (cObs : Computability.BitCodec Obs) (cMem : Computability.BitCodec Mem)
    (A : APIAdversary Prompt Msg Obs Mem)
    (initCoins queryCoins obsCoins finCoins : ℕ)
    (initCirc : BooleanCircuit.MultiCircuit (Fin initCoins) (Fin cMem.width))
    (queryCirc : BooleanCircuit.MultiCircuit (Fin cMem.width ⊕ Fin queryCoins)
      (APIQueryWire cPrompt.width cMsg.width cMem.width))
    (simCirc : Computability.OracleCircuit WDom WOut
      (ULift.{u₂} (Fin cPrompt.width ⊕ Fin cMsg.width)) (ULift.{u₂} (Fin cObs.width)))
    (obsCirc : BooleanCircuit.MultiCircuit ((Fin cMem.width ⊕ Fin cObs.width) ⊕ Fin obsCoins)
      (Fin cMem.width))
    (finCirc : BooleanCircuit.MultiCircuit (Fin cMem.width ⊕ Fin finCoins) PUnit.{1})
    (hA : IsRealizedByAdversaryCircuits cPrompt cMsg cObs cMem A
      initCoins queryCoins obsCoins finCoins initCirc queryCirc obsCirc finCirc)
    (hsim : CanonicalQueriesAt decDom encDom WOutValid
      (fun w ↦ ∃ ρ m, w = fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down)
      (fun w ↦ cObs.encode (cObs.decode (fun j ↦ w ⟨j⟩)) = fun j ↦ w ⟨j⟩) simCirc) :
    CanonicalQueriesAt decDom encDom WOutValid (fun _ ↦ True) (fun _ ↦ True)
      (compileAPIAdversary A.numQueries initCoins queryCoins obsCoins finCoins
        (cPrompt.encode cPrompt.defaultVal) (cMsg.encode cMsg.defaultVal)
        initCirc queryCirc simCirc obsCirc finCirc) := by
  let LoopInv : (APIAdversaryLoopWire.{u₂} cMem.width → Bool) → Prop := fun v ↦
    v (Sum.inl PUnit.unit) = false →
      ∃ mem : Mem, (fun i ↦ v (Sum.inr (Sum.inr ⟨i⟩))) = cMem.encode mem
  have hinit : CanonicalQueriesAt decDom encDom WOutValid (fun _ ↦ True) LoopInv
      (compileAdversaryInit initCoins initCirc) := by
    dsimp only [compileAdversaryInit]
    refine CanonicalQueriesAt.seq (Mid := fun _ ↦ True)
      (CanonicalQueriesAt.coin initCoins fun _ _ _ ↦ trivial)
      (CanonicalQueriesAt.pure _ fun w _ _ ↦ ?_)
    refine ⟨cMem.decode (initCirc.eval (fun k ↦ w (Sum.inr ⟨k⟩))), ?_⟩
    ext i
    simp only [BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_relabel,
      BooleanCircuit.MultiCircuit.eval_ofWireMap, BooleanCircuit.Wire.evalVal_input]
    exact congrFun (hA.2.1 _).symm i
  have hstep : CanonicalQueriesAt decDom encDom WOutValid LoopInv LoopInv
      (compileAdversaryStep queryCoins obsCoins
        (cPrompt.encode cPrompt.defaultVal) (cMsg.encode cMsg.defaultVal)
        queryCirc simCirc obsCirc) := by
    let Pre2 : (APIAdversaryLoopWire.{u₂} cMem.width ⊕ ULift.{u₂} (Fin queryCoins) → Bool) →
        Prop := fun u ↦ LoopInv (u ∘ Sum.inl)
    let G3 : (APIAdversaryLoopWire.{u₂} cMem.width ⊕
        ULift.{u₂} (APIQueryWire cPrompt.width cMsg.width cMem.width) → Bool) → Prop := fun w ↦
      (w ∘ Sum.inl) (Sum.inl PUnit.unit) = false → (w ∘ Sum.inr) ⟨Sum.inl ()⟩ = true →
        ∃ mem' : Mem,
          (fun i ↦ (w ∘ Sum.inr) ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))⟩) = cMem.encode mem'
    let Pre3 : ((APIAdversaryLoopWire.{u₂} cMem.width ⊕
        ULift.{u₂} (APIQueryWire cPrompt.width cMsg.width cMem.width)) ⊕
        ULift.{u₂} (Fin cPrompt.width ⊕ Fin cMsg.width) → Bool) → Prop :=
      fun u ↦ G3 (u ∘ Sum.inl) ∧
        (∃ ρ m, (u ∘ Sum.inr) = fun k ↦ Sum.elim (cPrompt.encode ρ) (cMsg.encode m) k.down)
    let Pre4 : (((APIAdversaryLoopWire.{u₂} cMem.width ⊕
        ULift.{u₂} (APIQueryWire cPrompt.width cMsg.width cMem.width)) ⊕
        ULift.{u₂} (Fin cObs.width)) → Bool) → Prop :=
      fun u ↦ G3 (u ∘ Sum.inl) ∧
        cObs.encode (cObs.decode (fun j ↦ (u ∘ Sum.inr) ⟨j⟩)) = fun j ↦ (u ∘ Sum.inr) ⟨j⟩
    let Pre5 : ((((APIAdversaryLoopWire.{u₂} cMem.width ⊕
        ULift.{u₂} (APIQueryWire cPrompt.width cMsg.width cMem.width)) ⊕
        ULift.{u₂} (Fin cObs.width)) ⊕ ULift.{u₂} (Fin obsCoins)) → Bool) → Prop :=
      fun u ↦ Pre4 (u ∘ Sum.inl)
    have hs1 : CanonicalQueriesAt decDom encDom WOutValid LoopInv Pre2
        (Computability.OracleCircuit.coin queryCoins) :=
      CanonicalQueriesAt.coin queryCoins fun _ _ hv ↦ hv
    have hs2 : CanonicalQueriesAt decDom encDom WOutValid Pre2 Pre3
        (Computability.OracleCircuit.pure
          (advStage2Circ.{u₂} (cPrompt.encode cPrompt.defaultVal)
            (cMsg.encode cMsg.defaultVal) queryCirc)) := by
      refine CanonicalQueriesAt.pure _ fun u hu ↦ ?_
      have hu_eq : u = Sum.elim (u ∘ Sum.inl)
          (fun k : ULift.{u₂} (Fin queryCoins) ↦ (u ∘ Sum.inr ∘ ULift.up) k.down) := by
        ext (x | ⟨j⟩) <;> rfl
      rw [hu_eq, eval_advStage2Circ]
      dsimp only [Function.comp_apply]
      let v := u ∘ Sum.inl
      let rQ : Fin queryCoins → Bool := u ∘ Sum.inr ∘ ULift.up
      let qw := queryCirc.eval (Sum.elim (fun i ↦ v (Sum.inr (Sum.inr ⟨i⟩))) rQ)
      refine ⟨fun hv0 hq0 ↦ ?_, ?_⟩
      · obtain ⟨mem, hmem⟩ := hu hv0
        have hq0' : queryCirc.eval (Sum.elim (cMem.encode mem) rQ) (Sum.inl ()) = true := by
          change queryCirc.eval (Sum.elim (fun i ↦ v (Sum.inr (Sum.inr ⟨i⟩))) rQ) (Sum.inl ()) =
            true at hq0
          rwa [hmem] at hq0
        have hcanon := hA.2.2.2.1 mem rQ
        rw [hasCanonicalQueryCodewords_def] at hcanon
        obtain ⟨_, _, hmem'⟩ := hcanon hq0'
        refine ⟨cMem.decode (fun i ↦ qw (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))), ?_⟩
        change (fun i ↦ qw (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = _
        have hqweq : qw = queryCirc.eval (Sum.elim (cMem.encode mem) rQ) := by
          dsimp only [qw, v]
          rw [hmem]
        rw [hqweq]
        exact hmem'.symm
      · cases hv0 : v (Sum.inl PUnit.unit) <;> cases hq0 : qw (Sum.inl ())
        · dsimp only [v, rQ, qw, Function.comp_def] at hv0 hq0
          refine ⟨cPrompt.defaultVal, cMsg.defaultVal, ?_⟩
          ext ⟨k⟩
          simp only [Function.comp_def, Sum.elim_inr, hv0, Bool.not_false, hq0, Bool.true_and,
            Bool.false_eq_true, ↓reduceIte]
        · obtain ⟨mem, hmem⟩ := hu hv0
          have hq0' : queryCirc.eval (Sum.elim (cMem.encode mem) rQ) (Sum.inl ()) = true := by
            change qw (Sum.inl ()) = true at hq0
            dsimp only [qw, v] at hq0
            rwa [hmem] at hq0
          have hcanon := hA.2.2.2.1 mem rQ
          rw [hasCanonicalQueryCodewords_def] at hcanon
          obtain ⟨hP, hM, _⟩ := hcanon hq0'
          refine ⟨cPrompt.decode (fun i ↦ qw (Sum.inr (Sum.inr (Sum.inl i)))),
            cMsg.decode (fun j ↦ qw (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))), ?_⟩
          dsimp only [v, rQ, qw, Function.comp_def] at hv0 hq0
          have hqweq : qw = queryCirc.eval (Sum.elim (cMem.encode mem) rQ) := by
            dsimp only [qw, v]
            rw [hmem]
          ext ⟨i | j⟩ <;>
            simp only [Function.comp_def, Sum.elim_inr, hv0, Bool.not_false, hq0, Bool.true_and,
              ↓reduceIte, Sum.elim_inl, Sum.elim_inr] <;>
            rw [hqweq,
              show (fun i ↦ u (Sum.inl (Sum.inr (Sum.inr ⟨i⟩)))) = cMem.encode mem from hmem]
          · exact (congrFun hP i).symm
          · exact (congrFun hM j).symm
        · dsimp only [v, Function.comp_def] at hv0
          refine ⟨cPrompt.defaultVal, cMsg.defaultVal, ?_⟩
          ext ⟨k⟩
          simp only [Function.comp_def, Sum.elim_inr, hv0, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
        · dsimp only [v, Function.comp_def] at hv0
          refine ⟨cPrompt.defaultVal, cMsg.defaultVal, ?_⟩
          ext ⟨k⟩
          simp only [Function.comp_def, Sum.elim_inr, hv0, Bool.not_true, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
    have hs3 : CanonicalQueriesAt decDom encDom WOutValid Pre3 Pre4
        (simCirc.liftLeft (APIAdversaryLoopWire.{u₂} cMem.width ⊕
          ULift.{u₂} (APIQueryWire cPrompt.width cMsg.width cMem.width))) :=
      canonicalQueriesAt_liftLeft (APIAdversaryLoopWire.{u₂} cMem.width ⊕
        ULift.{u₂} (APIQueryWire cPrompt.width cMsg.width cMem.width)) G3 hsim
    have hs4 : CanonicalQueriesAt decDom encDom WOutValid Pre4 Pre5
        (Computability.OracleCircuit.coin obsCoins) :=
      CanonicalQueriesAt.coin obsCoins fun _ _ hv ↦ hv
    have hs5 : CanonicalQueriesAt decDom encDom WOutValid Pre5 LoopInv
        (Computability.OracleCircuit.pure (advStage5Circ.{u₂} obsCirc)) := by
      refine CanonicalQueriesAt.pure _ fun u hu ↦ ?_
      have hu_eq : u = Sum.elim (Sum.elim (Sum.elim (u ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl)
          (u ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)) (u ∘ Sum.inl ∘ Sum.inr))
          (fun k : ULift.{u₂} (Fin obsCoins) ↦ (u ∘ Sum.inr ∘ ULift.up) k.down) := by
        ext (((x | y) | z) | ⟨k⟩) <;> rfl
      rw [hu_eq]
      intro hv_out
      let v := u ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl
      let qw := u ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr
      let vObs := u ∘ Sum.inl ∘ Sum.inr
      let rO : Fin obsCoins → Bool := u ∘ Sum.inr ∘ ULift.up
      cases hv0 : v (Sum.inl PUnit.unit) with
      | true =>
        rw [eval_advStage5Circ_halted obsCirc hv0] at hv_out
        exact absurd hv_out (by simp [hv0])
      | false =>
        cases hq0 : qw ⟨Sum.inl ()⟩ with
        | false =>
          rw [eval_advStage5Circ_halt obsCirc hv0 hq0] at hv_out
          exact absurd hv_out Bool.false_ne_true.symm
        | true =>
          rw [eval_advStage5Circ_cont obsCirc hv0 hq0]
          obtain ⟨mem', hmem'⟩ := hu.1 hv0 hq0
          have hvObs : (fun j ↦ vObs ⟨j⟩) = cObs.encode (cObs.decode (fun j ↦ vObs ⟨j⟩)) :=
            hu.2.symm
          have hrew : Sum.elim (Sum.elim (fun i ↦ qw ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))⟩)
              (fun j ↦ vObs ⟨j⟩)) rO =
              Sum.elim (Sum.elim (cMem.encode mem')
                (cObs.encode (cObs.decode (fun j ↦ vObs ⟨j⟩)))) rO := by
            have hmem'' : (fun i ↦ qw ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))⟩) =
                cMem.encode mem' := hmem'
            rw [← hmem'', ← hvObs]
          refine ⟨cMem.decode (obsCirc.eval (Sum.elim
            (Sum.elim (cMem.encode mem') (cObs.encode (cObs.decode (fun j ↦ vObs ⟨j⟩)))) rO)),
            ?_⟩
          ext i
          change (mkLoopWire.{u₂} false _ (obsCirc.eval (Sum.elim (Sum.elim
            (fun i ↦ qw ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))⟩)
            (fun j ↦ vObs ⟨j⟩)) rO))) (Sum.inr (Sum.inr ⟨i⟩)) = _
          rw [mkLoopWire_mem, hrew]
          exact congrFun (hA.2.2.2.2.2.1 mem' (cObs.decode (fun j ↦ vObs ⟨j⟩)) rO).symm i
    exact CanonicalQueriesAt.seq (CanonicalQueriesAt.seq (CanonicalQueriesAt.seq
      (CanonicalQueriesAt.seq hs1 hs2) hs3) hs4) hs5
  have hloop : ∀ q : ℕ, CanonicalQueriesAt decDom encDom WOutValid LoopInv (fun _ ↦ True)
      (compileAdversaryLoop queryCoins obsCoins finCoins
        (cPrompt.encode cPrompt.defaultVal) (cMsg.encode cMsg.defaultVal)
        queryCirc simCirc obsCirc finCirc q) := by
    intro q
    induction q with
    | zero =>
      dsimp only [compileAdversaryLoop]
      refine CanonicalQueriesAt.seq (Mid := fun _ ↦ True)
        (CanonicalQueriesAt.coin finCoins fun _ _ _ ↦ trivial)
        (CanonicalQueriesAt.pure _ fun _ _ ↦ trivial)
    | succ q ih =>
      dsimp only [compileAdversaryLoop]
      exact CanonicalQueriesAt.seq hstep ih
  dsimp only [compileAPIAdversary]
  exact CanonicalQueriesAt.seq hinit (hloop A.numQueries)

/-- **General Adaptive Adversary Compilation**: every `IsPolyTimeAdversaryFamily` interacting with
an `IsPolyTimeOracleSimulator` induces a `Computability.IsPolyCircuitDistinguisherFamily` whose
`PMF` output law agrees identically with `runAPIAdversary (A lam) (simOracle lam O)`. -/
theorem isPolyCircuitDistinguisherFamily_runAPIAdversary
    {Dom Out Prompt Msg Obs Mem : ℕ → Type*} {WDom : ℕ → Type u₁} {WOut : ℕ → Type u₂}
    [∀ lam, Fintype (WDom lam)] [∀ lam, Fintype (WOut lam)]
    (decDom : ∀ lam, (WDom lam → Bool) → Dom lam)
    (encOut : ∀ lam, Out lam → (WOut lam → Bool))
    (cPrompt : ∀ lam, Computability.BitCodec (Prompt lam))
    (cMsg : ∀ lam, Computability.BitCodec (Msg lam))
    (cObs : ∀ lam, Computability.BitCodec (Obs lam))
    (simOracle : ∀ lam, (Dom lam → Out lam) → Prompt lam → Msg lam → PMF (Obs lam))
    (hsim : IsPolyTimeOracleSimulator decDom encOut cPrompt cMsg cObs simOracle)
    (A : ∀ lam, APIAdversary (Prompt lam) (Msg lam) (Obs lam) (Mem lam))
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg cObs A) :
    Computability.IsPolyCircuitDistinguisherFamily decDom encOut
      (fun lam O ↦ runAPIAdversary (A lam) (simOracle lam O)) := by
  rcases hsim with ⟨hWDom, hWOut, simCirc, hSimGate, hSimQuery, hSimCoin, hSimReal⟩
  rw [isPolyTimeAdversaryFamily_iff] at hA
  rcases hA with ⟨hcPW, hcMW, _, hQ, cMem, _, hcMemW, initCoins, queryCoins, obsCoins, finCoins,
    initCirc, queryCirc, obsCirc, finCirc,
    hIC, hQC, hOC, hFC, hIS, hQS, hOS, hFS, hAReal⟩
  let P : ∀ lam, Computability.OracleCircuit (WDom lam) (WOut lam) PEmpty.{u₂ + 1} PUnit.{u₂ + 1} :=
    fun lam ↦ compileAPIAdversary (A lam).numQueries
      (initCoins lam) (queryCoins lam) (obsCoins lam) (finCoins lam)
      ((cPrompt lam).encode (cPrompt lam).defaultVal)
      ((cMsg lam).encode (cMsg lam).defaultVal)
      (initCirc lam) (queryCirc lam) (simCirc lam) (obsCirc lam) (finCirc lam)
  rw [Computability.isPolyCircuitDistinguisherFamily_iff]
  refine ⟨hWDom, hWOut, P, ?_, ?_, ?_, ?_⟩
  · have hpm : Computability.IsPolyBounded (fun lam ↦ 2 + 4 * ((cPrompt lam).width +
        (cMsg lam).width)) :=
      (Computability.isPolyBounded_const 2).add
        ((Computability.isPolyBounded_const 4).mul (hcPW.add hcMW))
    have hstep : Computability.IsPolyBounded (fun lam ↦
        (queryCirc lam).size + (2 + 4 * ((cPrompt lam).width + (cMsg lam).width)) +
          (simCirc lam).gateCount + (obsCirc lam).size + 8 * (2 + (cMem lam).width)) :=
      ((((hQS.add hpm).add hSimGate).add hOS)).add
        ((Computability.isPolyBounded_const 8).mul
          ((Computability.isPolyBounded_const 2).add hcMemW))
    have htot : Computability.IsPolyBounded (fun lam ↦
        (initCirc lam).size +
          (A lam).numQueries * ((queryCirc lam).size +
            (2 + 4 * ((cPrompt lam).width + (cMsg lam).width)) + (simCirc lam).gateCount +
            (obsCirc lam).size + 8 * (2 + (cMem lam).width)) +
          ((finCirc lam).size + 4)) :=
      (hIS.add (hQ.mul hstep)).add (hFS.add (Computability.isPolyBounded_const 4))
    refine htot.mono fun lam ↦ ?_
    dsimp only [P]
    rw [gateCount_compileAPIAdversary]
  · refine (hQ.mul hSimQuery).mono fun lam ↦ ?_
    dsimp only [P]
    rw [queryCount_compileAPIAdversary]
  · have htot : Computability.IsPolyBounded (fun lam ↦
        initCoins lam +
          (A lam).numQueries * (queryCoins lam + (simCirc lam).coinCount + obsCoins lam) +
          finCoins lam) :=
      (hIC.add (hQ.mul ((hQC.add hSimCoin).add hOC))).add hFC
    refine htot.mono fun lam ↦ ?_
    dsimp only [P]
    rw [coinCount_compileAPIAdversary]
  · intro lam O
    exact (toDistinguisher_compileAPIAdversary (decDom lam) (encOut lam)
      (cPrompt lam) (cMsg lam) (cObs lam) (cMem lam) (simOracle lam) (simCirc lam)
      (hSimReal lam) (A lam) (initCoins lam) (queryCoins lam) (obsCoins lam) (finCoins lam)
      ((cPrompt lam).encode (cPrompt lam).defaultVal)
      ((cMsg lam).encode (cMsg lam).defaultVal)
      (initCirc lam) (queryCirc lam) (obsCirc lam) (finCirc lam) (hAReal lam) O).symm

end GeneralAdversaryCompilation

end Papers.arxiv_2609_24994

end
