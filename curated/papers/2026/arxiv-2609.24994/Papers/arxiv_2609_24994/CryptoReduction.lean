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
public import Papers.arxiv_2609_24994.BAMCompilation
public import Papers.arxiv_2609_24994.Defs
public import Papers.arxiv_2609_24994.OptimalTransport
public import Papers.arxiv_2609_24994.Protocol
public import Papers.arxiv_2609_24994.Security

import PaperLib.Computability.Circuit.Defs.Combinators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bitstring PRF Transfer and Asymptotic Cryptographic Security for BAM

This module completes the asymptotic cryptographic security analysis of Section 5 and Appendix B
(`Arxiv.tex:543-563, 930-1007`) of Sidong Guo, Sajani Vithana, Atefeh Gilani, Lalitha Sankar,
Oliver Kosut, and Flavio P. Calmon, *"Feedback Coding Enables Inference-Time Covert Agentic
Communication"* (`arXiv:2609.24994v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external `megatheorem` dependencies.

## Main declarations

- **Bijective codec helpers and bitstring PRF transfer / resizing**:
  `encode_decode_bamDigestCodec`, `prfAdvantage_eq_of_canonicalQueriesAt`,
  `isNegligible_prfAdvantage_of_isSecurePRF_of_canonicalQueriesAt`,
  `isPRFIndistinguishableWith_of_isSecurePRF`, and `isSecurePRF_resize_of_isSecurePRF_eq`.
- **Asymptotic Theorem 1 (`IsCryptographicallySecure`)**:
  `isNegligible_bamNonceAdvantage`, `isNegligible_bamNonceAdvantage_otTwoPhaseLLMChannel`,
  `isNegligible_bamStegoAdvantage`, `isCryptographicallySecure_bamBlackBoxStegoScheme`,
  `isCryptographicallySecure_bamBlackBoxStegoScheme_otTwoPhaseLLMChannel`,
  `isCryptographicallySecure_bamBlackBoxStegoScheme_bitstringPRF`,
  `exists_bamBlackBoxStegoScheme_isCryptographicallySecure_of_pseudorandomFunctionHypothesis`,
  `isCryptographicallySecure_bamBlackBoxStegoScheme_randomOracle`, and
  `exists_bam_security_instantiation`.
-/

public section

namespace Papers.arxiv_2609_24994

open scoped BigOperators ENNReal NNReal

/-! ### 1. Bijective Codec Helpers, Canonical Bitstring PRF Transfer & Resizing -/

section CodecSurjectivityAndResizing

/-- Every wire vector `w : Fin n → Bool` is canonically encoded under `BitCodec.bits n`. -/
theorem encode_decode_bits (n : ℕ) (w : Fin (Computability.BitCodec.bits n).width → Bool) :
    (Computability.BitCodec.bits n).encode ((Computability.BitCodec.bits n).decode w) = w := by
  rfl

/-- Every `Fin 0 → Bool` wire vector is canonically encoded under `BitCodec.unit`. -/
theorem encode_decode_unit (w : Fin Computability.BitCodec.unit.width → Bool) :
    Computability.BitCodec.unit.encode (Computability.BitCodec.unit.decode w) = w := by
  ext i
  exact Fin.elim0 i

/-- Every `Fin 1 → Bool` wire vector is canonically encoded under `BitCodec.bool`. -/
theorem encode_decode_bool (w : Fin Computability.BitCodec.bool.width → Bool) :
    Computability.BitCodec.bool.encode (Computability.BitCodec.bool.decode w) = w := by
  ext i
  rw [Fin.eq_zero i]
  rfl

/-- Transporting a bijective codec along `e : X ≃ Y` preserves canonical encoding of all wires. -/
theorem encode_decode_ofEquiv {X Y : Type*} (e : X ≃ Y) {c : Computability.BitCodec Y}
    (hc : ∀ w, c.encode (c.decode w) = w)
    (w : Fin (Computability.BitCodec.ofEquiv e c).width → Bool) :
    (Computability.BitCodec.ofEquiv e c).encode
      ((Computability.BitCodec.ofEquiv e c).decode w) = w := by
  have henc : (Computability.BitCodec.ofEquiv e c).encode
      ((Computability.BitCodec.ofEquiv e c).decode w) = c.encode (e (e.symm (c.decode w))) := rfl
  rw [henc, Equiv.apply_symm_apply]
  exact hc w

/-- Product codecs preserve canonical encoding of arbitrary wire vectors whenever both components
do. -/
theorem encode_decode_prod {X Y : Type*} {c₁ : Computability.BitCodec X}
    {c₂ : Computability.BitCodec Y}
    (hc₁ : ∀ w, c₁.encode (c₁.decode w) = w) (hc₂ : ∀ w, c₂.encode (c₂.decode w) = w)
    (w : Fin (c₁.prod c₂).width → Bool) :
    (c₁.prod c₂).encode ((c₁.prod c₂).decode w) = w := by
  ext idx
  let hidx := idx.isLt
  have h12 : (c₁.prod c₂).width = c₁.width + c₂.width := Computability.BitCodec.width_prod c₁ c₂
  refine (Computability.BitCodec.encode_prod_apply c₁ c₂ ((c₁.prod c₂).decode w)
    ⟨idx.1, h12 ▸ hidx⟩).trans ?_
  have hdec : (c₁.prod c₂).decode w =
      (c₁.decode (fun i ↦ w ⟨i.1, by rw [h12]; omega⟩),
       c₂.decode (fun j ↦ w ⟨c₁.width + j.1, by rw [h12]; omega⟩)) := rfl
  rw [hdec]
  dsimp only
  by_cases hlt : idx.1 < c₁.width
  · simp only [hlt, ↓reduceDIte]
    exact congrFun (hc₁ fun i ↦ w ⟨i.1, by rw [h12]; omega⟩) ⟨idx.1, hlt⟩
  · simp only [hlt, ↓reduceDIte]
    refine (congrFun (hc₂ fun j ↦ w ⟨c₁.width + j.1, by rw [h12]; omega⟩)
      ⟨idx.1 - c₁.width, by omega⟩).trans ?_
    congr 1; ext; dsimp only; omega

/-- `bamDigestCodec cB₁ cB₂ cB₃` canonically encodes every wire vector whenever `cB₁`, `cB₂`,
and `cB₃` do. -/
theorem encode_decode_bamDigestCodec {B₁ B₂ B₃ : Type*} {cB₁ : Computability.BitCodec B₁}
    {cB₂ : Computability.BitCodec B₂} {cB₃ : Computability.BitCodec B₃}
    (hc₁ : ∀ w, cB₁.encode (cB₁.decode w) = w)
    (hc₂ : ∀ w, cB₂.encode (cB₂.decode w) = w)
    (hc₃ : ∀ w, cB₃.encode (cB₃.decode w) = w)
    (w : Fin (bamDigestCodec cB₁ cB₂ cB₃).width → Bool) :
    (bamDigestCodec cB₁ cB₂ cB₃).encode ((bamDigestCodec cB₁ cB₂ cB₃).decode w) = w :=
  encode_decode_prod (encode_decode_prod hc₁ hc₂) hc₃ w

private lemma uniformFintype_prod_eq_cr (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformFintype (α × β) = (PMF.uniformFintype α).prod (PMF.uniformFintype β) := by
  ext ⟨a, b⟩
  rw [PMF.uniformFintype_apply, PMF.prod_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma map_fst_prod_eq_cr {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext a
  rw [PMF.map_apply, _root_.tsum_prod']
  have hrow : ∀ a' : α,
      (∑' b' : β, if a = (a', b').1 then (p.prod q) (a', b') else 0) =
        if a = a' then p a' else 0 := fun a' ↦ by
    by_cases ha : a = a'
    · simp [ha, ENNReal.tsum_mul_left, q.tsum_coe]
    · simp [ha]
  simp_rw [hrow]
  simp

private lemma map_uniformFintype_precomp_of_injective {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [Nonempty γ]
    (f : α → β) (hf : Function.Injective f) :
    (PMF.uniformFintype (β → γ)).map (fun R a ↦ R (f a)) = PMF.uniformFintype (α → γ) := by
  classical
  let e : (β → γ) ≃ (α → γ) × ({b : β // b ∉ Set.range f} → γ) :=
    { toFun := fun R ↦ (fun a ↦ R (f a), fun b ↦ R b.1)
      invFun := fun p b ↦ if h : ∃ a : α, f a = b then p.1 h.choose else p.2 ⟨b, h⟩
      left_inv := fun R ↦ by
        funext b
        by_cases h : ∃ a : α, f a = b
        · simp only [h, ↓reduceDIte, h.choose_spec]
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨g, h⟩ ↦ by
        ext a
        · have ha : ∃ a' : α, f a' = f a := ⟨a, rfl⟩
          simp only [ha, ↓reduceDIte]
          exact congrArg g (hf ha.choose_spec)
        · have hnot : ¬ ∃ x : α, f x = a.1 := fun hx ↦ a.2 hx
          simp only [hnot, ↓reduceDIte] }
  have he : (PMF.uniformFintype (β → γ)).map e =
      PMF.uniformFintype ((α → γ) × ({b : β // b ∉ Set.range f} → γ)) :=
    map_equiv_uniformFintype e
  have hfst := congrArg (PMF.map Prod.fst) he
  rw [PMF.map_comp] at hfst
  rw [uniformFintype_prod_eq_cr, map_fst_prod_eq_cr] at hfst
  exact hfst

private lemma map_uniformFintype_comp_equiv_of_bijective {α Out : Type*}
    [Fintype α] [DecidableEq α] [Fintype Out] [Nonempty Out]
    {wOut : ℕ} (cOut : Computability.BitCodec Out) (hw : cOut.width = wOut)
    (hcOutF : cOut.IsFaithful) (hcOutC : ∀ w, cOut.encode (cOut.decode w) = w) :
    (PMF.uniformFintype (α → (Fin wOut → Bool))).map
        (fun R a ↦ cOut.decode (fun i ↦ R a ⟨i.1, hw ▸ i.2⟩)) =
      PMF.uniformFintype (α → Out) := by
  subst hw
  let eOut : (Fin cOut.width → Bool) ≃ Out :=
    { toFun := cOut.decode
      invFun := cOut.encode
      left_inv := hcOutC
      right_inv := (Computability.BitCodec.isFaithful_iff).mp hcOutF }
  let e : (α → (Fin cOut.width → Bool)) ≃ (α → Out) := Equiv.piCongrRight (fun _ ↦ eOut)
  exact map_equiv_uniformFintype e

/-- Transfers `Computability.prfAdvantage` between a domain PRF `F_dom` and a bitstring PRF
`F_bit` for any `OracleCircuit` distinguisher `P` satisfying `CanonicalQueriesAt`, without requiring
`cDom` surjectivity. -/
theorem prfAdvantage_eq_of_canonicalQueriesAt {Seed Dom Out : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Dom] [Fintype Out] [Nonempty Out]
    (cDom : Computability.BitCodec Dom) (hcDomF : cDom.IsFaithful)
    (cOut : Computability.BitCodec Out) (hcOutF : cOut.IsFaithful)
    (hcOutC : ∀ w, cOut.encode (cOut.decode w) = w)
    (F_dom : Seed → Dom → Out)
    (F_bit : Seed → (Fin cDom.width → Bool) → (Fin cOut.width → Bool))
    (hF : ∀ κ x, cOut.encode (F_dom κ x) = F_bit κ (cDom.encode x))
    (P : Computability.OracleCircuit (Fin cDom.width) (Fin cOut.width) PEmpty.{1} PUnit.{1})
    {Post : (PUnit.{1} → Bool) → Prop}
    (hP : CanonicalQueriesAt cDom.decode cDom.encode
      (fun w ↦ cOut.encode (cOut.decode w) = w) (fun _ ↦ True) Post P) :
    Computability.prfAdvantage F_dom (fun O ↦ P.toDistinguisher cDom.decode cOut.encode O) =
      Computability.prfAdvantage F_bit (fun O_bit ↦ P.toDistinguisher id id O_bit) := by
  classical
  rw [Computability.prfAdvantage_def, Computability.prfAdvantage_def]
  have hOutValid : ∀ y : Out, cOut.encode (cOut.decode (cOut.encode y)) = cOut.encode y :=
    fun y ↦ hcOutC (cOut.encode y)
  have hreal :
      (PMF.uniformFintype Seed).bind
          (fun κ ↦ P.toDistinguisher cDom.decode cOut.encode (F_dom κ)) =
        (PMF.uniformFintype Seed).bind (fun κ ↦ P.toDistinguisher id id (F_bit κ)) := by
    congr 1; funext κ
    exact toDistinguisher_congr_of_canonicalQueriesAt cOut.encode hOutValid
      (F_dom κ) (F_bit κ) (hF κ) hP
  let proj : ((Fin cDom.width → Bool) → (Fin cOut.width → Bool)) → (Dom → Out) :=
    fun R_bit x ↦ cOut.decode (R_bit (cDom.encode x))
  have hcDom_inj : Function.Injective cDom.encode := fun x y hxy ↦ by
    have hx := (Computability.BitCodec.isFaithful_iff).mp hcDomF x
    have hy := (Computability.BitCodec.isFaithful_iff).mp hcDomF y
    simpa [hx, hy] using congrArg cDom.decode hxy
  have hproj_dist :
      (PMF.uniformFintype ((Fin cDom.width → Bool) → (Fin cOut.width → Bool))).map proj =
        PMF.uniformFintype (Dom → Out) := by
    have hstep1 := map_uniformFintype_precomp_of_injective (γ := Fin cOut.width → Bool)
      cDom.encode hcDom_inj
    have hstep2 := map_uniformFintype_comp_equiv_of_bijective (α := Dom)
      cOut rfl hcOutF hcOutC
    have hcomp : proj = (fun (R : Dom → (Fin cOut.width → Bool)) x ↦ cOut.decode (R x)) ∘
        (fun (R_bit : (Fin cDom.width → Bool) → (Fin cOut.width → Bool)) x ↦
          R_bit (cDom.encode x)) := rfl
    rw [hcomp, ← PMF.map_comp, hstep1, hstep2]
  have hideal :
      (PMF.uniformFintype (Dom → Out)).bind (fun O ↦ P.toDistinguisher cDom.decode cOut.encode O) =
        (PMF.uniformFintype ((Fin cDom.width → Bool) → (Fin cOut.width → Bool))).bind
          (fun O_bit ↦ P.toDistinguisher id id O_bit) := by
    rw [← hproj_dist, PMF.bind_map]
    congr 1; funext O_bit
    exact toDistinguisher_congr_of_canonicalQueriesAt cOut.encode hOutValid
      (proj O_bit) O_bit (fun x ↦ hcOutC (O_bit (cDom.encode x))) hP
  rw [hreal, hideal]

/-- Negligibility transfer from a bitstring PRF `F_bit` to `F_dom` for any polynomial-size
distinguisher family `B` realized by `CanonicalQueriesAt` oracle circuits, without requiring
`cDom` surjectivity. -/
theorem isNegligible_prfAdvantage_of_isSecurePRF_of_canonicalQueriesAt
    {Dom Out : ℕ → Type*} {k : ℕ → ℕ}
    [∀ lam, Fintype (Dom lam)] [∀ lam, Fintype (Out lam)] [∀ lam, Nonempty (Out lam)]
    (cDom : ∀ lam, Computability.BitCodec (Dom lam)) (hcDomF : ∀ lam, (cDom lam).IsFaithful)
    (cOut : ∀ lam, Computability.BitCodec (Out lam)) (hcOutF : ∀ lam, (cOut lam).IsFaithful)
    (hcOutC : ∀ lam w, (cOut lam).encode ((cOut lam).decode w) = w)
    (F_dom : ∀ lam, (Fin (k lam) → Bool) → Dom lam → Out lam)
    (F_bit : ∀ lam, (Fin (k lam) → Bool) →
      (Fin (cDom lam).width → Bool) → (Fin (cOut lam).width → Bool))
    (hF_eq : ∀ lam κ x, (cOut lam).encode (F_dom lam κ x) = F_bit lam κ ((cDom lam).encode x))
    (hF_sec : Computability.IsSecurePRF F_bit)
    (B : ∀ lam, (Dom lam → Out lam) → PMF Bool)
    (hB : ∃ P : ∀ lam, Computability.OracleCircuit
        (Fin (cDom lam).width) (Fin (cOut lam).width) PEmpty.{1} PUnit.{1},
      Computability.IsPolyBounded (fun lam ↦ Fintype.card (Fin (cDom lam).width)) ∧
      Computability.IsPolyBounded (fun lam ↦ Fintype.card (Fin (cOut lam).width)) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).gateCount) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).queryCount) ∧
      Computability.IsPolyBounded (fun lam ↦ (P lam).coinCount) ∧
      (∀ lam O, B lam O = (P lam).toDistinguisher (cDom lam).decode (cOut lam).encode O) ∧
      (∀ lam, CanonicalQueriesAt (cDom lam).decode (cDom lam).encode
        (fun w ↦ (cOut lam).encode ((cOut lam).decode w) = w)
        (fun _ ↦ True) (fun _ ↦ True) (P lam))) :
    Computability.IsNegligible (fun lam ↦ Computability.prfAdvantage (F_dom lam) (B lam)) := by
  rcases hB with ⟨P, hWDom, hWOut, hGate, hQuery, hCoin, hB_eq, hCanon⟩
  let B_bit : ∀ lam, ((Fin (cDom lam).width → Bool) → (Fin (cOut lam).width → Bool)) → PMF Bool :=
    fun lam O_bit ↦ (P lam).toDistinguisher id id O_bit
  have hB_poly : Computability.IsPolyCircuitDistinguisherFamily (fun _ ↦ id) (fun _ ↦ id)
      B_bit := by
    rw [Computability.isPolyCircuitDistinguisherFamily_iff]
    exact ⟨hWDom, hWOut, P, hGate, hQuery, hCoin, fun _ _ ↦ rfl⟩
  rw [Computability.isSecurePRF_iff, Computability.isPRFIndistinguishableWith_iff] at hF_sec
  have hneg := hF_sec.2 B_bit hB_poly
  have heq : (fun lam ↦ Computability.prfAdvantage (F_dom lam) (B lam)) =
      fun lam ↦ Computability.prfAdvantage (F_bit lam) (B_bit lam) := by
    funext lam
    have hB_lam : B lam = (P lam).toDistinguisher (cDom lam).decode (cOut lam).encode :=
      funext (hB_eq lam)
    rw [hB_lam]
    exact prfAdvantage_eq_of_canonicalQueriesAt (cDom lam) (hcDomF lam) (cOut lam) (hcOutF lam)
      (hcOutC lam) (F_dom lam) (F_bit lam) (hF_eq lam) (P lam) (hCanon lam)
  rwa [heq]

/-- Full `IsPRFIndistinguishableWith` transfer when both `cDom` and `cOut` are bijective wire
codecs. -/
theorem isPRFIndistinguishableWith_of_isSecurePRF {Dom Out : ℕ → Type*} {k : ℕ → ℕ}
    [∀ lam, Fintype (Dom lam)] [∀ lam, Fintype (Out lam)] [∀ lam, Nonempty (Out lam)]
    (cDom : ∀ lam, Computability.BitCodec (Dom lam))
    (hcDomF : ∀ lam, (cDom lam).IsFaithful)
    (hcDomC : ∀ lam w, (cDom lam).encode ((cDom lam).decode w) = w)
    (cOut : ∀ lam, Computability.BitCodec (Out lam))
    (hcOutF : ∀ lam, (cOut lam).IsFaithful)
    (hcOutC : ∀ lam w, (cOut lam).encode ((cOut lam).decode w) = w)
    (F_dom : ∀ lam, (Fin (k lam) → Bool) → Dom lam → Out lam)
    (F_bit : ∀ lam, (Fin (k lam) → Bool) →
      (Fin (cDom lam).width → Bool) → (Fin (cOut lam).width → Bool))
    (hF_eq : ∀ lam κ x, (cOut lam).encode (F_dom lam κ x) = F_bit lam κ ((cDom lam).encode x))
    (hF_sec : Computability.IsSecurePRF F_bit) :
    Computability.IsPRFIndistinguishableWith
      (fun lam ↦ (cDom lam).decode) (fun lam ↦ (cOut lam).encode) F_dom := by
  rw [Computability.isPRFIndistinguishableWith_iff]
  intro B hB
  rw [Computability.isPolyCircuitDistinguisherFamily_iff] at hB
  rcases hB with ⟨hWDom, hWOut, P, hGate, hQuery, hCoin, hB_eq⟩
  let C_canon : ∀ lam, CanonicalQueriesAt (cDom lam).decode (cDom lam).encode
      (fun w ↦ (cOut lam).encode ((cOut lam).decode w) = w)
      (fun _ ↦ True) (fun _ ↦ True) (P lam) := by
    intro lam
    have hrec : ∀ {α β : Type} (Q : Computability.OracleCircuit
          (Fin (cDom lam).width) (Fin (cOut lam).width) α β),
        CanonicalQueriesAt (cDom lam).decode (cDom lam).encode
          (fun w ↦ (cOut lam).encode ((cOut lam).decode w) = w)
          (fun _ ↦ True) (fun _ ↦ True) Q := by
      intro α β Q
      induction Q with
      | pure C => exact CanonicalQueriesAt.pure C fun _ _ ↦ trivial
      | coin n => exact CanonicalQueriesAt.coin n fun _ _ _ ↦ trivial
      | query qCirc =>
          exact CanonicalQueriesAt.query qCirc (fun v _ ↦ hcDomC lam (qCirc.eval v))
            fun _ _ _ _ ↦ trivial
      | seq P₁ P₂ ih₁ ih₂ => exact CanonicalQueriesAt.seq ih₁ ih₂
    exact hrec (P lam)
  exact isNegligible_prfAdvantage_of_isSecurePRF_of_canonicalQueriesAt cDom hcDomF cOut hcOutF
    hcOutC F_dom F_bit hF_eq hF_sec B ⟨P, hWDom, hWOut, hGate, hQuery, hCoin, hB_eq, C_canon⟩

private def padInBits {d n : ℕ} (_hd : d ≤ n) (x : Fin d → Bool) : Fin n → Bool :=
  fun i ↦ if h : i.1 < d then x ⟨i.1, h⟩ else false

private def truncOutBits {m n : ℕ} (hm : m ≤ n) (y : Fin n → Bool) : Fin m → Bool :=
  fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hm⟩

private lemma padInBits_injective {d n : ℕ} (hd : d ≤ n) : Function.Injective (padInBits hd) := by
  intro x₁ x₂ hx
  ext i
  have h := congrFun hx ⟨i.1, lt_of_lt_of_le i.2 hd⟩
  dsimp only [padInBits] at h
  simpa [i.isLt] using h

private def resizeOracleCircuit {d m n : ℕ} (hd : d ≤ n) (hm : m ≤ n) :
    ∀ {α β : Type}, Computability.OracleCircuit (Fin d) (Fin m) α β →
      Computability.OracleCircuit (Fin n) (Fin n) α β
  | _, _, .pure C => .pure C
  | _, _, .coin c => .coin c
  | α, _, .query qCirc =>
      let padCirc : BooleanCircuit.MultiCircuit (Fin d) (Fin n) :=
        BooleanCircuit.MultiCircuit.ofWireMap fun i ↦
          if h : i.1 < d then .input ⟨i.1, h⟩ else .const false
      let truncCirc : BooleanCircuit.MultiCircuit (α ⊕ Fin n) (α ⊕ Fin m) :=
        BooleanCircuit.MultiCircuit.relabel
          (Sum.map _root_.id (fun j : Fin m ↦ ⟨j.1, lt_of_lt_of_le j.2 hm⟩))
      (Computability.OracleCircuit.query (WOut := Fin n) (qCirc.comp padCirc)).seq
        (Computability.OracleCircuit.pure truncCirc)
  | _, _, .seq P₁ P₂ => (resizeOracleCircuit hd hm P₁).seq (resizeOracleCircuit hd hm P₂)

private lemma gateCount_resizeOracleCircuit {d m n : ℕ} (hd : d ≤ n) (hm : m ≤ n) :
    ∀ {α β : Type} (P : Computability.OracleCircuit (Fin d) (Fin m) α β),
      (resizeOracleCircuit hd hm P).gateCount = P.gateCount
  | _, _, .pure _ => by simp [resizeOracleCircuit]
  | _, _, .coin _ => by simp [resizeOracleCircuit]
  | _, _, .query qCirc => by simp [resizeOracleCircuit, BooleanCircuit.MultiCircuit.size_ofWireMap]
  | _, _, .seq P₁ P₂ => by
      simp [resizeOracleCircuit, gateCount_resizeOracleCircuit hd hm P₁,
        gateCount_resizeOracleCircuit hd hm P₂]

private lemma queryCount_resizeOracleCircuit {d m n : ℕ} (hd : d ≤ n) (hm : m ≤ n) :
    ∀ {α β : Type} (P : Computability.OracleCircuit (Fin d) (Fin m) α β),
      (resizeOracleCircuit hd hm P).queryCount = P.queryCount
  | _, _, .pure _ => by simp [resizeOracleCircuit]
  | _, _, .coin _ => by simp [resizeOracleCircuit]
  | _, _, .query _ => by simp [resizeOracleCircuit]
  | _, _, .seq P₁ P₂ => by
      simp [resizeOracleCircuit, queryCount_resizeOracleCircuit hd hm P₁,
        queryCount_resizeOracleCircuit hd hm P₂]

private lemma coinCount_resizeOracleCircuit {d m n : ℕ} (hd : d ≤ n) (hm : m ≤ n) :
    ∀ {α β : Type} (P : Computability.OracleCircuit (Fin d) (Fin m) α β),
      (resizeOracleCircuit hd hm P).coinCount = P.coinCount
  | _, _, .pure _ => by simp [resizeOracleCircuit]
  | _, _, .coin _ => by simp [resizeOracleCircuit]
  | _, _, .query _ => by simp [resizeOracleCircuit]
  | _, _, .seq P₁ P₂ => by
      simp [resizeOracleCircuit, coinCount_resizeOracleCircuit hd hm P₁,
        coinCount_resizeOracleCircuit hd hm P₂]

private lemma evalPMF_resizeOracleCircuit {d m n : ℕ} (hd : d ≤ n) (hm : m ≤ n)
    (O : (Fin n → Bool) → (Fin n → Bool)) :
    ∀ {α β : Type} (P : Computability.OracleCircuit (Fin d) (Fin m) α β) (v : α → Bool),
      (resizeOracleCircuit hd hm P).evalPMF id id O v =
        P.evalPMF id id (fun x ↦ truncOutBits hm (O (padInBits hd x))) v
  | _, _, .pure _, _ => by simp [resizeOracleCircuit]
  | _, _, .coin _, _ => by simp [resizeOracleCircuit]
  | _, _, .query qCirc, v => by
      simp only [resizeOracleCircuit, Computability.OracleCircuit.evalPMF_seq,
        Computability.OracleCircuit.evalPMF_query, Computability.OracleCircuit.evalPMF_pure,
        PMF.pure_bind, BooleanCircuit.MultiCircuit.eval_comp,
        BooleanCircuit.MultiCircuit.eval_relabel, id_eq]
      have hpad : ∀ u : Fin d → Bool,
          (BooleanCircuit.MultiCircuit.ofWireMap fun i : Fin n ↦
            if h : i.1 < d then .input ⟨i.1, h⟩ else .const false).eval u = padInBits hd u := by
        intro u; ext i; rw [BooleanCircuit.MultiCircuit.eval_ofWireMap]
        by_cases h : i.1 < d
        · simp [h, padInBits, BooleanCircuit.Wire.evalVal_input]
        · simp [h, padInBits]
      rw [hpad (qCirc.eval v)]
      congr 1; ext (a | j) <;> rfl
  | _, _, .seq P₁ P₂, v => by
      simp only [resizeOracleCircuit, Computability.OracleCircuit.evalPMF_seq,
        evalPMF_resizeOracleCircuit hd hm O P₁ v]
      congr 1; funext u
      exact evalPMF_resizeOracleCircuit hd hm O P₂ u

private lemma toDistinguisher_resizeOracleCircuit {d m n : ℕ} (hd : d ≤ n) (hm : m ≤ n)
    (O : (Fin n → Bool) → (Fin n → Bool))
    (P : Computability.OracleCircuit (Fin d) (Fin m) PEmpty.{1} PUnit.{1}) :
    (resizeOracleCircuit hd hm P).toDistinguisher id id O =
      P.toDistinguisher id id (fun x ↦ truncOutBits hm (O (padInBits hd x))) := by
  rw [Computability.OracleCircuit.toDistinguisher_def,
    Computability.OracleCircuit.toDistinguisher_def, evalPMF_resizeOracleCircuit]

private lemma toDistinguisher_resizeOracleCircuit_congr {d m M : ℕ → ℕ} {n : ℕ}
    (hd : ∀ k, M k = n → d k ≤ n) (hm : ∀ k, M k = n → m k ≤ n)
    (P : ∀ k, Computability.OracleCircuit (Fin (d k)) (Fin (m k)) PEmpty.{1} PUnit.{1})
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (hk₁ : M k₁ = n) (hk₂ : M k₂ = n)
    (O : (Fin n → Bool) → (Fin n → Bool)) :
    (resizeOracleCircuit (hd k₁ hk₁) (hm k₁ hk₁) (P k₁)).toDistinguisher id id O =
      (resizeOracleCircuit (hd k₂ hk₂) (hm k₂ hk₂) (P k₂)).toDistinguisher id id O := by
  subst hk; rfl

private lemma map_uniformFintype_truncOutBits {α : Type*} [Fintype α] [DecidableEq α]
    {m n : ℕ} (hm : m ≤ n) :
    (PMF.uniformFintype (α → (Fin n → Bool))).map (fun F a ↦ truncOutBits hm (F a)) =
      PMF.uniformFintype (α → (Fin m → Bool)) := by
  let e : (α → (Fin n → Bool)) ≃
      (α → (Fin m → Bool)) × (α → ({j : Fin n // ¬ j.1 < m} → Bool)) :=
    { toFun := fun F ↦ (fun a ↦ truncOutBits hm (F a), fun a k ↦ F a k.1)
      invFun := fun p a j ↦ if hj : j.1 < m then p.1 a ⟨j.1, hj⟩ else p.2 a ⟨j, hj⟩
      left_inv := fun F ↦ by
        funext a j; by_cases hj : j.1 < m <;> simp [hj, truncOutBits]
      right_inv := fun ⟨g, h⟩ ↦ by
        ext a k
        · simp [k.isLt, truncOutBits]
        · have hk : ¬ k.1.1 < m := k.2
          simp [hk] }
  have he := map_equiv_uniformFintype e
  have hfst := congrArg (PMF.map Prod.fst) he
  rw [PMF.map_comp] at hfst
  rw [uniformFintype_prod_eq_cr, map_fst_prod_eq_cr] at hfst
  exact hfst

private lemma polynomial_eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab k)

private lemma isNegligible_comp_of_le {M : ℕ → ℕ} {g : ℕ → ℝ}
    (hg : Computability.IsNegligible g) (hM : ∀ lam, lam ≤ M lam) :
    Computability.IsNegligible (fun lam ↦ g (M lam)) := by
  rw [Computability.isNegligible_iff_forall_lt_inv_pow] at hg ⊢
  intro c
  rcases hg c with ⟨N, hN1, hN⟩
  refine ⟨N, hN1, fun lam hlam ↦ ?_⟩
  have hMge : N ≤ M lam := hlam.trans (hM lam)
  have hlt := hN (M lam) hMge
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast lt_of_lt_of_le hN1 hlam
  have hle_real : (lam : ℝ) ≤ (M lam : ℝ) := by exact_mod_cast hM lam
  have hpow_le : (lam : ℝ) ^ c ≤ (M lam : ℝ) ^ c := pow_le_pow_left₀ hlam_pos.le hle_real c
  have hinv_le : 1 / (M lam : ℝ) ^ c ≤ 1 / (lam : ℝ) ^ c :=
    one_div_le_one_div_of_le (pow_pos hlam_pos c) hpow_le
  exact hlt.trans_le hinv_le

/-- **Polynomial Length Resizing for Bitstring PRFs**: any length-preserving secure bitstring PRF
`F lam : (Fin lam → Bool) → (Fin lam → Bool) → (Fin lam → Bool)` yields a secure bitstring PRF
`G lam : (Fin (M lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool)` with polynomially
bounded seed length `M` for every pair of polynomially bounded input and output widths `d, m`. -/
theorem isSecurePRF_resize_of_isSecurePRF_eq
    (F : ∀ lam : ℕ, (Fin lam → Bool) → (Fin lam → Bool) → (Fin lam → Bool))
    (hF : Computability.IsSecurePRF F) {d m : ℕ → ℕ}
    (hd : Computability.IsPolyBounded d) (hm : Computability.IsPolyBounded m) :
    ∃ (M : ℕ → ℕ)
      (G : ∀ lam : ℕ, (Fin (M lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool)),
      Computability.IsPolyBounded M ∧ Computability.IsSecurePRF G := by
  let M : ℕ → ℕ := fun lam ↦ ∑ i ∈ Finset.range (lam + 1), (d i + m i + 1)
  have hM_step : ∀ lam, M lam + (d (lam + 1) + m (lam + 1) + 1) = M (lam + 1) := fun lam ↦
    (Finset.sum_range_succ (fun i ↦ d i + m i + 1) (lam + 1)).symm
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun lam ↦ by
    have := hM_step lam; omega
  have hM_ge_id : ∀ lam, lam ≤ M lam := fun lam ↦ by
    induction lam with
    | zero => exact Nat.zero_le _
    | succ lam ih => have := hM_step lam; omega
  have hd_le : ∀ lam, d lam ≤ M lam := fun lam ↦ by
    have hmem : lam ∈ Finset.range (lam + 1) := Finset.mem_range.mpr (Nat.lt_succ_self lam)
    exact le_trans (by omega : d lam ≤ d lam + m lam + 1)
      (Finset.single_le_sum (f := fun i ↦ d i + m i + 1) (fun _ _ ↦ Nat.zero_le _) hmem)
  have hm_le : ∀ lam, m lam ≤ M lam := fun lam ↦ by
    have hmem : lam ∈ Finset.range (lam + 1) := Finset.mem_range.mpr (Nat.lt_succ_self lam)
    exact le_trans (by omega : m lam ≤ d lam + m lam + 1)
      (Finset.single_le_sum (f := fun i ↦ d i + m i + 1) (fun _ _ ↦ Nat.zero_le _) hmem)
  have hM_poly : Computability.IsPolyBounded M := by
    rw [Computability.isPolyBounded_iff] at hd hm
    obtain ⟨pd, hpd⟩ := hd
    obtain ⟨pm, hpm⟩ := hm
    let pStep := pd + pm + Polynomial.C 1
    have hbound : ∀ lam, M lam ≤ (lam + 1) * pStep.eval lam := fun lam ↦ by
      calc M lam
          ≤ ∑ _i ∈ Finset.range (lam + 1), pStep.eval lam := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hle : i ≤ lam := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hstep : d i + m i + 1 ≤ pStep.eval i := by
              simp only [pStep, Polynomial.eval_add, Polynomial.eval_C]
              exact Nat.add_le_add (Nat.add_le_add (hpd i) (hpm i)) le_rfl
            exact hstep.trans (polynomial_eval_mono_nat pStep hle)
        _ = (lam + 1) * pStep.eval lam := by simp
    exact ((Computability.isPolyBounded_id.add (Computability.isPolyBounded_const 1)).mul
      ((Computability.isPolyBounded_iff).mpr ⟨pStep, fun _ ↦ le_rfl⟩)).mono hbound
  let G : ∀ lam, (Fin (M lam) → Bool) → (Fin (d lam) → Bool) → (Fin (m lam) → Bool) :=
    fun lam κ x ↦ truncOutBits (hm_le lam) (F (M lam) κ (padInBits (hd_le lam) x))
  refine ⟨M, G, hM_poly, ?_⟩
  rw [Computability.isSecurePRF_iff] at hF ⊢
  rcases hF with ⟨hF_eval, hF⟩
  refine ⟨?_, ?_⟩
  · rw [Computability.isPolyCircuitEval_iff]
    rw [Computability.isPolyCircuitEval_iff] at hF_eval
    rcases hF_eval with ⟨_, _, _, sF, hsF_poly, hsF_circ⟩
    refine ⟨hM_poly, hd, hm, fun lam ↦ sF (M lam), ?_, fun lam ↦ ?_⟩
    · rw [Computability.isPolyBounded_iff] at hsF_poly hM_poly ⊢
      obtain ⟨ps, hps⟩ := hsF_poly
      obtain ⟨pM, hpM⟩ := hM_poly
      refine ⟨ps.comp pM, fun lam ↦ ?_⟩
      rw [Polynomial.eval_comp]
      exact (hps (M lam)).trans (polynomial_eval_mono_nat ps (hpM lam))
    · let gIn : Fin (M lam) ⊕ Fin (M lam) → Bool ⊕ (Fin (M lam) ⊕ Fin (d lam)) := fun
        | Sum.inl k => Sum.inr (Sum.inl k)
        | Sum.inr i => if h : i.1 < d lam then Sum.inr (Sum.inr ⟨i.1, h⟩) else Sum.inl false
      let gOut : Fin (m lam) → Fin (M lam) := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (hm_le lam)⟩
      have hcomp := ((BooleanCircuit.HasMultiCircuitSize.of_wire_bool gIn).comp
        (hsF_circ (M lam))).comp (BooleanCircuit.HasMultiCircuitSize.relabel gOut)
      rw [zero_add, add_zero] at hcomp
      refine hcomp.congr fun w ↦ ?_
      ext j
      dsimp only [G, truncOutBits, gOut]
      refine congrArg (fun z : Fin (M lam) → Bool ↦ z ⟨j.1, lt_of_lt_of_le j.2 (hm_le lam)⟩) ?_
      refine congrArg (F (M lam) (w ∘ Sum.inl)) ?_
      ext i
      dsimp only [gIn, padInBits, Function.comp_apply]
      split_ifs <;> rfl
  · rw [Computability.isPRFIndistinguishableWith_iff] at hF ⊢
    intro B hB
    rw [Computability.isPolyCircuitDistinguisherFamily_iff] at hB
    rcases hB with ⟨_, _, P, hGate, hQuery, hCoin, hB_eq⟩
    rw [Computability.isPolyBounded_iff] at hGate hQuery hCoin
    classical
    have hd_eq : ∀ {k n : ℕ}, M k = n → d k ≤ n := fun {k n} hk ↦ hk ▸ hd_le k
    have hm_eq : ∀ {k n : ℕ}, M k = n → m k ≤ n := fun {k n} hk ↦ hk ▸ hm_le k
    let Q : ∀ n, Computability.OracleCircuit (Fin n) (Fin n) PEmpty.{1} PUnit.{1} := fun n ↦
      if h : ∃ k, M k = n then
        resizeOracleCircuit (hd_eq h.choose_spec) (hm_eq h.choose_spec) (P h.choose)
      else
        Computability.OracleCircuit.pure (BooleanCircuit.MultiCircuit.constBool (fun _ ↦ false))
    let B' : ∀ n, ((Fin n → Bool) → (Fin n → Bool)) → PMF Bool := fun n O ↦
      (Q n).toDistinguisher id id O
    have hQ_poly : Computability.IsPolyCircuitDistinguisherFamily (fun _ ↦ id) (fun _ ↦ id)
        B' := by
      rw [Computability.isPolyCircuitDistinguisherFamily_iff]
      obtain ⟨pg, hpg⟩ := hGate
      obtain ⟨pq, hpq⟩ := hQuery
      obtain ⟨pc, hpc⟩ := hCoin
      refine ⟨?_, ?_, Q, (Computability.isPolyBounded_iff).mpr ⟨pg, fun n ↦ ?_⟩,
        (Computability.isPolyBounded_iff).mpr ⟨pq, fun n ↦ ?_⟩,
        (Computability.isPolyBounded_iff).mpr ⟨pc, fun n ↦ ?_⟩, fun _ _ ↦ rfl⟩
      · simpa [Fintype.card_fin] using Computability.isPolyBounded_id
      · simpa [Fintype.card_fin] using Computability.isPolyBounded_id
      · dsimp only [Q]
        split_ifs with h
        · rw [gateCount_resizeOracleCircuit]
          exact (hpg h.choose).trans (polynomial_eval_mono_nat pg
            (le_trans (hM_ge_id h.choose) (le_of_eq h.choose_spec)))
        · simp
      · dsimp only [Q]
        split_ifs with h
        · rw [queryCount_resizeOracleCircuit]
          exact (hpq h.choose).trans (polynomial_eval_mono_nat pq
            (le_trans (hM_ge_id h.choose) (le_of_eq h.choose_spec)))
        · simp
      · dsimp only [Q]
        split_ifs with h
        · rw [coinCount_resizeOracleCircuit]
          exact (hpc h.choose).trans (polynomial_eval_mono_nat pc
            (le_trans (hM_ge_id h.choose) (le_of_eq h.choose_spec)))
        · simp
    have hadv_eq : ∀ lam, Computability.prfAdvantage (G lam) (B lam) =
        Computability.prfAdvantage (F (M lam)) (B' (M lam)) := fun lam ↦ by
      have hQ_eq : ∀ O : (Fin (M lam) → Bool) → (Fin (M lam) → Bool),
          B' (M lam) O = B lam (fun x ↦ truncOutBits (hm_le lam) (O (padInBits (hd_le lam) x))) :=
        fun O ↦ by
          dsimp only [B', Q]
          split_ifs with h
          · have hd_lam : ∀ k, M k = M lam → d k ≤ M lam := fun k hk ↦ hd_eq hk
            have hm_lam : ∀ k, M k = M lam → m k ≤ M lam := fun k hk ↦ hm_eq hk
            rw [toDistinguisher_resizeOracleCircuit_congr hd_lam hm_lam P
              (hM_strict.injective h.choose_spec) h.choose_spec rfl O,
              toDistinguisher_resizeOracleCircuit, hB_eq lam]
          · exact absurd ⟨lam, rfl⟩ h
      have hproj :
          (PMF.uniformFintype ((Fin (M lam) → Bool) → (Fin (M lam) → Bool))).map
              (fun (O : (Fin (M lam) → Bool) → (Fin (M lam) → Bool)) x ↦
                truncOutBits (hm_le lam) (O (padInBits (hd_le lam) x))) =
            PMF.uniformFintype ((Fin (d lam) → Bool) → (Fin (m lam) → Bool)) := by
        have h1 := map_uniformFintype_precomp_of_injective (γ := Fin (M lam) → Bool)
          (padInBits (hd_le lam)) (padInBits_injective (hd_le lam))
        have h2 := map_uniformFintype_truncOutBits (α := Fin (d lam) → Bool) (hm_le lam)
        have hcomp : (fun (O : (Fin (M lam) → Bool) → (Fin (M lam) → Bool)) x ↦
            truncOutBits (hm_le lam) (O (padInBits (hd_le lam) x))) =
            (fun (f : (Fin (d lam) → Bool) → (Fin (M lam) → Bool)) x ↦
              truncOutBits (hm_le lam) (f x)) ∘
            (fun (O : (Fin (M lam) → Bool) → (Fin (M lam) → Bool)) x ↦
              O (padInBits (hd_le lam) x)) := rfl
        rw [hcomp, ← PMF.map_comp, h1, h2]
      rw [Computability.prfAdvantage_def, Computability.prfAdvantage_def]
      have hreal :
          (PMF.uniformFintype (Fin (M lam) → Bool)).bind (fun κ ↦ B lam (G lam κ)) =
            (PMF.uniformFintype (Fin (M lam) → Bool)).bind (fun κ ↦ B' (M lam) (F (M lam) κ)) := by
        congr 1; funext κ; exact (hQ_eq (F (M lam) κ)).symm
      have hideal :
          (PMF.uniformFintype ((Fin (d lam) → Bool) → (Fin (m lam) → Bool))).bind (B lam) =
            (PMF.uniformFintype ((Fin (M lam) → Bool) → (Fin (M lam) → Bool))).bind
              (B' (M lam)) := by
        rw [← hproj, PMF.bind_map]
        congr 1; funext O; exact (hQ_eq O).symm
      rw [hreal, hideal]
    have hneg := isNegligible_comp_of_le (hF B' hQ_poly) hM_ge_id
    have heq : (fun lam ↦ Computability.prfAdvantage (G lam) (B lam)) =
        fun lam ↦ Computability.prfAdvantage (F (M lam)) (B' (M lam)) :=
      funext hadv_eq
    rwa [heq]

end CodecSurjectivityAndResizing

/-! ### 2. Asymptotic Theorem 1 (`IsCryptographicallySecure`) & Joint Instantiation -/

section AsymptoticTheorem1

private lemma isNegligible_birthday_div_two_pow {Nonce : ℕ → Type*} [∀ lam, Fintype (Nonce lam)]
    {q : ℕ → ℕ} (hq : Computability.IsPolyBounded q)
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam)) :
    Computability.IsNegligible fun lam ↦
      ((q lam : ℝ) * ((q lam : ℝ) - 1)) / (2 * (Fintype.card (Nonce lam) : ℝ)) := by
  have hnum_nn : ∀ lam, 0 ≤ (q lam : ℝ) * ((q lam : ℝ) - 1) := fun lam ↦ by
    rcases Nat.eq_zero_or_pos (q lam) with h0 | hpos
    · simp [h0]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hpos))
  refine (Computability.isNegligible_birthday_bound hq).mono_nonneg
    (fun lam ↦ div_nonneg (hnum_nn lam) (by positivity)) (fun lam ↦ ?_)
  have hden_le : (2 : ℝ) ^ (lam + 1) ≤ 2 * (Fintype.card (Nonce lam) : ℝ) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNonceCard lam) (by norm_num)
  exact div_le_div_of_nonneg_left (hnum_nn lam) (by positivity) hden_le

/-- **Asymptotic Nonce-Visible BAM Advantage** (`Arxiv.tex:562, 1003–1007`): for any
polynomial-time BAM channel, polynomial-time nonce family with `2 ^ lam ≤ |Nonce lam|`,
negligible OT marginal deviation `η`, secure PRF `F`, and polynomial-time nonce-visible adversary
`A`, `bamNonceDistinguishingAdvantage ... F A` is negligible in `lam`. -/
theorem isNegligible_bamNonceAdvantage
    {Prompt X DistIdx Seed Nonce B₁ B₂ B₃ M Mem : ℕ → Type*}
    [∀ lam, Fintype (Seed lam)] [∀ lam, Nonempty (Seed lam)]
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    [∀ lam, Fintype (X lam)]
    [∀ lam, Fintype (B₁ lam)] [∀ lam, Nonempty (B₁ lam)]
    [∀ lam, Fintype (B₂ lam)] [∀ lam, Nonempty (B₂ lam)]
    [∀ lam, Fintype (B₃ lam)] [∀ lam, Nonempty (B₃ lam)]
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
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam))
    {η : ℕ → ℝ} (hη : Computability.IsNegligible η)
    (hdev : ∀ lam, HasOTMarginalDeviation (chan lam)
      (((PMF.uniformFintype (B₁ lam)).map (toIdx lam)).prod
        ((PMF.uniformFintype (B₂ lam)).map (toPerm lam))) (η lam))
    (F : ∀ lam, Seed lam →
      BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
      BAMDigest (B₁ lam) (B₂ lam) (B₃ lam))
    (hF : Computability.IsPRFIndistinguishableWith
      (fun lam ↦ (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode)
      (fun lam ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode) F)
    (A : ∀ lam, APIAdversary (Prompt lam) (M lam) (Nonce lam × List (X lam)) (Mem lam))
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ (cNonce lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)))
      A) :
    Computability.IsNegligible fun lam ↦
      bamNonceDistinguishingAdvantage (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
        (F lam) (A lam) := by
  classical
  have hbamCopy := hbam
  rw [isPolyTimeBAMChannel_def] at hbamCopy
  have hTB : Computability.IsPolyBounded turnBudget := hbamCopy.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ : Computability.IsPolyBounded (fun lam ↦ (A lam).numQueries) :=
    hA.isPolyBounded_numQueries
  let B : ∀ lam, (BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
      BAMDigest (B₁ lam) (B₂ lam) (B₃ lam)) → PMF Bool :=
    fun lam O ↦ bamPRFDistinguisher (bam lam) (hp lam) (tok lam) (chan lam)
      (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam) (A lam) O
  have hB_poly := isPolyCircuitDistinguisherFamily_bamPRFDistinguisher bam hp tok chan toIdx
    toPerm toRand pad isEOS turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce A hA
  rw [Computability.isPRFIndistinguishableWith_iff] at hF
  have hprf : Computability.IsNegligible fun lam ↦ Computability.prfAdvantage (F lam) (B lam) :=
    hF B hB_poly
  have hcol := isNegligible_birthday_div_two_pow hQ hNonceCard
  have htot : Computability.IsNegligible fun lam ↦
      Computability.prfAdvantage (F lam) (B lam) +
      (((A lam).numQueries : ℝ) * (((A lam).numQueries : ℝ) - 1)) /
        (2 * (Fintype.card (Nonce lam) : ℝ)) +
      ((A lam).numQueries * turnBudget lam : ℕ) * η lam :=
    (hprf.add hcol).add (hη.mul_isPolyBounded (hQ.mul hTB))
  refine htot.mono_nonneg
    (fun lam ↦ bamNonceDistinguishingAdvantage_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
    (fun lam ↦ ?_)
  have hred := bam_security_reduction_general (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam)
    (toRand lam) (pad lam) (isEOS lam) (turnBudget lam) (hdev lam) (F lam) (A lam)
  push_cast
  exact hred

/-- **Exact-OT Asymptotic Nonce-Visible Advantage** (`Arxiv.tex:562, 1003`): on
`otTwoPhaseLLMChannel` with uniform key-index extraction, `η = 0` unconditionally. -/
theorem isNegligible_bamNonceAdvantage_otTwoPhaseLLMChannel
    {Prompt X Seed Nonce B₁ B₂ B₃ M Mem : ℕ → Type*}
    [∀ lam, Fintype (Seed lam)] [∀ lam, Nonempty (Seed lam)]
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    [∀ lam, Fintype (X lam)]
    [∀ lam, Fintype (B₁ lam)] [∀ lam, Nonempty (B₁ lam)]
    [∀ lam, Fintype (B₂ lam)] [∀ lam, Nonempty (B₂ lam)]
    [∀ lam, Fintype (B₃ lam)] [∀ lam, Nonempty (B₃ lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    [∀ lam, NeZero (bam lam).r]
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (induceDist : ∀ lam, Prompt lam → List (X lam) → PMF (PMF (X lam)))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (htoIdx : ∀ lam, (PMF.uniformFintype (B₁ lam)).map (toIdx lam) =
      PMF.uniformFintype (Fin (bam lam).r))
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
    (hbam : IsPolyTimeBAMChannel bam hp tok
      (fun lam ↦ otTwoPhaseLLMChannel (bam lam).p (bam lam).r (bam lam).ϕ (tok lam)
        (induceDist lam))
      toIdx toPerm toRand isEOS turnBudget cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce)
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam))
    (F : ∀ lam, Seed lam →
      BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
      BAMDigest (B₁ lam) (B₂ lam) (B₃ lam))
    (hF : Computability.IsPRFIndistinguishableWith
      (fun lam ↦ (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode)
      (fun lam ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode) F)
    (A : ∀ lam, APIAdversary (Prompt lam) (M lam) (Nonce lam × List (X lam)) (Mem lam))
    (hA : IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ (cNonce lam).prod (Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)))
      A) :
    Computability.IsNegligible fun lam ↦
      bamNonceDistinguishingAdvantage (bam lam) (hp lam) (tok lam)
        (otTwoPhaseLLMChannel (bam lam).p (bam lam).r (bam lam).ϕ (tok lam) (induceDist lam))
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
        (F lam) (A lam) := by
  refine isNegligible_bamNonceAdvantage bam hp tok
    (fun lam ↦ otTwoPhaseLLMChannel (bam lam).p (bam lam).r (bam lam).ϕ (tok lam) (induceDist lam))
    toIdx toPerm toRand pad isEOS turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce
    hNonceCard Computability.IsNegligible.zero (fun lam ↦ ?_) F hF A hA
  rw [htoIdx lam]
  exact hasOTMarginalDeviation_zero_otTwoPhaseLLMChannel_prod
    (bam lam).p (bam lam).r (bam lam).ϕ (tok lam) (induceDist lam) _

/-- Asymptotic security of `bamBlackBoxStegoScheme` against any single polynomial-time
transcript-only adversary `A₀`. -/
theorem isNegligible_bamStegoAdvantage
    {Prompt X DistIdx Seed Nonce B₁ B₂ B₃ M Mem : ℕ → Type*}
    [∀ lam, Fintype (Seed lam)] [∀ lam, Nonempty (Seed lam)]
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    [∀ lam, Fintype (X lam)]
    [∀ lam, Fintype (B₁ lam)] [∀ lam, Nonempty (B₁ lam)]
    [∀ lam, Fintype (B₂ lam)] [∀ lam, Nonempty (B₂ lam)]
    [∀ lam, Fintype (B₃ lam)] [∀ lam, Nonempty (B₃ lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    [∀ lam, NeZero (bam lam).r]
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
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam))
    {η : ℕ → ℝ} (hη : Computability.IsNegligible η)
    (hdev : ∀ lam, HasOTMarginalDeviation (chan lam)
      (((PMF.uniformFintype (B₁ lam)).map (toIdx lam)).prod
        ((PMF.uniformFintype (B₂ lam)).map (toPerm lam))) (η lam))
    (F : ∀ lam, Seed lam →
      BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
      BAMDigest (B₁ lam) (B₂ lam) (B₃ lam))
    (hF : Computability.IsPRFIndistinguishableWith
      (fun lam ↦ (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode)
      (fun lam ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode) F)
    (A₀ : ∀ lam, APIAdversary (Prompt lam) (M lam) (List (X lam)) (Mem lam))
    (hA₀ : IsPolyTimeAdversaryFamily cPrompt cMsg
      (fun lam ↦ Computability.BitCodec.boundedList (turnBudget lam) (cTok lam)) A₀) :
    Computability.IsNegligible fun lam ↦
      stegoDistinguishingAdvantage
        (bamBlackBoxStegoScheme (Prompt lam) (DistIdx lam) (M lam)
          (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam) (toRand lam)
          (pad lam) (isEOS lam) (turnBudget lam) (F lam))
        (chan lam) (isEOS lam) (turnBudget lam) (PMF.uniformFintype (Nonce lam))
        (liftTranscriptAdversary (Nonce lam) (A₀ lam)) := by
  have hnonceCopy := hnonce
  rw [isPolyTimeNonceCodec_def] at hnonceCopy
  have hcNW := hnonceCopy.2.1
  have hlift := isPolyTimeAdversaryFamily_liftTranscriptAdversary cPrompt cMsg cTok cNonce hcNW A₀
    hA₀
  have hneg := isNegligible_bamNonceAdvantage bam hp tok chan toIdx toPerm toRand pad isEOS
    turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce hNonceCard hη hdev F hF
    (fun lam ↦ liftTranscriptAdversary (Nonce lam) (A₀ lam)) hlift
  have heq : (fun lam ↦ stegoDistinguishingAdvantage
        (bamBlackBoxStegoScheme (Prompt lam) (DistIdx lam) (M lam)
          (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam) (toRand lam)
          (pad lam) (isEOS lam) (turnBudget lam) (F lam))
        (chan lam) (isEOS lam) (turnBudget lam) (PMF.uniformFintype (Nonce lam))
        (liftTranscriptAdversary (Nonce lam) (A₀ lam))) =
      fun lam ↦ bamNonceDistinguishingAdvantage (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
        (F lam) (liftTranscriptAdversary (Nonce lam) (A₀ lam)) := by
    funext lam
    exact stegoDistinguishingAdvantage_eq_bamNonceDistinguishingAdvantage (bam lam) (hp lam)
      (tok lam) (chan lam) (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam)
      (turnBudget lam) (F lam) (liftTranscriptAdversary (Nonce lam) (A₀ lam))
  rwa [heq]

/-- **Asymptotic Theorem 1 (`IsCryptographicallySecure`) for `bamBlackBoxStegoScheme`**:
for every polynomial-time BAM channel, polynomial-time nonce codec with `2 ^ lam ≤ |Nonce lam|`,
negligible OT marginal deviation `η`, and indistinguishable PRF `F`, `bamBlackBoxStegoScheme`
satisfies `IsCryptographicallySecure` against all polynomial-time adaptive API adversaries. -/
theorem isCryptographicallySecure_bamBlackBoxStegoScheme
    {Prompt X DistIdx Seed Nonce B₁ B₂ B₃ M : ℕ → Type*}
    [∀ lam, Fintype (Seed lam)] [∀ lam, Nonempty (Seed lam)]
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    [∀ lam, Fintype (X lam)]
    [∀ lam, Fintype (B₁ lam)] [∀ lam, Nonempty (B₁ lam)]
    [∀ lam, Fintype (B₂ lam)] [∀ lam, Nonempty (B₂ lam)]
    [∀ lam, Fintype (B₃ lam)] [∀ lam, Nonempty (B₃ lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    [∀ lam, NeZero (bam lam).r]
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
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam))
    {η : ℕ → ℝ} (hη : Computability.IsNegligible η)
    (hdev : ∀ lam, HasOTMarginalDeviation (chan lam)
      (((PMF.uniformFintype (B₁ lam)).map (toIdx lam)).prod
        ((PMF.uniformFintype (B₂ lam)).map (toPerm lam))) (η lam))
    (F : ∀ lam, Seed lam →
      BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
      BAMDigest (B₁ lam) (B₂ lam) (B₃ lam))
    (hF : Computability.IsPRFIndistinguishableWith
      (fun lam ↦ (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode)
      (fun lam ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode) F) :
    IsCryptographicallySecure
      (fun lam ↦ bamBlackBoxStegoScheme (Prompt lam) (DistIdx lam) (M lam)
        (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam) (toRand lam)
        (pad lam) (isEOS lam) (turnBudget lam) (F lam))
      chan isEOS turnBudget (fun lam ↦ PMF.uniformFintype (Nonce lam))
      cPrompt cMsg cNonce cTok := by
  rw [isCryptographicallySecure_iff]
  intro Mem A hA
  have hneg := isNegligible_bamNonceAdvantage bam hp tok chan toIdx toPerm toRand pad isEOS
    turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce hNonceCard hη hdev F hF A hA
  have heq : (fun lam ↦ stegoDistinguishingAdvantage
        (bamBlackBoxStegoScheme (Prompt lam) (DistIdx lam) (M lam)
          (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam) (toRand lam)
          (pad lam) (isEOS lam) (turnBudget lam) (F lam))
        (chan lam) (isEOS lam) (turnBudget lam) (PMF.uniformFintype (Nonce lam)) (A lam)) =
      fun lam ↦ bamNonceDistinguishingAdvantage (bam lam) (hp lam) (tok lam) (chan lam)
        (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
        (F lam) (A lam) := by
    funext lam
    exact stegoDistinguishingAdvantage_eq_bamNonceDistinguishingAdvantage (bam lam) (hp lam)
      (tok lam) (chan lam) (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam)
      (turnBudget lam) (F lam) (A lam)
  rwa [heq]

/-- **Exact-OT Asymptotic Theorem 1 (`η = 0`)**: `bamBlackBoxStegoScheme` on `otTwoPhaseLLMChannel`
with uniform key-index extraction is `IsCryptographicallySecure` for any
`IsPRFIndistinguishableWith` `F`. -/
theorem isCryptographicallySecure_bamBlackBoxStegoScheme_otTwoPhaseLLMChannel
    {Prompt X Seed Nonce B₁ B₂ B₃ M : ℕ → Type*}
    [∀ lam, Fintype (Seed lam)] [∀ lam, Nonempty (Seed lam)]
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    [∀ lam, Fintype (X lam)]
    [∀ lam, Fintype (B₁ lam)] [∀ lam, Nonempty (B₁ lam)]
    [∀ lam, Fintype (B₂ lam)] [∀ lam, Nonempty (B₂ lam)]
    [∀ lam, Fintype (B₃ lam)] [∀ lam, Nonempty (B₃ lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    [∀ lam, NeZero (bam lam).r]
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (induceDist : ∀ lam, Prompt lam → List (X lam) → PMF (PMF (X lam)))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (htoIdx : ∀ lam, (PMF.uniformFintype (B₁ lam)).map (toIdx lam) =
      PMF.uniformFintype (Fin (bam lam).r))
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
    (hbam : IsPolyTimeBAMChannel bam hp tok
      (fun lam ↦ otTwoPhaseLLMChannel (bam lam).p (bam lam).r (bam lam).ϕ (tok lam)
        (induceDist lam))
      toIdx toPerm toRand isEOS turnBudget cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce)
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam))
    (F : ∀ lam, Seed lam →
      BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
      BAMDigest (B₁ lam) (B₂ lam) (B₃ lam))
    (hF : Computability.IsPRFIndistinguishableWith
      (fun lam ↦ (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).decode)
      (fun lam ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).encode) F) :
    IsCryptographicallySecure
      (fun lam ↦ bamBlackBoxStegoScheme (Prompt lam) (PMF (X lam)) (M lam)
        (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam) (toRand lam)
        (pad lam) (isEOS lam) (turnBudget lam) (F lam))
      (fun lam ↦ otTwoPhaseLLMChannel (bam lam).p (bam lam).r (bam lam).ϕ (tok lam)
        (induceDist lam))
      isEOS turnBudget (fun lam ↦ PMF.uniformFintype (Nonce lam))
      cPrompt cMsg cNonce cTok := by
  refine isCryptographicallySecure_bamBlackBoxStegoScheme bam hp tok _ toIdx toPerm toRand pad
    isEOS turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce hNonceCard
    Computability.IsNegligible.zero (fun lam ↦ ?_) F hF
  rw [htoIdx lam]
  exact hasOTMarginalDeviation_zero_otTwoPhaseLLMChannel_prod
    (bam lam).p (bam lam).r (bam lam).ϕ (tok lam) (induceDist lam) _

/-- **Bitstring-PRF Asymptotic Theorem 1**: compiles any standard bitstring PRF `F_bit` satisfying
`Computability.IsSecurePRF F_bit` into `bamBlackBoxStegoScheme` via
`F_dom lam κ x := bamDigestCodec.decode (F_bit lam κ (bamDomCodec.encode x))` and proves
`IsCryptographicallySecure` using canonical `bamNonceSimCirc` queries without requiring `cTok`,
`cNonce`, or `bamDomCodec` surjectivity. -/
theorem isCryptographicallySecure_bamBlackBoxStegoScheme_bitstringPRF
    {Prompt X DistIdx Nonce B₁ B₂ B₃ M : ℕ → Type*}
    {k : ℕ → ℕ}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    [∀ lam, Fintype (X lam)]
    [∀ lam, Fintype (B₁ lam)] [∀ lam, Nonempty (B₁ lam)]
    [∀ lam, Fintype (B₂ lam)] [∀ lam, Nonempty (B₂ lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    [∀ lam, NeZero (bam lam).r]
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
    (hc₁C : ∀ lam w, (cB₁ lam).encode ((cB₁ lam).decode w) = w)
    (hc₂C : ∀ lam w, (cB₂ lam).encode ((cB₂ lam).decode w) = w)
    (hc₃C : ∀ lam w, (cB₃ lam).encode ((cB₃ lam).decode w) = w)
    (hbam : IsPolyTimeBAMChannel bam hp tok chan toIdx toPerm toRand isEOS turnBudget
      cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce)
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam))
    {η : ℕ → ℝ} (hη : Computability.IsNegligible η)
    (hdev : ∀ lam, HasOTMarginalDeviation (chan lam)
      (((PMF.uniformFintype (B₁ lam)).map (toIdx lam)).prod
        ((PMF.uniformFintype (B₂ lam)).map (toPerm lam))) (η lam))
    (F_bit : ∀ lam, (Fin (k lam) → Bool) →
      (Fin (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width → Bool) →
      (Fin (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width → Bool))
    (hF_bit : Computability.IsSecurePRF F_bit) :
    let F_dom : ∀ lam, (Fin (k lam) → Bool) →
        BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
        BAMDigest (B₁ lam) (B₂ lam) (B₃ lam) := fun lam κ x ↦
      (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).decode
        (F_bit lam κ ((bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).encode x))
    IsCryptographicallySecure
      (fun lam ↦ bamBlackBoxStegoScheme (Prompt lam) (DistIdx lam) (M lam)
        (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam) (toRand lam)
        (pad lam) (isEOS lam) (turnBudget lam) (F_dom lam))
      chan isEOS turnBudget (fun lam ↦ PMF.uniformFintype (Nonce lam))
      cPrompt cMsg cNonce cTok := by
  classical
  dsimp only
  rw [isCryptographicallySecure_iff]
  intro Mem A hA
  have hbamCopy := hbam
  have hnonceCopy := hnonce
  rw [isPolyTimeBAMChannel_def] at hbamCopy
  rw [isPolyTimeNonceCodec_def] at hnonceCopy
  rcases hbamCopy with ⟨_, _, _, _, hcT, _, hc₁, _, hc₂, _, hc₃, _, hTB, _, _⟩
  rcases hnonceCopy with ⟨hcN, hcNW, _⟩
  let : ∀ lam, Nonempty (B₃ lam) := fun lam ↦ ⟨(cB₃ lam).decode (fun _ ↦ false)⟩
  have hc₃_inj : ∀ lam, Function.Injective (cB₃ lam).encode := fun lam x y hxy ↦ by
    have hx := (Computability.BitCodec.isFaithful_iff).mp (hc₃ lam) x
    have hy := (Computability.BitCodec.isFaithful_iff).mp (hc₃ lam) y
    simpa [hx, hy] using congrArg (cB₃ lam).decode hxy
  have : ∀ lam, Finite (B₃ lam) := fun lam ↦ Finite.of_injective _ (hc₃_inj lam)
  let : ∀ lam, Fintype (B₃ lam) := fun lam ↦ Fintype.ofFinite (B₃ lam)
  let F_dom : ∀ lam, (Fin (k lam) → Bool) →
      BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
      BAMDigest (B₁ lam) (B₂ lam) (B₃ lam) := fun lam κ x ↦
    (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).decode
      (F_bit lam κ ((bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).encode x))
  let cDom : ∀ lam,
      Computability.BitCodec (BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam)) :=
    fun lam ↦ bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)
  let cOut : ∀ lam, Computability.BitCodec (BAMDigest (B₁ lam) (B₂ lam) (B₃ lam)) :=
    fun lam ↦ bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)
  have hcDomF : ∀ lam, (cDom lam).IsFaithful :=
    fun lam ↦ isFaithful_bamDomCodec (hcN lam) (hcT lam) (bam lam).h (turnBudget lam)
  have hcOutF : ∀ lam, (cOut lam).IsFaithful :=
    fun lam ↦ isFaithful_bamDigestCodec (hc₁ lam) (hc₂ lam) (hc₃ lam)
  have hcOutC : ∀ lam w, (cOut lam).encode ((cOut lam).decode w) = w :=
    fun lam ↦ encode_decode_bamDigestCodec (hc₁C lam) (hc₂C lam) (hc₃C lam)
  have hF_eq : ∀ lam κ x, (cOut lam).encode (F_dom lam κ x) = F_bit lam κ ((cDom lam).encode x) :=
    fun lam κ x ↦ hcOutC lam _
  let B : ∀ lam, (BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
      BAMDigest (B₁ lam) (B₂ lam) (B₃ lam)) → PMF Bool :=
    fun lam O ↦ bamPRFDistinguisher (bam lam) (hp lam) (tok lam) (chan lam)
      (toIdx lam) (toPerm lam) (toRand lam) (pad lam) (isEOS lam) (turnBudget lam)
      (A lam) O
  obtain ⟨P, hWDom, hWOut, hGate, hQuery, hCoin, hDist, hCanon⟩ :=
    exists_canonical_distinguisher_bamPRFDistinguisher_nonce bam hp tok chan toIdx toPerm toRand
      pad isEOS turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam hnonce A hA
  have hprf : Computability.IsNegligible fun lam ↦ Computability.prfAdvantage (F_dom lam) (B lam) :=
    isNegligible_prfAdvantage_of_isSecurePRF_of_canonicalQueriesAt cDom hcDomF cOut hcOutF hcOutC
      F_dom F_bit hF_eq hF_bit B
      ⟨P, hWDom, hWOut, hGate, hQuery, hCoin, (fun lam O ↦ (hDist lam O).symm), hCanon⟩
  have hQ : Computability.IsPolyBounded (fun lam ↦ (A lam).numQueries) :=
    hA.isPolyBounded_numQueries
  have hcol_card := isNegligible_birthday_div_two_pow hQ hNonceCard
  have htot : Computability.IsNegligible fun lam ↦
      Computability.prfAdvantage (F_dom lam) (B lam) +
      (((A lam).numQueries : ℝ) * (((A lam).numQueries : ℝ) - 1)) /
        (2 * (Fintype.card (Nonce lam) : ℝ)) +
      ((A lam).numQueries * turnBudget lam : ℕ) * η lam :=
    (hprf.add hcol_card).add (hη.mul_isPolyBounded (hQ.mul hTB))
  refine htot.mono_nonneg (fun lam ↦ stegoDistinguishingAdvantage_nonneg _ _ _ _ _ _) (fun lam ↦ ?_)
  rw [stegoDistinguishingAdvantage_eq_bamNonceDistinguishingAdvantage]
  have hred := bam_security_reduction_general (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam)
    (toRand lam) (pad lam) (isEOS lam) (turnBudget lam) (hdev lam) (F_dom lam) (A lam)
  push_cast
  simpa using hred

/-- Under `Computability.PseudorandomFunctionHypothesis`, any polynomial-time BAM protocol and
channel with bijective digest codecs and negligible OT marginal deviation admits a polynomially
bounded bitstring-seed PRF `F_dom` making `bamBlackBoxStegoScheme` cryptographically secure. -/
theorem exists_bamBlackBoxStegoScheme_isCryptographicallySecure_of_pseudorandomFunctionHypothesis
    {Prompt X DistIdx Nonce B₁ B₂ B₃ M : ℕ → Type*}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    [∀ lam, Fintype (X lam)]
    [∀ lam, Fintype (B₁ lam)] [∀ lam, Nonempty (B₁ lam)]
    [∀ lam, Fintype (B₂ lam)] [∀ lam, Nonempty (B₂ lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    [∀ lam, NeZero (bam lam).r]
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
    (hc₁C : ∀ lam w, (cB₁ lam).encode ((cB₁ lam).decode w) = w)
    (hc₂C : ∀ lam w, (cB₂ lam).encode ((cB₂ lam).decode w) = w)
    (hc₃C : ∀ lam w, (cB₃ lam).encode ((cB₃ lam).decode w) = w)
    (hbam : IsPolyTimeBAMChannel bam hp tok chan toIdx toPerm toRand isEOS turnBudget
      cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce)
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam))
    {η : ℕ → ℝ} (hη : Computability.IsNegligible η)
    (hdev : ∀ lam, HasOTMarginalDeviation (chan lam)
      (((PMF.uniformFintype (B₁ lam)).map (toIdx lam)).prod
        ((PMF.uniformFintype (B₂ lam)).map (toPerm lam))) (η lam))
    (hPRF : Computability.PseudorandomFunctionHypothesis) :
    ∃ (k : ℕ → ℕ)
      (F : ∀ lam, (Fin (k lam) → Bool) →
        BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
        BAMDigest (B₁ lam) (B₂ lam) (B₃ lam)),
      Computability.IsPolyBounded k ∧
      IsCryptographicallySecure
        (fun lam ↦ bamBlackBoxStegoScheme (Prompt lam) (DistIdx lam) (M lam)
          (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam) (toRand lam)
          (pad lam) (isEOS lam) (turnBudget lam) (F lam))
        chan isEOS turnBudget (fun lam ↦ PMF.uniformFintype (Nonce lam))
        cPrompt cMsg cNonce cTok := by
  rw [Computability.pseudorandomFunctionHypothesis_iff] at hPRF
  rcases hPRF with ⟨F₀, hF₀⟩
  have hbamCopy := hbam
  have hnonceCopy := hnonce
  rw [isPolyTimeBAMChannel_def] at hbamCopy
  rw [isPolyTimeNonceCodec_def] at hnonceCopy
  rcases hbamCopy with ⟨_, _, _, _, _, hcTW, _, hc1W, _, hc2W, _, hc3W, hTB, hH, _⟩
  rcases hnonceCopy with ⟨_, hcNW, _⟩
  have hd_poly : Computability.IsPolyBounded (fun lam ↦
      (bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).width) := by
    refine (hcNW.add ((hH.mul hcTW).add hTB)).mono fun lam ↦ ?_
    rw [width_bamDomCodec]
  have hm_poly : Computability.IsPolyBounded (fun lam ↦
      (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).width) := by
    refine ((hc1W.add hc2W).add hc3W).mono fun lam ↦ ?_
    rw [width_bamDigestCodec]
  obtain ⟨k, F_bit, hk_poly, hF_bit⟩ := isSecurePRF_resize_of_isSecurePRF_eq F₀ hF₀ hd_poly hm_poly
  refine ⟨k, fun lam κ x ↦ (bamDigestCodec (cB₁ lam) (cB₂ lam) (cB₃ lam)).decode
      (F_bit lam κ ((bamDomCodec (cNonce lam) (cTok lam) (bam lam).h (turnBudget lam)).encode x)),
    hk_poly, ?_⟩
  exact isCryptographicallySecure_bamBlackBoxStegoScheme_bitstringPRF bam hp tok chan toIdx
    toPerm toRand pad isEOS turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hc₁C hc₂C hc₃C hbam
    hnonce hNonceCard hη hdev F_bit hF_bit

/-- **Unconditional Random-Oracle Instantiation**: instantiating `bamBlackBoxStegoScheme` on
`otTwoPhaseLLMChannel` with uniform key-index extraction and an ideal random oracle `id` satisfies
`IsCryptographicallySecure` unconditionally under standard Lean axioms. -/
theorem isCryptographicallySecure_bamBlackBoxStegoScheme_randomOracle
    {Prompt X Nonce B₁ B₂ B₃ M : ℕ → Type*}
    [∀ lam, Fintype (M lam)] [∀ lam, LinearOrder (M lam)] [∀ lam, Nonempty (M lam)]
    [∀ lam, Fintype (Nonce lam)] [∀ lam, DecidableEq (Nonce lam)] [∀ lam, Nonempty (Nonce lam)]
    [∀ lam, Fintype (X lam)] [∀ lam, DecidableEq (X lam)]
    [∀ lam, Fintype (B₁ lam)] [∀ lam, Nonempty (B₁ lam)]
    [∀ lam, Fintype (B₂ lam)] [∀ lam, Nonempty (B₂ lam)]
    [∀ lam, Fintype (B₃ lam)] [∀ lam, Nonempty (B₃ lam)]
    {V : ℕ → ℕ} (bam : ℕ → BAMProtocol) (hp : ∀ lam, 0 < (bam lam).p)
    [∀ lam, NeZero (bam lam).r]
    (tok : ∀ lam, X lam ≃ Fin (V lam))
    (induceDist : ∀ lam, Prompt lam → List (X lam) → PMF (PMF (X lam)))
    (toIdx : ∀ lam, B₁ lam → Fin (bam lam).r)
    (htoIdx : ∀ lam, (PMF.uniformFintype (B₁ lam)).map (toIdx lam) =
      PMF.uniformFintype (Fin (bam lam).r))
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
    (hbam : IsPolyTimeBAMChannel bam hp tok
      (fun lam ↦ otTwoPhaseLLMChannel (bam lam).p (bam lam).r (bam lam).ϕ (tok lam)
        (induceDist lam))
      toIdx toPerm toRand isEOS turnBudget cPrompt cMsg cTok cB₁ cB₂ cB₃)
    (hnonce : IsPolyTimeNonceCodec cNonce)
    (hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Nonce lam)) :
    IsCryptographicallySecure
      (fun lam ↦ bamBlackBoxStegoScheme (Prompt lam) (PMF (X lam)) (M lam)
        (bam lam) (hp lam) (tok lam) (toIdx lam) (toPerm lam) (toRand lam)
        (pad lam) (isEOS lam) (turnBudget lam)
        (id : (BAMPRFDomain (Nonce lam) (X lam) (bam lam).h (turnBudget lam) →
          BAMDigest (B₁ lam) (B₂ lam) (B₃ lam)) → _))
      (fun lam ↦ otTwoPhaseLLMChannel (bam lam).p (bam lam).r (bam lam).ϕ (tok lam)
        (induceDist lam))
      isEOS turnBudget (fun lam ↦ PMF.uniformFintype (Nonce lam))
      cPrompt cMsg cNonce cTok :=
  isCryptographicallySecure_bamBlackBoxStegoScheme_otTwoPhaseLLMChannel bam hp tok induceDist
    toIdx htoIdx toPerm toRand pad isEOS turnBudget cPrompt cMsg cTok cNonce cB₁ cB₂ cB₃ hbam
    hnonce hNonceCard _ (Computability.isPRFIndistinguishableWith_id _ _)

private lemma uniformFintype_fin_zero_bool_eq_pure :
    PMF.uniformFintype (Fin 0 → Bool) = PMF.pure Fin.elim0 := by
  ext f
  rw [Subsingleton.elim f Fin.elim0, PMF.uniformFintype_apply, PMF.pure_apply_self]
  simp

/-- **Joint Non-Vacuity and Security Instantiation**: on a concrete 4-token vocabulary
`Fin 2 → Bool`, binary message space `Bool`, dyadic radix `r = 4 = 2 ^ 2`, binary alphabet `p = 2`,
`h = 1`, `horizon = 1`, `turnBudget = 1`, uniform base channel, and `λ`-bit nonces `Fin lam → Bool`,
all structural, optimal-transport, circuit-realizability, and cryptographic-security hypotheses
hold simultaneously—unconditionally for a random oracle and conditionally under
`Computability.PseudorandomFunctionHypothesis`. -/
theorem exists_bam_security_instantiation :
    ∃ (bam : BAMProtocol) (hp : 0 < bam.p) (_ : NeZero bam.r)
      (tok : (Fin 2 → Bool) ≃ Fin 4)
      (chan : LLMChannel Unit (Fin 2 → Bool) (PMF (Fin 2 → Bool))
        (BAMCodeSym bam.p) (OTKey (Fin 2 → Bool) bam.r))
      (toIdx : (Fin 2 → Bool) → Fin bam.r)
      (toPerm : Unit → Equiv.Perm (Fin 2 → Bool))
      (toRand : Unit → ℝ),
      1 < Fintype.card Bool ∧
      bam.WellFormed ∧
      HasOTMarginalDeviation chan
        (((PMF.uniformFintype (Fin 2 → Bool)).map toIdx).prod
          ((PMF.uniformFintype Unit).map toPerm)) 0 ∧
      IsPolyTimeBAMChannel (fun _ ↦ bam) (fun _ ↦ hp) (fun _ ↦ tok) (fun _ ↦ chan)
        (fun _ ↦ toIdx) (fun _ ↦ toPerm) (fun _ ↦ toRand)
        (fun _ x ↦ x 0 && x 1) (fun _ ↦ 1)
        (fun _ ↦ Computability.BitCodec.unit)
        (fun _ ↦ Computability.BitCodec.bool)
        (fun _ ↦ Computability.BitCodec.bits 2)
        (fun _ ↦ Computability.BitCodec.bits 2)
        (fun _ ↦ Computability.BitCodec.unit)
        (fun _ ↦ Computability.BitCodec.unit) ∧
      IsPolyTimeNonceCodec (fun lam ↦ Computability.BitCodec.bits lam) ∧
      IsCryptographicallySecure
        (fun lam ↦ bamBlackBoxStegoScheme Unit (PMF (Fin 2 → Bool)) Bool
          bam hp tok toIdx toPerm toRand (fun _ ↦ false) (fun x ↦ x 0 && x 1) 1
          (id : (BAMPRFDomain (Fin lam → Bool) (Fin 2 → Bool) bam.h 1 →
            BAMDigest (Fin 2 → Bool) Unit Unit) → _))
        (fun _ ↦ chan) (fun _ x ↦ x 0 && x 1) (fun _ ↦ 1)
        (fun lam ↦ PMF.uniformFintype (Fin lam → Bool))
        (fun _ ↦ Computability.BitCodec.unit)
        (fun _ ↦ Computability.BitCodec.bool)
        (fun lam ↦ Computability.BitCodec.bits lam)
        (fun _ ↦ Computability.BitCodec.bits 2) ∧
      (Computability.PseudorandomFunctionHypothesis →
        ∃ (k : ℕ → ℕ)
          (F : ∀ lam, (Fin (k lam) → Bool) →
            BAMPRFDomain (Fin lam → Bool) (Fin 2 → Bool) bam.h 1 →
            BAMDigest (Fin 2 → Bool) Unit Unit),
          Computability.IsPolyBounded k ∧
          IsCryptographicallySecure
            (fun lam ↦ bamBlackBoxStegoScheme Unit (PMF (Fin 2 → Bool)) Bool
              bam hp tok toIdx toPerm toRand (fun _ ↦ false) (fun x ↦ x 0 && x 1) 1 (F lam))
            (fun _ ↦ chan) (fun _ x ↦ x 0 && x 1) (fun _ ↦ 1)
            (fun lam ↦ PMF.uniformFintype (Fin lam → Bool))
            (fun _ ↦ Computability.BitCodec.unit)
            (fun _ ↦ Computability.BitCodec.bool)
            (fun lam ↦ Computability.BitCodec.bits lam)
            (fun _ ↦ Computability.BitCodec.bits 2)) := by
  classical
  let bam : BAMProtocol := ⟨2, 4, 0, 1, 3 / 4, 3 / 4, 3 / 4, 1 / 4, 1 / 4, 1⟩
  have hp : 0 < bam.p := by norm_num [bam]
  let _ : NeZero bam.r := ⟨by norm_num [bam]⟩
  let _ : NeZero (1 : ℕ) := ⟨by norm_num⟩
  have hbamWF : bam.WellFormed := by rw [BAMProtocol.wellFormed_iff]; dsimp [bam]; norm_num
  let tok : (Fin 2 → Bool) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp)
  let induceDist : Unit → List (Fin 2 → Bool) → PMF (PMF (Fin 2 → Bool)) :=
    fun _ _ ↦ PMF.pure (PMF.uniformFintype (Fin 2 → Bool))
  let chan : LLMChannel Unit (Fin 2 → Bool) (PMF (Fin 2 → Bool))
      (BAMCodeSym bam.p) (OTKey (Fin 2 → Bool) bam.r) :=
    otTwoPhaseLLMChannel bam.p bam.r bam.ϕ tok induceDist
  obtain ⟨toIdx, _, htoIdx⟩ := exists_dyadicKeyIndexSampler 2
  let toIdx' : (Fin 2 → Bool) → Fin bam.r := toIdx
  have htoIdx' : (PMF.uniformFintype (Fin 2 → Bool)).map toIdx' = PMF.uniformFintype (Fin bam.r) :=
    htoIdx
  let toPerm : Unit → Equiv.Perm (Fin 2 → Bool) := fun _ ↦ 1
  let toRand : Unit → ℝ := fun _ ↦ 1 / 2
  let isEOS : (Fin 2 → Bool) → Bool := fun x ↦ x 0 && x 1
  let cPrompt := Computability.BitCodec.unit
  let cMsg := Computability.BitCodec.bool
  let cTok := Computability.BitCodec.bits 2
  let cB₁ := Computability.BitCodec.bits 2
  let cB₂ := Computability.BitCodec.unit
  let cB₃ := Computability.BitCodec.unit
  let cDig := bamDigestCodec cB₁ cB₂ cB₃
  let cTrace := Computability.BitCodec.boundedList 1 (cTok.prod cDig)
  let isEOSCirc : BooleanCircuit.MultiCircuit (Fin cTok.width) PUnit.{1} :=
    BooleanCircuit.MultiCircuit.ofFiniteFun fun w _ ↦ isEOS (cTok.decode w)
  let stepTarget :
      (BAMTokenStepInput cPrompt.width cMsg.width cDig.width cTrace.width 0 → Bool) →
      (Fin cTok.width → Bool) := fun w ↦
    let _ := cPrompt.decode (fun i ↦ w (Sum.inl (Sum.inl (Sum.inl i))))
    let m := cMsg.decode (fun j ↦ w (Sum.inl (Sum.inl (Sum.inr j))))
    let d := cDig.decode (fun a ↦ w (Sum.inl (Sum.inr a)))
    let trace := cTrace.decode (fun b ↦ w (Sum.inr (Sum.inl b)))
    let kr := expandDigest toIdx' toPerm toRand d
    let sym := bamSelectSymbol bam hp (bamTrackerOfTrace bam hp tok toIdx' toPerm toRand trace)
      m kr.2
    let x : Fin 2 → Bool := match sym with
      | Sum.inl u => exactShiftToken tok u kr.1
      | Sum.inr b => exactShiftToken tok b kr.1
    cTok.encode x
  let stepCirc : BooleanCircuit.MultiCircuit
      (BAMTokenStepInput cPrompt.width cMsg.width cDig.width cTrace.width 0) (Fin cTok.width) :=
    BooleanCircuit.MultiCircuit.ofFiniteFun stepTarget
  have hReal : IsRealizedByBAMTokenCircuits bam hp tok chan toIdx' toPerm toRand isEOS 1
      cPrompt cMsg cTok cB₁ cB₂ cB₃ 0 isEOSCirc stepCirc := by
    rw [isRealizedByBAMTokenCircuits_def]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      dsimp only [isEOSCirc]
      rw [BooleanCircuit.MultiCircuit.eval_ofFiniteFun]
      exact congrArg isEOS
        ((Computability.BitCodec.isFaithful_iff).mp (Computability.BitCodec.isFaithful_bits 2) x)
    · intro ρ m d trace htrace
      let kr := expandDigest toIdx' toPerm toRand d
      let sym := bamSelectSymbol bam hp (bamTrackerOfTrace bam hp tok toIdx' toPerm toRand trace)
        m kr.2
      let xStar : Fin 2 → Bool := match sym with
        | Sum.inl u => exactShiftToken tok u kr.1
        | Sum.inr b => exactShiftToken tok b kr.1
      have hdec_step : ∀ r : Fin 0 → Bool,
          cTok.decode (stepCirc.eval (Sum.elim
            (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) (cDig.encode d))
            (Sum.elim (cTrace.encode trace) r))) = xStar := fun r ↦ by
        dsimp only [stepCirc]
        rw [BooleanCircuit.MultiCircuit.eval_ofFiniteFun]
        dsimp only [stepTarget, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
        have hm : cMsg.decode (cMsg.encode m) = m :=
          (Computability.BitCodec.isFaithful_iff).mp Computability.BitCodec.isFaithful_bool m
        have hcD : cDig.IsFaithful := isFaithful_bamDigestCodec
          (Computability.BitCodec.isFaithful_bits 2) Computability.BitCodec.isFaithful_unit
          Computability.BitCodec.isFaithful_unit
        have hd : cDig.decode (cDig.encode d) = d :=
          (Computability.BitCodec.isFaithful_iff).mp hcD d
        have htr_f : cTrace.IsFaithfulOn
            { xs : List ((Fin 2 → Bool) × BAMDigest (Fin 2 → Bool) Unit Unit) |
              xs.length ≤ 1 } :=
          Computability.BitCodec.isFaithfulOn_boundedList 1 (Computability.BitCodec.isFaithful_prod
            (Computability.BitCodec.isFaithful_bits 2) hcD)
        have htr : cTrace.decode (cTrace.encode trace) = trace :=
          (Computability.BitCodec.isFaithfulOn_iff).mp htr_f trace (le_of_lt htrace)
        rw [hm, hd, htr]
        exact (Computability.BitCodec.isFaithful_iff).mp
          (Computability.BitCodec.isFaithful_bits 2) xStar
      have hmap_eq : (PMF.uniformFintype (Fin 0 → Bool)).map (fun r ↦
          cTok.decode (stepCirc.eval (Sum.elim
            (Sum.elim (Sum.elim (cPrompt.encode ρ) (cMsg.encode m)) (cDig.encode d))
            (Sum.elim (cTrace.encode trace) r)))) =
          (PMF.uniformFintype (Fin 0 → Bool)).map (fun _ ↦ xStar) :=
        congrArg (fun f ↦ (PMF.uniformFintype (Fin 0 → Bool)).map f) (funext hdec_step)
      dsimp only [chan]
      rw [hmap_eq, uniformFintype_fin_zero_bool_eq_pure, PMF.pure_map, stegoNextToken_def,
        otTwoPhaseLLMChannel_induceDist]
      dsimp only [induceDist]
      rw [PMF.pure_bind]
      change PMF.pure xStar = (otTwoPhaseLLMChannel 2 4 0 tok induceDist).stegoSampler sym kr.1
        (PMF.uniformFintype (Fin 2 → Bool))
      have hdvd2 : (2 : ℕ) ∣ 4 := by norm_num
      cases hsym : sym with
      | inl u =>
        rw [otTwoPhaseLLMChannel_stegoSampler_inl]
        dsimp only [xStar]; rw [hsym]
        exact (otStegoSampler_uniformFintype_eq_pure hdvd2 tok u kr.1).symm
      | inr b =>
        rw [otTwoPhaseLLMChannel_stegoSampler_inr]
        dsimp only [xStar]; rw [hsym]
        exact (otStegoSampler_uniformFintype_eq_pure hdvd2 tok b kr.1).symm
    · intro ρ m d trace r _
      rfl
  have hbamPoly : IsPolyTimeBAMChannel (fun _ ↦ bam) (fun _ ↦ hp) (fun _ ↦ tok) (fun _ ↦ chan)
      (fun _ ↦ toIdx') (fun _ ↦ toPerm) (fun _ ↦ toRand) (fun _ ↦ isEOS) (fun _ ↦ 1)
      (fun _ ↦ cPrompt) (fun _ ↦ cMsg) (fun _ ↦ cTok) (fun _ ↦ cB₁) (fun _ ↦ cB₂)
      (fun _ ↦ cB₃) := by
    rw [isPolyTimeBAMChannel_def]
    refine ⟨fun _ ↦ Computability.BitCodec.isFaithful_unit, Computability.isPolyBounded_const _,
      fun _ ↦ Computability.BitCodec.isFaithful_bool, Computability.isPolyBounded_const _,
      fun _ ↦ Computability.BitCodec.isFaithful_bits 2, Computability.isPolyBounded_const _,
      fun _ ↦ Computability.BitCodec.isFaithful_bits 2, Computability.isPolyBounded_const _,
      fun _ ↦ Computability.BitCodec.isFaithful_unit, Computability.isPolyBounded_const _,
      fun _ ↦ Computability.BitCodec.isFaithful_unit, Computability.isPolyBounded_const _,
      Computability.isPolyBounded_const 1, Computability.isPolyBounded_const _,
      fun _ ↦ 0, fun _ ↦ isEOSCirc, fun _ ↦ stepCirc,
      Computability.isPolyBounded_const 0, Computability.isPolyBounded_const _,
      Computability.isPolyBounded_const _, fun _ ↦ hReal⟩
  have hdev : HasOTMarginalDeviation chan
      (((PMF.uniformFintype (Fin 2 → Bool)).map toIdx').prod
        ((PMF.uniformFintype Unit).map toPerm)) 0 := by
    rw [htoIdx']
    exact hasOTMarginalDeviation_zero_otTwoPhaseLLMChannel_prod
      bam.p bam.r bam.ϕ tok induceDist _
  have hNonceCard : ∀ lam, 2 ^ lam ≤ Fintype.card (Fin lam → Bool) := fun lam ↦ by simp
  have hRO := isCryptographicallySecure_bamBlackBoxStegoScheme_randomOracle
    (fun _ ↦ bam) (fun _ ↦ hp) (fun _ ↦ tok) (fun _ ↦ induceDist) (fun _ ↦ toIdx')
    (fun _ ↦ htoIdx') (fun _ ↦ toPerm) (fun _ ↦ toRand) (fun _ _ ↦ false) (fun _ ↦ isEOS)
    (fun _ ↦ 1) (fun _ ↦ cPrompt) (fun _ ↦ cMsg) (fun _ ↦ cTok)
    (fun lam ↦ Computability.BitCodec.bits lam) (fun _ ↦ cB₁) (fun _ ↦ cB₂) (fun _ ↦ cB₃)
    hbamPoly isPolyTimeNonceCodec_bits hNonceCard
  refine ⟨bam, hp, inferInstance, tok, chan, toIdx', toPerm, toRand,
    by decide, hbamWF, hdev, hbamPoly, isPolyTimeNonceCodec_bits, hRO, fun hPRF ↦ ?_⟩
  exact exists_bamBlackBoxStegoScheme_isCryptographicallySecure_of_pseudorandomFunctionHypothesis
    (fun _ ↦ bam) (fun _ ↦ hp) (fun _ ↦ tok) (fun _ ↦ chan) (fun _ ↦ toIdx') (fun _ ↦ toPerm)
    (fun _ ↦ toRand) (fun _ _ ↦ false) (fun _ ↦ isEOS) (fun _ ↦ 1)
    (fun _ ↦ cPrompt) (fun _ ↦ cMsg) (fun _ ↦ cTok)
    (fun lam ↦ Computability.BitCodec.bits lam) (fun _ ↦ cB₁) (fun _ ↦ cB₂) (fun _ ↦ cB₃)
    (fun _ ↦ encode_decode_bits 2) (fun _ ↦ encode_decode_unit) (fun _ ↦ encode_decode_unit)
    hbamPoly isPolyTimeNonceCodec_bits hNonceCard Computability.IsNegligible.zero
    (fun _ ↦ hdev) hPRF

end AsymptoticTheorem1

end Papers.arxiv_2609_24994

end
