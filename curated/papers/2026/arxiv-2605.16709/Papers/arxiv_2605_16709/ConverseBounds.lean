module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidong Guo, Tyler Kann, Teodora Baluta,
   Matthieu R. Bloch, "Covert Multi-bit LLM Watermarking: An Information Theory and Coding
   Approach", arXiv:2605.16709 (v1), https://arxiv.org/abs/2605.16709. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16709.Model
public import PaperLib.InformationTheory.Entropy.Continuity
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Single-Block Converse Information Inequalities for Covert Multi-Bit Watermarking

Formalization of the finite-blocklength Gelfand–Pinsker reliability bound (`converse_gp_bound`)
and total-variation covertness key-rate bound (`converse_covert_bound`) from
`appendix.tex` (Section B, lines 85–149), using the fixed-alphabet
time-sharing auxiliary `UTime n ℓ r S X`, Csiszár's sum identity, Fano's inequality, and
alphabet-independent total-variation continuity of conditional Shannon entropy. All results in
this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2605_16709

/-! ### 1. Joint sample space, coordinate variables, and uniform time-sharing auxiliary -/

section SampleSpace

/-- Joint sample space `(M, K, S^n, X^n)` of a single-block watermarking code. -/
abbrev CodeSpace (X S : Type*) (n ℓ r : ℕ) : Type _ :=
  (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) × (Fin n → X)

/-- Fixed finite alphabet for `U_i = (M, K, S_{i+1}^n, X^{i-1})` across all `i : Fin n`. -/
@[ext]
structure UTime (n ℓ r : ℕ) (S X : Type*) where
  /-- Message bits `M : Fin ℓ → Bool`. -/
  msg : Fin ℓ → Bool
  /-- Shared secret key bits `K : Fin r → Bool`. -/
  key : Fin r → Bool
  /-- Future state suffix `S_{i+1}^n`, padded with `none` for `j ≤ i`. -/
  sSuffix : Fin n → Option S
  /-- Past token prefix `X^{i-1}`, padded with `none` for `j ≥ i`. -/
  xPrefix : Fin n → Option X

/-- Product equivalence witnessing finiteness of `UTime`. -/
def uTimeEquiv (n ℓ r : ℕ) (S X : Type*) :
    UTime n ℓ r S X ≃
      (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → Option S) × (Fin n → Option X) where
  toFun u := (u.msg, u.key, u.sSuffix, u.xPrefix)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `uTimeEquiv`. -/
lemma uTimeEquiv_def (n ℓ r : ℕ) (S X : Type*) :
    uTimeEquiv n ℓ r S X =
      { toFun := fun u ↦ (u.msg, u.key, u.sSuffix, u.xPrefix)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl

instance instFintypeUTime {n ℓ r : ℕ} {S X : Type*} [Fintype S] [Fintype X] :
    Fintype (UTime n ℓ r S X) :=
  Fintype.ofEquiv _ (uTimeEquiv n ℓ r S X).symm

instance instNonemptyUTime {n ℓ r : ℕ} {S X : Type*} : Nonempty (UTime n ℓ r S X) :=
  ⟨⟨fun _ ↦ false, fun _ ↦ false, fun _ ↦ none, fun _ ↦ none⟩⟩

instance instMeasurableSpaceUTime {n ℓ r : ℕ} {S X : Type*} :
    MeasurableSpace (UTime n ℓ r S X) := ⊤

instance instMeasurableSingletonClassUTime {n ℓ r : ℕ} {S X : Type*} :
    MeasurableSingletonClass (UTime n ℓ r S X) := ⟨fun _ ↦ trivial⟩

private def sSufSlice {n : ℕ} {S : Type*} (i : Fin n) (sSeq : Fin n → S) :
    Fin (n - 1 - i.1) → S :=
  fun j ↦ sSeq ⟨i.1 + 1 + j.1, by omega⟩

private def sPreSlice {n : ℕ} {S : Type*} (i : Fin n) (sSeq : Fin n → S) : Fin i.1 → S :=
  fun j ↦ sSeq ⟨j.1, j.2.trans i.2⟩

private def xPreSlice {n : ℕ} {X : Type*} (i : Fin n) (xSeq : Fin n → X) : Fin i.1 → X :=
  fun j ↦ xSeq ⟨j.1, j.2.trans i.2⟩

private def embSuf {n : ℕ} {S : Type*} (i : Fin n) (f : Fin (n - 1 - i.1) → S) :
    Fin n → Option S :=
  fun j ↦ if h : i.1 < j.1 then some (f ⟨j.1 - (i.1 + 1), by omega⟩) else none

private def embPre {n : ℕ} {X : Type*} (i : Fin n) (f : Fin i.1 → X) :
    Fin n → Option X :=
  fun j ↦ if h : j.1 < i.1 then some (f ⟨j.1, h⟩) else none

private lemma embSuf_injective {n : ℕ} {S : Type*} (i : Fin n) :
    Function.Injective (embSuf (S := S) i) := by
  intro f₁ f₂ heq; ext k
  have h := congrFun heq ⟨i.1 + 1 + k.1, by omega⟩
  have hlt : i.1 < i.1 + 1 + k.1 := by omega
  simp only [embSuf, dite_eq_left hlt] at h
  have hk : (⟨(i.1 + 1 + k.1) - (i.1 + 1), by omega⟩ : Fin (n - 1 - i.1)) = k :=
    Fin.ext (by dsimp; omega)
  exact Option.some.inj (by simpa [hk] using h)

private lemma embPre_injective {n : ℕ} {X : Type*} (i : Fin n) :
    Function.Injective (embPre (X := X) i) := by
  intro f₁ f₂ heq; ext k
  have h := congrFun heq ⟨k.1, k.2.trans i.2⟩
  simp only [embPre, dite_eq_left k.2] at h
  exact Option.some.inj h

private lemma embSuf_sSufSlice {n : ℕ} {S : Type*} (i : Fin n) (sSeq : Fin n → S) :
    embSuf i (sSufSlice i sSeq) = fun j ↦ if i.1 < j.1 then some (sSeq j) else none := by
  funext j; dsimp only [embSuf, sSufSlice]; split_ifs with h
  · congr 2; ext; dsimp; omega
  · rfl

private lemma embPre_xPreSlice {n : ℕ} {X : Type*} (i : Fin n) (xSeq : Fin n → X) :
    embPre i (xPreSlice i xSeq) = fun j ↦ if j.1 < i.1 then some (xSeq j) else none := by
  funext j; dsimp only [embPre, xPreSlice]; split_ifs <;> rfl

/-- Message random variable `M` on `CodeSpace`. -/
def mVar {X S : Type*} {n ℓ r : ℕ} (ω : CodeSpace X S n ℓ r) : Fin ℓ → Bool := ω.1

/-- Definitional unfolding of `mVar`. -/
lemma mVar_def {X S : Type*} {n ℓ r : ℕ} (ω : CodeSpace X S n ℓ r) : mVar ω = ω.1 := by rfl

/-- Shared-key random variable `K` on `CodeSpace`. -/
def kVar {X S : Type*} {n ℓ r : ℕ} (ω : CodeSpace X S n ℓ r) : Fin r → Bool := ω.2.1

/-- Definitional unfolding of `kVar`. -/
lemma kVar_def {X S : Type*} {n ℓ r : ℕ} (ω : CodeSpace X S n ℓ r) : kVar ω = ω.2.1 := by rfl

/-- State-sequence random variable `S^n` on `CodeSpace`. -/
def sSeqVar {X S : Type*} {n ℓ r : ℕ} (ω : CodeSpace X S n ℓ r) : Fin n → S := ω.2.2.1

/-- Definitional unfolding of `sSeqVar`. -/
lemma sSeqVar_def {X S : Type*} {n ℓ r : ℕ} (ω : CodeSpace X S n ℓ r) :
    sSeqVar ω = ω.2.2.1 := by rfl

/-- Token-sequence random variable `X^n` on `CodeSpace`. -/
def xSeqVar {X S : Type*} {n ℓ r : ℕ} (ω : CodeSpace X S n ℓ r) : Fin n → X := ω.2.2.2

/-- Definitional unfolding of `xSeqVar`. -/
lemma xSeqVar_def {X S : Type*} {n ℓ r : ℕ} (ω : CodeSpace X S n ℓ r) :
    xSeqVar ω = ω.2.2.2 := by rfl

/-- `i`-th state coordinate `S_i` on `CodeSpace`. -/
def sVar {X S : Type*} {n ℓ r : ℕ} (i : Fin n) (ω : CodeSpace X S n ℓ r) : S := ω.2.2.1 i

/-- Definitional unfolding of `sVar`. -/
lemma sVar_def {X S : Type*} {n ℓ r : ℕ} (i : Fin n) (ω : CodeSpace X S n ℓ r) :
    sVar i ω = ω.2.2.1 i := by rfl

/-- `i`-th token coordinate `X_i` on `CodeSpace`. -/
def xVar {X S : Type*} {n ℓ r : ℕ} (i : Fin n) (ω : CodeSpace X S n ℓ r) : X := ω.2.2.2 i

/-- Definitional unfolding of `xVar`. -/
lemma xVar_def {X S : Type*} {n ℓ r : ℕ} (i : Fin n) (ω : CodeSpace X S n ℓ r) :
    xVar i ω = ω.2.2.2 i := by rfl

/-- Auxiliary random variable `U_i = (M, K, S_{i+1}^n, X^{i-1})` embedded in `UTime`. -/
def uVar {X S : Type*} {n ℓ r : ℕ} (i : Fin n) (ω : CodeSpace X S n ℓ r) :
    UTime n ℓ r S X :=
  ⟨ω.1, ω.2.1, fun j ↦ if i.1 < j.1 then some (ω.2.2.1 j) else none,
    fun j ↦ if j.1 < i.1 then some (ω.2.2.2 j) else none⟩

/-- Definitional unfolding of `uVar`. -/
lemma uVar_def {X S : Type*} {n ℓ r : ℕ} (i : Fin n) (ω : CodeSpace X S n ℓ r) :
    uVar i ω = ⟨ω.1, ω.2.1, fun j ↦ if i.1 < j.1 then some (ω.2.2.1 j) else none,
      fun j ↦ if j.1 < i.1 then some (ω.2.2.2 j) else none⟩ := by rfl

private lemma uVar_eq_slices {X S : Type*} {n ℓ r : ℕ} (i : Fin n) (ω : CodeSpace X S n ℓ r) :
    uVar i ω = ⟨mVar ω, kVar ω, embSuf i (sSufSlice i (sSeqVar ω)),
      embPre i (xPreSlice i (xSeqVar ω))⟩ := by
  rw [uVar_def, mVar_def, kVar_def, sSeqVar_def, xSeqVar_def, embSuf_sSufSlice, embPre_xPreSlice]

end SampleSpace

/-! ### 2. Entropy invariance under injective maps, chain rules, and TV contraction -/

section EntropyHelpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma shannonEntropyRVReal_comp_injective {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → α} (hZ : AEMeasurable Z P)
    {f : α → β} (hf : Function.Injective f) :
    shannonEntropyRVReal (f ∘ Z) P = shannonEntropyRVReal Z P := by
  have hfm : Measurable f := measurable_of_finite f
  have _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 ‹_›
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    ← AEMeasurable.map_map_of_aemeasurable hfm.aemeasurable hZ]
  conv_lhs => rw [← (P.map Z).toPMF_toMeasure, PMF.toMeasure_map _ _ hfm,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hf]
  conv_rhs => rw [← (P.map Z).toPMF_toMeasure, shannonEntropyReal_toMeasure]

private lemma condEntropyRVReal_comp_injective_left {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → γ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : α → β} (hf : Function.Injective f) :
    condEntropyRVReal (f ∘ U) V P = condEntropyRVReal U V P := by
  have hfm : Measurable f := measurable_of_finite f
  have hp := shannonEntropyRVReal_prod_eq_right (hfm.comp_aemeasurable hU) hV
  have hq := shannonEntropyRVReal_prod_eq_right hU hV
  have hinj : Function.Injective (Prod.map f (id : γ → γ)) := hf.prodMap Function.injective_id
  have hcomp := shannonEntropyRVReal_comp_injective (hU.prodMk hV) hinj
  change shannonEntropyRVReal (fun ω ↦ ((f ∘ U) ω, V ω)) P =
    shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P at hcomp
  linarith

private lemma condEntropyRVReal_comp_injective_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {g : β → γ} (hg : Function.Injective g) :
    condEntropyRVReal U (g ∘ V) P = condEntropyRVReal U V P := by
  have hgm : Measurable g := measurable_of_finite g
  have hp := shannonEntropyRVReal_prod_eq_right hU (hgm.comp_aemeasurable hV)
  have hq := shannonEntropyRVReal_prod_eq_right hU hV
  have hV_eq := shannonEntropyRVReal_comp_injective hV hg
  have hinj : Function.Injective (Prod.map (id : α → α) g) := Function.injective_id.prodMap hg
  have hcomp := shannonEntropyRVReal_comp_injective (hU.prodMk hV) hinj
  change shannonEntropyRVReal (fun ω ↦ (U ω, (g ∘ V) ω)) P =
    shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P at hcomp
  linarith

private lemma toReal_mutualInfoRV_comp_injective_left {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [Finite γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → γ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : α → β} (hf : Function.Injective f) :
    (mutualInfoRV (f ∘ U) V P).toReal = (mutualInfoRV U V P).toReal := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  have hfm : Measurable f := measurable_of_finite f
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hfm.comp_aemeasurable hU) hV,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV,
    shannonEntropyRVReal_comp_injective hU hf,
    condEntropyRVReal_comp_injective_left hU hV hf]

private lemma toReal_mutualInfoRV_comp_injective_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [Finite γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {g : β → γ} (hg : Function.Injective g) :
    (mutualInfoRV U (g ∘ V) P).toReal = (mutualInfoRV U V P).toReal := by
  have hgm : Measurable g := measurable_of_finite g
  rw [mutualInfoRV_comm hU (hgm.comp_aemeasurable hV),
    mutualInfoRV_comm hU hV, toReal_mutualInfoRV_comp_injective_left hV hU hg]

private lemma condMutualInfoRVReal_eq_sub_mutualInfoRV {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P =
      (mutualInfoRV (fun ω ↦ (U ω, W ω)) V P).toReal - (mutualInfoRV W V P).toReal := by
  rw [condMutualInfoRVReal_eq_joint hU hV hW,
    toReal_mutualInfoRV_eq_add_sub_joint (hU.prodMk hW) hV,
    toReal_mutualInfoRV_eq_add_sub_joint hW hV]
  let fswap : β × γ → γ × β := Prod.swap
  have hswap : shannonEntropyRVReal (fswap ∘ fun ω ↦ (V ω, W ω)) P =
      shannonEntropyRVReal (fun ω ↦ (V ω, W ω)) P :=
    shannonEntropyRVReal_comp_injective (hV.prodMk hW) Prod.swap_injective
  let ftr : (α × β) × γ → (α × γ) × β := fun p ↦ ((p.1.1, p.2), p.1.2)
  have hftr : Function.Injective ftr := fun x y h ↦ by
    rcases x with ⟨⟨u₁, v₁⟩, w₁⟩; rcases y with ⟨⟨u₂, v₂⟩, w₂⟩
    simp only [ftr, Prod.mk.injEq] at h ⊢; tauto
  have htriple : shannonEntropyRVReal (ftr ∘ fun ω ↦ ((U ω, V ω), W ω)) P =
      shannonEntropyRVReal (fun ω ↦ ((U ω, V ω), W ω)) P :=
    shannonEntropyRVReal_comp_injective ((hU.prodMk hV).prodMk hW) hftr
  change shannonEntropyRVReal (fun ω ↦ (W ω, V ω)) P = _ at hswap
  change shannonEntropyRVReal (fun ω ↦ ((U ω, W ω), V ω)) P = _ at htriple
  linarith

private lemma condMutualInfoRVReal_prod_left_sub {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {Z : Ω → δ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal U V W P =
      condMutualInfoRVReal (fun ω ↦ (U ω, Z ω)) V W P -
        condMutualInfoRVReal V Z (fun ω ↦ (U ω, W ω)) P := by
  rw [condMutualInfoRVReal_comm hU hV hW, condMutualInfoRVReal_eq_cond_sub hV hU hW,
    condMutualInfoRVReal_comm (hU.prodMk hZ) hV hW,
    condMutualInfoRVReal_eq_cond_sub hV (hU.prodMk hZ) hW,
    condMutualInfoRVReal_eq_cond_sub hV hZ (hU.prodMk hW)]
  let frearr : (α × δ) × γ → δ × α × γ := fun p ↦ (p.1.2, (p.1.1, p.2))
  have hfinj : Function.Injective frearr := fun x y h ↦ by
    rcases x with ⟨⟨u₁, z₁⟩, w₁⟩; rcases y with ⟨⟨u₂, z₂⟩, w₂⟩
    simp only [frearr, Prod.mk.injEq] at h ⊢; tauto
  have hrearr := condEntropyRVReal_comp_injective_right hV ((hU.prodMk hZ).prodMk hW) hfinj
  change condEntropyRVReal V (fun ω ↦ (Z ω, (U ω, W ω))) P = _ at hrearr
  linarith

private lemma condEntropyRVReal_pi_fin {Ω Z : Type*} {n : ℕ} {α : Fin n → Type*}
    [MeasurableSpace Ω] [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin n, Ω → α k} {V : Ω → Z}
    (hU : ∀ k, AEMeasurable (U k) P) (hV : AEMeasurable V P) :
    condEntropyRVReal (fun ω (k : Fin n) ↦ U k ω) V P =
      ∑ k : Fin n, condEntropyRVReal (U k)
        (fun ω ↦ (V ω, fun j : Fin k.1 ↦ U ⟨j.1, j.2.trans k.2⟩ ω)) P := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    let d : ∀ k : Fin 0, α k := fun k ↦ k.elim0
    have hconst : (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ d :=
      funext fun _ ↦ funext fun k ↦ k.elim0
    rw [hconst, condEntropyRVReal_const_left _ hV]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      (Fin.snocEquiv α).symm
    have he : e ∘ (fun ω (k : Fin (m + 1)) ↦ U k ω) =
        fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω) := by
      funext ω; ext1 <;> [rfl; (funext j; rfl)]
    have hsplit : condEntropyRVReal (fun ω (k : Fin (m + 1)) ↦ U k ω) V P =
        condEntropyRVReal (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) V P := by
      rw [← he]
      exact (condEntropyRVReal_comp_injective_left (AEMeasurable.of_eval hU) hV e.injective).symm
    have hswap : condEntropyRVReal (U (Fin.last m))
        (fun ω ↦ (fun j : Fin m ↦ U j.castSucc ω, V ω)) P =
        condEntropyRVReal (U (Fin.last m))
          (fun ω ↦ (V ω, fun j : Fin m ↦ U j.castSucc ω)) P := by
      have h := condEntropyRVReal_comp_injective_right (hU (Fin.last m))
        ((AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc).prodMk hV) Prod.swap_injective
      exact h.symm
    rw [hsplit, condEntropyRVReal_prod_left (hU (Fin.last m))
        (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hV,
      hswap, ih (fun j ↦ hU j.castSucc), Fin.sum_univ_castSucc]
    rfl

private lemma condMutualInfoRVReal_pi_fin {Ω α β γ : Type*} {n : ℕ}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → α} {X : Fin n → Ω → β} {V : Ω → γ}
    (hW : AEMeasurable W P) (hX : ∀ k, AEMeasurable (X k) P) (hV : AEMeasurable V P) :
    condMutualInfoRVReal W (fun ω (k : Fin n) ↦ X k ω) V P =
      ∑ k : Fin n, condMutualInfoRVReal W (X k)
        (fun ω ↦ (V ω, fun j : Fin k.1 ↦ X ⟨j.1, j.2.trans k.2⟩ ω)) P := by
  rw [condMutualInfoRVReal_comm hW (AEMeasurable.of_eval hX) hV,
    condMutualInfoRVReal_eq_cond_sub (AEMeasurable.of_eval hX) hW hV,
    condEntropyRVReal_pi_fin hX hV, condEntropyRVReal_pi_fin hX (hW.prodMk hV),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let frearr : (α × γ) × (Fin k.1 → β) → α × γ × (Fin k.1 → β) := fun p ↦ (p.1.1, (p.1.2, p.2))
  have hfinj : Function.Injective frearr := fun x y h ↦ by
    rcases x with ⟨⟨w₁, v₁⟩, p₁⟩; rcases y with ⟨⟨w₂, v₂⟩, p₂⟩
    simp only [frearr, Prod.mk.injEq] at h ⊢; tauto
  have hpre : AEMeasurable (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.2.trans k.2⟩ ω) P :=
    AEMeasurable.of_eval fun j : Fin k.1 ↦ hX ⟨j.1, j.2.trans k.2⟩
  have hrearr := condEntropyRVReal_comp_injective_right (hX k)
    ((hW.prodMk hV).prodMk hpre) hfinj
  change condEntropyRVReal (X k)
      (fun ω ↦ (W ω, (V ω, fun j : Fin k.1 ↦ X ⟨j.1, j.2.trans k.2⟩ ω))) P = _ at hrearr
  rw [← hrearr, ← condMutualInfoRVReal_eq_cond_sub (hX k) hW (hV.prodMk hpre),
    condMutualInfoRVReal_comm (hX k) hW (hV.prodMk hpre)]

/-- Convexity bound for `pmfTVDist` under `PMF.bind`:
`pmfTVDist (μ.bind p) q ≤ ∑ a, (μ a).toReal * pmfTVDist (p a) q`. -/
theorem pmfTVDist_bind_left_le {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (p : α → PMF β) (q : PMF β) :
    pmfTVDist (μ.bind p) q ≤ ∑ a : α, (μ a).toReal * pmfTVDist (p a) q := by
  have hl1 : pmfL1Dist (μ.bind p) q ≤ ∑ a : α, (μ a).toReal * pmfL1Dist (p a) q := by
    rw [pmfL1Dist_def]
    have hpt : ∀ b : β, |((μ.bind p) b).toReal - (q b).toReal| ≤
        ∑ a : α, (μ a).toReal * |(p a b).toReal - (q b).toReal| := fun b ↦ by
      have hbind : ((μ.bind p) b).toReal = ∑ a : α, (μ a).toReal * (p a b).toReal := by
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) ((p a).apply_ne_top b)]
        exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
      have hq : (q b).toReal = ∑ a : α, (μ a).toReal * (q b).toReal := by
        rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
      conv_lhs => rw [hbind, hq, ← Finset.sum_sub_distrib]
      calc |∑ a : α, ((μ a).toReal * (p a b).toReal - (μ a).toReal * (q b).toReal)|
          ≤ ∑ a : α, |(μ a).toReal * (p a b).toReal - (μ a).toReal * (q b).toReal| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : α, (μ a).toReal * |(p a b).toReal - (q b).toReal| := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc ∑ b : β, |((μ.bind p) b).toReal - (q b).toReal|
        ≤ ∑ b : β, ∑ a : α, (μ a).toReal * |(p a b).toReal - (q b).toReal| :=
          Finset.sum_le_sum fun b _ ↦ hpt b
      _ = ∑ a : α, (μ a).toReal * pmfL1Dist (p a) q := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, pmfL1Dist_def]
  simp only [pmfTVDist_eq_pmfL1Dist_div_two]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hl1 (by norm_num)

/-- Data-processing contraction of `pmfTVDist` under `PMF.map`. -/
theorem pmfTVDist_map_contraction {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (f : α → β) :
    pmfTVDist (p.map f) (q.map f) ≤ pmfTVDist p q := by
  classical
  have hl1 : pmfL1Dist (p.map f) (q.map f) ≤ pmfL1Dist p q := by
    rw [pmfL1Dist_def, pmfL1Dist_def,
      ← Finset.sum_fiberwise_of_maps_to (g := f) (fun x _ ↦ Finset.mem_univ (f x))]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hmap : ∀ (r : PMF α), (r.map f y).toReal = ∑ x with f x = y, (r x).toReal := fun r ↦ by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> [exact r.apply_ne_top x; simp],
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : y = f x <;> [simp [hx]; simp [hx, Ne.symm hx]]
    rw [hmap p, hmap q, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfTVDist_eq_pmfL1Dist_div_two]
  exact div_le_div_of_nonneg_right hl1 (by norm_num)

end EntropyHelpers

/-! ### 3. Independence properties of `inducedCodeJointPMF` and `baseJointPMF` -/

section CodeIndependence

private lemma indepFun_of_pmf_map_prod {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [Finite β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (p : PMF Ω) {f : Ω → α} {g : Ω → β} (hf : Measurable f) (hg : Measurable g)
    (hprod : ∀ x y, p.map (fun ω ↦ (f ω, g ω)) (x, y) = p.map f x * p.map g y) :
    f ⟂ᵢ[p.toMeasure] g := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    PMF.toMeasure_map _ _ (hf.prodMk hg), PMF.toMeasure_map _ _ hf, PMF.toMeasure_map _ _ hg,
    Measure.ext_iff_singleton]
  rintro ⟨x, y⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hprod x y

private lemma prod_fin_erase_eq {n : ℕ} (i : Fin n) {M : Type*} [CommMonoid M]
    (f : Fin n → M) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ j : {j : Fin n // j ≠ i}, f j.1 := by
  classical
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
    ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
      fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]
  rfl

private lemma map_eval_stateSeqPMF {S : Type*} [Finite S] (pS : PMF S) {n : ℕ} (i : Fin n) :
    (stateSeqPMF pS n).map (fun sSeq ↦ sSeq i) = pS := by
  classical
  let _ := Fintype.ofFinite S
  ext s; rw [PMF.map_apply, tsum_fintype]
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ S)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (s₀ : S) (g : ∀ j : {j : Fin n // j ≠ i}, S),
      (if s = eqv (s₀, g) i then stateSeqPMF pS n (eqv (s₀, g)) else 0) =
        if s = s₀ then pS s₀ * ∏ j : {j : Fin n // j ≠ i}, pS (g j) else 0 := by
    intro s₀ g
    have hi : eqv (s₀, g) i = s₀ := by simp [eqv]
    rw [hi]; split_ifs with hs
    · rw [stateSeqPMF_apply]
      have hprod : ∏ j : Fin n, pS (eqv (s₀, g) j) =
          pS (eqv (s₀, g) i) * ∏ j : {j : Fin n // j ≠ i}, pS (g j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi]
        congr 1; rw [prod_fin_erase_eq i]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [eqv, j.2]
      rwa [hi] at hprod
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single s]
  · simp only [ite_true]
    rw [← Finset.mul_sum]
    have hrest : (∑ g : ∀ j : {j : Fin n // j ≠ i}, S,
        ∏ j : {j : Fin n // j ≠ i}, pS (g j)) = 1 := by
      have hpi : ∀ g : ∀ j : {j : Fin n // j ≠ i}, S,
          ∏ j : {j : Fin n // j ≠ i}, pS (g j) =
            PMF.pi (fun _ : {j : Fin n // j ≠ i} ↦ pS) g := fun g ↦ (PMF.pi_apply _ g).symm
      simp_rw [hpi]
      simpa [tsum_fintype] using (PMF.pi fun _ : {j : Fin n // j ≠ i} ↦ pS).tsum_coe
    rw [hrest, mul_one]
  · intro s₀ _ hs₀; simp [Ne.symm hs₀]
  · intro hs; exact absurd (Finset.mem_univ s) hs

private lemma inducedCodeJointPMF_map_msg_key_apply {X S U : Type*} [Finite S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) (k : Fin r → Bool) :
    (inducedCodeJointPMF pS C).map (fun z ↦ (z.1, z.2.1)) (m, k) =
      ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let _ := Fintype.ofFinite S
  have hcomp : (fun z : CodeSpace X S n ℓ r ↦ (z.1, z.2.1)) =
      (fun w : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) ↦ (w.1, w.2.1)) ∘
        (fun z ↦ (z.1, z.2.1, z.2.2.1)) := rfl
  rw [hcomp, ← PMF.map_comp, PMF.map_apply, tsum_prod', tsum_eq_single m]
  · rw [tsum_prod', tsum_eq_single k]
    · simp only [inducedCodeJointPMF_map_msg_key_state_apply, ite_true,
        ENNReal.tsum_mul_left, (stateSeqPMF pS n).tsum_coe, mul_one]
    · intro k' hk'; simp [Ne.symm hk']
  · intro m' hm'; simp [Ne.symm hm']

private lemma inducedCodeJointPMF_map_msg_state_apply {X S U : Type*} [Finite S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r)
    (m : Fin ℓ → Bool) (sSeq : Fin n → S) :
    (inducedCodeJointPMF pS C).map (fun z ↦ (z.1, z.2.2.1)) (m, sSeq) =
      ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq := by
  classical
  let _ := Fintype.ofFinite S
  have hcomp : (fun z : CodeSpace X S n ℓ r ↦ (z.1, z.2.2.1)) =
      (fun w : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) ↦ (w.1, w.2.2)) ∘
        (fun z ↦ (z.1, z.2.1, z.2.2.1)) := rfl
  rw [hcomp, ← PMF.map_comp, PMF.map_apply, tsum_prod', tsum_eq_single m]
  · rw [tsum_prod', tsum_fintype]; dsimp only
    trans ∑ _k : Fin r → Bool,
        ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tsum_eq_single sSeq]
      · simp only [ite_true, inducedCodeJointPMF_map_msg_key_state_apply]
      · intro s' hs'; simp [Ne.symm hs']
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcardR : Fintype.card (Fin r → Bool) = 2 ^ r := by simp [Fintype.card_bool]
      rw [hcardR]
      calc ((2 ^ r : ℕ) : ℝ≥0∞) *
            (((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq)
          = ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ *
              (((2 ^ r : ℕ) : ℝ≥0∞) * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹) * stateSeqPMF pS n sSeq := by ring
        _ = ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq := by
            rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero r two_ne_zero))
              (ENNReal.natCast_ne_top _), mul_one]
  · intro m' hm'; simp [Ne.symm hm']

private lemma map_mVar_inducedCodeJointPMF {X S U : Type*} {n ℓ r : ℕ}
    (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) (m : Fin ℓ → Bool) :
    (inducedCodeJointPMF pS C).map mVar m = ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [show (mVar : CodeSpace X S n ℓ r → Fin ℓ → Bool) = Prod.fst from funext mVar_def,
    inducedCodeJointPMF_map_fst, PMF.uniformFintype_apply]; simp [Fintype.card_bool]

private lemma map_kVar_inducedCodeJointPMF {X S U : Type*} {n ℓ r : ℕ}
    (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) (k : Fin r → Bool) :
    (inducedCodeJointPMF pS C).map kVar k = ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [show (kVar : CodeSpace X S n ℓ r → Fin r → Bool) = fun z ↦ z.2.1 from funext kVar_def,
    inducedCodeJointPMF_map_key, PMF.uniformFintype_apply]; simp [Fintype.card_bool]

private lemma mVar_indepFun_kVar {X S U : Type*} [Finite X] [Finite S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    mVar ⟂ᵢ[(inducedCodeJointPMF pS C).toMeasure] kVar := by
  refine indepFun_of_pmf_map_prod _ (measurable_of_finite _) (measurable_of_finite _) fun m k ↦ ?_
  rw [map_mVar_inducedCodeJointPMF, map_kVar_inducedCodeJointPMF,
    show (fun ω : CodeSpace X S n ℓ r ↦ (mVar ω, kVar ω)) = fun z ↦ (z.1, z.2.1) from
      funext fun ω ↦ Prod.ext (mVar_def ω) (kVar_def ω)]
  exact inducedCodeJointPMF_map_msg_key_apply pS C m k

private lemma kVar_indepFun_mVar_sSeqVar {X S U : Type*} [Finite X] [Finite S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    kVar ⟂ᵢ[(inducedCodeJointPMF pS C).toMeasure] (fun ω ↦ (mVar ω, sSeqVar ω)) := by
  classical
  refine indepFun_of_pmf_map_prod _ (measurable_of_finite _) (measurable_of_finite _) ?_
  intro k ⟨m, sSeq⟩
  have h2 : (inducedCodeJointPMF pS C).map (fun ω ↦ (mVar ω, sSeqVar ω)) (m, sSeq) =
      ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq := by
    rw [show (fun ω : CodeSpace X S n ℓ r ↦ (mVar ω, sSeqVar ω)) = fun z ↦ (z.1, z.2.2.1) from
      funext fun ω ↦ Prod.ext (mVar_def ω) (sSeqVar_def ω)]
    exact inducedCodeJointPMF_map_msg_state_apply pS C m sSeq
  have h3 : (inducedCodeJointPMF pS C).map (fun ω ↦ (kVar ω, (mVar ω, sSeqVar ω))) (k, (m, sSeq)) =
      (inducedCodeJointPMF pS C).map (fun z ↦ (z.1, z.2.1, z.2.2.1)) (m, k, sSeq) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    have heqv : ((k, (m, sSeq)) = (kVar z, (mVar z, sSeqVar z))) ↔
        ((m, k, sSeq) = (z.1, z.2.1, z.2.2.1)) := by
      simp [kVar_def, mVar_def, sSeqVar_def, Prod.ext_iff]; tauto
    by_cases ha : (k, (m, sSeq)) = (kVar z, (mVar z, sSeqVar z))
    · simp [ha, heqv.mp ha]
    · simp [ha, mt heqv.mpr ha]
  rw [h3, inducedCodeJointPMF_map_msg_key_state_apply, map_kVar_inducedCodeJointPMF, h2]; ring

private lemma mVar_indepFun_sSeqVar {X S U : Type*} [Finite X] [Finite S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    mVar ⟂ᵢ[(inducedCodeJointPMF pS C).toMeasure] sSeqVar := by
  refine indepFun_of_pmf_map_prod _ (measurable_of_finite _) (measurable_of_finite _) ?_
  intro m sSeq
  have h2 : (inducedCodeJointPMF pS C).map sSeqVar sSeq = stateSeqPMF pS n sSeq := by
    rw [show (sSeqVar : CodeSpace X S n ℓ r → Fin n → S) = fun z ↦ z.2.2.1 from
      funext sSeqVar_def, inducedCodeJointPMF_map_state]
  rw [map_mVar_inducedCodeJointPMF, h2, show (fun ω : CodeSpace X S n ℓ r ↦ (mVar ω, sSeqVar ω)) =
    fun z ↦ (z.1, z.2.2.1) from funext fun ω ↦ Prod.ext (mVar_def ω) (sSeqVar_def ω)]
  exact inducedCodeJointPMF_map_msg_state_apply pS C m sSeq

private lemma msg_key_sSuf_indepFun_sVar {X S U : Type*} [Finite X] [Finite S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) (i : Fin n) :
    (fun ω ↦ (mVar ω, kVar ω, sSufSlice i (sSeqVar ω))) ⟂ᵢ[(inducedCodeJointPMF pS C).toMeasure]
      (sVar i) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite S
  let rest : CodeSpace X S n ℓ r → (Fin ℓ → Bool) × (Fin r → Bool) ×
      (∀ j : {j : Fin n // j ≠ i}, S) :=
    fun ω ↦ (mVar ω, kVar ω, fun j ↦ sSeqVar ω j.1)
  have hsplit : ∀ (m : Fin ℓ → Bool) (k : Fin r → Bool) (g : ∀ j : {j : Fin n // j ≠ i}, S)
      (s₀ : S),
      (inducedCodeJointPMF pS C).map (fun ω ↦ (rest ω, sVar i ω)) ((m, k, g), s₀) =
        ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ *
          (∏ j : {j : Fin n // j ≠ i}, pS (g j)) * pS s₀ := by
    classical
    intro m k g s₀
    let eqv : (S × ∀ j : {j : Fin n // j ≠ i}, S) ≃ (Fin n → S) :=
      (Equiv.piSplitAt i (fun _ : Fin n ↦ S)).symm
    let sSeq₀ := eqv (s₀, g)
    have hsSeq₀_i : sSeq₀ i = s₀ := by simp [sSeq₀, eqv]
    have hsSeq₀_ne : ∀ j : {j : Fin n // j ≠ i}, sSeq₀ j.1 = g j := fun j ↦ by
      simp [sSeq₀, eqv, j.2]
    have hcomp : (fun ω : CodeSpace X S n ℓ r ↦ (rest ω, sVar i ω)) =
        (fun w : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin n → S) ↦
          ((w.1, w.2.1, fun j ↦ w.2.2 j.1), w.2.2 i)) ∘ (fun z ↦ (z.1, z.2.1, z.2.2.1)) := by
      funext ω; simp [rest, mVar_def, kVar_def, sSeqVar_def, sVar_def]
    rw [hcomp, ← PMF.map_comp, PMF.map_apply, tsum_eq_single (m, k, sSeq₀)]
    · have hev : ((m, k, fun j : {j : Fin n // j ≠ i} ↦ sSeq₀ j.1), sSeq₀ i) =
          ((m, k, g), s₀) :=
        Prod.ext (Prod.ext rfl (Prod.ext rfl (funext hsSeq₀_ne))) hsSeq₀_i
      dsimp only; split_ifs with hcond
      · rw [inducedCodeJointPMF_map_msg_key_state_apply, stateSeqPMF_apply]
        have hprod : ∏ j : Fin n, pS (sSeq₀ j) =
            (∏ j : {j : Fin n // j ≠ i}, pS (g j)) * pS s₀ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hsSeq₀_i, mul_comm]
          congr 1; rw [prod_fin_erase_eq i]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← hsSeq₀_ne j]
        rw [hprod]; ring
      · exact absurd hev.symm hcond
    · rintro ⟨m', k', sSeq'⟩ hne
      have hne' : ¬ ((m, k, g), s₀) = ((m', k', fun j ↦ sSeq' j.1), sSeq' i) := fun h ↦ by
        apply hne; simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl, hg⟩, hs⟩
        refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
        by_cases hji : j = i
        · subst hji; exact hs.symm.trans hsSeq₀_i.symm
        · have hj := congrFun hg ⟨j, hji⟩; exact hj.symm.trans (hsSeq₀_ne ⟨j, hji⟩).symm
      simp [hne']
  have hrest : rest ⟂ᵢ[(inducedCodeJointPMF pS C).toMeasure] (sVar i) := by
    refine indepFun_of_pmf_map_prod _ (measurable_of_finite _) (measurable_of_finite _) ?_
    rintro ⟨m, k, g⟩ s₀
    have hrest_marg : (inducedCodeJointPMF pS C).map rest (m, k, g) =
        ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ *
          ∏ j : {j : Fin n // j ≠ i}, pS (g j) := by
      classical
      have h1 : (inducedCodeJointPMF pS C).map rest (m, k, g) =
          ((inducedCodeJointPMF pS C).map (fun ω ↦ (rest ω, sVar i ω))).map Prod.fst (m, k, g) := by
        rw [PMF.map_comp]; rfl
      rw [h1, PMF.map_fst_apply_fintype]
      simp_rw [hsplit m k g, ← Finset.mul_sum]
      have hpS : ∑ s : S, pS s = 1 := (tsum_fintype (fun s : S ↦ pS s)).symm.trans pS.tsum_coe
      rw [hpS, mul_one]
    have hs_marg : (inducedCodeJointPMF pS C).map (sVar i) s₀ = pS s₀ := by
      have hscomp : (sVar i : CodeSpace X S n ℓ r → S) =
          (fun sSeq : Fin n → S ↦ sSeq i) ∘ sSeqVar := funext fun ω ↦ by
        rw [Function.comp_apply, sVar_def, sSeqVar_def]
      have hsmap : (inducedCodeJointPMF pS C).map sSeqVar = stateSeqPMF pS n := by
        rw [show (sSeqVar : CodeSpace X S n ℓ r → Fin n → S) = fun z ↦ z.2.2.1 from
          funext fun ω ↦ sSeqVar_def ω, inducedCodeJointPMF_map_state]
      rw [hscomp, ← PMF.map_comp, hsmap, map_eval_stateSeqPMF]
    rw [hsplit m k g s₀, hrest_marg, hs_marg]
  let proj : (Fin ℓ → Bool) × (Fin r → Bool) × (∀ j : {j : Fin n // j ≠ i}, S) →
      (Fin ℓ → Bool) × (Fin r → Bool) × (Fin (n - 1 - i.1) → S) :=
    fun p ↦ (p.1, p.2.1, fun j ↦ p.2.2 ⟨⟨i.1 + 1 + j.1, by omega⟩,
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩)
  exact hrest.comp (measurable_of_finite proj) (measurable_of_finite (id : S → S))

end CodeIndependence

/-! ### 4. Total-variation covertness bounds and Gelfand–Pinsker converse bound -/

section Bounds

/-- Total-variation distance between the code-induced `(S^n, X^n)` marginal and `baseJointPMF` is
bounded above by `watermarkMaxCovertTV pS pXGivenS C`. -/
theorem pmfTVDist_inducedCodeSX_le_watermarkMaxCovertTV {X S U : Type*} [Fintype X] [Fintype S]
    {n ℓ r : ℕ} (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (C : WatermarkBlockCode X S U n ℓ r) :
    pmfTVDist ((inducedCodeJointPMF pS C).map (fun z ↦ (z.2.2.1, z.2.2.2)))
        (baseJointPMF pS pXGivenS n) ≤
      watermarkMaxCovertTV pS pXGivenS C := by
  rw [inducedCodeJointPMF_map_snd_snd]
  refine (pmfTVDist_bind_left_le _ _ _).trans ?_
  calc ∑ m : Fin ℓ → Bool,
        ((PMF.uniformFintype (Fin ℓ → Bool) m).toReal *
          pmfTVDist (inducedMsgJointPMF pS C m) (baseJointPMF pS pXGivenS n))
      ≤ ∑ m : Fin ℓ → Bool,
          ((PMF.uniformFintype (Fin ℓ → Bool) m).toReal * watermarkMaxCovertTV pS pXGivenS C) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (by rw [← watermarkCovertTV_def]; exact watermarkCovertTV_le_watermarkMaxCovertTV _ _ _ m)
          ENNReal.toReal_nonneg
    _ = watermarkMaxCovertTV pS pXGivenS C := by
        rw [← Finset.sum_mul, (PMF.uniformFintype _).sum_toReal_eq_one, one_mul]

/-- Measure-theoretic version of `pmfTVDist_inducedCodeSX_le_watermarkMaxCovertTV`. -/
theorem tvDist_inducedCodeSX_le_watermarkMaxCovertTV {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (C : WatermarkBlockCode X S U n ℓ r) :
    tvDist ((inducedCodeJointPMF pS C).toMeasure.map (fun z ↦ (z.2.2.1, z.2.2.2)))
        (baseJointPMF pS pXGivenS n).toMeasure / 2 ≤
      watermarkMaxCovertTV pS pXGivenS C := by
  rw [PMF.toMeasure_map _ _ (measurable_of_finite _), ← pmfTVDist_eq_tvDist_div_two]
  exact pmfTVDist_inducedCodeSX_le_watermarkMaxCovertTV pS pXGivenS C

/-- Upper bound on `I(M; S^n, X^n)` in terms of `watermarkMaxCovertTV`. -/
theorem mutualInfoRV_msg_stateToken_le {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (C : WatermarkBlockCode X S U n ℓ r) :
    (mutualInfoRV mVar (fun ω ↦ (sSeqVar ω, xSeqVar ω))
      (inducedCodeJointPMF pS C).toMeasure).toReal / Real.log 2 ≤
      2 * ((n : ℝ) * watermarkMaxCovertTV pS pXGivenS C *
        Real.logb 2 (Fintype.card X * Fintype.card S) +
        Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) / Real.log 2) := by
  classical
  set P := (inducedCodeJointPMF pS C).toMeasure
  set pMSX : PMF ((Fin ℓ → Bool) × (Fin n → S) × (Fin n → X)) :=
    (inducedCodeJointPMF pS C).map (fun z ↦ (z.1, (z.2.2.1, z.2.2.2)))
  set pSX : PMF ((Fin n → S) × (Fin n → X)) :=
    (inducedCodeJointPMF pS C).map (fun z ↦ (z.2.2.1, z.2.2.2))
  set base := baseJointPMF pS pXGivenS n
  set σ := watermarkMaxCovertTV pS pXGivenS C
  have hσ0 : 0 ≤ σ := watermarkMaxCovertTV_nonneg pS pXGivenS C
  have hp_fst : pMSX.map Prod.fst = PMF.uniformFintype (Fin ℓ → Bool) := by
    rw [show pMSX.map Prod.fst = (inducedCodeJointPMF pS C).map Prod.fst from by
      rw [PMF.map_comp]; rfl, inducedCodeJointPMF_map_fst]
  have hp_snd : pMSX.map Prod.snd = pSX := by rw [PMF.map_comp]; rfl
  have hfiber (m : Fin ℓ → Bool) (hm : pMSX.map Prod.fst m ≠ 0) :
      (pMSX.fiberCond Prod.fst m hm).map Prod.snd = inducedMsgJointPMF pS C m := by
    have hm' : (PMF.uniformFintype (Fin ℓ → Bool) m) = ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [PMF.uniformFintype_apply]; simp [Fintype.card_bool]
    have hpm : pMSX.map Prod.fst m = ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ := by rw [hp_fst, hm']
    ext ⟨sSeq, xSeq⟩
    rw [PMF.map_snd_apply_fintype, Finset.sum_eq_single m]
    · have hmem : (m, (sSeq, xSeq)) ∈ Prod.fst ⁻¹' ({m} : Set (Fin ℓ → Bool)) := rfl
      rw [PMF.fiberCond_apply, Set.indicator_of_mem hmem, hpm, inv_inv]
      have hsum_k : pMSX (m, (sSeq, xSeq)) =
          ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * inducedMsgJointPMF pS C m (sSeq, xSeq) := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single m]
        · simp only [Fintype.sum_prod_type]
          trans ∑ k : Fin r → Bool, inducedCodeJointPMF pS C (m, k, sSeq, xSeq)
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single sSeq, Finset.sum_eq_single xSeq]
            · simp
            · intro x' _ hx'; simp [Ne.symm hx']
            · intro hx; exact absurd (Finset.mem_univ xSeq) hx
            · intro s' _ hs'; simp [Ne.symm hs']
            · intro hs; exact absurd (Finset.mem_univ sSeq) hs
          · simp_rw [inducedCodeJointPMF_apply_eq_mul, inducedMsgJointPMF_apply_eq_mul]
            have hchan : inducedChannel C m sSeq xSeq =
                (∑ k : Fin r → Bool, C.channel (C.encoder sSeq m k, sSeq) xSeq) *
                  ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [inducedChannel_apply, ENNReal.div_eq_inv_mul, mul_comm]
            rw [hchan]
            have hf1 (k : Fin r → Bool) :
                ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq *
                  C.channel (C.encoder sSeq m k, sSeq) xSeq =
                ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ * stateSeqPMF pS n sSeq *
                  ((2 ^ r : ℕ) : ℝ≥0∞)⁻¹ * C.channel (C.encoder sSeq m k, sSeq) xSeq := by ring
            simp_rw [hf1, ← Finset.mul_sum]; ring
        · intro m' _ hm'; simp [Ne.symm hm']
        · intro hm_u; exact absurd (Finset.mem_univ m) hm_u
      rw [hsum_k, mul_comm ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹, mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), mul_one]
    · intro m' _ hm'; simp [PMF.fiberCond_apply, hm']
    · intro hm_u; exact absurd (Finset.mem_univ m) hm_u
  have hmi_eq : (mutualInfoRV mVar (fun ω ↦ (sSeqVar ω, xSeqVar ω)) P).toReal / Real.log 2 =
      pmfEntropyBase 2 pSX -
        ∑ m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹ * pmfEntropyBase 2 (inducedMsgJointPMF pS C m) := by
    have hmap : P.map (fun ω ↦ (mVar ω, (sSeqVar ω, xSeqVar ω))) = pMSX.toMeasure := by
      have hf : (fun ω : CodeSpace X S n ℓ r ↦ (mVar ω, (sSeqVar ω, xSeqVar ω))) =
          fun z ↦ (z.1, (z.2.2.1, z.2.2.2)) :=
        funext fun ω ↦ Prod.ext (mVar_def ω) (Prod.ext (sSeqVar_def ω) (xSeqVar_def ω))
      rw [hf, PMF.toMeasure_map _ _ (measurable_of_finite _)]
    rw [mutualInfoRV_def, hmap, toReal_mutualInfo_eq,
      Measure.fst, Measure.snd, PMF.toMeasure_map _ _ measurable_fst,
      PMF.toMeasure_map _ _ measurable_snd, shannonEntropyReal_toMeasure,
      shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
      pmfShannonEntropyReal_grouping pMSX Prod.fst, hp_snd]
    have hsum_f : (∑ m : Fin ℓ → Bool,
        if hm : pMSX.map Prod.fst m ≠ 0 then
          (pMSX.map Prod.fst m).toReal * pmfShannonEntropyReal (pMSX.fiberCond Prod.fst m hm)
        else 0) =
        ∑ m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹ *
          pmfShannonEntropyReal (inducedMsgJointPMF pS C m) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_ne : pMSX.map Prod.fst m ≠ 0 := by rw [hp_fst]; simp
      rw [dite_eq_left hm_ne, hp_fst, PMF.uniformFintype_apply]
      have hcardL : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by simp [Fintype.card_bool]
      have hent : pmfShannonEntropyReal (pMSX.fiberCond Prod.fst m hm_ne) =
          pmfShannonEntropyReal (inducedMsgJointPMF pS C m) := by
        rw [← hfiber m hm_ne]
        refine ((pmfShannonEntropyReal_map_eq_iff _ _).2 ?_).symm
        rintro ⟨m₁, z₁⟩ hz₁ ⟨m₂, z₂⟩ hz₂ heq
        rw [PMF.support_fiberCond] at hz₁ hz₂
        exact Prod.ext (hz₁.1.trans hz₂.1.symm) heq
      rw [hent, hcardL, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsum_f]
    simp only [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, Nat.cast_ofNat]
    have hsum_eq : ∑ m : Fin ℓ → Bool,
        (2 ^ ℓ : ℝ)⁻¹ * (pmfShannonEntropyReal (inducedMsgJointPMF pS C m) / Real.log 2) =
        (∑ m : Fin ℓ → Bool,
          (2 ^ ℓ : ℝ)⁻¹ * pmfShannonEntropyReal (inducedMsgJointPMF pS C m)) / Real.log 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ (mul_div_assoc _ _ _).symm
    rw [hsum_eq]; ring
  have hcard_sx : Real.logb 2 (Fintype.card ((Fin n → S) × (Fin n → X))) =
      (n : ℝ) * Real.logb 2 (Fintype.card X * Fintype.card S) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, mul_comm,
      ← mul_pow, Nat.cast_pow, Nat.cast_mul, Real.logb, Real.log_pow, Real.logb]; ring
  have hlog_card_nn : 0 ≤ Real.logb 2 (Fintype.card X * Fintype.card S) := by
    have _ : Nonempty S := pS.support_nonempty.nonempty
    have _ : Nonempty X := (pXGivenS pS.support_nonempty.some).support_nonempty.nonempty
    have h1 : (1 : ℝ) ≤ Fintype.card X * Fintype.card S := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
    exact Real.logb_nonneg (by norm_num) h1
  have hbound (q : PMF ((Fin n → S) × (Fin n → X))) (hq : pmfTVDist q base ≤ σ) :
      |pmfEntropyBase 2 q - pmfEntropyBase 2 base| ≤
        (n : ℝ) * σ * Real.logb 2 (Fintype.card X * Fintype.card S) +
          Real.binEntropy (min σ (1 / 2)) / Real.log 2 := by
    have h1 := abs_pmfEntropyBase_sub_le_monotone 2 q base
    simp only [Nat.cast_ofNat] at h1; rw [hcard_sx] at h1
    have hmon := monotoneOn_binEntropy_min (pmfTVDist_nonneg q base) hσ0 hq
    refine h1.trans (add_le_add ?_ (div_le_div_of_nonneg_right hmon log_two_pos.le))
    have hmul : pmfTVDist q base * ((n : ℝ) * Real.logb 2 (Fintype.card X * Fintype.card S)) ≤
        σ * ((n : ℝ) * Real.logb 2 (Fintype.card X * Fintype.card S)) :=
      mul_le_mul_of_nonneg_right hq (mul_nonneg (Nat.cast_nonneg n) hlog_card_nn)
    linarith
  have hmix_bd := hbound pSX (pmfTVDist_inducedCodeSX_le_watermarkMaxCovertTV pS pXGivenS C)
  have hmsg_bd (m : Fin ℓ → Bool) :
      |pmfEntropyBase 2 (inducedMsgJointPMF pS C m) - pmfEntropyBase 2 base| ≤
        (n : ℝ) * σ * Real.logb 2 (Fintype.card X * Fintype.card S) +
          Real.binEntropy (min σ (1 / 2)) / Real.log 2 :=
    hbound (inducedMsgJointPMF pS C m)
      (by rw [← watermarkCovertTV_def]; exact watermarkCovertTV_le_watermarkMaxCovertTV _ _ _ m)
  have hsplit : pmfEntropyBase 2 pSX -
      ∑ m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹ * pmfEntropyBase 2 (inducedMsgJointPMF pS C m) =
      (pmfEntropyBase 2 pSX - pmfEntropyBase 2 base) +
        ∑ m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹ *
          (pmfEntropyBase 2 base - pmfEntropyBase 2 (inducedMsgJointPMF pS C m)) := by
    have hsum_unif : ∑ _m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹ = 1 := by simp [Fintype.card_bool]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_unif, one_mul]; ring
  have hmsg_sum : ∑ m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹ *
      (pmfEntropyBase 2 base - pmfEntropyBase 2 (inducedMsgJointPMF pS C m)) ≤
      (n : ℝ) * σ * Real.logb 2 (Fintype.card X * Fintype.card S) +
        Real.binEntropy (min σ (1 / 2)) / Real.log 2 := by
    calc ∑ m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹ *
          (pmfEntropyBase 2 base - pmfEntropyBase 2 (inducedMsgJointPMF pS C m))
        ≤ ∑ _m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹ *
            ((n : ℝ) * σ * Real.logb 2 (Fintype.card X * Fintype.card S) +
              Real.binEntropy (min σ (1 / 2)) / Real.log 2) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hmsg_bd m)) (by positivity)
      _ = (n : ℝ) * σ * Real.logb 2 (Fintype.card X * Fintype.card S) +
            Real.binEntropy (min σ (1 / 2)) / Real.log 2 := by
          rw [← Finset.sum_mul, show (∑ _m : Fin ℓ → Bool, (2 ^ ℓ : ℝ)⁻¹) = 1 by
            simp [Fintype.card_bool], one_mul]
  rw [hmi_eq, hsplit]
  linarith [(le_abs_self _).trans hmix_bd]

private lemma condMutualInfoRVReal_xCoord_aCoord_sCoord_base_eq_zero {X S : Type*}
    [Fintype X] [Fintype S] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S] {n : ℕ}
    (pS : PMF S) (pXGivenS : DiscreteChannel S X) (i : Fin n) :
    let aCoord : (Fin n → S) × (Fin n → X) →
        (Fin i.1 → X) × (Fin i.1 → S) × (Fin (n - 1 - i.1) → S) :=
      fun p ↦ (xPreSlice i p.2, sPreSlice i p.1, sSufSlice i p.1)
    condMutualInfoRVReal (fun p ↦ p.2 i) aCoord (fun p ↦ p.1 i)
      (baseJointPMF pS pXGivenS n).toMeasure = 0 := by
  intro aCoord
  let Q := (baseJointPMF pS pXGivenS n).toMeasure
  let rest : (Fin n → S) × (Fin n → X) → ∀ j : {j : Fin n // j ≠ i}, S × X :=
    fun p j ↦ (p.1 j.1, p.2 j.1)
  have hjoint : ∀ (x₀ : X) (s₀ : S) (g : ∀ j : {j : Fin n // j ≠ i}, S × X),
      (baseJointPMF pS pXGivenS n).map
        (fun p : (Fin n → S) × (Fin n → X) ↦ ((p.2 i, p.1 i), rest p)) ((x₀, s₀), g) =
        channelJointPMF pS pXGivenS (s₀, x₀) *
          ∏ j : {j : Fin n // j ≠ i}, channelJointPMF pS pXGivenS (g j) := by
    classical
    intro x₀ s₀ g
    let eqv : ((S × X) × ∀ j : {j : Fin n // j ≠ i}, S × X) ≃ (Fin n → S × X) :=
      (Equiv.piSplitAt i (fun _ : Fin n ↦ S × X)).symm
    let p₀ : (Fin n → S) × (Fin n → X) := (seqProdEquiv S X n).symm (eqv ((s₀, x₀), g))
    have hp₀_i : (p₀.2 i, p₀.1 i) = (x₀, s₀) := by simp [p₀, eqv]
    have hp₀_ne : ∀ j : {j : Fin n // j ≠ i}, (p₀.1 j.1, p₀.2 j.1) = g j := fun j ↦ by
      simp [p₀, eqv, j.2]
    rw [PMF.map_apply, tsum_eq_single p₀]
    · have hp₀ : ((p₀.2 i, p₀.1 i), rest p₀) = ((x₀, s₀), g) :=
        Prod.ext hp₀_i (funext hp₀_ne)
      split_ifs with hcond
      · rw [baseJointPMF_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hi_val : pS (p₀.1 i) * pXGivenS (p₀.1 i) (p₀.2 i) =
            channelJointPMF pS pXGivenS (s₀, x₀) := by
          have h1 : p₀.1 i = s₀ := congrArg Prod.snd hp₀_i
          have h2 : p₀.2 i = x₀ := congrArg Prod.fst hp₀_i
          rw [h1, h2, channelJointPMF_apply]
        rw [hi_val]; congr 1
        rw [prod_fin_erase_eq i]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h1 : p₀.1 j.1 = (g j).1 := congrArg Prod.fst (hp₀_ne j)
        have h2 : p₀.2 j.1 = (g j).2 := congrArg Prod.snd (hp₀_ne j)
        change pS (p₀.1 j.1) * pXGivenS (p₀.1 j.1) (p₀.2 j.1) = _
        rw [h1, h2, channelJointPMF_apply]
      · exact absurd hp₀.symm hcond
    · intro p hne
      have hne' : ¬ ((x₀, s₀), g) = ((p.2 i, p.1 i), rest p) := fun h ↦ by
        apply hne; simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨hx, hs⟩, hg⟩
        ext j
        · by_cases hji : j = i
          · subst hji; exact hs.symm.trans (congrArg Prod.snd hp₀_i).symm
          · exact (congrArg (fun f ↦ (f ⟨j, hji⟩).1) hg).symm.trans
              (congrArg Prod.fst (hp₀_ne ⟨j, hji⟩)).symm
        · by_cases hji : j = i
          · subst hji; exact hx.symm.trans (congrArg Prod.fst hp₀_i).symm
          · exact (congrArg (fun f ↦ (f ⟨j, hji⟩).2) hg).symm.trans
              (congrArg Prod.snd (hp₀_ne ⟨j, hji⟩)).symm
      simp [hne']
  have hindep_rest : (fun p : (Fin n → S) × (Fin n → X) ↦ (p.2 i, p.1 i)) ⟂ᵢ[Q] rest := by
    refine indepFun_of_pmf_map_prod _ (measurable_of_finite _) (measurable_of_finite _) ?_
    rintro ⟨x₀, s₀⟩ g
    have hm1 : (baseJointPMF pS pXGivenS n).map (fun p ↦ (p.2 i, p.1 i)) (x₀, s₀) =
        channelJointPMF pS pXGivenS (s₀, x₀) := by
      classical
      have h1 : (baseJointPMF pS pXGivenS n).map (fun p ↦ (p.2 i, p.1 i)) (x₀, s₀) =
          ((baseJointPMF pS pXGivenS n).map
            (fun p ↦ ((p.2 i, p.1 i), rest p))).map Prod.fst (x₀, s₀) := by
        rw [PMF.map_comp]; rfl
      rw [h1, PMF.map_fst_apply_fintype]
      simp_rw [hjoint x₀ s₀, ← Finset.mul_sum]
      have hsum_g : (∑ g : ∀ j : {j : Fin n // j ≠ i}, S × X,
          ∏ j : {j : Fin n // j ≠ i}, channelJointPMF pS pXGivenS (g j)) = 1 := by
        have hpi : ∀ g : ∀ j : {j : Fin n // j ≠ i}, S × X,
            ∏ j : {j : Fin n // j ≠ i}, channelJointPMF pS pXGivenS (g j) =
              PMF.pi (fun _ : {j : Fin n // j ≠ i} ↦ channelJointPMF pS pXGivenS) g :=
          fun g ↦ (PMF.pi_apply _ g).symm
        simp_rw [hpi]
        simpa [tsum_fintype] using
          (PMF.pi fun _ : {j : Fin n // j ≠ i} ↦ channelJointPMF pS pXGivenS).tsum_coe
      rw [hsum_g, mul_one]
    have hm2 : (baseJointPMF pS pXGivenS n).map rest g =
        ∏ j : {j : Fin n // j ≠ i}, channelJointPMF pS pXGivenS (g j) := by
      have h1 : (baseJointPMF pS pXGivenS n).map rest g =
          ((baseJointPMF pS pXGivenS n).map
            (fun p ↦ ((p.2 i, p.1 i), rest p))).map Prod.snd g := by
        rw [PMF.map_comp]; rfl
      rw [h1, PMF.map_snd_apply_fintype]
      have hjoint_g (p : X × S) : (baseJointPMF pS pXGivenS n).map
          (fun p : (Fin n → S) × (Fin n → X) ↦ ((p.2 i, p.1 i), rest p)) (p, g) =
          channelJointPMF pS pXGivenS (p.2, p.1) *
            ∏ j : {j : Fin n // j ≠ i}, channelJointPMF pS pXGivenS (g j) :=
        hjoint p.1 p.2 g
      simp_rw [hjoint_g, ← Finset.sum_mul]
      have hsum_xs : ∑ xs : X × S, channelJointPMF pS pXGivenS (xs.2, xs.1) = 1 := by
        rw [show (∑ xs : X × S, channelJointPMF pS pXGivenS (xs.2, xs.1)) =
            ∑ xs : X × S, channelJointPMF pS pXGivenS ((Equiv.prodComm X S) xs) from rfl,
          (Equiv.prodComm X S).sum_comp]
        simpa [tsum_fintype] using (channelJointPMF pS pXGivenS).tsum_coe
      rw [hsum_xs, one_mul]
    rw [hjoint x₀ s₀ g, hm1, hm2]
  let φ : (∀ j : {j : Fin n // j ≠ i}, S × X) →
      (Fin i.1 → X) × (Fin i.1 → S) × (Fin (n - 1 - i.1) → S) :=
    fun f ↦ (fun j ↦ (f ⟨⟨j.1, j.2.trans i.2⟩, Fin.ne_of_lt j.2⟩).2,
      fun j ↦ (f ⟨⟨j.1, j.2.trans i.2⟩, Fin.ne_of_lt j.2⟩).1,
      fun j ↦ (f ⟨⟨i.1 + 1 + j.1, by omega⟩,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩).1)
  have hindep_a : (fun p : (Fin n → S) × (Fin n → X) ↦ (p.2 i, p.1 i)) ⟂ᵢ[Q] aCoord :=
    hindep_rest.comp (measurable_of_finite id) (measurable_of_finite φ)
  have hindep_s : (fun p : (Fin n → S) × (Fin n → X) ↦ p.1 i) ⟂ᵢ[Q] aCoord :=
    hindep_a.comp (measurable_of_finite Prod.snd) (measurable_of_finite id)
  rw [condMutualInfoRVReal_eq_sub_mutualInfoRV (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable]
  rw [(mutualInfoRV_eq_zero_iff_indepFun (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable).2 hindep_a,
    (mutualInfoRV_eq_zero_iff_indepFun (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable).2 hindep_s, ENNReal.toReal_zero, sub_self]

private lemma converse_gp_fano {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (ℓ : ℝ) * Real.log 2 ≤
      condMutualInfoRVReal mVar xSeqVar kVar (inducedCodeJointPMF pS C).toMeasure +
        (Real.binEntropy (watermarkAvgError pS C) +
          watermarkAvgError pS C * ((ℓ : ℝ) * Real.log 2)) := by
  let P := (inducedCodeJointPMF pS C).toMeasure
  let δ := watermarkAvgError pS C
  have hδ0 : 0 ≤ δ := watermarkAvgError_nonneg pS C
  have hδ1 : δ ≤ 1 := watermarkAvgError_le_one pS C
  have hm_ae : AEMeasurable mVar P := (measurable_of_finite mVar).aemeasurable
  have hk_ae : AEMeasurable kVar P := (measurable_of_finite kVar).aemeasurable
  have hxSeq_ae : AEMeasurable xSeqVar P := (measurable_of_finite xSeqVar).aemeasurable
  have hHm : shannonEntropyRVReal mVar P = (ℓ : ℝ) * Real.log 2 := by
    have hcard : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by simp [Fintype.card_bool]
    have hunif : P.map mVar = (PMF.uniformFintype (Fin ℓ → Bool)).toMeasure := by
      have hm_eq : (mVar : CodeSpace X S n ℓ r → Fin ℓ → Bool) = Prod.fst :=
        funext mVar_def
      rw [hm_eq, PMF.toMeasure_map _ _ (measurable_of_finite _)]; congr 1
      exact inducedCodeJointPMF_map_fst pS C
    rw [shannonEntropyRVReal_def, hunif, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin ℓ → Bool))).2 rfl,
      hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hcond_eq : shannonEntropyRVReal mVar P = condEntropyRVReal mVar kVar P :=
    ((condEntropyRVReal_eq_shannonEntropyRVReal_iff hm_ae hk_ae).2 (mVar_indepFun_kVar pS C)).symm
  have hsplit := condMutualInfoRVReal_eq_cond_sub hm_ae hxSeq_ae hk_ae
  rw [← hcond_eq, hHm] at hsplit
  have hrem : condEntropyRVReal mVar (fun ω ↦ (xSeqVar ω, kVar ω)) P ≤
      Real.binEntropy δ + δ * ((ℓ : ℝ) * Real.log 2) := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · let m0 : CodeSpace X S n 0 r → (Fin 0 → Bool) := fun _ j ↦ j.elim0
      have hconst : (mVar : CodeSpace X S n 0 r → Fin 0 → Bool) = m0 :=
        funext fun _ ↦ funext fun j ↦ j.elim0
      rw [hconst, condEntropyRVReal_const_left _ (hxSeq_ae.prodMk hk_ae)]
      simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
      exact Real.binEntropy_nonneg hδ0 hδ1
    · have hcard2 : 2 ≤ Fintype.card (Fin ℓ → Bool) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.le_self_pow hℓ0 2
      let gHat : (Fin n → X) × (Fin r → Bool) → (Fin ℓ → Bool) := fun p ↦ C.decoder p.1 p.2
      have herr : P.real {ω | gHat (xSeqVar ω, kVar ω) ≠ mVar ω} = δ := by
        have hset : {ω : CodeSpace X S n ℓ r | gHat (xSeqVar ω, kVar ω) ≠ mVar ω} =
            {z | C.decoder z.2.2.2 z.2.1 ≠ z.1} := by
          ext ω; simp [gHat, xSeqVar_def, kVar_def, mVar_def]
        rw [hset]; exact (watermarkAvgError_eq_measureReal pS C).symm
      have hfano_q := condEntropyRVReal_le_binEntropy_add_mul_log hcard2 hm_ae
        (hxSeq_ae.prodMk hk_ae) (measurable_of_finite gHat)
      rw [herr] at hfano_q
      have hlog_le : Real.log ((Fintype.card (Fin ℓ → Bool) : ℝ) - 1) ≤ (ℓ : ℝ) * Real.log 2 := by
        have hcard : (Fintype.card (Fin ℓ → Bool) : ℝ) = (2 : ℝ) ^ ℓ := by
          simp [Fintype.card_bool]
        rw [hcard, ← Real.log_pow]
        have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
          have : (2 : ℕ) ≤ 2 ^ ℓ := Nat.le_self_pow hℓ0 2
          exact_mod_cast this
        exact Real.log_le_log (by linarith) (by linarith)
      exact hfano_q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le hδ0))
  linarith

private lemma converse_gp_csiszar {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    ∑ i : Fin n, condMutualInfoRVReal (xVar i) (fun ω ↦ sSufSlice i (sSeqVar ω))
      (fun ω ↦ ((mVar ω, kVar ω), xPreSlice i (xSeqVar ω)))
      (inducedCodeJointPMF pS C).toMeasure =
    ∑ i : Fin n, condMutualInfoRVReal (fun ω ↦ xPreSlice i (xSeqVar ω)) (sVar i)
      (fun ω ↦ ((mVar ω, kVar ω), sSufSlice i (sSeqVar ω)))
      (inducedCodeJointPMF pS C).toMeasure := by
  let P := (inducedCodeJointPMF pS C).toMeasure
  have hm_ae : AEMeasurable mVar P := (measurable_of_finite mVar).aemeasurable
  have hk_ae : AEMeasurable kVar P := (measurable_of_finite kVar).aemeasurable
  have hx_ae (i : Fin n) : AEMeasurable (xVar i) P := (measurable_of_finite (xVar i)).aemeasurable
  have hs_ae (i : Fin n) : AEMeasurable (sVar i) P := (measurable_of_finite (sVar i)).aemeasurable
  have hs_suf (i : Fin n) (ω : CodeSpace X S n ℓ r) :
      sSufSlice i (sSeqVar ω) = fun j ↦ sVar ⟨i.1 + 1 + j.1, by omega⟩ ω := rfl
  have hx_pre (i : Fin n) (ω : CodeSpace X S n ℓ r) :
      xPreSlice i (xSeqVar ω) = fun j ↦ xVar ⟨j.1, by omega⟩ ω := rfl
  have hcs := csiszar_sum_identity n (P := P) (W := fun ω ↦ (mVar ω, kVar ω))
    (X := xVar) (S := sVar) (hm_ae.prodMk hk_ae) hx_ae hs_ae
  simpa only [hs_suf, hx_pre] using hcs

private lemma converse_gp_x_ub {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) (i : Fin n) :
    condMutualInfoRVReal (fun ω ↦ (mVar ω, sSufSlice i (sSeqVar ω))) (xVar i)
      (fun ω ↦ (kVar ω, xPreSlice i (xSeqVar ω))) (inducedCodeJointPMF pS C).toMeasure ≤
      (mutualInfoRV (uVar i) (xVar i) (inducedCodeJointPMF pS C).toMeasure).toReal := by
  let P := (inducedCodeJointPMF pS C).toMeasure
  have hm_ae : AEMeasurable mVar P := (measurable_of_finite mVar).aemeasurable
  have hx_ae : AEMeasurable (xVar i) P := (measurable_of_finite (xVar i)).aemeasurable
  have hu_ae : AEMeasurable (uVar i) P := (measurable_of_finite (uVar i)).aemeasurable
  have hsuf_ae : AEMeasurable (fun ω ↦ sSufSlice i (sSeqVar ω)) P :=
    (measurable_of_finite (fun ω ↦ sSufSlice i (sSeqVar ω))).aemeasurable
  have hkp_ae : AEMeasurable (fun ω ↦ (kVar ω, xPreSlice i (xSeqVar ω))) P :=
    (measurable_of_finite (fun ω ↦ (kVar ω, xPreSlice i (xSeqVar ω)))).aemeasurable
  have h1 := condMutualInfoRVReal_eq_cond_sub hx_ae (hm_ae.prodMk hsuf_ae) hkp_ae
  rw [condMutualInfoRVReal_comm hx_ae (hm_ae.prodMk hsuf_ae) hkp_ae] at h1
  have hdrop := condEntropyRVReal_le_shannonEntropyRVReal hx_ae hkp_ae
  let f : ((Fin ℓ → Bool) × (Fin (n - 1 - i.1) → S)) × ((Fin r → Bool) × (Fin i.1 → X)) →
      UTime n ℓ r S X := fun p ↦ ⟨p.1.1, p.2.1, embSuf i p.1.2, embPre i p.2.2⟩
  have hf : Function.Injective f := fun _ _ h ↦ Prod.ext
    (Prod.ext (congrArg UTime.msg h) (embSuf_injective i (congrArg UTime.sSuffix h)))
    (Prod.ext (congrArg UTime.key h) (embPre_injective i (congrArg UTime.xPrefix h)))
  have hfu : f ∘ (fun ω ↦ ((mVar ω, sSufSlice i (sSeqVar ω)),
      (kVar ω, xPreSlice i (xSeqVar ω)))) = uVar i :=
    funext fun ω ↦ (uVar_eq_slices i ω).symm
  have hcond_u := condEntropyRVReal_comp_injective_right hx_ae
    ((hm_ae.prodMk hsuf_ae).prodMk hkp_ae) hf
  rw [hfu] at hcond_u
  have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hx_ae hu_ae
  rw [mutualInfoRV_comm hx_ae hu_ae] at hmi
  linarith

private lemma converse_gp_s_eq {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) (i : Fin n) :
    condMutualInfoRVReal (fun ω ↦ xPreSlice i (xSeqVar ω)) (sVar i)
      (fun ω ↦ ((mVar ω, kVar ω), sSufSlice i (sSeqVar ω)))
      (inducedCodeJointPMF pS C).toMeasure =
      (mutualInfoRV (uVar i) (sVar i) (inducedCodeJointPMF pS C).toMeasure).toReal := by
  let P := (inducedCodeJointPMF pS C).toMeasure
  have hs_ae : AEMeasurable (sVar i) P := (measurable_of_finite (sVar i)).aemeasurable
  have hu_ae : AEMeasurable (uVar i) P := (measurable_of_finite (uVar i)).aemeasurable
  have hxpre_ae : AEMeasurable (fun ω ↦ xPreSlice i (xSeqVar ω)) P :=
    (measurable_of_finite (fun ω ↦ xPreSlice i (xSeqVar ω))).aemeasurable
  have hmks_ae : AEMeasurable (fun ω ↦ ((mVar ω, kVar ω), sSufSlice i (sSeqVar ω))) P :=
    (measurable_of_finite (fun ω ↦ ((mVar ω, kVar ω), sSufSlice i (sSeqVar ω)))).aemeasurable
  have h1 := condMutualInfoRVReal_eq_cond_sub hs_ae hxpre_ae hmks_ae
  rw [condMutualInfoRVReal_comm hs_ae hxpre_ae hmks_ae] at h1
  have hind : (fun ω ↦ (mVar ω, kVar ω, sSufSlice i (sSeqVar ω))) ⟂ᵢ[P] (sVar i) :=
    msg_key_sSuf_indepFun_sVar pS C i
  have hcond_ind : condEntropyRVReal (sVar i)
      (fun ω ↦ ((mVar ω, kVar ω), sSufSlice i (sSeqVar ω))) P =
      shannonEntropyRVReal (sVar i) P := by
    have hind' : (sVar i) ⟂ᵢ[P] (fun ω ↦ ((mVar ω, kVar ω), sSufSlice i (sSeqVar ω))) :=
      hind.symm.comp (measurable_of_finite id)
        (measurable_of_finite fun p : (Fin ℓ → Bool) × (Fin r → Bool) × _ ↦
          ((p.1, p.2.1), p.2.2))
    exact (condEntropyRVReal_eq_shannonEntropyRVReal_iff hs_ae hmks_ae).2 hind'
  let f : (Fin i.1 → X) × (((Fin ℓ → Bool) × (Fin r → Bool)) × (Fin (n - 1 - i.1) → S)) →
      UTime n ℓ r S X := fun p ↦ ⟨p.2.1.1, p.2.1.2, embSuf i p.2.2, embPre i p.1⟩
  have hf : Function.Injective f := fun _ _ h ↦ Prod.ext
    (embPre_injective i (congrArg UTime.xPrefix h))
    (Prod.ext (Prod.ext (congrArg UTime.msg h) (congrArg UTime.key h))
      (embSuf_injective i (congrArg UTime.sSuffix h)))
  have hfu : f ∘ (fun ω ↦ (xPreSlice i (xSeqVar ω),
      ((mVar ω, kVar ω), sSufSlice i (sSeqVar ω)))) = uVar i :=
    funext fun ω ↦ (uVar_eq_slices i ω).symm
  have hcond_u := condEntropyRVReal_comp_injective_right hs_ae (hxpre_ae.prodMk hmks_ae) hf
  rw [hfu] at hcond_u
  have hmi := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hs_ae hu_ae
  rw [mutualInfoRV_comm hs_ae hu_ae] at hmi
  linarith

/-- **Gelfand–Pinsker finite-blocklength rate converse bound** (`appendix.tex`, lines 130–148):
for any single-block watermarking code `C` of blocklength `n` carrying `ℓ` message bits with
average decoding error `watermarkAvgError pS C`,
`ℓ ≤ ∑ i, (I(U_i; X_i) - I(U_i; S_i)) / log 2 + h_2(P_e) / log 2 + P_e * ℓ`. -/
theorem converse_gp_bound {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (C : WatermarkBlockCode X S U n ℓ r) :
    (ℓ : ℝ) ≤
      (∑ i : Fin n,
        ((mutualInfoRV (uVar i) (xVar i) (inducedCodeJointPMF pS C).toMeasure).toReal -
          (mutualInfoRV (uVar i) (sVar i) (inducedCodeJointPMF pS C).toMeasure).toReal) /
          Real.log 2) +
      (Real.binEntropy (watermarkAvgError pS C) / Real.log 2 +
        watermarkAvgError pS C * (ℓ : ℝ)) := by
  let P := (inducedCodeJointPMF pS C).toMeasure
  have hm_ae : AEMeasurable mVar P := (measurable_of_finite mVar).aemeasurable
  have hk_ae : AEMeasurable kVar P := (measurable_of_finite kVar).aemeasurable
  have hx_ae (i : Fin n) : AEMeasurable (xVar i) P := (measurable_of_finite (xVar i)).aemeasurable
  have hfano := converse_gp_fano pS C
  have htel : condMutualInfoRVReal mVar xSeqVar kVar P =
      ∑ i : Fin n, condMutualInfoRVReal mVar (xVar i)
        (fun ω ↦ (kVar ω, xPreSlice i (xSeqVar ω))) P := by
    have hcomp : (fun (ω : CodeSpace X S n ℓ r) (k : Fin n) ↦ xVar k ω) = xSeqVar :=
      funext fun ω ↦ funext fun k ↦ xVar_def k ω
    have h := condMutualInfoRVReal_pi_fin hm_ae hx_ae hk_ae
    rw [hcomp] at h; exact h
  have hsplit_suf (i : Fin n) :
      condMutualInfoRVReal mVar (xVar i) (fun ω ↦ (kVar ω, xPreSlice i (xSeqVar ω))) P =
        condMutualInfoRVReal (fun ω ↦ (mVar ω, sSufSlice i (sSeqVar ω))) (xVar i)
          (fun ω ↦ (kVar ω, xPreSlice i (xSeqVar ω))) P -
        condMutualInfoRVReal (xVar i) (fun ω ↦ sSufSlice i (sSeqVar ω))
          (fun ω ↦ ((mVar ω, kVar ω), xPreSlice i (xSeqVar ω))) P := by
    have hxpre_ae : AEMeasurable (fun ω ↦ xPreSlice i (xSeqVar ω)) P :=
      (measurable_of_finite (fun ω ↦ xPreSlice i (xSeqVar ω))).aemeasurable
    have hsuf_ae : AEMeasurable (fun ω ↦ sSufSlice i (sSeqVar ω)) P :=
      (measurable_of_finite (fun ω ↦ sSufSlice i (sSeqVar ω))).aemeasurable
    have h1 := condMutualInfoRVReal_prod_left_sub hm_ae (hx_ae i)
      (hk_ae.prodMk hxpre_ae) hsuf_ae
    let frearr : (Fin ℓ → Bool) × (Fin r → Bool) × (Fin i.1 → X) →
        ((Fin ℓ → Bool) × (Fin r → Bool)) × (Fin i.1 → X) := fun p ↦ ((p.1, p.2.1), p.2.2)
    have hfinj : Function.Injective frearr := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      simp only [frearr, Prod.mk.injEq] at h ⊢; tauto
    have hrearr : condMutualInfoRVReal (xVar i) (fun ω ↦ sSufSlice i (sSeqVar ω))
        (frearr ∘ fun ω ↦ (mVar ω, (kVar ω, xPreSlice i (xSeqVar ω)))) P =
        condMutualInfoRVReal (xVar i) (fun ω ↦ sSufSlice i (sSeqVar ω))
          (fun ω ↦ (mVar ω, (kVar ω, xPreSlice i (xSeqVar ω)))) P := by
      have hcond_ae := hm_ae.prodMk (hk_ae.prodMk hxpre_ae)
      have hdrop := condEntropyRVReal_comp_injective_right (hx_ae i) hcond_ae hfinj
      have hdrop2 := condEntropyRVReal_comp_injective_right hsuf_ae hcond_ae hfinj
      have hdrop3 := condEntropyRVReal_comp_injective_right ((hx_ae i).prodMk hsuf_ae)
        hcond_ae hfinj
      rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, hdrop, hdrop2, hdrop3]
    change condMutualInfoRVReal (xVar i) (fun ω ↦ sSufSlice i (sSeqVar ω))
      (fun ω ↦ ((mVar ω, kVar ω), xPreSlice i (xSeqVar ω))) P = _ at hrearr
    linarith
  have hsum_bd : condMutualInfoRVReal mVar xSeqVar kVar P ≤
      ∑ i : Fin n, ((mutualInfoRV (uVar i) (xVar i) P).toReal -
        (mutualInfoRV (uVar i) (sVar i) P).toReal) := by
    rw [htel, Finset.sum_congr rfl fun i _ ↦ hsplit_suf i, Finset.sum_sub_distrib,
      converse_gp_csiszar pS C,
      Finset.sum_congr rfl fun i _ ↦ converse_gp_s_eq pS C i, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ sub_le_sub_right (converse_gp_x_ub pS C i) _
  have hlog_bd : (ℓ : ℝ) * Real.log 2 ≤
      (∑ i : Fin n, ((mutualInfoRV (uVar i) (xVar i) P).toReal -
        (mutualInfoRV (uVar i) (sVar i) P).toReal)) +
      (Real.binEntropy (watermarkAvgError pS C) +
        watermarkAvgError pS C * ((ℓ : ℝ) * Real.log 2)) := by linarith
  have hdiv := div_le_div_of_nonneg_right hlog_bd log_two_pos.le
  rw [mul_div_cancel_right₀ _ log_two_pos.ne', add_div, Finset.sum_div, add_div,
    mul_div_assoc, mul_div_cancel_right₀ _ log_two_pos.ne'] at hdiv
  exact hdiv

/-- **Total-variation covertness key-rate converse bound** (`appendix.tex`, lines 88–128):
`∑ i, I(U_i; X_i | S_i) / log 2` is bounded above by `r` plus explicit total-variation
continuity error terms vanishing as `watermarkMaxCovertTV pS pXGivenS C → 0`. -/
theorem converse_covert_bound {X S U : Type*} [Fintype X] [Fintype S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {n ℓ r : ℕ} (pS : PMF S) (pXGivenS : DiscreteChannel S X)
    (C : WatermarkBlockCode X S U n ℓ r) :
    ∑ i : Fin n,
      condMutualInfoRVReal (uVar i) (xVar i) (sVar i)
        (inducedCodeJointPMF pS C).toMeasure / Real.log 2 ≤
      (r : ℝ) +
        2 * ((n : ℝ) * watermarkMaxCovertTV pS pXGivenS C *
          Real.logb 2 (Fintype.card X * Fintype.card S) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) / Real.log 2) +
        2 * (n : ℝ) * (watermarkMaxCovertTV pS pXGivenS C * Real.logb 2 (Fintype.card X) +
          Real.binEntropy (min (watermarkMaxCovertTV pS pXGivenS C) (1 / 2)) / Real.log 2) := by
  set P := (inducedCodeJointPMF pS C).toMeasure
  set σ := watermarkMaxCovertTV pS pXGivenS C
  have hm_ae : AEMeasurable mVar P := (measurable_of_finite mVar).aemeasurable
  have hk_ae : AEMeasurable kVar P := (measurable_of_finite kVar).aemeasurable
  have hsSeq_ae : AEMeasurable sSeqVar P := (measurable_of_finite sSeqVar).aemeasurable
  have hxSeq_ae : AEMeasurable xSeqVar P := (measurable_of_finite xSeqVar).aemeasurable
  have hx_ae (i : Fin n) : AEMeasurable (xVar i) P := (measurable_of_finite (xVar i)).aemeasurable
  have hs_ae (i : Fin n) : AEMeasurable (sVar i) P := (measurable_of_finite (sVar i)).aemeasurable
  have hu_ae (i : Fin n) : AEMeasurable (uVar i) P := (measurable_of_finite (uVar i)).aemeasurable
  have hHk : shannonEntropyRVReal kVar P = (r : ℝ) * Real.log 2 := by
    have hcard : Fintype.card (Fin r → Bool) = 2 ^ r := by simp [Fintype.card_bool]
    have hunif : P.map kVar = (PMF.uniformFintype (Fin r → Bool)).toMeasure := by
      have hk_eq : (kVar : CodeSpace X S n ℓ r → Fin r → Bool) = fun z ↦ z.2.1 := funext kVar_def
      rw [hk_eq, PMF.toMeasure_map _ _ (measurable_of_finite _)]; congr 1
      exact inducedCodeJointPMF_map_key pS C
    rw [shannonEntropyRVReal_def, hunif, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin r → Bool))).2 rfl,
      hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hr_ge_miK : condMutualInfoRVReal kVar xSeqVar (fun ω ↦ (mVar ω, sSeqVar ω)) P ≤
      (r : ℝ) * Real.log 2 := by
    have h1 := condMutualInfoRVReal_eq_cond_sub hk_ae hxSeq_ae (hm_ae.prodMk hsSeq_ae)
    have h2 : condEntropyRVReal kVar (fun ω ↦ (mVar ω, sSeqVar ω)) P =
        shannonEntropyRVReal kVar P :=
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff hk_ae (hm_ae.prodMk hsSeq_ae)).2
        (kVar_indepFun_mVar_sSeqVar pS C)
    have hnn := condEntropyRVReal_nonneg kVar (fun ω ↦ (xSeqVar ω, (mVar ω, sSeqVar ω))) P
    linarith
  have hchain_mk : condMutualInfoRVReal kVar xSeqVar (fun ω ↦ (mVar ω, sSeqVar ω)) P =
      condMutualInfoRVReal (fun ω ↦ (mVar ω, kVar ω)) xSeqVar sSeqVar P -
        condMutualInfoRVReal mVar xSeqVar sSeqVar P := by
    have h1 := condMutualInfoRVReal_prod_left_sub hm_ae hxSeq_ae hsSeq_ae hk_ae
    have hrearr : condMutualInfoRVReal xSeqVar kVar (fun ω ↦ (mVar ω, sSeqVar ω)) P =
        condMutualInfoRVReal kVar xSeqVar (fun ω ↦ (mVar ω, sSeqVar ω)) P :=
      condMutualInfoRVReal_comm hxSeq_ae hk_ae (hm_ae.prodMk hsSeq_ae)
    linarith
  have hmiM_eq : condMutualInfoRVReal mVar xSeqVar sSeqVar P =
      (mutualInfoRV mVar (fun ω ↦ (sSeqVar ω, xSeqVar ω)) P).toReal := by
    have hzero : (mutualInfoRV sSeqVar mVar P).toReal = 0 := by
      rw [(mutualInfoRV_eq_zero_iff_indepFun hsSeq_ae hm_ae).2 (mVar_indepFun_sSeqVar pS C).symm,
        ENNReal.toReal_zero]
    have hid := condMutualInfoRVReal_eq_sub_mutualInfoRV hxSeq_ae hm_ae hsSeq_ae
    have hswap := toReal_mutualInfoRV_comp_injective_right hm_ae (hxSeq_ae.prodMk hsSeq_ae)
      Prod.swap_injective
    have hsw : (Prod.swap ∘ fun ω : CodeSpace X S n ℓ r ↦ (xSeqVar ω, sSeqVar ω)) =
        fun ω ↦ (sSeqVar ω, xSeqVar ω) := rfl
    rw [hsw] at hswap
    rw [condMutualInfoRVReal_comm hm_ae hxSeq_ae hsSeq_ae, hid, hzero, sub_zero,
      mutualInfoRV_comm (hxSeq_ae.prodMk hsSeq_ae) hm_ae, hswap]
  have htel : condMutualInfoRVReal (fun ω ↦ (mVar ω, kVar ω)) xSeqVar sSeqVar P =
      ∑ i : Fin n, condMutualInfoRVReal (fun ω ↦ (mVar ω, kVar ω)) (xVar i)
        (fun ω ↦ (sSeqVar ω, xPreSlice i (xSeqVar ω))) P := by
    have hcomp : (fun (ω : CodeSpace X S n ℓ r) (k : Fin n) ↦ xVar k ω) = xSeqVar :=
      funext fun ω ↦ funext fun k ↦ xVar_def k ω
    have h := condMutualInfoRVReal_pi_fin (hm_ae.prodMk hk_ae) hx_ae hsSeq_ae
    rw [hcomp] at h; exact h
  have hterm_ge (i : Fin n) :
      condMutualInfoRVReal (uVar i) (xVar i) (sVar i) P -
        condMutualInfoRVReal (xVar i)
          (fun ω ↦ (xPreSlice i (xSeqVar ω), sPreSlice i (sSeqVar ω), sSufSlice i (sSeqVar ω)))
          (sVar i) P ≤
      condMutualInfoRVReal (fun ω ↦ (mVar ω, kVar ω)) (xVar i)
        (fun ω ↦ (sSeqVar ω, xPreSlice i (xSeqVar ω))) P := by
    let aVar : CodeSpace X S n ℓ r →
        (Fin i.1 → X) × (Fin i.1 → S) × (Fin (n - 1 - i.1) → S) :=
      fun ω ↦ (xPreSlice i (xSeqVar ω), sPreSlice i (sSeqVar ω), sSufSlice i (sSeqVar ω))
    have ha_ae : AEMeasurable aVar P := (measurable_of_finite aVar).aemeasurable
    have hxpre_ae : AEMeasurable (fun ω ↦ xPreSlice i (xSeqVar ω)) P :=
      (measurable_of_finite (fun ω ↦ xPreSlice i (xSeqVar ω))).aemeasurable
    have hLHS := condMutualInfoRVReal_eq_cond_sub (hx_ae i) (hm_ae.prodMk hk_ae)
      (hsSeq_ae.prodMk hxpre_ae)
    rw [condMutualInfoRVReal_comm (hx_ae i) (hm_ae.prodMk hk_ae) (hsSeq_ae.prodMk hxpre_ae)]
      at hLHS
    let f : (Fin n → S) × (Fin i.1 → X) →
        ((Fin i.1 → X) × (Fin i.1 → S) × (Fin (n - 1 - i.1) → S)) × S :=
      fun p ↦ ((p.2, sPreSlice i p.1, sSufSlice i p.1), p.1 i)
    have hf : Function.Injective f := fun p₁ p₂ h ↦ by
      simp only [f, Prod.mk.injEq] at h
      rcases h with ⟨⟨hx, hs1, hs2⟩, hsi⟩
      refine Prod.ext (funext fun j ↦ ?_) hx
      rcases lt_trichotomy j.1 i.1 with hj | hj | hj
      · exact congrFun hs1 ⟨j.1, hj⟩
      · have hji : j = i := Fin.ext hj; simpa [hji] using hsi
      · have h1 := congrFun hs2 ⟨j.1 - (i.1 + 1), by omega⟩
        simp only [sSufSlice] at h1
        have hidx : (⟨i.1 + 1 + (j.1 - (i.1 + 1)), by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        simpa [hidx] using h1
    have hf_comp : f ∘ (fun ω ↦ (sSeqVar ω, xPreSlice i (xSeqVar ω))) =
        fun ω ↦ (aVar ω, sVar i ω) := funext fun ω ↦ Prod.ext rfl (sVar_def i ω).symm
    have heqv_a := condEntropyRVReal_comp_injective_right (hx_ae i)
      (hsSeq_ae.prodMk hxpre_ae) hf
    rw [hf_comp] at heqv_a
    have hdrop : condEntropyRVReal (xVar i)
        (fun ω ↦ ((mVar ω, kVar ω), (sSeqVar ω, xPreSlice i (xSeqVar ω)))) P ≤
        condEntropyRVReal (xVar i) (fun ω ↦ (uVar i ω, sVar i ω)) P := by
      let hmap : ((Fin ℓ → Bool) × (Fin r → Bool)) × ((Fin n → S) × (Fin i.1 → X)) →
          UTime n ℓ r S X × S := fun p ↦
        (⟨p.1.1, p.1.2, embSuf i (sSufSlice i p.2.1), embPre i p.2.2⟩, p.2.1 i)
      have hcomp : hmap ∘ (fun ω ↦ ((mVar ω, kVar ω), (sSeqVar ω, xPreSlice i (xSeqVar ω)))) =
          fun ω ↦ (uVar i ω, sVar i ω) :=
        funext fun ω ↦ by simp [hmap, uVar_eq_slices, sVar_def, sSeqVar_def]
      rw [← hcomp]
      exact condEntropyRVReal_le_comp_right (hx_ae i)
        (measurable_of_finite _).aemeasurable (measurable_of_finite hmap)
    have hA_split := condMutualInfoRVReal_eq_cond_sub (hx_ae i) ha_ae (hs_ae i)
    have hU_split := condMutualInfoRVReal_eq_cond_sub (hx_ae i) (hu_ae i) (hs_ae i)
    rw [condMutualInfoRVReal_comm (hu_ae i) (hx_ae i) (hs_ae i)]
    linarith
  have hA_bd (i : Fin n) :
      condMutualInfoRVReal (xVar i)
        (fun ω ↦ (xPreSlice i (xSeqVar ω), sPreSlice i (sSeqVar ω), sSufSlice i (sSeqVar ω)))
        (sVar i) P ≤
        2 * (σ * Real.log (Fintype.card X) + Real.binEntropy (min σ (1 / 2))) := by
    let P_sx := ((inducedCodeJointPMF pS C).map (fun z ↦ (z.2.2.1, z.2.2.2))).toMeasure
    let P_base := (baseJointPMF pS pXGivenS n).toMeasure
    let xCoord : (Fin n → S) × (Fin n → X) → X := fun p ↦ p.2 i
    let sCoord : (Fin n → S) × (Fin n → X) → S := fun p ↦ p.1 i
    let aCoord : (Fin n → S) × (Fin n → X) →
        (Fin i.1 → X) × (Fin i.1 → S) × (Fin (n - 1 - i.1) → S) :=
      fun p ↦ (xPreSlice i p.2, sPreSlice i p.1, sSufSlice i p.1)
    have hpush_map : P.map (fun ω ↦ (sSeqVar ω, xSeqVar ω)) = P_sx := by
      have hf : (fun ω : CodeSpace X S n ℓ r ↦ (sSeqVar ω, xSeqVar ω)) =
          fun z ↦ (z.2.2.1, z.2.2.2) :=
        funext fun ω ↦ Prod.ext (sSeqVar_def ω) (xSeqVar_def ω)
      rw [hf, PMF.toMeasure_map _ _ (measurable_of_finite _)]
    have hcond1 : condEntropyRVReal (xVar i) (sVar i) P =
        condEntropyRVReal xCoord sCoord P_sx := by
      have h1 : (fun ω : CodeSpace X S n ℓ r ↦ (xVar i ω, sVar i ω)) =
          (fun p ↦ (xCoord p, sCoord p)) ∘ fun ω ↦ (sSeqVar ω, xSeqVar ω) :=
        funext fun ω ↦ Prod.ext (xVar_def i ω) (sVar_def i ω)
      rw [condEntropyRVReal_def, condEntropyRVReal_def, h1,
        ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hpush_map]
    have hcond2 : condEntropyRVReal (xVar i)
        (fun ω ↦ ((xPreSlice i (xSeqVar ω), sPreSlice i (sSeqVar ω), sSufSlice i (sSeqVar ω)),
          sVar i ω)) P =
        condEntropyRVReal xCoord (fun p ↦ (aCoord p, sCoord p)) P_sx := by
      have h1 : (fun ω : CodeSpace X S n ℓ r ↦ (xVar i ω,
            ((xPreSlice i (xSeqVar ω), sPreSlice i (sSeqVar ω), sSufSlice i (sSeqVar ω)),
              sVar i ω))) =
          (fun p ↦ (xCoord p, (aCoord p, sCoord p))) ∘ fun ω ↦ (sSeqVar ω, xSeqVar ω) :=
        funext fun ω ↦ Prod.ext (xVar_def i ω) (Prod.ext rfl (sVar_def i ω))
      rw [condEntropyRVReal_def, condEntropyRVReal_def, h1,
        ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), hpush_map]
    have hbase0 := condMutualInfoRVReal_xCoord_aCoord_sCoord_base_eq_zero pS pXGivenS i
    have hbase_split := condMutualInfoRVReal_eq_cond_sub (measurable_of_finite xCoord).aemeasurable
      (measurable_of_finite aCoord).aemeasurable (measurable_of_finite sCoord).aemeasurable
      (P := P_base)
    have hc_split := condMutualInfoRVReal_eq_cond_sub (hx_ae i)
      (measurable_of_finite fun ω ↦
        (xPreSlice i (xSeqVar ω), sPreSlice i (sSeqVar ω), sSufSlice i (sSeqVar ω))).aemeasurable
      (hs_ae i) (P := P)
    have htv_le : tvDist P_sx P_base / 2 ≤ σ := by
      rw [← pmfTVDist_eq_tvDist_div_two]
      exact pmfTVDist_inducedCodeSX_le_watermarkMaxCovertTV pS pXGivenS C
    have hmon := monotoneOn_mul_add_binEntropy_min (Real.log_natCast_nonneg (Fintype.card X))
      (div_nonneg tvDist_nonneg (by norm_num)) (watermarkMaxCovertTV_nonneg pS pXGivenS C) htv_le
    have hd1 := (abs_condEntropyRVReal_sub_le_tvDist (P₁ := P_sx) (P₂ := P_base)
      (measurable_of_finite xCoord) (measurable_of_finite sCoord)).trans hmon
    have hd2 := (abs_condEntropyRVReal_sub_le_tvDist (P₁ := P_sx) (P₂ := P_base)
      (measurable_of_finite xCoord)
      (measurable_of_finite fun p ↦ (aCoord p, sCoord p))).trans hmon
    rcases abs_le.mp hd1 with ⟨_, h1_hi⟩; rcases abs_le.mp hd2 with ⟨h2_lo, _⟩
    linarith
  have hsum_cmi : ∑ i : Fin n, condMutualInfoRVReal (uVar i) (xVar i) (sVar i) P ≤
      (r : ℝ) * Real.log 2 +
        (mutualInfoRV mVar (fun ω ↦ (sSeqVar ω, xSeqVar ω)) P).toReal +
        (n : ℝ) * (2 * (σ * Real.log (Fintype.card X) + Real.binEntropy (min σ (1 / 2)))) := by
    have hA_sum : ∑ i : Fin n, condMutualInfoRVReal (xVar i)
        (fun ω ↦ (xPreSlice i (xSeqVar ω), sPreSlice i (sSeqVar ω), sSufSlice i (sSeqVar ω)))
        (sVar i) P ≤
        (n : ℝ) * (2 * (σ * Real.log (Fintype.card X) + Real.binEntropy (min σ (1 / 2)))) :=
      (Finset.sum_le_sum fun i _ ↦ hA_bd i).trans_eq (by simp)
    have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
      hterm_ge i
    rw [Finset.sum_sub_distrib, ← htel] at hsum_step
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum_cmi log_two_pos.le
  rw [Finset.sum_div, add_div, add_div, mul_div_cancel_right₀ _ log_two_pos.ne'] at hdiv
  have hM := mutualInfoRV_msg_stateToken_le pS pXGivenS C
  have hN : (n : ℝ) * (2 * (σ * Real.log (Fintype.card X) + Real.binEntropy (min σ (1 / 2)))) /
      Real.log 2 =
      2 * (n : ℝ) * (σ * Real.logb 2 (Fintype.card X) +
        Real.binEntropy (min σ (1 / 2)) / Real.log 2) := by rw [Real.logb]; ring
  rw [hN] at hdiv
  linarith

end Bounds

end Papers.arxiv_2605_16709

end

end
