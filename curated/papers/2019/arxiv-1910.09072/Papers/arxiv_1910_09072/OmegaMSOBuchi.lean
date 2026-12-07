module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.Defs
public import Cslib.Computability.Languages.OmegaRegularLanguage

/-!
# Büchi's Theorem and Quantifier-Rank MSO Types on ω-Strings

This module proves the ω-automata and monadic second-order logic foundations used in the
equivalence between `ω-NMSOT` and `ω-NSST` (Theorem 1):

* Universe-polymorphic closure of `Cslib.ωLanguage.IsRegular` under letter-to-letter maps,
  preimages, and complementation over any finite alphabet.
* Büchi's theorem (`omegaMSO_isRegular`): every closed `OmegaMSOFormula` over a finite alphabet
  defines an ω-regular language.
* Finite quantifier-rank MSO types (`MSOType A q m k`), Hintikka characteristic formulas
  (`MSOType.toFormula`), Feferman–Vaught / Shelah composition (`compType`) for both `u ++ω w`
  and `u₁ ++ u₂`, and ω-regularity of the suffix-type-annotated language `SuffixTypeLang A q`.
-/

public section

open Filter Set Cslib Cslib.Automata Cslib.Automata.ωAcceptor

namespace Papers.arxiv_1910_09072

universe u v

/-! ### Universe-polymorphic ω-regularity helpers -/

section OmegaRegularHelpers

/-- Preimage of an ω-regular language under a letter-to-letter map is ω-regular. -/
theorem omegaReg_preimage_map {A : Type u} {B : Type v} (f : A → B) {L : ωLanguage B}
    (h : L.IsRegular) :
    (ωLanguage.ofSet { w : ωSequence A | w.map f ∈ L }).IsRegular := by
  obtain ⟨State, hfin, na, hlang⟩ := h
  let na' : NA.Buchi State A :=
    { Tr := fun s a s' => na.Tr s (f a) s'
      start := na.start
      accept := na.accept }
  refine ⟨State, hfin, na', ?_⟩
  apply ωLanguage.mem_ext
  intro w
  change (∃ ss, na'.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ na'.accept) ↔ w.map f ∈ L
  rw [← hlang]
  exact ⟨fun ⟨ss, ⟨hs, ht⟩, ha⟩ => ⟨ss, ⟨hs, ht⟩, ha⟩,
    fun ⟨ss, ⟨hs, ht⟩, ha⟩ => ⟨ss, ⟨hs, ht⟩, ha⟩⟩

/-- Image of an ω-regular language under a letter-to-letter map is ω-regular. -/
theorem omegaReg_image_map {A : Type u} {B : Type v} (f : A → B) {L : ωLanguage A}
    (h : L.IsRegular) :
    (ωLanguage.ofSet { v : ωSequence B | ∃ w ∈ L, w.map f = v }).IsRegular := by
  obtain ⟨State, hfin, na, hlang⟩ := h
  let na' : NA.Buchi State B :=
    { Tr := fun s b s' => ∃ a : A, f a = b ∧ na.Tr s a s'
      start := na.start
      accept := na.accept }
  refine ⟨State, hfin, na', ?_⟩
  apply ωLanguage.mem_ext
  intro v
  change (∃ ss, na'.Run v ss ∧ ∃ᶠ k in atTop, ss k ∈ na'.accept) ↔
    ∃ w ∈ L, w.map f = v
  rw [← hlang]
  constructor
  · rintro ⟨ss, ⟨hstart, htr⟩, hacc⟩
    have hex : ∀ k : ℕ, ∃ a : A, f a = v k ∧ na.Tr (ss k) a (ss (k + 1)) := fun k => htr k
    choose wfun hwfun using hex
    refine ⟨⟨wfun⟩, ⟨ss, ⟨hstart, fun k => (hwfun k).2⟩, hacc⟩, ?_⟩
    ext k; exact (hwfun k).1
  · rintro ⟨w, ⟨ss, ⟨hstart, htr⟩, hacc⟩, rfl⟩
    exact ⟨ss, ⟨hstart, fun k => ⟨w k, rfl, htr k⟩⟩, hacc⟩

/-- Complementation of an ω-regular language over any finite alphabet (in any universe, without
requiring `Inhabited`). -/
theorem omegaReg_compl {A : Type u} [Finite A] {L : ωLanguage A} (h : L.IsRegular) :
    (Lᶜ).IsRegular := by
  rcases isEmpty_or_nonempty A with hE | hNE
  · have hbot : Lᶜ = ⊥ := by
      apply ωLanguage.mem_ext
      intro w
      exact (hE.false (w 0)).elim
    rw [hbot]
    exact ωLanguage.IsRegular.bot
  · have : Fintype A := Fintype.ofFinite A
    have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr hNE
    let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    have : Inhabited (Fin (Fintype.card A)) := ⟨⟨0, hpos⟩⟩
    let L' : ωLanguage (Fin (Fintype.card A)) :=
      ωLanguage.ofSet { v | ∃ w ∈ L, w.map e = v }
    have hL' : L'.IsRegular := omegaReg_image_map e h
    have hL'c : (L'ᶜ).IsRegular := ωLanguage.IsRegular.compl hL'
    have hpre := omegaReg_preimage_map e hL'c
    have heq : ωLanguage.ofSet { w : ωSequence A | w.map e ∈ L'ᶜ } = Lᶜ := by
      apply ωLanguage.mem_ext
      intro w
      change (¬ ∃ w₀ ∈ L, w₀.map e = w.map e) ↔ w ∉ L
      constructor
      · intro hnot hw
        exact hnot ⟨w, hw, rfl⟩
      · rintro hw ⟨w₀, hw₀, heqw⟩
        have hww : w₀ = w := by
          ext k
          exact e.injective (congrFun (congrArg ωSequence.get heqw) k)
        exact hw (hww ▸ hw₀)
    rwa [heq] at hpre

/-- Helper for finite intersection indexed by `Fin n` of ω-regular languages. -/
theorem omegaReg_fin_iInf {A : Type u} {n : ℕ} {L : Fin n → ωLanguage A}
    (h : ∀ i, (L i).IsRegular) :
    (ωLanguage.ofSet { w : ωSequence A | ∀ i : Fin n, w ∈ L i }).IsRegular := by
  have heq : ωLanguage.ofSet { w : ωSequence A | ∀ i : Fin n, w ∈ L i } =
      ⨅ i ∈ (Set.univ : Set (Fin n)), L i := by
    apply ωLanguage.mem_ext
    intro w
    simp only [ωLanguage.mem_iInf, Set.mem_univ, iInf_true]
    rfl
  rw [heq]
  exact ωLanguage.IsRegular.iInf fun i _ => h i

end OmegaRegularHelpers

/-! ### Büchi's Theorem (`ω-MSO → NBA`) -/

section BuchiTheorem

/-- Encoded alphabet carrying an input letter together with `m` FO marker bits and `k` SO set
membership bits. -/
abbrev EncAlpha (A : Type u) (m k : ℕ) : Type u :=
  A × (Fin m → Bool) × (Fin k → Bool)

/-- An ω-word over `EncAlpha A m k` is valid iff every FO coordinate `x : Fin m` is `true` at a
unique position `t : ℕ`. -/
@[expose] def ValidEnc (A : Type u) (m k : ℕ) : ωLanguage (EncAlpha A m k) :=
  ωLanguage.ofSet { u | ∀ x : Fin m, ∃! t : ℕ, (u t).2.1 x = true }

private theorem uniqueBit_isRegular {A : Type u} {m k : ℕ} (x : Fin m) :
    (ωLanguage.ofSet
      { u : ωSequence (EncAlpha A m k) | ∃! t : ℕ, (u t).2.1 x = true }).IsRegular := by
  let na : NA.Buchi Bool (EncAlpha A m k) :=
    { Tr := fun s a s' =>
        match s, a.2.1 x with
        | false, false => s' = false
        | false, true => s' = true
        | true, false => s' = true
        | true, true => False
      start := {false}
      accept := {true} }
  refine ⟨Bool, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro u
  change (∃ ss, na.Run u ss ∧ ∃ᶠ n in atTop, ss n = true) ↔ ∃! t : ℕ, (u t).2.1 x = true
  constructor
  · rintro ⟨ss, ⟨hstart, htr⟩, hacc⟩
    have h0 : ss 0 = false := hstart
    have hex : ∃ n, ss n = true := by
      obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hacc 0
      exact ⟨n, hn⟩
    classical
    let N := Nat.find hex
    have hN : ss N = true := Nat.find_spec hex
    have hN_pos : 0 < N := by
      by_contra h0'; have hN0 : N = 0 := by omega
      rw [hN0, h0] at hN; cases hN
    let t := N - 1
    have ht_succ : t + 1 = N := by omega
    have hlt : ∀ j < N, ss j = false := by
      intro j hj
      cases h : ss j
      · rfl
      · exact absurd h (Nat.find_min hex hj)
    have hst : ss t = false := hlt t (by omega)
    have htr_t := htr t
    rw [hst, ht_succ, hN] at htr_t
    have hut : (u t).2.1 x = true := by
      cases hb : (u t).2.1 x
      · simp [na, hb] at htr_t
      · rfl
    have hge : ∀ j ≥ N, ss j = true ∧ (u j).2.1 x = false := by
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      clear hj
      induction d with
      | zero =>
        have hstep := htr (N + 0)
        rw [Nat.add_zero, hN] at hstep
        cases hb : (u N).2.1 x
        · exact ⟨hN, rfl⟩
        · simp [na, hb] at hstep
      | succ d ih =>
        have hprev := htr (N + d)
        rw [ih.1] at hprev
        have hss1 : ss (N + d + 1) = true := by simpa [na, ih.2] using hprev
        have hnext := htr (N + d + 1)
        rw [hss1] at hnext
        cases hb : (u (N + d + 1)).2.1 x
        · exact ⟨hss1, rfl⟩
        · simp [na, hb] at hnext
    refine ⟨t, hut, fun j hj => ?_⟩
    dsimp only at hj
    by_cases h1 : j < t
    · have hstep := htr j
      rw [hlt j (by omega)] at hstep
      simp only [na, hj] at hstep
      have := hlt (j + 1) (by omega)
      rw [hstep] at this; cases this
    · by_cases h2 : j = t
      · exact h2
      · have := (hge j (by omega)).2
        rw [hj] at this; cases this
  · rintro ⟨t, hut, huniq⟩
    let ss : ωSequence Bool := ⟨fun n => decide (t < n)⟩
    refine ⟨ss, ⟨by simp [na, ss], fun k => ?_⟩, ?_⟩
    · by_cases hk : k < t
      · have hne : (u k).2.1 x = false := by
          cases hb : (u k).2.1 x
          · rfl
          · have := huniq k hb; omega
        simp [na, ss, show ¬ t < k by omega, show ¬ t < k + 1 by omega, hne]
      · by_cases heq : k = t
        · subst heq
          simp [na, ss, hut]
        · have hne : (u k).2.1 x = false := by
            cases hb : (u k).2.1 x
            · rfl
            · have := huniq k hb; omega
          simp [na, ss, show t < k by omega, show t < k + 1 by omega, hne]
    · rw [Filter.frequently_atTop]
      intro M
      exact ⟨max M (t + 1), le_max_left _ _, by simp [ss, show t < max M (t + 1) by omega]⟩

/-- `ValidEnc A m k` is ω-regular. -/
theorem validEnc_isRegular {A : Type u} (m k : ℕ) : (ValidEnc A m k).IsRegular :=
  omegaReg_fin_iInf fun x => uniqueBit_isRegular (A := A) (m := m) (k := k) x

/-- Decode the underlying ω-word over `A` from an encoded sequence. -/
@[expose] def decodeWord {A : Type u} {m k : ℕ} (u : ωSequence (EncAlpha A m k)) : ωSequence A :=
  u.map Prod.fst

/-- Decode the first-order assignment from an encoded sequence. -/
noncomputable def decodeFO {A : Type u} {m k : ℕ} (u : ωSequence (EncAlpha A m k)) : Fin m → ℕ :=
  fun x => by
    classical
    exact if h : ∃ t : ℕ, (u t).2.1 x = true then Classical.choose h else 0

/-- Decode the second-order assignment from an encoded sequence. -/
@[expose] def decodeSO {A : Type u} {m k : ℕ} (u : ωSequence (EncAlpha A m k)) : Fin k → Set ℕ :=
  fun X => { t : ℕ | (u t).2.2 X = true }

private theorem decodeFO_spec {A : Type u} {m k : ℕ} {u : ωSequence (EncAlpha A m k)}
    (hu : u ∈ ValidEnc A m k) (x : Fin m) :
    (u (decodeFO u x)).2.1 x = true := by
  classical
  obtain ⟨t, ht, _⟩ := hu x
  have hex : ∃ t, (u t).2.1 x = true := ⟨t, ht⟩
  simp only [decodeFO, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem decodeFO_eq_iff {A : Type u} {m k : ℕ} {u : ωSequence (EncAlpha A m k)}
    (hu : u ∈ ValidEnc A m k) (x : Fin m) (t : ℕ) :
    (u t).2.1 x = true ↔ t = decodeFO u x := by
  obtain ⟨t₀, _, huniq⟩ := hu x
  have hdec := decodeFO_spec hu x
  constructor
  · intro ht; exact (huniq t ht).trans (huniq (decodeFO u x) hdec).symm
  · rintro rfl; exact hdec

/-- The encoded ω-language of an `OmegaMSOFormula A m k`. -/
def formulaLang {A : Type u} {m k : ℕ} (φ : OmegaMSOFormula A m k) :
    ωLanguage (EncAlpha A m k) :=
  ωLanguage.ofSet { u | u ∈ ValidEnc A m k ∧
    φ.Realize (decodeWord u) (decodeFO u) (decodeSO u) }

private theorem existsPos_isRegular {A : Type u} (P : A → Prop) :
    (ωLanguage.ofSet { w : ωSequence A | ∃ t : ℕ, P (w t) }).IsRegular := by
  let na : NA.Buchi Bool A :=
    { Tr := fun s a s' =>
        match s with
        | false => s' = false ∨ (P a ∧ s' = true)
        | true => s' = true
      start := {false}
      accept := {true} }
  refine ⟨Bool, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  change (∃ ss, na.Run w ss ∧ ∃ᶠ n in atTop, ss n = true) ↔ ∃ t : ℕ, P (w t)
  constructor
  · rintro ⟨ss, ⟨hstart, htr⟩, hacc⟩
    have h0 : ss 0 = false := hstart
    have hex : ∃ n, ss n = true := by
      obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hacc 0
      exact ⟨n, hn⟩
    classical
    let N := Nat.find hex
    have hN : ss N = true := Nat.find_spec hex
    have hN_pos : 0 < N := by
      by_contra h; have h0' : N = 0 := by omega
      rw [h0', h0] at hN; cases hN
    have hprev : ss (N - 1) = false := by
      cases h : ss (N - 1)
      · rfl
      · exact absurd h (Nat.find_min hex (by omega))
    have hstep := htr (N - 1)
    rw [hprev, show N - 1 + 1 = N by omega, hN] at hstep
    rcases hstep with hbot | ⟨hp, _⟩
    · simp at hbot
    · exact ⟨N - 1, hp⟩
  · rintro ⟨t, ht⟩
    let ss : ωSequence Bool := ⟨fun n => decide (t < n)⟩
    refine ⟨ss, ⟨by simp [na, ss], fun k => ?_⟩, ?_⟩
    · by_cases hk : k < t
      · simp [na, ss, show ¬ t < k by omega, show ¬ t < k + 1 by omega]
      · by_cases heq : k = t
        · subst heq; simp [na, ss, ht]
        · simp [na, ss, show t < k by omega, show t < k + 1 by omega]
    · rw [Filter.frequently_atTop]
      intro M
      exact ⟨max M (t + 1), le_max_left _ _, by simp [ss, show t < max M (t + 1) by omega]⟩

private theorem existsLtPos_isRegular {A : Type u} (P Q : A → Prop) :
    (ωLanguage.ofSet
      { w : ωSequence A | ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ P (w t₁) ∧ Q (w t₂) }).IsRegular := by
  let na : NA.Buchi (Fin 3) A :=
    { Tr := fun s a s' =>
        match s.val with
        | 0 => s' = 0 ∨ (P a ∧ s' = 1)
        | 1 => s' = 1 ∨ (Q a ∧ s' = 2)
        | _ => s' = 2
      start := {0}
      accept := {2} }
  refine ⟨Fin 3, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  change (∃ ss, na.Run w ss ∧ ∃ᶠ n in atTop, ss n = 2) ↔
    ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧ P (w t₁) ∧ Q (w t₂)
  constructor
  · rintro ⟨ss, ⟨hstart, htr⟩, hacc⟩
    have h0 : ss 0 = 0 := hstart
    have hex2 : ∃ n, ss n = 2 := by
      obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hacc 0
      exact ⟨n, hn⟩
    classical
    let N₂ := Nat.find hex2
    have hN₂ : ss N₂ = 2 := Nat.find_spec hex2
    have hN₂_pos : 0 < N₂ := by
      by_contra h; have : N₂ = 0 := by omega
      rw [this, h0] at hN₂; cases hN₂
    have hprev₂_ne : ss (N₂ - 1) ≠ 2 := Nat.find_min hex2 (by omega)
    have hstep₂ := htr (N₂ - 1)
    rw [show N₂ - 1 + 1 = N₂ by omega, hN₂] at hstep₂
    have hprev₂ : ss (N₂ - 1) = 1 ∧ Q (w (N₂ - 1)) := by
      rcases hs : ss (N₂ - 1) with ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp [na, hs] at hstep₂
      | 1, _ =>
        simp only [na, hs] at hstep₂
        rcases hstep₂ with h12 | ⟨hq, _⟩
        · cases h12
        · exact ⟨rfl, hq⟩
      | 2, _ => exact absurd (hs.trans rfl) hprev₂_ne
    have hex1 : ∃ n, ss n = 1 := ⟨N₂ - 1, hprev₂.1⟩
    let N₁ := Nat.find hex1
    have hN₁ : ss N₁ = 1 := Nat.find_spec hex1
    have hN₁_le : N₁ ≤ N₂ - 1 := Nat.find_min' hex1 hprev₂.1
    have hN₁_pos : 0 < N₁ := by
      by_contra h; have : N₁ = 0 := by omega
      rw [this, h0] at hN₁; cases hN₁
    have hprev₁_ne1 : ss (N₁ - 1) ≠ 1 := Nat.find_min hex1 (by omega)
    have hprev₁_ne2 : ss (N₁ - 1) ≠ 2 := Nat.find_min hex2 (by omega)
    have hstep₁ := htr (N₁ - 1)
    rw [show N₁ - 1 + 1 = N₁ by omega, hN₁] at hstep₁
    have hprev₁ : P (w (N₁ - 1)) := by
      rcases hs : ss (N₁ - 1) with ⟨v, hv⟩
      match v, hv with
      | 0, _ =>
        simp only [na, hs] at hstep₁
        rcases hstep₁ with h01 | ⟨hp, _⟩
        · cases h01
        · exact hp
      | 1, _ => exact absurd (hs.trans rfl) hprev₁_ne1
      | 2, _ => exact absurd (hs.trans rfl) hprev₁_ne2
    exact ⟨N₁ - 1, N₂ - 1, by omega, hprev₁, hprev₂.2⟩
  · rintro ⟨t₁, t₂, hlt, hp, hq⟩
    let ss : ωSequence (Fin 3) := ⟨fun n => if n ≤ t₁ then 0 else if n ≤ t₂ then 1 else 2⟩
    refine ⟨ss, ⟨by simp [na, ss], fun k => ?_⟩, ?_⟩
    · by_cases h1 : k < t₁
      · simp [na, ss, show k ≤ t₁ by omega, show k + 1 ≤ t₁ by omega]
      · by_cases he1 : k = t₁
        · subst he1
          simp [na, ss, show ¬ k + 1 ≤ k by omega, show k + 1 ≤ t₂ by omega, hp]
        · by_cases h2 : k < t₂
          · simp [na, ss, show ¬ k ≤ t₁ by omega, show k ≤ t₂ by omega,
              show ¬ k + 1 ≤ t₁ by omega, show k + 1 ≤ t₂ by omega]
          · by_cases he2 : k = t₂
            · subst he2
              simp [na, ss, show ¬ k ≤ t₁ by omega, show ¬ k + 1 ≤ t₁ by omega,
                show ¬ k + 1 ≤ k by omega, hq]
            · simp [na, ss, show ¬ k ≤ t₁ by omega, show ¬ k ≤ t₂ by omega,
                show ¬ k + 1 ≤ t₁ by omega, show ¬ k + 1 ≤ t₂ by omega]
    · rw [Filter.frequently_atTop]
      intro M
      refine ⟨max M (t₂ + 1), le_max_left _ _, ?_⟩
      simp [ss, show ¬ max M (t₂ + 1) ≤ t₁ by omega, show ¬ max M (t₂ + 1) ≤ t₂ by omega]

/-- **Büchi's Theorem (open formulas)**: the encoded language of any `OmegaMSOFormula` over a
finite alphabet is ω-regular. -/
theorem formulaLang_isRegular {A : Type u} [Finite A] :
    ∀ {m k : ℕ} (φ : OmegaMSOFormula A m k), (formulaLang φ).IsRegular
  | m, k, .letter a x => by
    have heq : formulaLang (.letter a x : OmegaMSOFormula A m k) =
        ValidEnc A m k ⊓
        ωLanguage.ofSet { u | ∃ t : ℕ, (u t).2.1 x = true ∧ (u t).1 = a } := by
      apply ωLanguage.mem_ext
      intro u
      change (u ∈ ValidEnc A m k ∧ (u (decodeFO u x)).1 = a) ↔
        (u ∈ ValidEnc A m k ∧ ∃ t, (u t).2.1 x = true ∧ (u t).1 = a)
      constructor
      · rintro ⟨hu, ha⟩; exact ⟨hu, decodeFO u x, decodeFO_spec hu x, ha⟩
      · rintro ⟨hu, t, ht, ha⟩
        have heqt := (decodeFO_eq_iff hu x t).mp ht
        exact ⟨hu, by rwa [← heqt]⟩
    rw [heq]
    exact ωLanguage.IsRegular.inf (validEnc_isRegular m k)
      (existsPos_isRegular fun (c : EncAlpha A m k) => c.2.1 x = true ∧ c.1 = a)
  | m, k, .lt x y => by
    have heq : formulaLang (.lt x y : OmegaMSOFormula A m k) =
        ValidEnc A m k ⊓
        ωLanguage.ofSet { u | ∃ t₁ t₂ : ℕ, t₁ < t₂ ∧
          (u t₁).2.1 x = true ∧ (u t₂).2.1 y = true } := by
      apply ωLanguage.mem_ext
      intro u
      change (u ∈ ValidEnc A m k ∧ decodeFO u x < decodeFO u y) ↔
        (u ∈ ValidEnc A m k ∧ ∃ t₁ t₂, t₁ < t₂ ∧ (u t₁).2.1 x = true ∧ (u t₂).2.1 y = true)
      constructor
      · rintro ⟨hu, hlt⟩
        exact ⟨hu, decodeFO u x, decodeFO u y, hlt, decodeFO_spec hu x, decodeFO_spec hu y⟩
      · rintro ⟨hu, t₁, t₂, hlt, h1, h2⟩
        rw [← (decodeFO_eq_iff hu x t₁).mp h1, ← (decodeFO_eq_iff hu y t₂).mp h2]
        exact ⟨hu, hlt⟩
    rw [heq]
    exact ωLanguage.IsRegular.inf (validEnc_isRegular m k)
      (existsLtPos_isRegular (fun (c : EncAlpha A m k) => c.2.1 x = true)
        (fun (c : EncAlpha A m k) => c.2.1 y = true))
  | m, k, .mem x X => by
    have heq : formulaLang (.mem x X : OmegaMSOFormula A m k) =
        ValidEnc A m k ⊓
        ωLanguage.ofSet { u | ∃ t : ℕ, (u t).2.1 x = true ∧ (u t).2.2 X = true } := by
      apply ωLanguage.mem_ext
      intro u
      change (u ∈ ValidEnc A m k ∧ (u (decodeFO u x)).2.2 X = true) ↔
        (u ∈ ValidEnc A m k ∧ ∃ t, (u t).2.1 x = true ∧ (u t).2.2 X = true)
      constructor
      · rintro ⟨hu, hm⟩; exact ⟨hu, decodeFO u x, decodeFO_spec hu x, hm⟩
      · rintro ⟨hu, t, ht, hm⟩
        have heqt := (decodeFO_eq_iff hu x t).mp ht
        exact ⟨hu, by rwa [← heqt]⟩
    rw [heq]
    exact ωLanguage.IsRegular.inf (validEnc_isRegular m k)
      (existsPos_isRegular fun (c : EncAlpha A m k) => c.2.1 x = true ∧ c.2.2 X = true)
  | m, k, .not φ => by
    have heq : formulaLang (.not φ) = ValidEnc A m k ⊓ (formulaLang φ)ᶜ := by
      apply ωLanguage.mem_ext
      intro u
      change (u ∈ ValidEnc A m k ∧ ¬ φ.Realize (decodeWord u) (decodeFO u) (decodeSO u)) ↔
        (u ∈ ValidEnc A m k ∧ ¬ (u ∈ ValidEnc A m k ∧
          φ.Realize (decodeWord u) (decodeFO u) (decodeSO u)))
      tauto
    rw [heq]
    exact ωLanguage.IsRegular.inf (validEnc_isRegular m k)
      (omegaReg_compl (formulaLang_isRegular φ))
  | m, k, .and φ ψ => by
    have heq : formulaLang (.and φ ψ) = formulaLang φ ⊓ formulaLang ψ := by
      apply ωLanguage.mem_ext
      intro u
      change (u ∈ ValidEnc A m k ∧ (φ.Realize _ _ _ ∧ ψ.Realize _ _ _)) ↔
        ((u ∈ ValidEnc A m k ∧ φ.Realize _ _ _) ∧ (u ∈ ValidEnc A m k ∧ ψ.Realize _ _ _))
      tauto
    rw [heq]
    exact ωLanguage.IsRegular.inf (formulaLang_isRegular φ) (formulaLang_isRegular ψ)
  | m, k, .or φ ψ => by
    have heq : formulaLang (.or φ ψ) = formulaLang φ ⊔ formulaLang ψ := by
      apply ωLanguage.mem_ext
      intro u
      change (u ∈ ValidEnc A m k ∧ (φ.Realize _ _ _ ∨ ψ.Realize _ _ _)) ↔
        ((u ∈ ValidEnc A m k ∧ φ.Realize _ _ _) ∨ (u ∈ ValidEnc A m k ∧ ψ.Realize _ _ _))
      tauto
    rw [heq]
    exact ωLanguage.IsRegular.sup (formulaLang_isRegular φ) (formulaLang_isRegular ψ)
  | m, k, .ex φ => by
    let proj : EncAlpha A (m + 1) k → EncAlpha A m k :=
      fun ⟨a, b, c⟩ => (a, fun i => b i.castSucc, c)
    have heq : formulaLang (.ex φ) =
        ωLanguage.ofSet { u | ∃ u' ∈ formulaLang φ, u'.map proj = u } := by
      apply ωLanguage.mem_ext
      intro u
      change (u ∈ ValidEnc A m k ∧ ∃ i : ℕ,
          φ.Realize (decodeWord u) (Fin.snoc (decodeFO u) i) (decodeSO u)) ↔
        ∃ u' ∈ formulaLang φ, u'.map proj = u
      constructor
      · rintro ⟨hu, i, hreal⟩
        let u' : ωSequence (EncAlpha A (m + 1) k) :=
          ⟨fun t => ((u t).1, Fin.snoc (u t).2.1 (decide (t = i)), (u t).2.2)⟩
        have hu'_val : u' ∈ ValidEnc A (m + 1) k := by
          intro x
          refine Fin.lastCases ?_ ?_ x
          · exact ⟨i, by simp [u'], fun j hj => by simpa [u'] using hj⟩
          · intro j
            obtain ⟨t, ht, huniq⟩ := hu j
            exact ⟨t, by simpa [u'] using ht, fun s hs => huniq s (by simpa [u'] using hs)⟩
        have hdw : decodeWord u' = decodeWord u := rfl
        have hds : decodeSO u' = decodeSO u := rfl
        have hdf : decodeFO u' = Fin.snoc (decodeFO u) i := by
          ext x
          refine Fin.lastCases ?_ ?_ x
          · symm
            rw [Fin.snoc_last]
            exact (decodeFO_eq_iff hu'_val (Fin.last m) i).mp (by simp [u'])
          · intro j
            symm
            rw [Fin.snoc_castSucc]
            exact (decodeFO_eq_iff hu'_val j.castSucc (decodeFO u j)).mp
              (by simpa [u'] using decodeFO_spec hu j)
        refine ⟨u', ⟨hu'_val, by rwa [hdw, hdf, hds]⟩, ?_⟩
        exact DFunLike.ext _ _ fun t =>
          Prod.ext rfl (Prod.ext (funext fun j => by simp [u', proj, ωSequence.map]) rfl)
      · rintro ⟨u', ⟨hu'_val, hreal⟩, rfl⟩
        have hu_val : u'.map proj ∈ ValidEnc A m k := by
          intro x
          obtain ⟨t, ht, huniq⟩ := hu'_val x.castSucc
          exact ⟨t, ht, huniq⟩
        have hdw : decodeWord (u'.map proj) = decodeWord u' := rfl
        have hds : decodeSO (u'.map proj) = decodeSO u' := rfl
        have hdf : Fin.snoc (decodeFO (u'.map proj)) (decodeFO u' (Fin.last m)) = decodeFO u' := by
          ext x
          refine Fin.lastCases ?_ ?_ x
          · rw [Fin.snoc_last]
          · intro j
            rw [Fin.snoc_castSucc]
            exact ((decodeFO_eq_iff hu'_val j.castSucc (decodeFO (u'.map proj) j)).mp
              (decodeFO_spec hu_val j))
        exact ⟨hu_val, decodeFO u' (Fin.last m), by rwa [hdw, hdf, hds]⟩
    rw [heq]
    exact omegaReg_image_map proj (formulaLang_isRegular φ)
  | m, k, .exSet φ => by
    let proj : EncAlpha A m (k + 1) → EncAlpha A m k :=
      fun ⟨a, b, c⟩ => (a, b, fun j => c j.castSucc)
    have heq : formulaLang (.exSet φ) =
        ωLanguage.ofSet { u | ∃ u' ∈ formulaLang φ, u'.map proj = u } := by
      apply ωLanguage.mem_ext
      intro u
      change (u ∈ ValidEnc A m k ∧ ∃ S : Set ℕ,
          φ.Realize (decodeWord u) (decodeFO u) (Fin.snoc (decodeSO u) S)) ↔
        ∃ u' ∈ formulaLang φ, u'.map proj = u
      constructor
      · rintro ⟨hu, S, hreal⟩
        classical
        let u' : ωSequence (EncAlpha A m (k + 1)) :=
          ⟨fun t => ((u t).1, (u t).2.1, Fin.snoc (u t).2.2 (decide (t ∈ S)))⟩
        have hu'_val : u' ∈ ValidEnc A m (k + 1) := hu
        have hdw : decodeWord u' = decodeWord u := rfl
        have hdf : decodeFO u' = decodeFO u := rfl
        have hds : decodeSO u' = Fin.snoc (decodeSO u) S := by
          ext X t
          refine Fin.lastCases ?_ ?_ X
          · simp [decodeSO, u']
          · intro j; simp [decodeSO, u']
        refine ⟨u', ⟨hu'_val, by rwa [hdw, hdf, hds]⟩, ?_⟩
        exact DFunLike.ext _ _ fun t =>
          Prod.ext rfl (Prod.ext rfl (funext fun j => by simp [u', proj, ωSequence.map]))
      · rintro ⟨u', ⟨hu'_val, hreal⟩, rfl⟩
        have hu_val : u'.map proj ∈ ValidEnc A m k := hu'_val
        have hdw : decodeWord (u'.map proj) = decodeWord u' := rfl
        have hdf : decodeFO (u'.map proj) = decodeFO u' := rfl
        have hds : Fin.snoc (decodeSO (u'.map proj)) (decodeSO u' (Fin.last k)) = decodeSO u' := by
          ext X t
          refine Fin.lastCases ?_ ?_ X
          · simp [decodeSO]
          · intro j; simp [decodeSO, proj, ωSequence.map]
        exact ⟨hu_val, decodeSO u' (Fin.last k), by rwa [hdw, hdf, hds]⟩
    rw [heq]
    exact omegaReg_image_map proj (formulaLang_isRegular φ)

/-- **Büchi's Theorem**: Every closed MSO sentence over a finite alphabet defines an ω-regular
language. -/
theorem omegaMSO_isRegular {A : Type u} [Finite A] (φ : OmegaMSOFormula A 0 0) :
    φ.language.IsRegular := by
  have heq : φ.language =
      ωLanguage.ofSet { w : ωSequence A | ∃ u ∈ formulaLang φ, u.map Prod.fst = w } := by
    apply ωLanguage.mem_ext
    intro w
    change φ.Realize w Fin.elim0 Fin.elim0 ↔ ∃ u ∈ formulaLang φ, u.map Prod.fst = w
    constructor
    · intro hreal
      let u : ωSequence (EncAlpha A 0 0) := ⟨fun t => (w t, Fin.elim0, Fin.elim0)⟩
      have hdw : decodeWord u = w := rfl
      have hdf : decodeFO u = Fin.elim0 := funext fun i => Fin.elim0 i
      have hds : decodeSO u = Fin.elim0 := funext fun i => Fin.elim0 i
      exact ⟨u, ⟨fun x => Fin.elim0 x, by rwa [hdw, hdf, hds]⟩, rfl⟩
    · rintro ⟨u, ⟨_, hreal⟩, rfl⟩
      have hdf : decodeFO u = Fin.elim0 := funext fun i => Fin.elim0 i
      have hds : decodeSO u = Fin.elim0 := funext fun i => Fin.elim0 i
      rwa [hdf, hds] at hreal
  rw [heq]
  exact omegaReg_image_map Prod.fst (formulaLang_isRegular φ)

end BuchiTheorem

end Papers.arxiv_1910_09072
