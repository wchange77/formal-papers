module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Cimatti, Luca Geatti, Nicola
   Gigante, Angelo Montanari, Stefano Tonetta, "Expressiveness of Extended Bounded Response
   LTL", arXiv:2109.08319, https://arxiv.org/abs/2109.08319, DOI:
   https://doi.org/10.4204/EPTCS.346.10. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08319.AutomataSafety

import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-!
# Star-Free Expressiveness of `LTLFP` and `LTL` (`arXiv:2109.08319`, Proposition 1)

This module proves Proposition 1 (`prop:ltlfpsf`, `main.tex:466-468`) of `arXiv:2109.08319`
together with the finite-word suffix-type reduction `suffixTrans` shared with `Expressiveness`:

* **Finite words (`prop_ltlfpsf_fin`)**: over a finite nonempty proposition set `AP`,
  `semLTLFP AP = StarFreePlus (Set AP)` (`⟦LTLFP⟧ = SF⁺`), reusing `CslibFrontier`'s
  McNaughton–Papert theorem (`Cslib.Logic.WordMSO.FODefinable.isStarFree`) and
  `Cslib.Language.StarFreeExpression`.
* **`ω`-words (`prop_ltlfpsf_omega`)**: over a finite nonempty proposition set `AP`,
  `semLTL AP = OmegaSF (Set AP)` (`⟦LTL⟧ = ωSF`), proved via `suffixTrans` and strong
  induction on formula size.

## Main definitions

* `subForm`, `suffixTrans`, `extendType`

## Main results

* `prop_ltlfpsf_fin`
* `prop_ltlfpsf_omega`
* `satOpt_some_suffixTrans`
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Language Cslib.Logic.WordMSO

universe u

variable {AP : Type u}

/-! ### Part 1: First-Order Translation of Finite-Word `StrictLTLP` -/

section FOTranslation

private noncomputable def foDisj {α : Type u} {ι : Type*} {m n : ℕ}
    (s : Finset ι) (φ : ι → Formula α m n) : Formula α m n :=
  (s.toList.map φ).foldr Formula.or Formula.falsum

private theorem isFO_foldr_or {α : Type u} {m n : ℕ} (l : List (Formula α m n))
    (h : ∀ φ ∈ l, φ.IsFO) : (l.foldr Formula.or Formula.falsum).IsFO := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    simp only [List.foldr_cons, Formula.isFO_or]
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

private theorem isFO_foDisj {α : Type u} {ι : Type*} {m n : ℕ} (s : Finset ι)
    (φ : ι → Formula α m n) (h : ∀ i ∈ s, (φ i).IsFO) : (foDisj s φ).IsFO := by
  unfold foDisj
  apply isFO_foldr_or
  intro ψ hψ
  rw [List.mem_map] at hψ
  obtain ⟨i, hi, rfl⟩ := hψ
  exact h i (Finset.mem_toList.1 hi)

private theorem realize_foldr_or {α : Type u} {ℓ m n : ℕ}
    {w : Fin ℓ → α} {v : Fin m → Fin ℓ} {V : Fin n → Set (Fin ℓ)}
    (l : List (Formula α m n)) :
    (l.foldr Formula.or Formula.falsum).Realize w v V ↔ ∃ φ ∈ l, φ.Realize w v V := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

private theorem realize_foDisj {α : Type u} {ι : Type*} {ℓ m n : ℕ}
    {w : Fin ℓ → α} {v : Fin m → Fin ℓ} {V : Fin n → Set (Fin ℓ)}
    (s : Finset ι) (φ : ι → Formula α m n) :
    (foDisj s φ).Realize w v V ↔ ∃ i ∈ s, (φ i).Realize w v V := by
  simp [foDisj, realize_foldr_or]

/-- Translate a `StrictLTLP` formula evaluated at position variable `x` into a first-order
`WordMSO.Formula` over the finite alphabet `Set AP`. -/
private noncomputable def strictToFO [Finite AP] :
    ∀ {m : ℕ}, StrictLTLP AP → Fin m → Formula (Set AP) m 0
  | _, .bot, _ => .falsum
  | _, .top, _ => .top
  | _, .atom p, x =>
    let _ : Fintype (Set AP) := Fintype.ofFinite (Set AP)
    let _ : DecidablePred (fun a : Set AP => p ∈ a) := Classical.decPred _
    foDisj (Finset.univ.filter fun a : Set AP => p ∈ a) fun a => .letter a x
  | _, .not φ, x => .not (strictToFO φ x)
  | _, .or φ₁ φ₂, x => .or (strictToFO φ₁ x) (strictToFO φ₂ x)
  | _, .and φ₁ φ₂, x => .and (strictToFO φ₁ x) (strictToFO φ₂ x)
  | m, .sUntil φ₁ φ₂, x =>
    .ex (.and (.lt x.castSucc (Fin.last m))
      (.and (strictToFO φ₂ (Fin.last m))
        (.all (.imp (.and (.lt x.castSucc.castSucc (Fin.last (m + 1)))
                          (.lt (Fin.last (m + 1)) (Fin.last m).castSucc))
                    (strictToFO φ₁ (Fin.last (m + 1)))))))
  | m, .sSince φ₁ φ₂, x =>
    .ex (.and (.lt (Fin.last m) x.castSucc)
      (.and (strictToFO φ₂ (Fin.last m))
        (.all (.imp (.and (.lt (Fin.last m).castSucc (Fin.last (m + 1)))
                          (.lt (Fin.last (m + 1)) x.castSucc.castSucc))
                    (strictToFO φ₁ (Fin.last (m + 1)))))))

private theorem isFO_strictToFO [Finite AP] :
    ∀ {m : ℕ} (φ : StrictLTLP AP) (x : Fin m), (strictToFO φ x).IsFO
  | _, .bot, _ => by simp [strictToFO]
  | _, .top, _ => by simp [strictToFO]
  | _, .atom p, x => by
    unfold strictToFO
    exact isFO_foDisj _ _ fun _ _ => Formula.isFO_letter _ _
  | _, .not φ, x => by simp [strictToFO, isFO_strictToFO φ x]
  | _, .or φ₁ φ₂, x => by simp [strictToFO, isFO_strictToFO φ₁ x, isFO_strictToFO φ₂ x]
  | _, .and φ₁ φ₂, x => by simp [strictToFO, isFO_strictToFO φ₁ x, isFO_strictToFO φ₂ x]
  | m, .sUntil φ₁ φ₂, x => by
    simp [strictToFO, isFO_strictToFO φ₁ (Fin.last (m + 1)), isFO_strictToFO φ₂ (Fin.last m)]
  | m, .sSince φ₁ φ₂, x => by
    simp [strictToFO, isFO_strictToFO φ₁ (Fin.last (m + 1)), isFO_strictToFO φ₂ (Fin.last m)]

private theorem realize_strictToFO [Finite AP] (w : List (Set AP)) (ys : ωSequence (Set AP)) :
    ∀ {m : ℕ} (φ : StrictLTLP AP) (v : Fin m → Fin w.length) (x : Fin m),
      (strictToFO φ x).Realize (fun i : Fin w.length => w[i]) v Fin.elim0 ↔
        StrictLTLP.satOpt (some w.length) (w ++ω ys) (v x).val φ := by
  intro m φ
  induction φ generalizing m with
  | bot =>
    intro v x; simp [strictToFO, StrictLTLP.satOpt_bot]
  | top =>
    intro v x; simp [strictToFO, StrictLTLP.satOpt_top]
  | atom p =>
    intro v x
    simp only [strictToFO, realize_foDisj, Finset.mem_filter, Finset.mem_univ, true_and,
      Formula.realize_letter, StrictLTLP.satOpt_atom,
      ωSequence.get_append_left (v x).val w ys (v x).isLt, Fin.getElem_fin]
    constructor
    · rintro ⟨a, ha, hwa⟩; rwa [hwa]
    · intro hp; exact ⟨w[(v x).val], hp, rfl⟩
  | not φ ih =>
    intro v x
    simp only [strictToFO, Formula.realize_not, StrictLTLP.satOpt_not]
    exact not_congr (ih v x)
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro v x
    simp only [strictToFO, Formula.realize_or, StrictLTLP.satOpt_or]
    exact or_congr (ih₁ v x) (ih₂ v x)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro v x
    simp only [strictToFO, Formula.realize_and, StrictLTLP.satOpt_and]
    exact and_congr (ih₁ v x) (ih₂ v x)
  | sUntil φ₁ φ₂ ih₁ ih₂ =>
    intro v x
    simp only [strictToFO, Formula.realize_ex, Formula.realize_and, Formula.realize_lt,
      Formula.realize_all, Formula.realize_imp, Fin.snoc_castSucc, Fin.snoc_last,
      StrictLTLP.satOpt_sUntil, StrictLTLP.within_some_iff]
    constructor
    · rintro ⟨y, hxy, hy₂, hmid⟩
      have hy₂' : StrictLTLP.satOpt (some w.length) (w ++ω ys) y.val φ₂ := by
        simpa [Fin.snoc_last] using (ih₂ (Fin.snoc v y) (Fin.last m)).1 hy₂
      refine ⟨y.val, hxy, y.isLt, hy₂', fun k hxk hky => ?_⟩
      let z : Fin w.length := ⟨k, lt_trans hky y.isLt⟩
      have hz := hmid z ⟨hxk, hky⟩
      simpa [Fin.snoc_last] using (ih₁ (Fin.snoc (Fin.snoc v y) z) (Fin.last (m + 1))).1 hz
    · rintro ⟨j, hxj, hjlen, hj₂, hmid⟩
      let y : Fin w.length := ⟨j, hjlen⟩
      refine ⟨y, hxj, ?_, fun z ⟨hxz, hzy⟩ => ?_⟩
      · exact (ih₂ (Fin.snoc v y) (Fin.last m)).2 (by simpa [Fin.snoc_last] using hj₂)
      · exact (ih₁ (Fin.snoc (Fin.snoc v y) z) (Fin.last (m + 1))).2
          (by simpa [Fin.snoc_last] using hmid z.val hxz hzy)
  | sSince φ₁ φ₂ ih₁ ih₂ =>
    intro v x
    simp only [strictToFO, Formula.realize_ex, Formula.realize_and, Formula.realize_lt,
      Formula.realize_all, Formula.realize_imp, Fin.snoc_castSucc, Fin.snoc_last,
      StrictLTLP.satOpt_sSince]
    constructor
    · rintro ⟨y, hyx, hy₂, hmid⟩
      have hy₂' : StrictLTLP.satOpt (some w.length) (w ++ω ys) y.val φ₂ := by
        simpa [Fin.snoc_last] using (ih₂ (Fin.snoc v y) (Fin.last m)).1 hy₂
      refine ⟨y.val, hyx, hy₂', fun k hyk hkx => ?_⟩
      let z : Fin w.length := ⟨k, lt_trans hkx (v x).isLt⟩
      have hz := hmid z ⟨hyk, hkx⟩
      simpa [Fin.snoc_last] using (ih₁ (Fin.snoc (Fin.snoc v y) z) (Fin.last (m + 1))).1 hz
    · rintro ⟨j, hjx, hj₂, hmid⟩
      let y : Fin w.length := ⟨j, lt_trans hjx (v x).isLt⟩
      refine ⟨y, hjx, ?_, fun z ⟨hyz, hzx⟩ => ?_⟩
      · exact (ih₂ (Fin.snoc v y) (Fin.last m)).2 (by simpa [Fin.snoc_last] using hj₂)
      · exact (ih₁ (Fin.snoc (Fin.snoc v y) z) (Fin.last (m + 1))).2
          (by simpa [Fin.snoc_last] using hmid z.val hyz hzx)

end FOTranslation

/-! ### Part 2: Proposition 1a (`⟦LTLFP⟧ = SF⁺`, Finite Words) -/

/-- Exact letter-matching pure-past formula over a finite proposition set `AP`. -/
private noncomputable def letterFormula [Finite AP] (p₀ : AP) (a : Set AP) : LTLP AP :=
  let _ : Fintype AP := Fintype.ofFinite AP
  let _ : DecidablePred (· ∈ a) := Classical.decPred _
  LTLP.bigAnd p₀ (Finset.univ.toList.map fun p => if p ∈ a then .atom p else .not (.atom p))

private theorem isPurePast_letterFormula [Finite AP] (p₀ : AP) (a : Set AP) :
    (letterFormula p₀ a).IsPurePast := by
  unfold letterFormula
  refine LTLP.isPurePast_bigAnd _ _ fun φ hφ => ?_
  rw [List.mem_map] at hφ
  obtain ⟨p, _, rfl⟩ := hφ
  split_ifs
  · exact LTLP.isPurePast_atom p
  · exact LTLP.isPurePast_not (LTLP.isPurePast_atom p)

private theorem sat_letterFormula [Finite AP] (p₀ : AP) (a : Set AP)
    (σ : ωSequence (Set AP)) (i : ℕ) :
    LTLP.sat σ i (letterFormula p₀ a) ↔ σ i = a := by
  classical
  let _ : Fintype AP := Fintype.ofFinite AP
  unfold letterFormula
  rw [LTLP.sat_bigAnd]
  constructor
  · intro h
    ext p
    have hp := h (if p ∈ a then .atom p else .not (.atom p))
      (List.mem_map.2 ⟨p, Finset.mem_toList.2 (Finset.mem_univ p), by simp⟩)
    by_cases hpa : p ∈ a
    · simp only [hpa, ↓reduceIte, LTLP.sat_atom] at hp
      exact ⟨fun _ => hpa, fun _ => hp⟩
    · simp only [hpa, ↓reduceIte, LTLP.sat_not, LTLP.sat_atom] at hp
      exact ⟨fun h1 => absurd h1 hp, fun h1 => absurd h1 hpa⟩
  · rintro rfl φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨p, _, rfl⟩ := hφ
    by_cases hpa : p ∈ σ i
    · simp [hpa, LTLP.sat_atom]
    · simp [hpa, LTLP.sat_not, LTLP.sat_atom]

private theorem mem_finLang_or_iff {a b : LTLP AP} (ha : a.IsPurePast) (hb : b.IsPurePast)
    {w : List (Set AP)} (hw : 0 < w.length) :
    w ∈ (LTLP.or a b).finLang ↔ w ∈ a.finLang ∨ w ∈ b.finLang := by
  let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
  rw [LTLP.mem_finLang_iff, LTLP.mem_finLang_iff, LTLP.mem_finLang_iff]
  simp only [hw, true_and]
  rw [LTLP.finPastSat_iff_sat_append (LTLP.isPurePast_or ha hb) w ys₀ (by omega),
    LTLP.finPastSat_iff_sat_append ha w ys₀ (by omega),
    LTLP.finPastSat_iff_sat_append hb w ys₀ (by omega), LTLP.sat_or]

private theorem mem_finLang_not_iff {a : LTLP AP} (ha : a.IsPurePast)
    {w : List (Set AP)} (hw : 0 < w.length) :
    w ∈ (LTLP.not a).finLang ↔ w ∉ a.finLang := by
  let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
  rw [LTLP.mem_finLang_iff, LTLP.mem_finLang_iff]
  simp only [hw, true_and]
  rw [LTLP.finPastSat_iff_sat_append (LTLP.isPurePast_not ha) w ys₀ (by omega),
    LTLP.finPastSat_iff_sat_append ha w ys₀ (by omega), LTLP.sat_not]

private theorem notMem_finLang_botOf (p₀ : AP) (w : List (Set AP)) :
    w ∉ (LTLP.botOf p₀).finLang := by
  let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
  rw [LTLP.mem_finLang_iff]
  rintro ⟨hw, hsat⟩
  rw [LTLP.finPastSat_iff_sat_append (LTLP.isPurePast_botOf p₀) w ys₀ (by omega),
    LTLP.sat_botOf] at hsat
  exact hsat

private theorem exists_ltlfp_of_starFreeExpression [Finite AP] [Nonempty AP]
    (e : StarFreeExpression (Set AP)) :
    ∃ α : LTLP AP, α.IsPurePast ∧
      ∀ w : List (Set AP), 0 < w.length → (w ∈ α.finLang ↔ w ∈ e.matches') := by
  obtain ⟨p₀⟩ := ‹Nonempty AP›
  let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
  induction e with
  | zero =>
    refine ⟨LTLP.botOf p₀, LTLP.isPurePast_botOf p₀, fun w _ => ?_⟩
    simp [notMem_finLang_botOf]
  | char a =>
    let α : LTLP AP := .and (letterFormula p₀ a) (.not (.yesterday (LTLP.topOf p₀)))
    have hα : α.IsPurePast :=
      LTLP.isPurePast_and (isPurePast_letterFormula p₀ a)
        (LTLP.isPurePast_not (LTLP.isPurePast_yesterday (LTLP.isPurePast_topOf p₀)))
    refine ⟨α, hα, fun w hw => ?_⟩
    rw [LTLP.mem_finLang_iff]
    simp only [hw, true_and, StarFreeExpression.matches'_char]
    rw [LTLP.finPastSat_iff_sat_append hα w ys₀ (by omega)]
    simp only [α, LTLP.sat_and, sat_letterFormula, LTLP.sat_not, LTLP.sat_yesterday,
      LTLP.sat_topOf, and_true, not_lt, Nat.le_zero]
    rw [ωSequence.get_append_left (w.length - 1) w ys₀ (by omega)]
    change (w[w.length - 1] = a ∧ w.length - 1 = 0) ↔ w = [a]
    constructor
    · rintro ⟨ha, hlen⟩
      have hw1 : w.length = 1 := by omega
      cases w with
      | nil => simp at hw1
      | cons x xs =>
        simp only [List.length_cons, Nat.succ_inj, List.length_eq_zero_iff] at hw1
        subst hw1
        simpa using ha
    · rintro rfl; simp
  | plus e₁ e₂ ih₁ ih₂ =>
    obtain ⟨α₁, hα₁, h₁⟩ := ih₁
    obtain ⟨α₂, hα₂, h₂⟩ := ih₂
    refine ⟨.or α₁ α₂, LTLP.isPurePast_or hα₁ hα₂, fun w hw => ?_⟩
    rw [StarFreeExpression.matches'_plus, Language.mem_add, ← h₁ w hw, ← h₂ w hw,
      mem_finLang_or_iff hα₁ hα₂ hw]
  | compl e ih =>
    obtain ⟨α, hα, h⟩ := ih
    refine ⟨.not α, LTLP.isPurePast_not hα, fun w hw => ?_⟩
    rw [StarFreeExpression.matches'_compl]
    change w ∈ (LTLP.not α).finLang ↔ ¬ w ∈ e.matches'
    rw [← h w hw, mem_finLang_not_iff hα hw]
  | comp e₁ e₂ ih₁ ih₂ =>
    obtain ⟨α₁, hα₁, h₁⟩ := ih₁
    obtain ⟨α₂, hα₂, h₂⟩ := ih₂
    let lastCheck : StrictLTLP AP :=
      .and (StrictLTLP.ofLTLP α₂) (.not (.sUntil .top .top))
    let atStart : StrictLTLP AP := .or lastCheck (.sUntil .top lastCheck)
    obtain ⟨θ₂, hθ₂f, hθ₂_iff⟩ := exists_pureFuture_of_strict_fin_zero atStart
    have hθ₂_spec : ∀ (v : List (Set AP)) (ys : ωSequence (Set AP)), 0 < v.length →
        (StrictLTLP.satOpt (some v.length) (v ++ω ys) 0 θ₂ ↔ v ∈ α₂.finLang) := by
      intro v ys hv
      rw [hθ₂_iff v.length (v ++ω ys) hv]
      have hlast : ∀ j, j < v.length →
          (StrictLTLP.satOpt (some v.length) (v ++ω ys) j lastCheck ↔
            j = v.length - 1 ∧ v ∈ α₂.finLang) := by
        intro j hj
        simp only [lastCheck, StrictLTLP.satOpt_and, StrictLTLP.satOpt_not,
          StrictLTLP.satOpt_sUntil, StrictLTLP.satOpt_top, StrictLTLP.within_some_iff,
          imp_true_iff, and_true, not_exists, not_and]
        have hj_iff : (∀ x, j < x → ¬ x < v.length) ↔ j = v.length - 1 := by
          constructor
          · intro hall
            by_contra hne
            exact hall (j + 1) (by omega) (by omega)
          · intro rfl x hx; omega
        rw [hj_iff]
        constructor
        · rintro ⟨hsat, rfl⟩
          refine ⟨rfl, ?_⟩
          rw [LTLP.mem_finLang_iff]
          refine ⟨hv, ?_⟩
          rw [LTLP.finPastSat_iff_sat_append hα₂ v ys (by omega),
            ← StrictLTLP.satOpt_none_ofLTLP,
            ← StrictLTLP.satOpt_some_iff_none_of_isPurePast (StrictLTLP.isPurePast_ofLTLP hα₂)]
          exact hsat
        · rintro ⟨rfl, hmem⟩
          refine ⟨?_, rfl⟩
          rw [LTLP.mem_finLang_iff] at hmem
          rw [StrictLTLP.satOpt_some_iff_none_of_isPurePast (StrictLTLP.isPurePast_ofLTLP hα₂),
            StrictLTLP.satOpt_none_ofLTLP,
            ← LTLP.finPastSat_iff_sat_append hα₂ v ys (by omega)]
          exact hmem.2
      simp only [atStart, StrictLTLP.satOpt_or, StrictLTLP.satOpt_sUntil,
        StrictLTLP.within_some_iff, StrictLTLP.satOpt_top, imp_true_iff, and_true]
      constructor
      · rintro (h0 | ⟨j, _, hjlen, hj⟩)
        · exact ((hlast 0 hv).1 h0).2
        · exact ((hlast j hjlen).1 hj).2
      · intro hvmem
        rcases Nat.eq_zero_or_pos (v.length - 1) with h0 | hpos
        · exact Or.inl ((hlast 0 hv).2 ⟨h0.symm, hvmem⟩)
        · exact Or.inr ⟨v.length - 1, hpos, by omega, (hlast (v.length - 1) (by omega)).2
            ⟨rfl, hvmem⟩⟩
    let splitF : StrictLTLP AP :=
      .sSince .top (.and (StrictLTLP.ofLTLP α₁) (.sUntil .bot θ₂))
    obtain ⟨αSplit, hαSplit, hSplit_iff⟩ := exists_purePast_of_strict_fin splitF
    have hSplit_spec : ∀ w : List (Set AP), 0 < w.length →
        (w ∈ αSplit.finLang ↔
          ∃ u v : List (Set AP), 0 < u.length ∧ 0 < v.length ∧
            u ∈ e₁.matches' ∧ v ∈ e₂.matches' ∧ u ++ v = w) := by
      intro w hw
      rw [hSplit_iff w ys₀ hw]
      simp only [splitF, StrictLTLP.satOpt_sSince, StrictLTLP.satOpt_top, imp_true_iff, and_true,
        StrictLTLP.satOpt_and, StrictLTLP.satOpt_sUntil, StrictLTLP.within_some_iff,
        StrictLTLP.satOpt_bot]
      constructor
      · rintro ⟨k, hkw, hk₁, j, hkj, hjlen, hj₂, hbot⟩
        have hjk : j = k + 1 := by
          by_contra hne; exact hbot (k + 1) (by omega) (by omega)
        subst hjk
        let u := w.take (k + 1)
        let v := w.drop (k + 1)
        have hu_len : u.length = k + 1 := List.length_take_of_le (by omega)
        have hv_len : v.length = w.length - (k + 1) := List.length_drop
        have huv : u ++ v = w := List.take_append_drop (k + 1) w
        have hu_pos : 0 < u.length := by omega
        have hv_pos : 0 < v.length := by omega
        refine ⟨u, v, hu_pos, hv_pos, ?_, ?_, huv⟩
        · rw [← h₁ u hu_pos, LTLP.mem_finLang_iff]
          refine ⟨hu_pos, ?_⟩
          rw [LTLP.finPastSat_iff_sat_append hα₁ u ys₀ (by omega), hu_len, Nat.add_sub_cancel]
          rw [StrictLTLP.satOpt_some_iff_none_of_isPurePast (StrictLTLP.isPurePast_ofLTLP hα₁),
            StrictLTLP.satOpt_none_ofLTLP] at hk₁
          refine (LTLP.sat_congr_of_isPurePast hα₁ fun t ht => ?_).1 hk₁
          rw [ωSequence.get_append_left t w ys₀ (by omega),
            ωSequence.get_append_left t u ys₀ (by omega)]
          exact (List.getElem_take (xs := w) (i := t) (j := k + 1)
            (h := by rw [List.length_take]; omega)).symm
        · rw [← h₂ v hv_pos, ← hθ₂_spec v ys₀ hv_pos]
          have hdrop : (w ++ω ys₀).drop u.length = v ++ω ys₀ := by
            rw [← huv, ωSequence.append_append_ωSequence, ωSequence.drop_append_ωSequence]
          have hlen_add : u.length + v.length = w.length := by omega
          rw [← hdrop, StrictLTLP.satOpt_drop_of_isPureFuture hθ₂f v.length u.length (w ++ω ys₀) 0,
            hlen_add, Nat.add_zero, hu_len]
          exact hj₂
      · rintro ⟨u, v, hu, hv, hu₁, hv₂, rfl⟩
        refine ⟨u.length - 1, by simp; omega, ?_, u.length, by omega, by simp; omega, ?_,
          fun t ht1 ht2 => by omega⟩
        · rw [← h₁ u hu, LTLP.mem_finLang_iff] at hu₁
          rw [StrictLTLP.satOpt_some_iff_none_of_isPurePast (StrictLTLP.isPurePast_ofLTLP hα₁),
            StrictLTLP.satOpt_none_ofLTLP]
          have hsat := (LTLP.finPastSat_iff_sat_append hα₁ u ys₀ (by omega)).1 hu₁.2
          refine (LTLP.sat_congr_of_isPurePast hα₁ fun t ht => ?_).1 hsat
          rw [ωSequence.get_append_left t u ys₀ (by omega),
            ωSequence.get_append_left t (u ++ v) ys₀ (by simp; omega),
            List.getElem_append_left (by omega)]
        · rw [← h₂ v hv, ← hθ₂_spec v ys₀ hv] at hv₂
          have hdrop : ((u ++ v) ++ω ys₀).drop u.length = v ++ω ys₀ := by
            rw [ωSequence.append_append_ωSequence, ωSequence.drop_append_ωSequence]
          rw [← hdrop, StrictLTLP.satOpt_drop_of_isPureFuture hθ₂f v.length u.length
            ((u ++ v) ++ω ys₀) 0] at hv₂
          simpa [List.length_append] using hv₂
    let part1 : LTLP AP := if e₁.matchEpsilon = true then α₂ else LTLP.botOf p₀
    let part2 : LTLP AP := if e₂.matchEpsilon = true then α₁ else LTLP.botOf p₀
    let α : LTLP AP := .or αSplit (.or part1 part2)
    have hpart1 : part1.IsPurePast := by
      dsimp only [part1]; split_ifs <;> [exact hα₂; exact LTLP.isPurePast_botOf p₀]
    have hpart2 : part2.IsPurePast := by
      dsimp only [part2]; split_ifs <;> [exact hα₁; exact LTLP.isPurePast_botOf p₀]
    have hα : α.IsPurePast := LTLP.isPurePast_or hαSplit (LTLP.isPurePast_or hpart1 hpart2)
    refine ⟨α, hα, fun w hw => ?_⟩
    rw [mem_finLang_or_iff hαSplit (LTLP.isPurePast_or hpart1 hpart2) hw,
      mem_finLang_or_iff hpart1 hpart2 hw, hSplit_spec w hw, StarFreeExpression.matches'_comp,
      Language.mem_mul]
    have hp1 : w ∈ part1.finLang ↔ [] ∈ e₁.matches' ∧ w ∈ e₂.matches' := by
      dsimp only [part1]
      rw [← StarFreeExpression.matchEpsilon_iff e₁]
      split_ifs with he₁
      · simp [he₁, h₂ w hw]
      · simp [he₁, notMem_finLang_botOf]
    have hp2 : w ∈ part2.finLang ↔ w ∈ e₁.matches' ∧ [] ∈ e₂.matches' := by
      dsimp only [part2]
      rw [← StarFreeExpression.matchEpsilon_iff e₂]
      split_ifs with he₂
      · simp [he₂, h₁ w hw]
      · simp [he₂, notMem_finLang_botOf]
    rw [hp1, hp2]
    constructor
    · rintro (⟨u, v, _, _, hu, hv, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨u, hu, v, hv, rfl⟩
      · exact ⟨[], h1, w, h2, List.nil_append w⟩
      · exact ⟨w, h1, [], h2, List.append_nil w⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      cases u with
      | nil => exact Or.inr (Or.inl ⟨hu, hv⟩)
      | cons x xs =>
        cases v with
        | nil => exact Or.inr (Or.inr ⟨by simpa using hu, hv⟩)
        | cons y ys => exact Or.inl ⟨x :: xs, y :: ys, by simp, by simp, hu, hv, rfl⟩

/-- **Proposition 1 (finite-word part, `prop:ltlfpsf`, `main.tex:466-468`)**: over a finite
nonempty set of propositions `AP`, `LTLFP` captures exactly the star-free languages of nonempty
finite words (`⟦LTLFP⟧ = SF⁺`). -/
theorem prop_ltlfpsf_fin [Finite AP] [Nonempty AP] :
    semLTLFP AP = StarFreePlus (Set AP) := by
  ext K
  rw [mem_semLTLFP_iff, mem_starFreePlus_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨?_, ?_⟩
    · let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
      let φ : Sentence (Set AP) :=
        .ex (.and (.last (Fin.last 0)) (strictToFO (StrictLTLP.ofLTLP α) (Fin.last 0)))
      have hfo : FODefinable α.finLang := by
        refine ⟨φ, by simp [φ, isFO_strictToFO], ?_⟩
        ext w
        change φ.Realize (fun i : Fin w.length => w[i]) Fin.elim0 Fin.elim0 ↔ w ∈ α.finLang
        simp only [φ, Formula.realize_ex, Formula.realize_and, Formula.realize_last,
          Fin.snoc_last, realize_strictToFO w ys₀, LTLP.mem_finLang_iff]
        constructor
        · rintro ⟨i, hi, hsat⟩
          have hw : 0 < w.length := by omega
          have hival : i.val = w.length - 1 := by omega
          refine ⟨hw, ?_⟩
          rw [LTLP.finPastSat_iff_sat_append hα w ys₀ (by omega),
            ← StrictLTLP.satOpt_none_ofLTLP,
            ← StrictLTLP.satOpt_some_iff_none_of_isPurePast (StrictLTLP.isPurePast_ofLTLP hα)]
          rwa [← hival]
        · rintro ⟨hw, hsat⟩
          let i : Fin w.length := ⟨w.length - 1, by omega⟩
          refine ⟨i, by simp [i]; omega, ?_⟩
          have hsat' : StrictLTLP.satOpt (some w.length) (w ++ω ys₀) (w.length - 1)
              (StrictLTLP.ofLTLP α) := by
            rw [StrictLTLP.satOpt_some_iff_none_of_isPurePast (StrictLTLP.isPurePast_ofLTLP hα),
              StrictLTLP.satOpt_none_ofLTLP,
              ← LTLP.finPastSat_iff_sat_append hα w ys₀ (by omega)]
            exact hsat
          simpa [i] using hsat'
      exact hfo.isStarFree
    · rw [LTLP.mem_finLang_iff]; simp
  · rintro ⟨⟨e, rfl⟩, hnil⟩
    obtain ⟨α, hα, hiff⟩ := exists_ltlfp_of_starFreeExpression e
    refine ⟨α, hα, ?_⟩
    ext w
    cases w with
    | nil =>
      rw [LTLP.mem_finLang_iff]; simp [hnil]
    | cons a l =>
      exact (hiff (a :: l) (by simp)).symm

/-! ### Part 3: Suffix-Type Finite-Word Reduction (`suffixTrans`) -/

section SuffixType

variable [DecidableEq AP]

/-- Finite set of all subformulas of a `StrictLTLP` formula. -/
def subForm : StrictLTLP AP → Finset (StrictLTLP AP)
  | .bot => {.bot}
  | .top => {.top}
  | .atom p => {.atom p}
  | .not φ => insert (.not φ) (subForm φ)
  | .or φ₁ φ₂ => insert (.or φ₁ φ₂) (subForm φ₁ ∪ subForm φ₂)
  | .and φ₁ φ₂ => insert (.and φ₁ φ₂) (subForm φ₁ ∪ subForm φ₂)
  | .sUntil φ₁ φ₂ => insert (.sUntil φ₁ φ₂) (subForm φ₁ ∪ subForm φ₂)
  | .sSince φ₁ φ₂ => insert (.sSince φ₁ φ₂) (subForm φ₁ ∪ subForm φ₂)

theorem mem_subForm_self (φ : StrictLTLP AP) : φ ∈ subForm φ := by
  cases φ <;> simp [subForm]

private theorem size_le_of_mem_subForm {ψ φ : StrictLTLP AP} (h : ψ ∈ subForm φ) :
    ψ.size ≤ φ.size := by
  induction φ with
  | bot | top | atom _ =>
    simp only [subForm, Finset.mem_singleton] at h; rw [h]
  | not φ₁ ih =>
    simp only [subForm, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := ih h; simp only [StrictLTLP.size_not]; omega
  | or φ₁ φ₂ ih₁ ih₂ | and φ₁ φ₂ ih₁ ih₂ | sUntil φ₁ φ₂ ih₁ ih₂ | sSince φ₁ φ₂ ih₁ ih₂ =>
    simp only [subForm, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact le_rfl
    · have := ih₁ h
      simp only [StrictLTLP.size_or, StrictLTLP.size_and, StrictLTLP.size_sUntil,
        StrictLTLP.size_sSince]
      omega
    · have := ih₂ h
      simp only [StrictLTLP.size_or, StrictLTLP.size_and, StrictLTLP.size_sUntil,
        StrictLTLP.size_sSince]
      omega

private theorem isPureFuture_of_mem_subForm {ψ φ : StrictLTLP AP} (h : ψ ∈ subForm φ)
    (hφ : φ.IsPureFuture) : ψ.IsPureFuture := by
  induction φ with
  | bot | top | atom _ =>
    simp only [subForm, Finset.mem_singleton] at h; rwa [h]
  | not φ₁ ih =>
    simp only [subForm, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact hφ
    · exact ih h (StrictLTLP.isPureFuture_not_iff.1 hφ)
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subForm, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact hφ
    · exact ih₁ h (StrictLTLP.isPureFuture_or_iff.1 hφ).1
    · exact ih₂ h (StrictLTLP.isPureFuture_or_iff.1 hφ).2
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [subForm, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact hφ
    · exact ih₁ h (StrictLTLP.isPureFuture_and_iff.1 hφ).1
    · exact ih₂ h (StrictLTLP.isPureFuture_and_iff.1 hφ).2
  | sUntil φ₁ φ₂ ih₁ ih₂ =>
    simp only [subForm, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact hφ
    · exact ih₁ h (StrictLTLP.isPureFuture_sUntil_iff.1 hφ).1
    · exact ih₂ h (StrictLTLP.isPureFuture_sUntil_iff.1 hφ).2
  | sSince _ _ => exact False.elim (StrictLTLP.not_isPureFuture_sSince _ _ hφ)

/-- Finite-word specialization of a pure-future `StrictLTLP` formula relative to a suffix
truth-table `T : StrictLTLP AP → Bool`. -/
def suffixTrans (T : StrictLTLP AP → Bool) : StrictLTLP AP → StrictLTLP AP
  | .bot => .bot
  | .top => .top
  | .atom p => .atom p
  | .not ψ => .not (suffixTrans T ψ)
  | .or ψ₁ ψ₂ => .or (suffixTrans T ψ₁) (suffixTrans T ψ₂)
  | .and ψ₁ ψ₂ => .and (suffixTrans T ψ₁) (suffixTrans T ψ₂)
  | .sSince _ _ => .bot
  | .sUntil ψ₁ ψ₂ =>
    let inU := StrictLTLP.sUntil (suffixTrans T ψ₁) (suffixTrans T ψ₂)
    if T ψ₂ || (T ψ₁ && T (.sUntil ψ₁ ψ₂)) then
      .or inU (.not (.sUntil .top (.not (suffixTrans T ψ₁))))
    else
      inU

/-- Soundness and completeness of `suffixTrans`: on `u ++ω ys`, evaluating `suffixTrans T φ`
on the finite prefix `u` matches evaluating `φ` on the full `ω`-word whenever `T` agrees with
`ys` on all subformulas of `φ`. -/
theorem satOpt_some_suffixTrans (T : StrictLTLP AP → Bool)
    (u : List (Set AP)) (ys : ωSequence (Set AP)) :
    ∀ (φ : StrictLTLP AP), φ.IsPureFuture →
      (∀ ψ ∈ subForm φ, T ψ = true ↔ StrictLTLP.satOpt none ys 0 ψ) →
      ∀ k < u.length,
        StrictLTLP.satOpt (some u.length) (u ++ω ys) k (suffixTrans T φ) ↔
          StrictLTLP.satOpt none (u ++ω ys) k φ := by
  intro φ
  induction φ with
  | bot => intro _ _ k _; simp [suffixTrans, StrictLTLP.satOpt_bot]
  | top => intro _ _ k _; simp [suffixTrans, StrictLTLP.satOpt_top]
  | atom p => intro _ _ k _; simp [suffixTrans, StrictLTLP.satOpt_atom]
  | not ψ ih =>
    intro hφ hT k hk
    simp only [suffixTrans, StrictLTLP.satOpt_not]
    exact not_congr (ih (StrictLTLP.isPureFuture_not_iff.1 hφ)
      (fun χ hχ => hT χ (Finset.mem_insert_of_mem hχ)) k hk)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hφ hT k hk
    simp only [suffixTrans, StrictLTLP.satOpt_or]
    have h12 := StrictLTLP.isPureFuture_or_iff.1 hφ
    exact or_congr
      (ih₁ h12.1 (fun χ hχ => hT χ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hχ))) k hk)
      (ih₂ h12.2 (fun χ hχ => hT χ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hχ))) k hk)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hφ hT k hk
    simp only [suffixTrans, StrictLTLP.satOpt_and]
    have h12 := StrictLTLP.isPureFuture_and_iff.1 hφ
    exact and_congr
      (ih₁ h12.1 (fun χ hχ => hT χ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hχ))) k hk)
      (ih₂ h12.2 (fun χ hχ => hT χ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hχ))) k hk)
  | sSince _ _ =>
    intro hφ; exact False.elim (StrictLTLP.not_isPureFuture_sSince _ _ hφ)
  | sUntil ψ₁ ψ₂ ih₁ ih₂ =>
    intro hφ hT k hk
    have h12 := StrictLTLP.isPureFuture_sUntil_iff.1 hφ
    have hT₁ : ∀ χ ∈ subForm ψ₁, T χ = true ↔ StrictLTLP.satOpt none ys 0 χ :=
      fun χ hχ => hT χ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hχ))
    have hT₂ : ∀ χ ∈ subForm ψ₂, T χ = true ↔ StrictLTLP.satOpt none ys 0 χ :=
      fun χ hχ => hT χ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hχ))
    have hsat₁ : ∀ t < u.length,
        StrictLTLP.satOpt (some u.length) (u ++ω ys) t (suffixTrans T ψ₁) ↔
          StrictLTLP.satOpt none (u ++ω ys) t ψ₁ := fun t ht => ih₁ h12.1 hT₁ t ht
    have hsat₂ : ∀ t < u.length,
        StrictLTLP.satOpt (some u.length) (u ++ω ys) t (suffixTrans T ψ₂) ↔
          StrictLTLP.satOpt none (u ++ω ys) t ψ₂ := fun t ht => ih₂ h12.2 hT₂ t ht
    have hdrop : (u ++ω ys).drop u.length = ys := ωSequence.drop_append_ωSequence u ys
    have hy_drop : ∀ χ : StrictLTLP AP, χ.IsPureFuture → ∀ i,
        StrictLTLP.satOpt none (u ++ω ys) (u.length + i) χ ↔ StrictLTLP.satOpt none ys i χ := by
      intro χ hχ i
      rw [← StrictLTLP.satOpt_none_drop_of_isPureFuture hχ u.length (u ++ω ys) i, hdrop]
    have hc_iff : (T ψ₂ || (T ψ₁ && T (.sUntil ψ₁ ψ₂))) = true ↔
        StrictLTLP.satOpt none ys 0 ψ₂ ∨
          (StrictLTLP.satOpt none ys 0 ψ₁ ∧ StrictLTLP.satOpt none ys 0 (.sUntil ψ₁ ψ₂)) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true,
        hT₂ ψ₂ (mem_subForm_self ψ₂), hT₁ ψ₁ (mem_subForm_self ψ₁),
        hT (.sUntil ψ₁ ψ₂) (mem_subForm_self _)]
    have hinU_iff :
        StrictLTLP.satOpt (some u.length) (u ++ω ys) k
          (.sUntil (suffixTrans T ψ₁) (suffixTrans T ψ₂)) ↔
        ∃ j, k < j ∧ j < u.length ∧ StrictLTLP.satOpt none (u ++ω ys) j ψ₂ ∧
          ∀ t, k < t → t < j → StrictLTLP.satOpt none (u ++ω ys) t ψ₁ := by
      simp only [StrictLTLP.satOpt_sUntil, StrictLTLP.within_some_iff]
      exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun hjlen =>
        and_congr (hsat₂ j hjlen)
          (forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun htj =>
            hsat₁ t (lt_trans htj hjlen))
    have hall_iff :
        StrictLTLP.satOpt (some u.length) (u ++ω ys) k
          (.not (.sUntil .top (.not (suffixTrans T ψ₁)))) ↔
        ∀ t, k < t → t < u.length → StrictLTLP.satOpt none (u ++ω ys) t ψ₁ := by
      simp only [StrictLTLP.satOpt_not, StrictLTLP.satOpt_sUntil, StrictLTLP.within_some_iff,
        StrictLTLP.satOpt_top, imp_true_iff, and_true, not_exists, not_and, not_not]
      exact forall_congr' fun t => imp_congr_right fun _ => imp_congr_right fun htlen =>
        hsat₁ t htlen
    dsimp only [suffixTrans]
    split_ifs with hc
    · rw [StrictLTLP.satOpt_or, hinU_iff, hall_iff, StrictLTLP.satOpt_sUntil]
      simp only [StrictLTLP.within_none, true_and]
      constructor
      · rintro (⟨j, hkj, _, hj₂, hmid⟩ | hall)
        · exact ⟨j, hkj, hj₂, hmid⟩
        · rcases hc_iff.1 hc with hy₂ | ⟨hy₁, hyu⟩
          · refine ⟨u.length, hk, ?_, fun t hkt htu => hall t hkt htu⟩
            simpa using (hy_drop ψ₂ h12.2 0).2 hy₂
          · rw [StrictLTLP.satOpt_sUntil] at hyu
            obtain ⟨j', hj'pos, _, hj'₂, hmid'⟩ := hyu
            refine ⟨u.length + j', by omega, (hy_drop ψ₂ h12.2 j').2 hj'₂, fun t hkt htj => ?_⟩
            rcases lt_trichotomy t u.length with hlt | rfl | hgt
            · exact hall t hkt hlt
            · simpa using (hy_drop ψ₁ h12.1 0).2 hy₁
            · have := hmid' (t - u.length) (by omega) (by omega)
              have h2 := (hy_drop ψ₁ h12.1 (t - u.length)).2 this
              rwa [show u.length + (t - u.length) = t by omega] at h2
      · rintro ⟨j, hkj, hj₂, hmid⟩
        by_cases hjlen : j < u.length
        · exact Or.inl ⟨j, hkj, hjlen, hj₂, hmid⟩
        · exact Or.inr fun t hkt htu => hmid t hkt (by omega)
    · rw [hinU_iff, StrictLTLP.satOpt_sUntil]
      simp only [StrictLTLP.within_none, true_and]
      constructor
      · rintro ⟨j, hkj, _, hj₂, hmid⟩; exact ⟨j, hkj, hj₂, hmid⟩
      · rintro ⟨j, hkj, hj₂, hmid⟩
        by_cases hjlen : j < u.length
        · exact ⟨j, hkj, hjlen, hj₂, hmid⟩
        · exfalso
          apply hc
          rw [hc_iff]
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hjlen) with rfl | hgt
          · exact Or.inl ((hy_drop ψ₂ h12.2 0).1 (by simpa using hj₂))
          · refine Or.inr ⟨(hy_drop ψ₁ h12.1 0).1 (by simpa using hmid u.length hk hgt), ?_⟩
            rw [StrictLTLP.satOpt_sUntil]
            refine ⟨j - u.length, by omega, StrictLTLP.within_none _, ?_, fun t ht1 ht2 => ?_⟩
            · exact (hy_drop ψ₂ h12.2 (j - u.length)).1
                (by rwa [show u.length + (j - u.length) = j by omega])
            · exact (hy_drop ψ₁ h12.1 t).1 (hmid (u.length + t) (by omega) (by omega))

/-- Extend a truth table defined on `subForm φ` to all `StrictLTLP` formulas. -/
def extendType (φ : StrictLTLP AP) (τ : { ψ // ψ ∈ subForm φ } → Bool) :
    StrictLTLP AP → Bool :=
  fun ψ => if h : ψ ∈ subForm φ then τ ⟨ψ, h⟩ else false

theorem extendType_apply (φ : StrictLTLP AP) (τ : { ψ // ψ ∈ subForm φ } → Bool)
    {ψ : StrictLTLP AP} (h : ψ ∈ subForm φ) :
    extendType φ τ ψ = τ ⟨ψ, h⟩ := by
  simp [extendType, h]

end SuffixType

/-! ### Part 4: Proposition 1b (`⟦LTL⟧ = ωSF`, Infinite Words) -/

theorem isOmegaStarFree_top {α : Type u} : IsOmegaStarFree (⊤ : ωLanguage α) := by
  rw [← compl_bot]
  exact IsOmegaStarFree.bot.compl

private theorem isOmegaStarFree_and {α : Type u} {L₁ L₂ : ωLanguage α}
    (h₁ : IsOmegaStarFree L₁) (h₂ : IsOmegaStarFree L₂) : IsOmegaStarFree (L₁ ⊓ L₂) := by
  have heq : (L₁ᶜ ⊔ L₂ᶜ)ᶜ = L₁ ⊓ L₂ := by simp
  rw [← heq]
  exact (h₁.compl.sup h₂.compl).compl

private theorem isOmegaStarFree_iSup {α : Type u} {ι : Type*} [Finite ι]
    {L : ι → ωLanguage α} (h : ∀ i, IsOmegaStarFree (L i)) : IsOmegaStarFree (⨆ i, L i) := by
  classical
  cases nonempty_fintype ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.univ.induction_on IsOmegaStarFree.bot fun i _ _ ih => ?_
  rw [Finset.sup_insert]
  exact (h i).sup ih

private theorem isOmegaStarFree_iInf {α : Type u} {ι : Type*} [Finite ι]
    {L : ι → ωLanguage α} (h : ∀ i, IsOmegaStarFree (L i)) : IsOmegaStarFree (⨅ i, L i) := by
  rw [← compl_compl (⨅ i, L i), compl_iInf]
  exact (isOmegaStarFree_iSup fun i => (h i).compl).compl

private theorem isOmegaStarFree_strict [Finite AP] :
    ∀ n (φ : StrictLTLP AP), φ.IsPureFuture → φ.size ≤ n →
      IsOmegaStarFree (ωLanguage.ofSet { σ : ωSequence (Set AP) |
        StrictLTLP.satOpt none σ 0 φ }) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro φ hφ hsize
    cases φ with
    | bot =>
      have heq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
          StrictLTLP.satOpt none σ 0 .bot } = ⊥ := by
        apply ωLanguage.mem_ext; intro σ
        change StrictLTLP.satOpt none σ 0 .bot ↔ σ ∈ (⊥ : ωLanguage (Set AP))
        simp [StrictLTLP.satOpt_bot]
      rw [heq]; exact IsOmegaStarFree.bot
    | top =>
      have heq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
          StrictLTLP.satOpt none σ 0 .top } = ⊤ := by
        apply ωLanguage.mem_ext; intro σ
        change StrictLTLP.satOpt none σ 0 .top ↔ σ ∈ (⊤ : ωLanguage (Set AP))
        simp [StrictLTLP.satOpt_top]
      rw [heq]; exact isOmegaStarFree_top
    | atom p =>
      let K : _root_.Language (Set AP) :=
        ⨆ a : { a : Set AP // p ∈ a }, ({[a.1]} : _root_.Language (Set AP))
      have hK : IsStarFree K := IsStarFree.iSup fun a => IsStarFree.char a.1
      have heq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
          StrictLTLP.satOpt none σ 0 (.atom p) } = K * (⊤ : ωLanguage (Set AP)) := by
        apply ωLanguage.mem_ext
        intro σ
        change StrictLTLP.satOpt none σ 0 (.atom p) ↔ σ ∈ K * (⊤ : ωLanguage (Set AP))
        rw [StrictLTLP.satOpt_atom, ωLanguage.mem_hmul]
        constructor
        · intro hp
          refine ⟨[σ 0], ?_, σ.tail, ωLanguage.mem_top _, ωSequence.append_ωSequence_head_tail σ⟩
          rw [Language.mem_iSup]
          exact ⟨⟨σ 0, hp⟩, rfl⟩
        · rintro ⟨w, hw, ys, _, rfl⟩
          rw [Language.mem_iSup] at hw
          obtain ⟨⟨a, ha⟩, hw⟩ := hw
          obtain rfl : w = [a] := hw
          simpa using ha
      rw [heq]
      exact IsOmegaStarFree.hmul hK isOmegaStarFree_top
    | not ψ =>
      have hψ := ih ψ.size (by simp only [StrictLTLP.size_not] at hsize; omega) ψ
        (StrictLTLP.isPureFuture_not_iff.1 hφ) le_rfl
      have heq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
          StrictLTLP.satOpt none σ 0 (.not ψ) } =
        (ωLanguage.ofSet { σ : ωSequence (Set AP) | StrictLTLP.satOpt none σ 0 ψ })ᶜ := by
        apply ωLanguage.mem_ext; intro σ
        rw [ωLanguage.mem_compl]
        exact StrictLTLP.satOpt_not none σ 0 ψ
      rw [heq]; exact hψ.compl
    | or ψ₁ ψ₂ =>
      have h12 := StrictLTLP.isPureFuture_or_iff.1 hφ
      have h1 := ih ψ₁.size (by simp only [StrictLTLP.size_or] at hsize; omega) ψ₁ h12.1 le_rfl
      have h2 := ih ψ₂.size (by simp only [StrictLTLP.size_or] at hsize; omega) ψ₂ h12.2 le_rfl
      have heq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
          StrictLTLP.satOpt none σ 0 (.or ψ₁ ψ₂) } =
        ωLanguage.ofSet { σ : ωSequence (Set AP) | StrictLTLP.satOpt none σ 0 ψ₁ } ⊔
        ωLanguage.ofSet { σ : ωSequence (Set AP) | StrictLTLP.satOpt none σ 0 ψ₂ } := by
        apply ωLanguage.mem_ext; intro σ
        rw [ωLanguage.mem_sup]
        exact StrictLTLP.satOpt_or none σ 0 ψ₁ ψ₂
      rw [heq]; exact h1.sup h2
    | and ψ₁ ψ₂ =>
      have h12 := StrictLTLP.isPureFuture_and_iff.1 hφ
      have h1 := ih ψ₁.size (by simp only [StrictLTLP.size_and] at hsize; omega) ψ₁ h12.1 le_rfl
      have h2 := ih ψ₂.size (by simp only [StrictLTLP.size_and] at hsize; omega) ψ₂ h12.2 le_rfl
      have heq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
          StrictLTLP.satOpt none σ 0 (.and ψ₁ ψ₂) } =
        ωLanguage.ofSet { σ : ωSequence (Set AP) | StrictLTLP.satOpt none σ 0 ψ₁ } ⊓
        ωLanguage.ofSet { σ : ωSequence (Set AP) | StrictLTLP.satOpt none σ 0 ψ₂ } := by
        apply ωLanguage.mem_ext; intro σ
        rw [ωLanguage.mem_inf]
        exact StrictLTLP.satOpt_and none σ 0 ψ₁ ψ₂
      rw [heq]; exact isOmegaStarFree_and h1 h2
    | sSince _ _ =>
      exact False.elim (StrictLTLP.not_isPureFuture_sSince _ _ hφ)
    | sUntil ψ₁ ψ₂ =>
      have h12 := StrictLTLP.isPureFuture_sUntil_iff.1 hφ
      let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
      let Table := { χ // χ ∈ subForm ψ₁ } → Bool
      let K : Table → _root_.Language (Set AP) := fun τ =>
        { u | 0 < u.length ∧ ∀ k, 0 < k → k < u.length →
          StrictLTLP.satOpt (some u.length) (u ++ω ys₀) k (suffixTrans (extendType ψ₁ τ) ψ₁) }
      let Y : Table → ωLanguage (Set AP) := fun τ =>
        ωLanguage.ofSet { ys | StrictLTLP.satOpt none ys 0 ψ₂ ∧
          ∀ x : { χ // χ ∈ subForm ψ₁ }, τ x = true ↔ StrictLTLP.satOpt none ys 0 x.1 }
      have hK_sf : ∀ τ : Table, IsStarFree (K τ) := by
        intro τ
        let sent : Sentence (Set AP) :=
          .and (.ex .top) (.all (.imp (.not (.first (Fin.last 0)))
            (strictToFO (suffixTrans (extendType ψ₁ τ) ψ₁) (Fin.last 0))))
        have hfo : FODefinable (K τ) := by
          refine ⟨sent, by simp [sent, isFO_strictToFO], ?_⟩
          ext u
          change sent.Realize (fun i : Fin u.length => u[i]) Fin.elim0 Fin.elim0 ↔ u ∈ K τ
          simp only [sent, Formula.realize_and, Formula.realize_ex, Formula.realize_top,
            Formula.realize_all, Formula.realize_imp, Formula.realize_not, Formula.realize_first,
            Fin.snoc_last, realize_strictToFO u ys₀]
          constructor
          · rintro ⟨⟨i₀, _⟩, hall⟩
            refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le i₀.val) i₀.isLt, fun k hk1 hk2 => ?_⟩
            exact hall ⟨k, hk2⟩ (by exact Nat.ne_of_gt hk1)
          · rintro ⟨hu, hall⟩
            refine ⟨⟨⟨0, hu⟩, trivial⟩, fun i hi => hall i.val (Nat.pos_of_ne_zero hi) i.isLt⟩
        exact hfo.isStarFree
      have hY_sf : ∀ τ : Table, IsOmegaStarFree (Y τ) := by
        intro τ
        have h2 : IsOmegaStarFree (ωLanguage.ofSet { ys | StrictLTLP.satOpt none ys 0 ψ₂ }) :=
          ih ψ₂.size (by simp only [StrictLTLP.size_sUntil] at hsize; omega) ψ₂ h12.2 le_rfl
        have hx : ∀ x : { χ // χ ∈ subForm ψ₁ },
            IsOmegaStarFree (ωLanguage.ofSet { ys |
              τ x = true ↔ StrictLTLP.satOpt none ys 0 x.1 }) := by
          intro x
          have hx_sf : IsOmegaStarFree
              (ωLanguage.ofSet { ys | StrictLTLP.satOpt none ys 0 x.1 }) :=
            ih x.1.size
              (by
                have hle := size_le_of_mem_subForm x.2
                simp only [StrictLTLP.size_sUntil] at hsize; omega)
              x.1 (isPureFuture_of_mem_subForm x.2 h12.1) le_rfl
          cases hτx : τ x with
          | true =>
            have heq : ωLanguage.ofSet { ys | true = true ↔ StrictLTLP.satOpt none ys 0 x.1 } =
                ωLanguage.ofSet { ys | StrictLTLP.satOpt none ys 0 x.1 } := by
              apply ωLanguage.mem_ext; intro ys; simp [ωLanguage.mem_def]
            rw [heq]; exact hx_sf
          | false =>
            have heq : ωLanguage.ofSet { ys | false = true ↔ StrictLTLP.satOpt none ys 0 x.1 } =
                (ωLanguage.ofSet { ys | StrictLTLP.satOpt none ys 0 x.1 })ᶜ := by
              apply ωLanguage.mem_ext; intro ys
              rw [ωLanguage.mem_compl]; simp [ωLanguage.mem_def]
            rw [heq]; exact hx_sf.compl
        have heq : Y τ = ωLanguage.ofSet { ys | StrictLTLP.satOpt none ys 0 ψ₂ } ⊓
            ⨅ x : { χ // χ ∈ subForm ψ₁ },
              ωLanguage.ofSet { ys | τ x = true ↔ StrictLTLP.satOpt none ys 0 x.1 } := by
          apply ωLanguage.mem_ext
          intro ys
          rw [ωLanguage.mem_inf, ωLanguage.mem_iInf]
          rfl
        rw [heq]
        exact isOmegaStarFree_and h2 (isOmegaStarFree_iInf hx)
      have hEq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
          StrictLTLP.satOpt none σ 0 (.sUntil ψ₁ ψ₂) } = ⨆ τ : Table, (K τ) * (Y τ) := by
        apply ωLanguage.mem_ext
        intro σ
        change StrictLTLP.satOpt none σ 0 (.sUntil ψ₁ ψ₂) ↔ σ ∈ ⨆ τ : Table, (K τ) * (Y τ)
        rw [StrictLTLP.satOpt_sUntil, ωLanguage.mem_iSup]
        simp only [StrictLTLP.within_none, true_and, ωLanguage.mem_hmul]
        constructor
        · rintro ⟨j, hjpos, hj₂, hmid⟩
          let u := σ.take j
          let ys := σ.drop j
          have huv : u ++ω ys = σ := ωSequence.append_take_drop j σ
          have hulen : u.length = j := ωSequence.length_take j σ
          let τ : Table := fun x => decide (StrictLTLP.satOpt none ys 0 x.1)
          refine ⟨τ, u, ?_, ys, ?_, huv⟩
          · refine ⟨by omega, fun k hk1 hk2 => ?_⟩
            have hcongr : StrictLTLP.satOpt (some u.length) (u ++ω ys₀) k
                (suffixTrans (extendType ψ₁ τ) ψ₁) ↔
                StrictLTLP.satOpt (some u.length) (u ++ω ys) k
                (suffixTrans (extendType ψ₁ τ) ψ₁) := by
              refine StrictLTLP.satOpt_some_congr (fun t ht => ?_) hk2
              rw [ωSequence.get_append_left t u ys₀ ht, ωSequence.get_append_left t u ys ht]
            rw [hcongr, satOpt_some_suffixTrans (extendType ψ₁ τ) u ys ψ₁ h12.1
              (fun χ hχ => by simp [extendType_apply, hχ, τ]) k hk2, huv]
            exact hmid k hk1 (by omega)
          · refine ⟨?_, fun x => by simp [τ]⟩
            rw [StrictLTLP.satOpt_none_drop_of_isPureFuture h12.2 j σ 0]
            simpa using hj₂
        · rintro ⟨τ, u, ⟨hupos, huK⟩, ys, ⟨hy₂, hyτ⟩, rfl⟩
          refine ⟨u.length, hupos, ?_, fun k hk1 hk2 => ?_⟩
          · have hdrop : (u ++ω ys).drop u.length = ys := ωSequence.drop_append_ωSequence u ys
            have h := StrictLTLP.satOpt_none_drop_of_isPureFuture h12.2 u.length (u ++ω ys) 0
            rw [hdrop, Nat.add_zero] at h
            exact h.1 hy₂
          · have hcongr : StrictLTLP.satOpt (some u.length) (u ++ω ys₀) k
                (suffixTrans (extendType ψ₁ τ) ψ₁) ↔
                StrictLTLP.satOpt (some u.length) (u ++ω ys) k
                (suffixTrans (extendType ψ₁ τ) ψ₁) := by
              refine StrictLTLP.satOpt_some_congr (fun t ht => ?_) hk2
              rw [ωSequence.get_append_left t u ys₀ ht, ωSequence.get_append_left t u ys ht]
            rw [← satOpt_some_suffixTrans (extendType ψ₁ τ) u ys ψ₁ h12.1
              (fun χ hχ => by rw [extendType_apply _ _ hχ]; exact hyτ ⟨χ, hχ⟩) k hk2, ← hcongr]
            exact huK k hk1 hk2
      rw [hEq]
      exact isOmegaStarFree_iSup fun τ => IsOmegaStarFree.hmul (hK_sf τ) (hY_sf τ)

/-- **Proposition 1 (`ω`-word part, `prop:ltlfpsf`, `main.tex:466-468`)**: over a finite
nonempty set of propositions `AP`, `LTL` captures exactly the star-free `ω`-languages
(`⟦LTL⟧ = ωSF`). -/
theorem prop_ltlfpsf_omega [Finite AP] [Nonempty AP] :
    semLTL AP = OmegaSF (Set AP) := by
  obtain ⟨p₀⟩ := ‹Nonempty AP›
  ext L
  rw [mem_semLTL_iff, mem_omegaSF_iff]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have h := isOmegaStarFree_strict (StrictLTLP.ofLTLP φ).size (StrictLTLP.ofLTLP φ)
      (StrictLTLP.isPureFuture_ofLTLP hφ) le_rfl
    have heq : ωLanguage.ofSet { σ : ωSequence (Set AP) |
        StrictLTLP.satOpt none σ 0 (StrictLTLP.ofLTLP φ) } = φ.lang := by
      apply ωLanguage.mem_ext
      intro σ
      rw [LTLP.mem_lang_iff, LTLP.models_iff]
      exact StrictLTLP.satOpt_none_ofLTLP σ 0 φ
    rwa [heq] at h
  · intro hL
    induction hL with
    | bot =>
      refine ⟨LTLP.botOf p₀, LTLP.isFuture_botOf p₀, ?_⟩
      apply ωLanguage.mem_ext; intro σ
      simp [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_botOf]
    | sup _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, h₁, rfl⟩ := ih₁
      obtain ⟨φ₂, h₂, rfl⟩ := ih₂
      refine ⟨.or φ₁ φ₂, LTLP.isFuture_or h₁ h₂, ?_⟩
      apply ωLanguage.mem_ext; intro σ
      simp [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_or]
    | compl _ ih =>
      obtain ⟨φ, h, rfl⟩ := ih
      refine ⟨.not φ, LTLP.isFuture_not h, ?_⟩
      apply ωLanguage.mem_ext; intro σ
      simp [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_not]
    | @hmul K _ hK _ ih =>
      obtain ⟨φ, hφ, rfl⟩ := ih
      let Kplus : _root_.Language (Set AP) := K ⊓ (1 : _root_.Language (Set AP))ᶜ
      have hKplus_mem : Kplus ∈ StarFreePlus (Set AP) := by
        rw [mem_starFreePlus_iff]
        refine ⟨hK.inf IsStarFree.one.compl, fun h => h.2 ((Language.mem_one _).2 rfl)⟩
      rw [← prop_ltlfpsf_fin, mem_semLTLFP_iff] at hKplus_mem
      obtain ⟨α, hα, hα_eq⟩ := hKplus_mem
      have hKplus_lang : Kplus * φ.lang = (LTLP.eventually (.and α (.next φ))).lang := by
        apply ωLanguage.mem_ext
        intro σ
        rw [ωLanguage.mem_hmul, LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_eventually]
        constructor
        · rintro ⟨w, hw, ys, hys, rfl⟩
          have hw_ne : w ≠ [] := fun h => by subst h; exact hw.2 ((Language.mem_one _).2 rfl)
          have hw_pos : 0 < w.length := List.length_pos_iff.2 hw_ne
          rw [hα_eq, LTLP.mem_finLang_iff] at hw
          refine ⟨w.length - 1, Nat.zero_le _, ?_⟩
          rw [LTLP.sat_and, LTLP.sat_next]
          refine ⟨?_, ?_⟩
          · exact (LTLP.finPastSat_iff_sat_append hα w ys (by omega)).1 hw.2
          · rw [show w.length - 1 + 1 = w.length by omega]
            rw [LTLP.mem_lang_iff, LTLP.models_iff] at hys
            have hdrop : (w ++ω ys).drop w.length = ys := ωSequence.drop_append_ωSequence w ys
            have h := LTLP.sat_drop_of_isFuture hφ (w ++ω ys) w.length 0
            rw [hdrop, Nat.add_zero] at h
            exact h.1 hys
        · rintro ⟨n, _, hsat⟩
          rw [LTLP.sat_and, LTLP.sat_next] at hsat
          refine ⟨σ.take (n + 1), ?_, σ.drop (n + 1), ?_, ωSequence.append_take_drop (n + 1) σ⟩
          · rw [hα_eq]
            exact (LTLP.take_succ_mem_finLang_iff hα σ n).2 hsat.1
          · rw [LTLP.mem_lang_iff, LTLP.models_iff]
            have h := LTLP.sat_drop_of_isFuture hφ σ (n + 1) 0
            rw [Nat.add_zero] at h
            exact h.2 hsat.2
      have hmul_in_ltlp : K * φ.lang ∈ semLTLP AP := by
        by_cases hnil : ([] : List (Set AP)) ∈ K
        · have heq : K * φ.lang = φ.lang ⊔ (Kplus * φ.lang) := by
            apply ωLanguage.mem_ext
            intro σ
            simp only [ωLanguage.mem_sup, ωLanguage.mem_hmul]
            constructor
            · rintro ⟨w, hw, ys, hys, rfl⟩
              cases w with
              | nil => exact Or.inl (by simpa using hys)
              | cons a l =>
                exact Or.inr ⟨a :: l,
                  ⟨hw, fun h => List.cons_ne_nil a l ((Language.mem_one _).1 h)⟩, ys, hys, rfl⟩
            · rintro (hσ | ⟨w, hw, ys, hys, rfl⟩)
              · exact ⟨[], hnil, σ, hσ, rfl⟩
              · exact ⟨w, hw.1, ys, hys, rfl⟩
          rw [heq, hKplus_lang, mem_semLTLP_iff]
          refine ⟨.or φ (.eventually (.and α (.next φ))), ?_⟩
          apply ωLanguage.mem_ext; intro σ
          simp [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_or]
        · have heq : K * φ.lang = Kplus * φ.lang := by
            apply ωLanguage.mem_ext
            intro σ
            simp only [ωLanguage.mem_hmul]
            constructor
            · rintro ⟨w, hw, ys, hys, rfl⟩
              exact ⟨w, ⟨hw, fun h1 => hnil (by rwa [(Language.mem_one _).1 h1] at hw)⟩,
                ys, hys, rfl⟩
            · rintro ⟨w, hw, ys, hys, rfl⟩
              exact ⟨w, hw.1, ys, hys, rfl⟩
          rw [heq, hKplus_lang, mem_semLTLP_iff]
          exact ⟨_, rfl⟩
      rw [semLTLP_eq_semLTL, mem_semLTL_iff] at hmul_in_ltlp
      exact hmul_in_ltlp

end Papers.arxiv_2109_08319
