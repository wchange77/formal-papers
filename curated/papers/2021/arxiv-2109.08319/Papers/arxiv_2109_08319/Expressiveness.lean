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

public import Papers.arxiv_2109_08319.StarFree

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-!
# Expressiveness of `LTL_{EBR+P}`, `SafetyLTL`, and `G α` (`arXiv:2109.08319`, Thms 1–2)

This module proves Theorem 1 (`th:normalformgalpha`), Theorem 2 (`th:ltlebrexpr`), the
Section 3.1 expressiveness equalities, and the concrete formula equivalences of
`arXiv:2109.08319`:

* **Theorem 1 (Chang–Manna–Pnueli normal form)**:
  `semLTL AP ∩ SafetyClass (Set AP) = semGAlpha AP` (`th_normalformgalpha`) and
  `semLTL AP ∩ CoSafetyClass (Set AP) = semFAlpha AP` (`th_normalformfalpha`).
* **Theorem 2 & Section 3.1**:
  `semLTLEBRP AP = semLTL AP ∩ SafetyClass (Set AP)` (`th_ltlebrexpr`),
  `semLTLEBRP AP = semSafetyLTL AP` (`semLTLEBRP_eq_semSafetyLTL`),
  `semLTLEBRP AP = semCanLTLEBRP AP` (`semLTLEBRP_eq_semCanLTLEBRP`),
  and over finite `AP`, `semSafetyLTL AP = SafetySF (Set AP)` and
  `semLTLEBRP AP = SafetySF (Set AP)`.
* Concrete formula equivalences (`main.tex:661-664, 768, 779`):
  `equiv_nested_release_past`, `equiv_phiG_past`, `equiv_phiG_release`.

## Main results

* `th_normalformgalpha`, `th_normalformfalpha`
* `th_ltlebrexpr`, `semLTLEBRP_eq_semSafetyLTL`, `semLTLEBRP_eq_semCanLTLEBRP`
* `semSafetyLTL_eq_safetySF`, `semLTLEBRP_eq_safetySF`
* `equiv_nested_release_past`, `equiv_phiG_past`, `equiv_phiG_release`
-/

public section

namespace Papers.arxiv_2109_08319

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Language

universe u

variable {AP : Type u}

/-! ### Part 1: Theorem 1 (`th:normalformgalpha`, Chang–Manna–Pnueli Normal Form) -/

/-- **Theorem 1 (safety part, `th:normalformgalpha`, `main.tex:472-477`, Chang–Manna–Pnueli 1992)**:
`⟦LTL⟧ ∩ Safety = ⟦G α⟧`. -/
theorem th_normalformgalpha [Nonempty AP] :
    semLTL AP ∩ SafetyClass (Set AP) = semGAlpha AP := by
  classical
  apply Set.Subset.antisymm _ semGAlpha_subset_inter_safety
  rintro L ⟨hL_ltl, hL_safe⟩
  rw [mem_semLTL_iff] at hL_ltl
  rw [mem_safetyClass_iff, isSafetyLang_iff] at hL_safe
  obtain ⟨φ₀, hφ₀, rfl⟩ := hL_ltl
  let φ : StrictLTLP AP := StrictLTLP.ofLTLP φ₀
  have hφ : φ.IsPureFuture := StrictLTLP.isPureFuture_ofLTLP hφ₀
  let Table := { χ // χ ∈ subForm φ } → Bool
  let _ : Fintype Table := Fintype.ofFinite Table
  let realTypes : Finset Table :=
    Finset.univ.filter fun τ =>
      ∃ ys : ωSequence (Set AP), ∀ x : { χ // χ ∈ subForm φ },
        τ x = true ↔ StrictLTLP.satOpt none ys 0 x.1
  let extGood : StrictLTLP AP :=
    realTypes.toList.foldr (fun τ acc => .or (suffixTrans (extendType φ τ) φ) acc) .bot
  have hfold_iff : ∀ (l : List Table) (b : Option ℕ) (σ : ωSequence (Set AP)) (i : ℕ),
      StrictLTLP.satOpt b σ i
        (l.foldr (fun τ acc => .or (suffixTrans (extendType φ τ) φ) acc) .bot) ↔
      ∃ τ ∈ l, StrictLTLP.satOpt b σ i (suffixTrans (extendType φ τ) φ) := by
    intro l b σ i
    induction l with
    | nil => simp [StrictLTLP.satOpt_bot]
    | cons τ l ih =>
      simp only [List.foldr_cons, StrictLTLP.satOpt_or, List.mem_cons, exists_eq_or_imp, ih]
  let atZero : StrictLTLP AP := .and extGood (.not (.sSince .top .top))
  let fromLast : StrictLTLP AP := .or atZero (.sSince .top atZero)
  obtain ⟨α, hα, hα_iff⟩ := exists_purePast_of_strict_fin fromLast
  have hα_ext : ∀ u : List (Set AP), 0 < u.length →
      (u ∈ α.finLang ↔ ∃ ys : ωSequence (Set AP), u ++ω ys ∈ φ₀.lang) := by
    intro u hu
    let ys₀ : ωSequence (Set AP) := ωSequence.const ∅
    rw [hα_iff u ys₀ hu]
    have hatZero : ∀ j < u.length,
        (StrictLTLP.satOpt (some u.length) (u ++ω ys₀) j atZero ↔
          j = 0 ∧ StrictLTLP.satOpt (some u.length) (u ++ω ys₀) 0 extGood) := by
      intro j _
      simp only [atZero, StrictLTLP.satOpt_and, StrictLTLP.satOpt_not, StrictLTLP.satOpt_sSince,
        StrictLTLP.satOpt_top, imp_true_iff, and_true, not_exists]
      have hj0 : (∀ x, ¬ x < j) ↔ j = 0 := by
        constructor
        · intro h; by_contra hne; exact h 0 (by omega)
        · rintro rfl x hx; omega
      rw [hj0]
      constructor
      · rintro ⟨hg, rfl⟩; exact ⟨rfl, hg⟩
      · rintro ⟨rfl, hg⟩; exact ⟨hg, rfl⟩
    have hfromLast : StrictLTLP.satOpt (some u.length) (u ++ω ys₀) (u.length - 1) fromLast ↔
        StrictLTLP.satOpt (some u.length) (u ++ω ys₀) 0 extGood := by
      simp only [fromLast, StrictLTLP.satOpt_or, StrictLTLP.satOpt_sSince,
        StrictLTLP.satOpt_top, imp_true_iff, and_true]
      constructor
      · rintro (h | ⟨j, hjlt, hj⟩)
        · exact ((hatZero (u.length - 1) (by omega)).1 h).2
        · exact ((hatZero j (by omega)).1 hj).2
      · intro hg
        rcases Nat.eq_zero_or_pos (u.length - 1) with h0 | hpos
        · exact Or.inl ((hatZero (u.length - 1) (by omega)).2 ⟨h0, hg⟩)
        · exact Or.inr ⟨0, hpos, (hatZero 0 hu).2 ⟨rfl, hg⟩⟩
    rw [hfromLast, hfold_iff]
    constructor
    · rintro ⟨τ, hτ, hsat⟩
      rw [Finset.mem_toList, Finset.mem_filter] at hτ
      obtain ⟨ys, hys⟩ := hτ.2
      refine ⟨ys, ?_⟩
      rw [LTLP.mem_lang_iff, LTLP.models_iff, ← StrictLTLP.satOpt_none_ofLTLP]
      have hcongr : StrictLTLP.satOpt (some u.length) (u ++ω ys₀) 0
          (suffixTrans (extendType φ τ) φ) ↔
          StrictLTLP.satOpt (some u.length) (u ++ω ys) 0
          (suffixTrans (extendType φ τ) φ) := by
        refine StrictLTLP.satOpt_some_congr (fun t ht => ?_) hu
        rw [ωSequence.get_append_left t u ys₀ ht, ωSequence.get_append_left t u ys ht]
      rw [hcongr, satOpt_some_suffixTrans (extendType φ τ) u ys φ hφ
        (fun χ hχ => by rw [extendType_apply _ _ hχ]; exact hys ⟨χ, hχ⟩) 0 hu] at hsat
      exact hsat
    · rintro ⟨ys, hmem⟩
      rw [LTLP.mem_lang_iff, LTLP.models_iff, ← StrictLTLP.satOpt_none_ofLTLP] at hmem
      let τ : Table := fun x => decide (StrictLTLP.satOpt none ys 0 x.1)
      have hτ_mem : τ ∈ realTypes.toList := by
        rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ τ, ys, fun x => by simp [τ]⟩
      refine ⟨τ, hτ_mem, ?_⟩
      have hcongr : StrictLTLP.satOpt (some u.length) (u ++ω ys₀) 0
          (suffixTrans (extendType φ τ) φ) ↔
          StrictLTLP.satOpt (some u.length) (u ++ω ys) 0
          (suffixTrans (extendType φ τ) φ) := by
        refine StrictLTLP.satOpt_some_congr (fun t ht => ?_) hu
        rw [ωSequence.get_append_left t u ys₀ ht, ωSequence.get_append_left t u ys ht]
      rw [hcongr, satOpt_some_suffixTrans (extendType φ τ) u ys φ hφ
        (fun χ hχ => by simp [extendType_apply, hχ, τ]) 0 hu]
      exact hmem
  rw [mem_semGAlpha_iff]
  refine ⟨α, hα, ?_⟩
  apply ωLanguage.mem_ext
  intro σ
  rw [LTLP.mem_lang_iff (α.globally), LTLP.models_iff, LTLP.sat_globally]
  constructor
  · intro hσ i _
    rw [← LTLP.take_succ_mem_finLang_iff hα σ i, hα_ext (σ.take (i + 1)) (by simp)]
    exact ⟨σ.drop (i + 1), by rwa [ωSequence.append_take_drop (i + 1) σ]⟩
  · intro hglob
    by_contra hnot
    obtain ⟨n, hn⟩ := (ωLanguage.isSafety_iff φ₀.lang).1 hL_safe.2 σ hnot
    cases n with
    | zero =>
      have h0 := (LTLP.take_succ_mem_finLang_iff hα σ 0).2 (hglob 0 (Nat.zero_le 0))
      obtain ⟨ys, hys⟩ := (hα_ext (σ.take 1) (by simp)).1 h0
      exact hn (σ.take 1 ++ω ys) (by simpa using hys)
    | succ m =>
      have hm := (LTLP.take_succ_mem_finLang_iff hα σ m).2 (hglob m (Nat.zero_le m))
      obtain ⟨ys, hys⟩ := (hα_ext (σ.take (m + 1)) (by simp)).1 hm
      exact hn ys hys

/-- **Theorem 1 (co-safety part, `th:normalformgalpha`, `main.tex:472-477`)**:
`⟦LTL⟧ ∩ CoSafety = ⟦F α⟧`. -/
theorem th_normalformfalpha [Nonempty AP] :
    semLTL AP ∩ CoSafetyClass (Set AP) = semFAlpha AP := by
  have hcompl_ltl : ∀ L : ωLanguage (Set AP), Lᶜ ∈ semLTL AP ↔ L ∈ semLTL AP := by
    intro L
    constructor
    · intro h
      rw [mem_semLTL_iff] at h ⊢
      obtain ⟨φ, hφ, heq⟩ := h
      refine ⟨.not φ, LTLP.isFuture_not hφ, ?_⟩
      apply ωLanguage.mem_ext
      intro σ
      have h1 : σ ∈ Lᶜ ↔ σ ∈ φ.lang := by rw [heq]
      simp only [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_not, ωLanguage.mem_compl] at h1 ⊢
      tauto
    · intro h
      rw [mem_semLTL_iff] at h ⊢
      obtain ⟨φ, hφ, rfl⟩ := h
      refine ⟨.not φ, LTLP.isFuture_not hφ, ?_⟩
      apply ωLanguage.mem_ext
      intro σ
      simp [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_not]
  ext L
  constructor
  · rintro ⟨hL_ltl, hL_co⟩
    rw [mem_coSafetyClass_iff, isCoSafetyLang_iff, ← mem_safetyClass_iff] at hL_co
    have hmem : Lᶜ ∈ semLTL AP ∩ SafetyClass (Set AP) := ⟨(hcompl_ltl L).2 hL_ltl, hL_co⟩
    rw [th_normalformgalpha, mem_semGAlpha_iff] at hmem
    obtain ⟨α, hα, heq⟩ := hmem
    rw [mem_semFAlpha_iff]
    refine ⟨.not α, LTLP.isPurePast_not hα, ?_⟩
    apply ωLanguage.mem_ext
    intro σ
    have h1 : σ ∈ Lᶜ ↔ σ ∈ (LTLP.globally α).lang := by rw [heq]
    simp only [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_globally, LTLP.sat_eventually,
      LTLP.sat_not, ωLanguage.mem_compl] at h1 ⊢
    constructor
    · intro hL
      by_contra hno
      push Not at hno
      exact h1.2 (fun j hj => hno j hj) hL
    · rintro ⟨j, hj, hnot⟩
      by_contra hnotL
      exact hnot (h1.1 hnotL j hj)
  · intro hF
    rw [mem_semFAlpha_iff] at hF
    obtain ⟨α, hα, rfl⟩ := hF
    have hcompl_eq : (LTLP.eventually α).langᶜ = (LTLP.globally (.not α)).lang := by
      apply ωLanguage.mem_ext
      intro σ
      simp [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_eventually, LTLP.sat_globally,
        LTLP.sat_not]
    have hg : (LTLP.globally (.not α)).lang ∈ semLTL AP ∩ SafetyClass (Set AP) := by
      rw [th_normalformgalpha, mem_semGAlpha_iff]
      exact ⟨.not α, LTLP.isPurePast_not hα, rfl⟩
    rw [← hcompl_eq] at hg
    have hsafe : IsSafetyLang (LTLP.eventually α).langᶜ := (mem_safetyClass_iff _).1 hg.2
    exact ⟨(hcompl_ltl _).1 hg.1, (mem_coSafetyClass_iff _).2 ((isCoSafetyLang_iff _).2 hsafe)⟩

/-! ### Part 2: Theorem 2 (`th:ltlebrexpr`) and Section 3.1 Equivalences -/

/-- Translate any pure-past `LTLP` formula into `PurePastLayer`. -/
private def ltlpToPurePastLayer (p₀ : AP) : (α : LTLP AP) → α.IsPurePast → PurePastLayer AP
  | .atom p, _ => .atom p
  | .not α, h => .not (ltlpToPurePastLayer p₀ α (LTLP.isPurePast_not_iff.1 h))
  | .or α₁ α₂, h =>
    .or (ltlpToPurePastLayer p₀ α₁ (LTLP.isPurePast_or_iff.1 h).1)
        (ltlpToPurePastLayer p₀ α₂ (LTLP.isPurePast_or_iff.1 h).2)
  | .and α₁ α₂, h =>
    .not (.or (.not (ltlpToPurePastLayer p₀ α₁ (LTLP.isPurePast_and_iff.1 h).1))
              (.not (ltlpToPurePastLayer p₀ α₂ (LTLP.isPurePast_and_iff.1 h).2)))
  | .yesterday α, h => .yesterday (ltlpToPurePastLayer p₀ α (LTLP.isPurePast_yesterday_iff.1 h))
  | .since α₁ α₂, h =>
    .since (ltlpToPurePastLayer p₀ α₁ (LTLP.isPurePast_since_iff.1 h).1)
           (ltlpToPurePastLayer p₀ α₂ (LTLP.isPurePast_since_iff.1 h).2)
  | .triggered α₁ α₂, h =>
    .not (.since (.not (ltlpToPurePastLayer p₀ α₁ (LTLP.isPurePast_triggered_iff.1 h).1))
                 (.not (ltlpToPurePastLayer p₀ α₂ (LTLP.isPurePast_triggered_iff.1 h).2)))
  | .once α, h =>
    .since (.or (.atom p₀) (.not (.atom p₀)))
           (ltlpToPurePastLayer p₀ α (LTLP.isPurePast_once_iff.1 h))
  | .historically α, h =>
    .not (.since (.or (.atom p₀) (.not (.atom p₀)))
                 (.not (ltlpToPurePastLayer p₀ α (LTLP.isPurePast_historically_iff.1 h))))
  | .weakYesterday α, h =>
    .not (.yesterday (.not (ltlpToPurePastLayer p₀ α (LTLP.isPurePast_weakYesterday_iff.1 h))))
  | .next _, h => False.elim (LTLP.not_isPurePast_next _ h)
  | .untilOp _ _, h => False.elim (LTLP.not_isPurePast_untilOp _ _ h)
  | .release _ _, h => False.elim (LTLP.not_isPurePast_release _ _ h)
  | .eventually _, h => False.elim (LTLP.not_isPurePast_eventually _ h)
  | .globally _, h => False.elim (LTLP.not_isPurePast_globally _ h)

private theorem sat_ltlpToPurePastLayer (p₀ : AP) (σ : ωSequence (Set AP)) :
    ∀ (α : LTLP AP) (hα : α.IsPurePast) (i : ℕ),
      LTLP.sat σ i (ltlpToPurePastLayer p₀ α hα).toLTLP ↔ LTLP.sat σ i α := by
  intro α
  induction α with
  | atom p => intro _ i; simp [ltlpToPurePastLayer, PurePastLayer.toLTLP_atom]
  | not α ih =>
    intro h i
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_not, LTLP.sat_not]
    exact not_congr (ih _ i)
  | or α₁ α₂ ih₁ ih₂ =>
    intro h i
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_or, LTLP.sat_or]
    exact or_congr (ih₁ _ i) (ih₂ _ i)
  | and α₁ α₂ ih₁ ih₂ =>
    intro h i
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_not, PurePastLayer.toLTLP_or,
      LTLP.sat_not, LTLP.sat_or, LTLP.sat_and, ih₁ _ i, ih₂ _ i]
    tauto
  | yesterday α ih =>
    intro h i
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_yesterday, LTLP.sat_yesterday]
    exact and_congr_right fun _ => ih _ (i - 1)
  | since α₁ α₂ ih₁ ih₂ =>
    intro h i
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_since, LTLP.sat_since]
    exact exists_congr fun j => and_congr_right fun _ =>
      and_congr (ih₂ _ j)
        (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ => ih₁ _ k)
  | triggered α₁ α₂ ih₁ ih₂ =>
    intro h i
    rw [LTLP.sat_triggered_iff_not_since]
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_not, PurePastLayer.toLTLP_since,
      LTLP.sat_not, LTLP.sat_since]
    apply not_congr
    exact exists_congr fun j => and_congr_right fun _ =>
      and_congr (not_congr (ih₂ _ j))
        (forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun _ =>
          not_congr (ih₁ _ k))
  | once α ih =>
    intro h i
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_since, PurePastLayer.toLTLP_or,
      PurePastLayer.toLTLP_not, PurePastLayer.toLTLP_atom, LTLP.sat_since, LTLP.sat_or,
      LTLP.sat_not, LTLP.sat_atom, LTLP.sat_once, em, imp_true_iff, and_true]
    exact exists_congr fun j => and_congr_right fun _ => ih _ j
  | historically α ih =>
    intro h i
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_not, PurePastLayer.toLTLP_since,
      PurePastLayer.toLTLP_or, PurePastLayer.toLTLP_atom, LTLP.sat_not, LTLP.sat_since,
      LTLP.sat_or, LTLP.sat_atom, LTLP.sat_historically, em, imp_true_iff, and_true]
    push Not
    exact forall_congr' fun j => imp_congr_right fun _ => ih _ j
  | weakYesterday α ih =>
    intro h i
    simp only [ltlpToPurePastLayer, PurePastLayer.toLTLP_not, PurePastLayer.toLTLP_yesterday,
      LTLP.sat_not, LTLP.sat_yesterday, LTLP.sat_weakYesterday]
    push Not
    rw [ih _ (i - 1)]
    cases i with
    | zero => simp
    | succ k => simp
  | next _ => intro h; exact False.elim (LTLP.not_isPurePast_next _ h)
  | untilOp _ _ => intro h; exact False.elim (LTLP.not_isPurePast_untilOp _ _ h)
  | release _ _ => intro h; exact False.elim (LTLP.not_isPurePast_release _ _ h)
  | eventually _ => intro h; exact False.elim (LTLP.not_isPurePast_eventually _ h)
  | globally _ => intro h; exact False.elim (LTLP.not_isPurePast_globally _ h)

/-- Iterated `next` inside `FutureLayer`. -/
private def futureLayerNextIter : ℕ → FutureLayer AP → FutureLayer AP
  | 0, φ => φ
  | n + 1, φ => .next (futureLayerNextIter n φ)

private theorem toLTLP_futureLayerNextIter (n : ℕ) (φ : FutureLayer AP) :
    (futureLayerNextIter n φ).toLTLP = LTLP.nextIter n φ.toLTLP := by
  induction n with
  | zero => rw [futureLayerNextIter, LTLP.nextIter_zero]
  | succ n ih =>
    rw [futureLayerNextIter, FutureLayer.toLTLP_next, LTLP.nextIter_succ, ih]

/-- Syntactic embedding `CanLTLEBRP → LTLEBRP`. -/
def CanLTLEBRP.toLTLEBRP : CanLTLEBRP AP → LTLEBRP AP
  | .past k α => .future (futureLayerNextIter k (.bounded (.past α)))
  | .globally k α => .future (futureLayerNextIter k (.globally (.bounded (.past α))))
  | .release k α β => .future (futureLayerNextIter k (.release (.past α) (.bounded (.past β))))
  | .and φ₁ φ₂ => .and φ₁.toLTLEBRP φ₂.toLTLEBRP
  | .or φ₁ φ₂ => .or φ₁.toLTLEBRP φ₂.toLTLEBRP

theorem CanLTLEBRP.toLTLP_toLTLEBRP (φ : CanLTLEBRP AP) :
    φ.toLTLEBRP.toLTLP = φ.toLTLP := by
  induction φ with
  | past k α =>
    simp [toLTLEBRP, LTLEBRP.toLTLP_future, toLTLP_futureLayerNextIter,
      FutureLayer.toLTLP_bounded, BoundedFutureLayer.toLTLP_past, CanLTLEBRP.toLTLP_past]
  | globally k α =>
    simp [toLTLEBRP, LTLEBRP.toLTLP_future, toLTLP_futureLayerNextIter,
      FutureLayer.toLTLP_globally, FutureLayer.toLTLP_bounded, BoundedFutureLayer.toLTLP_past,
      CanLTLEBRP.toLTLP_globally]
  | release k α β =>
    simp [toLTLEBRP, LTLEBRP.toLTLP_future, toLTLP_futureLayerNextIter,
      FutureLayer.toLTLP_release, FutureLayer.toLTLP_bounded, BoundedFutureLayer.toLTLP_past,
      CanLTLEBRP.toLTLP_release]
  | and _ _ ih₁ ih₂ =>
    simp [toLTLEBRP, LTLEBRP.toLTLP_and, CanLTLEBRP.toLTLP_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    simp [toLTLEBRP, LTLEBRP.toLTLP_or, CanLTLEBRP.toLTLP_or, ih₁, ih₂]

/-- `⟦G α⟧ ⊆ ⟦CanLTLEBRP⟧`. -/
theorem semGAlpha_subset_semCanLTLEBRP [Nonempty AP] :
    semGAlpha AP ⊆ semCanLTLEBRP AP := by
  obtain ⟨p₀⟩ := ‹Nonempty AP›
  intro L hL
  rw [mem_semGAlpha_iff] at hL
  rw [mem_semCanLTLEBRP_iff]
  obtain ⟨α, hα, rfl⟩ := hL
  refine ⟨.globally 0 (ltlpToPurePastLayer p₀ α hα), ?_⟩
  apply ωLanguage.mem_ext
  intro σ
  simp only [CanLTLEBRP.mem_lang_iff, LTLP.mem_lang_iff, LTLP.models_iff,
    CanLTLEBRP.toLTLP_globally, LTLP.nextIter_zero, LTLP.sat_globally]
  exact forall_congr' fun j => imp_congr_right fun _ =>
    (sat_ltlpToPurePastLayer p₀ σ α hα j).symm

/-- `⟦CanLTLEBRP⟧ ⊆ ⟦LTL_{EBR+P}⟧`. -/
theorem semCanLTLEBRP_subset_semLTLEBRP :
    semCanLTLEBRP AP ⊆ semLTLEBRP AP := by
  intro L hL
  rw [mem_semCanLTLEBRP_iff] at hL
  rw [mem_semLTLEBRP_iff]
  obtain ⟨φ, rfl⟩ := hL
  refine ⟨φ.toLTLEBRP, ?_⟩
  apply ωLanguage.mem_ext
  intro σ
  rw [LTLEBRP.mem_lang_iff, CanLTLEBRP.mem_lang_iff, CanLTLEBRP.toLTLP_toLTLEBRP]

/-- **Theorem 2 (`th:ltlebrexpr`, `main.tex:666-669`)**: `LTLEBRP` captures exactly the
`LTL`-definable safety properties (`⟦LTL_{EBR+P}⟧ = ⟦LTL⟧ ∩ Safety`). -/
theorem th_ltlebrexpr [Nonempty AP] :
    semLTLEBRP AP = semLTL AP ∩ SafetyClass (Set AP) :=
  Set.Subset.antisymm semLTLEBRP_subset_inter_safety
    (th_normalformgalpha.le.trans (semGAlpha_subset_semCanLTLEBRP.trans
      semCanLTLEBRP_subset_semLTLEBRP))

/-- **Section 3.1 (`main.tex:670-680`)**: `LTLEBRP` and `SafetyLTL` have the exact same
expressive power (`⟦LTL_{EBR+P}⟧ = ⟦Safety-LTL⟧`). -/
theorem semLTLEBRP_eq_semSafetyLTL [Nonempty AP] :
    semLTLEBRP AP = semSafetyLTL AP := by
  have hSafety : semSafetyLTL AP = semLTL AP ∩ SafetyClass (Set AP) :=
    Set.Subset.antisymm semSafetyLTL_subset_inter_safety
      (th_normalformgalpha.le.trans semGAlpha_subset_semSafetyLTL)
  rw [th_ltlebrexpr, hSafety]

/-- **Canonical form equivalence (`main.tex:554-567, 704-706`)**: `CanLTLEBRP` has the exact same
expressive power as `LTLEBRP` (`⟦LTL_{EBR+P}⟧ = ⟦CanLTLEBRP⟧`). -/
theorem semLTLEBRP_eq_semCanLTLEBRP [Nonempty AP] :
    semLTLEBRP AP = semCanLTLEBRP AP :=
  Set.Subset.antisymm
    (th_ltlebrexpr.le.trans (th_normalformgalpha.le.trans semGAlpha_subset_semCanLTLEBRP))
    semCanLTLEBRP_subset_semLTLEBRP

/-- **Star-free safety characterization (`main.tex:670-680`)**: over a finite nonempty set of
propositions `AP`, `⟦Safety-LTL⟧ = SafetySF`. -/
theorem semSafetyLTL_eq_safetySF [Finite AP] [Nonempty AP] :
    semSafetyLTL AP = SafetySF (Set AP) := by
  rw [← semLTLEBRP_eq_semSafetyLTL, th_ltlebrexpr, th_normalformgalpha]
  ext L
  rw [mem_semGAlpha_iff, mem_safetySF_iff, mem_coSafetySF_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hsf : (LTLP.not α).finLang ∈ StarFreePlus (Set AP) := by
      rw [← prop_ltlfpsf_fin, mem_semLTLFP_iff]
      exact ⟨.not α, LTLP.isPurePast_not hα, rfl⟩
    rw [mem_starFreePlus_iff] at hsf
    refine ⟨(LTLP.not α).finLang, hsf.1, ?_⟩
    apply ωLanguage.mem_ext
    intro σ
    rw [ωLanguage.mem_compl, LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_globally,
      ωLanguage.mem_hmul]
    push Not
    constructor
    · rintro ⟨j, _, hj⟩
      refine ⟨σ.take (j + 1), ?_, σ.drop (j + 1), ωLanguage.mem_top _,
        ωSequence.append_take_drop (j + 1) σ⟩
      rw [LTLP.take_succ_mem_finLang_iff (LTLP.isPurePast_not hα) σ j, LTLP.sat_not]
      exact hj
    · rintro ⟨w, hw, ys, _, rfl⟩
      rw [LTLP.mem_finLang_iff] at hw
      refine ⟨w.length - 1, Nat.zero_le _, ?_⟩
      have hsat := (LTLP.finPastSat_iff_sat_append (LTLP.isPurePast_not hα) w ys (by omega)).1 hw.2
      rwa [LTLP.sat_not] at hsat
  · rintro ⟨K, hKsf, hcompl⟩
    have hKreg : K.IsRegular := hKsf.isRegular
    have hLsafe : L ∈ SafetyClass (Set AP) :=
      (mem_safetyClass_iff_compl_eq_mul_top L).2 ⟨K, hKreg, hcompl⟩
    have hLcompl_omega : IsOmegaStarFree Lᶜ := by
      rw [hcompl]
      exact IsOmegaStarFree.hmul hKsf isOmegaStarFree_top
    have hL_omega : L ∈ OmegaSF (Set AP) := by
      rw [← compl_compl L, mem_omegaSF_iff]
      exact hLcompl_omega.compl
    rw [← prop_ltlfpsf_omega] at hL_omega
    have hmem : L ∈ semLTL AP ∩ SafetyClass (Set AP) := ⟨hL_omega, hLsafe⟩
    rw [th_normalformgalpha, mem_semGAlpha_iff] at hmem
    exact hmem

/-- Over a finite nonempty set of propositions `AP`, `⟦LTL_{EBR+P}⟧ = SafetySF`. -/
theorem semLTLEBRP_eq_safetySF [Finite AP] [Nonempty AP] :
    semLTLEBRP AP = SafetySF (Set AP) := by
  rw [semLTLEBRP_eq_semSafetyLTL, semSafetyLTL_eq_safetySF]

/-! ### Part 3: Concrete Formula Equivalences (`main.tex:661-664, 768, 779`) -/

/-- Concrete nested-release to `G α` equivalence from `main.tex:661-664`:
`p₁ R (p₂ R p₃) ≡ G(H p₃ ∨ O(p₂ ∧ O p₁ ∧ H p₃))`. -/
theorem equiv_nested_release_past (p₁ p₂ p₃ : AP) :
    LTLP.Equiv
      (.release (.atom p₁) (.release (.atom p₂) (.atom p₃)))
      (.globally (.or (.historically (.atom p₃))
        (.once (.and (.atom p₂) (.and (.once (.atom p₁)) (.historically (.atom p₃))))))) := by
  classical
  rw [← LTLP.lang_eq_iff]
  apply ωLanguage.mem_ext
  intro σ
  simp only [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_release_iff_forall, LTLP.sat_globally,
    LTLP.sat_or, LTLP.sat_historically, LTLP.sat_once, LTLP.sat_and, LTLP.sat_atom]
  constructor
  · intro h t _
    by_cases hH : ∀ k ≤ t, p₃ ∈ σ k
    · exact Or.inl hH
    · right
      push Not at hH
      have hex : ∃ n, p₃ ∉ σ n := by obtain ⟨k, _, hk⟩ := hH; exact ⟨k, hk⟩
      let t₀ := Nat.find hex
      have ht₀_not : p₃ ∉ σ t₀ := Nat.find_spec hex
      have ht₀_le : t₀ ≤ t := by
        obtain ⟨k, hkt, hk⟩ := hH
        exact le_trans (Nat.find_min' hex hk) hkt
      have ht₀_min : ∀ k < t₀, p₃ ∈ σ k := fun k hk => by
        by_contra hnot
        exact absurd (Nat.find_min' hex hnot) (not_le.2 hk)
      have hex_p1 : ∃ r < t₀, p₁ ∈ σ r := by
        rcases h t₀ (Nat.zero_le t₀) with hrel | ⟨r, _, hrt₀, hr⟩
        · rcases hrel t₀ le_rfl with hp₃ | ⟨k, hk1, hk2, _⟩
          · exact absurd hp₃ ht₀_not
          · omega
        · exact ⟨r, hrt₀, hr⟩
      let r₀ := Nat.find hex_p1
      have hr₀ : r₀ < t₀ ∧ p₁ ∈ σ r₀ := Nat.find_spec hex_p1
      have hr₀_min : ∀ k < r₀, p₁ ∉ σ k := fun k hk h1 =>
        absurd (Nat.find_min' hex_p1 ⟨lt_trans hk hr₀.1, h1⟩) (not_le.2 hk)
      rcases h r₀ (Nat.zero_le r₀) with hrel | ⟨k, _, hkr₀, hk⟩
      · rcases hrel t₀ (le_of_lt hr₀.1) with hp₃ | ⟨s, hr₀s, hst₀, hs⟩
        · exact absurd hp₃ ht₀_not
        · exact ⟨s, le_trans (le_of_lt hst₀) ht₀_le, hs, ⟨r₀, hr₀s, hr₀.2⟩,
            fun k hks => ht₀_min k (lt_of_le_of_lt hks hst₀)⟩
      · exact absurd hk (hr₀_min k hkr₀)
  · intro h j _
    by_cases hH : ∀ j' ≥ j, p₃ ∈ σ j'
    · exact Or.inl fun j' hj' => Or.inl (hH j' hj')
    · push Not at hH
      obtain ⟨j', hjj', hj'not⟩ := hH
      rcases h j' (Nat.zero_le j') with hHp₃ | ⟨s, hsj', hs₂, ⟨r, hrs, hr₁⟩, hHs⟩
      · exact absurd (hHp₃ j' le_rfl) hj'not
      · by_cases hrj : r < j
        · exact Or.inr ⟨r, Nat.zero_le r, hrj, hr₁⟩
        · left
          intro m hjm
          by_cases hms : m ≤ s
          · exact Or.inl (hHs m hms)
          · exact Or.inr ⟨s, by omega, by omega, hs₂⟩

/-- Equivalence (Equation `eq:phiGequiv`, `main.tex:768`):
`G(p₁ ∨ G p₂) ≡ G(¬p₂ → H p₁)`. -/
theorem equiv_phiG_past (p₁ p₂ : AP) :
    LTLP.Equiv
      (.globally (.or (.atom p₁) (.globally (.atom p₂))))
      (.globally (.or (.atom p₂) (.historically (.atom p₁)))) := by
  rw [← LTLP.lang_eq_iff]
  apply ωLanguage.mem_ext
  intro σ
  simp only [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_globally, LTLP.sat_or,
    LTLP.sat_historically, LTLP.sat_atom]
  constructor
  · intro h j _
    by_cases hp₂ : p₂ ∈ σ j
    · exact Or.inl hp₂
    · exact Or.inr fun i hij => (h i (Nat.zero_le i)).resolve_right fun hg => hp₂ (hg j hij)
  · intro h i _
    by_cases hp₁ : p₁ ∈ σ i
    · exact Or.inl hp₁
    · exact Or.inr fun j hij => (h j (Nat.zero_le j)).resolve_right fun hh => hp₁ (hh i hij)

/-- Equivalence from `main.tex:779`:
`G(p₁ ∨ G p₂) ≡ G p₂ ∨ ((X G p₂) R p₁)`. -/
theorem equiv_phiG_release (p₁ p₂ : AP) :
    LTLP.Equiv
      (.globally (.or (.atom p₁) (.globally (.atom p₂))))
      (.or (.globally (.atom p₂)) (.release (.next (.globally (.atom p₂))) (.atom p₁))) := by
  rw [← LTLP.lang_eq_iff]
  apply ωLanguage.mem_ext
  intro σ
  simp only [LTLP.mem_lang_iff, LTLP.models_iff, LTLP.sat_globally, LTLP.sat_or,
    LTLP.sat_release_iff_forall, LTLP.sat_next, LTLP.sat_atom]
  constructor
  · intro h
    by_cases hg : ∀ j ≥ 0, p₂ ∈ σ j
    · exact Or.inl hg
    · right
      push Not at hg
      obtain ⟨t, _, ht⟩ := hg
      intro i _
      rcases h i (Nat.zero_le i) with hp₁ | hgi
      · exact Or.inl hp₁
      · have hti : t < i := by
          by_contra hle
          exact ht (hgi t (Nat.le_of_not_lt hle))
        exact Or.inr ⟨i - 1, Nat.zero_le _, by omega, fun j hj => hgi j (by omega)⟩
  · rintro (hg | hrel) i _
    · exact Or.inr fun j _ => hg j (Nat.zero_le j)
    · rcases hrel i (Nat.zero_le i) with hp₁ | ⟨k, _, hki, hk⟩
      · exact Or.inl hp₁
      · exact Or.inr fun j hij => hk j (by omega)

end Papers.arxiv_2109_08319
