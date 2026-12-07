module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image

/-!
# Contextual Pattern Matching, Maximal Substrings, and the Symmetric CDAWG

This module formalizes Definition 1 (the Contextual Pattern Matching problem), maximal substrings,
the Compact Directed Acyclic Word Graph (`CDAWG`), the Symmetric CDAWG (`SCDAWG`), and Example 1
from Sections 1–3 of `arXiv:2606.31030` ("Optimal-Time Contextual Pattern Matching in Compressed
Space" by Gonzalo Navarro and Francisco Olivares).

## Main definitions

* `Papers.arxiv_2606_31030.Strings.HasSentinel`: sentinel-terminated text precondition.
* `Papers.arxiv_2606_31030.Strings.paddedText`, `OccursAt`, `contextWindow`,
  `contextualContexts`, `occ`, `SolvesContextualPM`: Definition 1 (`main.tex:127-133`).
* `Papers.arxiv_2606_31030.Strings.IsRightMaximal`, `IsLeftMaximal`, `IsMaximal`: right-maximal,
  left-maximal, and maximal substrings (`main.tex:148`).
* `Papers.arxiv_2606_31030.Strings.SCDAWG`: Symmetric CDAWG `(V, E_R, E_L)` with size
  `eRight`, `eLeft`, and `eBar = eRight + eLeft`.

## Main results

* `Papers.arxiv_2606_31030.Strings.isMaximal_reverse_iff`: reversal symmetry of maximal
  substrings, yielding `SCDAWG.eLeft_eq_eRight_reverse`.
* `Papers.arxiv_2606_31030.Strings.SCDAWG.outDegRight_ge_two`,
  `SCDAWG.outDegLeft_ge_two`: every non-sink SCDAWG node has right and left out-degree `≥ 2`.
* `Papers.arxiv_2606_31030.Strings.example1_alabaralalabarda`: concrete verification of
  Example 1 (`main.tex:423-427`) on `"alabaralalabarda$"`.
-/

public section

namespace Papers.arxiv_2606_31030.Strings

open Finset

/-! ## Section 1: Sentinel-terminated texts and Definition 1 (Contextual Pattern Matching) -/

/-- A text `T` is terminated by a unique sentinel symbol `sentinel` occurring solely at the last
position `T[T.length - 1]`. -/
@[expose] def HasSentinel (T : List ℕ) (sentinel : ℕ) : Prop :=
  0 < T.length ∧
  (∀ i (hi : i < T.length - 1), T[i]'(by omega) ≠ sentinel) ∧
  T.getLast? = some sentinel

/-- The sentinel-free body `S = T.dropLast` of a sentinel-terminated text `T`. -/
@[expose] def body (T : List ℕ) : List ℕ := T.dropLast

theorem body_eq_dropLast (T : List ℕ) : body T = T.dropLast := rfl

theorem body_length (T : List ℕ) : (body T).length = T.length - 1 := by
  simp [body]

theorem sentinel_last {T : List ℕ} {sentinel : ℕ} (hT : HasSentinel T sentinel) :
    T[T.length - 1]'(by have := hT.1; omega) = sentinel := by
  have hne : T ≠ [] := List.ne_nil_of_length_pos hT.1
  have h1 : T.getLast? = some (T.getLast hne) := List.getLast?_eq_some_getLast hne
  rw [hT.2.2] at h1
  have h2 := Option.some.inj h1
  rw [← List.getLast_eq_getElem hne]; exact h2.symm

theorem body_append_sentinel {T : List ℕ} {sentinel : ℕ} (hT : HasSentinel T sentinel) :
    body T ++ [sentinel] = T := by
  have hne : T ≠ [] := List.ne_nil_of_length_pos hT.1
  have hget : T.getLast hne = sentinel := by
    rw [List.getLast_eq_getElem]; exact sentinel_last hT
  simpa [body, hget] using List.dropLast_append_getLast hne

theorem sentinel_not_mem_body {T : List ℕ} {sentinel : ℕ} (hT : HasSentinel T sentinel) :
    sentinel ∉ body T := by
  intro hmem
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨i, hi, heq⟩ := hmem
  have hbl := body_length T
  have hi' : i < T.length - 1 := by omega
  have hget : (body T)[i]'hi = T[i]'(by omega) := by
    simp [body, List.getElem_dropLast]
  rw [hget] at heq
  exact hT.2.1 i hi' heq

/-- Text `T` padded on both sides with `lam` copies of `sentinel` (Definition 1,
`main.tex:131-132`). -/
@[expose] def paddedText (T : List ℕ) (sentinel lam : ℕ) : List ℕ :=
  List.replicate lam sentinel ++ T ++ List.replicate lam sentinel

theorem paddedText_length (T : List ℕ) (sentinel lam : ℕ) :
    (paddedText T sentinel lam).length = lam + T.length + lam := by
  simp [paddedText]; omega

/-- Pattern `P` occurs in `T` at 0-indexed position `p`. -/
@[expose] def OccursAt (T P : List ℕ) (p : ℕ) : Prop :=
  p + P.length ≤ T.length ∧ (T.drop p).take P.length = P

instance instDecidableOccursAt (T P : List ℕ) (p : ℕ) : Decidable (OccursAt T P p) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem occursAt_body_iff {T P : List ℕ} {sentinel : ℕ} (hT : HasSentinel T sentinel)
    (hPpos : 0 < P.length) (hP : sentinel ∉ P) {p : ℕ} :
    OccursAt T P p ↔ OccursAt (body T) P p := by
  have hbl := body_length T
  have happ := body_append_sentinel hT
  constructor
  · rintro ⟨hle, htake⟩
    have hlt : p + P.length ≤ (body T).length := by
      by_contra hgt
      have heq : p + P.length = T.length := by omega
      have hidx : P.length - 1 < P.length := by omega
      have h1 : ((T.drop p).take P.length)[P.length - 1]'(by simp; omega) =
          P[P.length - 1]'hidx := by
        have := congrArg (fun l => l[P.length - 1]?) htake
        rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem hidx, Option.some.injEq] at this
        exact this
      simp only [List.getElem_take, List.getElem_drop] at h1
      have hlast : T[p + (P.length - 1)]'(by omega) = sentinel := by
        have : p + (P.length - 1) = T.length - 1 := by omega
        simpa [this] using sentinel_last hT
      rw [hlast] at h1
      exact hP (h1 ▸ List.getElem_mem hidx)
    refine ⟨hlt, ?_⟩
    rw [← happ, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)] at htake
    exact htake
  · rintro ⟨hle, htake⟩
    refine ⟨by omega, ?_⟩
    rw [← happ, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
    exact htake

/-- The length-`(lam + P.length + lam)` context window `X · P · Y` around position `p` in
`paddedText T sentinel lam` (Definition 1, `main.tex:128-132`). -/
@[expose] def contextWindow (T P : List ℕ) (sentinel lam p : ℕ) : List ℕ :=
  ((paddedText T sentinel lam).drop p).take (lam + P.length + lam)

theorem contextWindow_length {T P : List ℕ} {sentinel lam p : ℕ}
    (hp : p + P.length ≤ T.length) :
    (contextWindow T P sentinel lam p).length = lam + P.length + lam := by
  unfold contextWindow; rw [List.length_take, List.length_drop, paddedText_length]; omega

/-- The `lam`-character left context `X` preceding position `p` in `paddedText`. -/
@[expose] def leftContext (T : List ℕ) (sentinel lam p : ℕ) : List ℕ :=
  ((paddedText T sentinel lam).drop p).take lam

/-- The `lam`-character right context `Y` following position `p + P.length - 1` in `paddedText`. -/
@[expose] def rightContext (T : List ℕ) (sentinel lam p m : ℕ) : List ℕ :=
  ((paddedText T sentinel lam).drop (p + lam + m)).take lam

theorem paddedText_getElem_eq {T : List ℕ} {sentinel lam k : ℕ}
    (hk : k < (paddedText T sentinel lam).length) :
    (paddedText T sentinel lam)[k]'hk =
      if k < lam then sentinel
      else if h2 : k - lam < T.length then T[k - lam]'h2
      else sentinel := by
  simp only [paddedText]
  by_cases h1 : k < lam
  · rw [ite_eq_left h1, List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega)]; simp
  · rw [ite_eq_right h1]
    by_cases h2 : k - lam < T.length
    · rw [dite_eq_left h2, List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
    · rw [dite_eq_right h2, List.getElem_append_right (by simp; omega)]; simp

theorem contextWindow_eq_append {T P : List ℕ} {sentinel lam p : ℕ}
    (hocc : OccursAt T P p) :
    contextWindow T P sentinel lam p =
      leftContext T sentinel lam p ++ P ++ rightContext T sentinel lam p P.length := by
  have hlen_pad : (paddedText T sentinel lam).length = lam + T.length + lam := by
    simp [paddedText]; omega
  apply List.ext_getElem
  · have h1 : (contextWindow T P sentinel lam p).length = lam + P.length + lam := by
      unfold contextWindow; rw [List.length_take, List.length_drop, hlen_pad]
      have := hocc.1; omega
    have h2 : (leftContext T sentinel lam p).length = lam := by
      unfold leftContext; rw [List.length_take, List.length_drop, hlen_pad]
      have := hocc.1; omega
    have h3 : (rightContext T sentinel lam p P.length).length = lam := by
      unfold rightContext; rw [List.length_take, List.length_drop, hlen_pad]
      have := hocc.1; omega
    simp only [h1, List.length_append, h2, h3]
  · intro i hi1 hi2
    have h2 : (leftContext T sentinel lam p).length = lam := by
      unfold leftContext; rw [List.length_take, List.length_drop, hlen_pad]
      have := hocc.1; omega
    have hi_lt : i < lam + P.length + lam := by
      unfold contextWindow at hi1; rw [List.length_take] at hi1; omega
    simp only [contextWindow, List.getElem_take, List.getElem_drop]
    by_cases hlt1 : i < lam
    · rw [List.getElem_append_left (by simp [h2]; omega),
        List.getElem_append_left (by omega)]
      simp only [leftContext, List.getElem_take, List.getElem_drop]
    · by_cases hlt2 : i < lam + P.length
      · rw [List.getElem_append_left (by simp [h2]; omega),
          List.getElem_append_right (by omega)]
        simp only [h2]
        rw [paddedText_getElem_eq (by rw [hlen_pad]; have := hocc.1; omega)]
        rw [ite_eq_right (by omega), dite_eq_left (by have := hocc.1; omega)]
        have hget : ((T.drop p).take P.length)[i - lam]'(by
            rw [List.length_take, List.length_drop]; have := hocc.1; omega) =
            P[i - lam]'(by omega) := by
          have := congrArg (fun l => l[i - lam]?) hocc.2
          rw [List.getElem?_eq_getElem (by
              rw [List.length_take, List.length_drop]; have := hocc.1; omega),
            List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
          exact this
        simp only [List.getElem_take, List.getElem_drop] at hget
        have hidx : p + i - lam = p + (i - lam) := by omega
        simpa [hidx] using hget
      · rw [List.getElem_append_right (by simp [h2]; omega)]
        simp only [List.length_append, h2]
        simp only [rightContext, List.getElem_take, List.getElem_drop]
        congr 1; omega

/-- The finite set of all distinct `lam`-contextual strings `X · P · Y` occurring in `paddedText`
for occurrences of `P` in `T` (Definition 1, `main.tex:128-132`). -/
@[expose] def contextualContexts (T P : List ℕ) (sentinel lam : ℕ) : Finset (List ℕ) :=
  ((Finset.range T.length).filter (fun p => OccursAt T P p)).image
    (contextWindow T P sentinel lam)

/-- The number `occ` of distinct `lam`-contextual occurrences of `P` in `T`. -/
@[expose] def occ (T P : List ℕ) (sentinel lam : ℕ) : ℕ :=
  (contextualContexts T P sentinel lam).card

/-- Output list `out` solves the Contextual Pattern Matching problem for `(T, P, lam)`
(Definition 1, `main.tex:127-133`): every reported position is a valid occurrence of `P` in `T`,
every distinct context `X · P · Y` is represented, and no context is reported twice. -/
@[expose] def SolvesContextualPM (T P : List ℕ) (sentinel lam : ℕ) (out : List ℕ) : Prop :=
  (∀ p ∈ out, OccursAt T P p) ∧
  (out.map (contextWindow T P sentinel lam)).Nodup ∧
  (∀ c ∈ contextualContexts T P sentinel lam,
    c ∈ out.map (contextWindow T P sentinel lam))

theorem SolvesContextualPM.length_eq_occ {T P : List ℕ} {sentinel lam : ℕ} {out : List ℕ}
    (hP : 0 < P.length) (h : SolvesContextualPM T P sentinel lam out) :
    out.length = occ T P sentinel lam := by
  rcases h with ⟨hocc, hnd, hcov⟩
  have hsub : (out.map (contextWindow T P sentinel lam)).toFinset =
      contextualContexts T P sentinel lam := by
    ext c
    simp only [List.mem_toFinset]
    constructor
    · intro hc
      rw [List.mem_map] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      have hop := hocc p hp
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hop.1; omega), hop⟩, rfl⟩
    · exact hcov c
  unfold occ
  rw [← hsub, List.toFinset_card_of_nodup hnd, List.length_map]

theorem SolvesContextualPM.nodup {T P : List ℕ} {sentinel lam : ℕ} {out : List ℕ}
    (h : SolvesContextualPM T P sentinel lam out) : out.Nodup :=
  h.2.1.of_map _

/-- Equivalent characterization of `contextWindow` purely in terms of the sentinel-free body `S`
and `sentinel`, convenient for SCDAWG proofs. -/
theorem contextWindow_getElem_body {T P : List ℕ} {sentinel lam p k : ℕ}
    (hT : HasSentinel T sentinel) (hocc : OccursAt (body T) P p)
    (hk : k < lam + P.length + lam) :
    (contextWindow T P sentinel lam p)[k]'(by
      unfold contextWindow; rw [List.length_take, List.length_drop]
      simp [paddedText]; have := hocc.1; have := body_length T; omega) =
      if p + k < lam then sentinel
      else if h2 : p + k - lam < (body T).length then (body T)[p + k - lam]'h2
      else sentinel := by
  simp only [contextWindow, List.getElem_take, List.getElem_drop]
  rw [paddedText_getElem_eq (by
    simp [paddedText]; have := hocc.1; have := body_length T; omega)]
  by_cases h1 : p + k < lam
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    have hbl := body_length T
    by_cases h2 : p + k - lam < (body T).length
    · rw [dite_eq_left (by omega), dite_eq_left h2]
      simp [body, List.getElem_dropLast]
    · rw [dite_eq_right h2]
      by_cases h3 : p + k - lam < T.length
      · rw [dite_eq_left h3]
        have heq : p + k - lam = T.length - 1 := by omega
        simpa [heq] using sentinel_last hT
      · rw [dite_eq_right h3]

theorem contextWindow_eq_iff_body {T P : List ℕ} {sentinel lam p₁ p₂ : ℕ}
    (hT : HasSentinel T sentinel) (h1 : OccursAt (body T) P p₁) (h2 : OccursAt (body T) P p₂) :
    contextWindow T P sentinel lam p₁ = contextWindow T P sentinel lam p₂ ↔
      (∀ d (hd : d < lam), (if h : p₁ < lam - d then sentinel else (body T)[p₁ - (lam - d)]'(by
          have := h1.1; omega)) =
        (if h : p₂ < lam - d then sentinel else (body T)[p₂ - (lam - d)]'(by
          have := h2.1; omega))) ∧
      (∀ d < lam, (if h : p₁ + P.length + d < (body T).length then (body T)[p₁ + P.length + d]'h
          else sentinel) =
        (if h : p₂ + P.length + d < (body T).length then (body T)[p₂ + P.length + d]'h
          else sentinel)) := by
  have hlen : ∀ p, OccursAt (body T) P p →
      (contextWindow T P sentinel lam p).length = lam + P.length + lam := by
    intro p hp; unfold contextWindow; rw [List.length_take, List.length_drop]
    simp [paddedText]; have := hp.1; have := body_length T; omega
  constructor
  · intro heq
    constructor
    · intro d hd
      have hk := congrArg (fun l => l[d]?) heq
      have h1k := contextWindow_getElem_body hT h1 (lam := lam) (k := d) (by omega)
      have h2k := contextWindow_getElem_body hT h2 (lam := lam) (k := d) (by omega)
      rw [List.getElem?_eq_getElem (by rw [hlen p₁ h1]; omega),
        List.getElem?_eq_getElem (by rw [hlen p₂ h2]; omega), Option.some.injEq] at hk
      rw [h1k, h2k] at hk
      by_cases ha : p₁ < lam - d <;> by_cases hb : p₂ < lam - d
      · rw [dite_eq_left ha, dite_eq_left hb]
      · rw [dite_eq_left ha, dite_eq_right hb]
        have hlt1 : p₁ + d < lam := by omega
        have hge2 : ¬ p₂ + d < lam := by omega
        have hlt2 : p₂ + d - lam < (body T).length := by have := h2.1; omega
        rw [ite_eq_left hlt1, ite_eq_right hge2, dite_eq_left hlt2] at hk
        convert hk using 2; omega
      · rw [dite_eq_right ha, dite_eq_left hb]
        have hge1 : ¬ p₁ + d < lam := by omega
        have hlt1 : p₁ + d - lam < (body T).length := by have := h1.1; omega
        have hlt2 : p₂ + d < lam := by omega
        rw [ite_eq_right hge1, dite_eq_left hlt1, ite_eq_left hlt2] at hk
        convert hk using 2; omega
      · rw [dite_eq_right ha, dite_eq_right hb]
        have hge1 : ¬ p₁ + d < lam := by omega
        have hlt1 : p₁ + d - lam < (body T).length := by have := h1.1; omega
        have hge2 : ¬ p₂ + d < lam := by omega
        have hlt2 : p₂ + d - lam < (body T).length := by have := h2.1; omega
        rw [ite_eq_right hge1, dite_eq_left hlt1, ite_eq_right hge2, dite_eq_left hlt2] at hk
        convert hk using 2 <;> omega
    · intro d hd
      have hk := congrArg (fun l => l[lam + P.length + d]?) heq
      have h1k := contextWindow_getElem_body hT h1 (lam := lam) (k := lam + P.length + d) (by omega)
      have h2k := contextWindow_getElem_body hT h2 (lam := lam) (k := lam + P.length + d) (by omega)
      rw [List.getElem?_eq_getElem (by rw [hlen p₁ h1]; omega),
        List.getElem?_eq_getElem (by rw [hlen p₂ h2]; omega), Option.some.injEq] at hk
      rw [h1k, h2k] at hk
      have hge1 : ¬ p₁ + (lam + P.length + d) < lam := by omega
      have hge2 : ¬ p₂ + (lam + P.length + d) < lam := by omega
      rw [ite_eq_right hge1, ite_eq_right hge2] at hk
      have ha : p₁ + (lam + P.length + d) - lam = p₁ + P.length + d := by omega
      have hb : p₂ + (lam + P.length + d) - lam = p₂ + P.length + d := by omega
      simpa only [ha, hb] using hk
  · rintro ⟨hL, hR⟩
    apply List.ext_getElem
    · rw [hlen p₁ h1, hlen p₂ h2]
    · intro k hk1 _
      have hk : k < lam + P.length + lam := by rw [hlen p₁ h1] at hk1; exact hk1
      rw [contextWindow_getElem_body hT h1 hk, contextWindow_getElem_body hT h2 hk]
      by_cases hc1 : k < lam
      · have hLk := hL k hc1
        by_cases ha : p₁ < lam - k <;> by_cases hb : p₂ < lam - k
        · rw [ite_eq_left (by omega : p₁ + k < lam), ite_eq_left (by omega : p₂ + k < lam)]
        · have hlt1 : p₁ + k < lam := by omega
          have hge2 : ¬ p₂ + k < lam := by omega
          have hlt2 : p₂ + k - lam < (body T).length := by have := h2.1; omega
          rw [ite_eq_left hlt1, ite_eq_right hge2, dite_eq_left hlt2]
          rw [dite_eq_left ha, dite_eq_right hb] at hLk
          convert hLk using 2; omega
        · have hge1 : ¬ p₁ + k < lam := by omega
          have hlt1 : p₁ + k - lam < (body T).length := by have := h1.1; omega
          have hlt2 : p₂ + k < lam := by omega
          rw [ite_eq_right hge1, dite_eq_left hlt1, ite_eq_left hlt2]
          rw [dite_eq_right ha, dite_eq_left hb] at hLk
          convert hLk using 2; omega
        · have hge1 : ¬ p₁ + k < lam := by omega
          have hlt1 : p₁ + k - lam < (body T).length := by have := h1.1; omega
          have hge2 : ¬ p₂ + k < lam := by omega
          have hlt2 : p₂ + k - lam < (body T).length := by have := h2.1; omega
          rw [ite_eq_right hge1, dite_eq_left hlt1, ite_eq_right hge2, dite_eq_left hlt2]
          rw [dite_eq_right ha, dite_eq_right hb] at hLk
          convert hLk using 2 <;> omega
      · by_cases hc2 : k < lam + P.length
        · have hge1 : ¬ p₁ + k < lam := by omega
          have hlt1 : p₁ + k - lam < (body T).length := by have := h1.1; omega
          have hge2 : ¬ p₂ + k < lam := by omega
          have hlt2 : p₂ + k - lam < (body T).length := by have := h2.1; omega
          rw [ite_eq_right hge1, dite_eq_left hlt1, ite_eq_right hge2, dite_eq_left hlt2]
          have hg1 : ((body T).drop p₁).take P.length = P := h1.2
          have hg2 : ((body T).drop p₂).take P.length = P := h2.2
          have e1 : (body T)[p₁ + (k - lam)]'(by have := h1.1; omega) = P[k - lam]'(by omega) := by
            have := congrArg (fun l => l[k - lam]?) hg1
            rw [List.getElem?_eq_getElem
                (by rw [List.length_take, List.length_drop]; have := h1.1; omega),
              List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
            simp only [List.getElem_take, List.getElem_drop] at this
            exact this
          have e2 : (body T)[p₂ + (k - lam)]'(by have := h2.1; omega) = P[k - lam]'(by omega) := by
            have := congrArg (fun l => l[k - lam]?) hg2
            rw [List.getElem?_eq_getElem
                (by rw [List.length_take, List.length_drop]; have := h2.1; omega),
              List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
            simp only [List.getElem_take, List.getElem_drop] at this
            exact this
          have ia : p₁ + k - lam = p₁ + (k - lam) := by omega
          have ib : p₂ + k - lam = p₂ + (k - lam) := by omega
          simp only [ia, ib, e1, e2]
        · have hRk := hR (k - (lam + P.length)) (by omega)
          have hge1 : ¬ p₁ + k < lam := by omega
          have hge2 : ¬ p₂ + k < lam := by omega
          rw [ite_eq_right hge1, ite_eq_right hge2]
          have ia : p₁ + k - lam = p₁ + P.length + (k - (lam + P.length)) := by omega
          have ib : p₂ + k - lam = p₂ + P.length + (k - (lam + P.length)) := by omega
          simpa only [ia, ib] using hRk

/-! ## Section 2: Substrings, extensions, closures, and maximal substrings -/

section Substrings

/-- Substring `S[i .. i + len - 1]`. -/
@[expose] def sub (S : List ℕ) (i len : ℕ) : List ℕ := (S.drop i).take len

theorem sub_eq_drop_take (S : List ℕ) (i len : ℕ) : sub S i len = (S.drop i).take len := rfl

theorem sub_zero (S : List ℕ) (i : ℕ) : sub S i 0 = [] := by
  unfold sub; simp

theorem sub_length {S : List ℕ} {i len : ℕ} (h : i + len ≤ S.length) :
    (sub S i len).length = len := by
  unfold sub; rw [List.length_take, List.length_drop]; omega

theorem sub_getElem {S : List ℕ} {i len j : ℕ} (h : i + len ≤ S.length) (hj : j < len) :
    (sub S i len)[j]'(by rw [sub_length h]; exact hj) = S[i + j]'(by omega) := by
  simp only [sub, List.getElem_take, List.getElem_drop]

theorem sub_append {S : List ℕ} {i a b : ℕ} (h : i + (a + b) ≤ S.length) :
    sub S i a ++ sub S (i + a) b = sub S i (a + b) := by
  apply List.ext_getElem
  · simp [sub_length (by omega : i + a ≤ S.length),
      sub_length (by omega : i + a + b ≤ S.length), sub_length h]
  · intro j hj1 _
    rw [sub_getElem h (by rw [sub_length h] at *; simp [sub_length (by omega : i + a ≤ S.length),
      sub_length (by omega : i + a + b ≤ S.length)] at hj1; omega)]
    by_cases hja : j < a
    · rw [List.getElem_append_left (by rw [sub_length (by omega)]; exact hja),
        sub_getElem (by omega) hja]
    · rw [List.getElem_append_right (by rw [sub_length (by omega)]; omega)]
      simp only [sub_length (by omega : i + a ≤ S.length)]
      rw [sub_getElem (by omega) (by
        simp [sub_length (by omega : i + a ≤ S.length),
          sub_length (by omega : i + a + b ≤ S.length)] at hj1; omega)]
      congr 1; omega

/-- Set of all 0-indexed start positions `i ≤ S.length - w.length` where `w` occurs in `S`. -/
@[expose] def occursPos (S w : List ℕ) : Finset ℕ :=
  (Finset.range (S.length + 1 - w.length)).filter
    (fun i => i + w.length ≤ S.length ∧ sub S i w.length = w)

theorem mem_occursPos {S w : List ℕ} {i : ℕ} :
    i ∈ occursPos S w ↔ i + w.length ≤ S.length ∧ sub S i w.length = w := by
  unfold occursPos; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

theorem mem_occursPos_iff_occursAt {S w : List ℕ} {i : ℕ} :
    i ∈ occursPos S w ↔ OccursAt S w i := mem_occursPos

theorem occursPos_nil (S : List ℕ) : occursPos S [] = Finset.range (S.length + 1) := by
  ext i; simp only [mem_occursPos, List.length_nil, add_zero, sub, List.take_zero, and_true,
    Finset.mem_range]; omega

/-- Set of all 0-indexed ending positions `i + w.length` of occurrences of `w` in `S`. -/
@[expose] def endPos (S w : List ℕ) : Finset ℕ :=
  (occursPos S w).image (· + w.length)

theorem mem_endPos {S w : List ℕ} {e : ℕ} :
    e ∈ endPos S w ↔ ∃ i ∈ occursPos S w, i + w.length = e := by
  simp [endPos]

theorem card_endPos (S w : List ℕ) : (endPos S w).card = (occursPos S w).card :=
  Finset.card_image_of_injective _ (fun _ _ h => by omega)

/-- Right-extension character at ending position `pos` in `S ++ [sentinel]`. -/
@[expose] def rightExtChar (S : List ℕ) (sentinel pos : ℕ) : ℕ :=
  if h : pos < S.length then S[pos]'h else sentinel

theorem rightExtChar_eq_dite (S : List ℕ) (sentinel pos : ℕ) :
    rightExtChar S sentinel pos = if h : pos < S.length then S[pos]'h else sentinel := rfl

theorem rightExtChar_of_lt {S : List ℕ} {sentinel pos : ℕ} (h : pos < S.length) :
    rightExtChar S sentinel pos = S[pos]'h := by
  unfold rightExtChar; rw [dite_eq_left h]

theorem rightExtChar_of_ge {S : List ℕ} {sentinel pos : ℕ} (h : S.length ≤ pos) :
    rightExtChar S sentinel pos = sentinel := by
  unfold rightExtChar; rw [dite_eq_right (by omega)]

/-- Left-extension character at starting position `pos` in `sentinel :: S`. -/
@[expose] def leftExtChar (S : List ℕ) (sentinel pos : ℕ) : ℕ :=
  if h : 0 < pos ∧ pos ≤ S.length then S[pos - 1]'(by omega) else sentinel

theorem leftExtChar_eq_dite (S : List ℕ) (sentinel pos : ℕ) :
    leftExtChar S sentinel pos =
      if h : 0 < pos ∧ pos ≤ S.length then S[pos - 1]'(by omega) else sentinel := rfl

theorem leftExtChar_of_pos {S : List ℕ} {sentinel pos : ℕ} (h1 : 0 < pos) (h2 : pos ≤ S.length) :
    leftExtChar S sentinel pos = S[pos - 1]'(by omega) := by
  unfold leftExtChar; rw [dite_eq_left ⟨h1, h2⟩]

theorem leftExtChar_of_zero (S : List ℕ) (sentinel : ℕ) :
    leftExtChar S sentinel 0 = sentinel := by
  unfold leftExtChar; rw [dite_eq_right (by omega)]

/-- Set of distinct right-extension symbols of `w` in `S ++ [sentinel]`. -/
@[expose] def rightExts (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Finset ℕ :=
  (occursPos S w).image (fun i => rightExtChar S sentinel (i + w.length))

theorem mem_rightExts_iff {S : List ℕ} {sentinel : ℕ} {w : List ℕ} {c : ℕ} :
    c ∈ rightExts S sentinel w ↔ ∃ i ∈ occursPos S w, rightExtChar S sentinel (i + w.length) = c :=
  Finset.mem_image

/-- Set of distinct left-extension symbols of `w` in `sentinel :: S`. -/
@[expose] def leftExts (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Finset ℕ :=
  (occursPos S w).image (fun i => leftExtChar S sentinel i)

theorem rightExts_eq_endPos_image (S : List ℕ) (sentinel : ℕ) (w : List ℕ) :
    rightExts S sentinel w = (endPos S w).image (rightExtChar S sentinel) := by
  unfold rightExts endPos; rw [Finset.image_image]; rfl

/-- `w` is right-maximal in `S ++ [sentinel]` iff it has at least two distinct right-extensions. -/
@[expose] def IsRightMaximal (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Prop :=
  2 ≤ (rightExts S sentinel w).card

theorem isRightMaximal_iff (S : List ℕ) (sentinel : ℕ) (w : List ℕ) :
    IsRightMaximal S sentinel w ↔ 2 ≤ (rightExts S sentinel w).card := Iff.rfl

/-- `w` is left-maximal in `sentinel :: S` iff it has at least two distinct left-extensions. -/
@[expose] def IsLeftMaximal (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Prop :=
  2 ≤ (leftExts S sentinel w).card

theorem isLeftMaximal_iff (S : List ℕ) (sentinel : ℕ) (w : List ℕ) :
    IsLeftMaximal S sentinel w ↔ 2 ≤ (leftExts S sentinel w).card := Iff.rfl

/-- `w` is maximal iff it is both right-maximal and left-maximal (`main.tex:148`). -/
@[expose] def IsMaximal (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Prop :=
  IsRightMaximal S sentinel w ∧ IsLeftMaximal S sentinel w

instance (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Decidable (IsRightMaximal S sentinel w) :=
  inferInstanceAs (Decidable (2 ≤ _))
instance (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Decidable (IsLeftMaximal S sentinel w) :=
  inferInstanceAs (Decidable (2 ≤ _))
instance (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : Decidable (IsMaximal S sentinel w) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem card_occursPos_ge_two_of_rightMax {S : List ℕ} {sentinel : ℕ} {w : List ℕ}
    (h : IsRightMaximal S sentinel w) : 2 ≤ (occursPos S w).card :=
  le_trans h Finset.card_image_le

theorem card_occursPos_ge_two_of_leftMax {S : List ℕ} {sentinel : ℕ} {w : List ℕ}
    (h : IsLeftMaximal S sentinel w) : 2 ≤ (occursPos S w).card :=
  le_trans h Finset.card_image_le

theorem occursPos_append_right {S : List ℕ} {w u : List ℕ} :
    occursPos S (w ++ u) =
      (occursPos S w).filter (fun i =>
        i + w.length + u.length ≤ S.length ∧ sub S (i + w.length) u.length = u) := by
  ext i
  simp only [mem_occursPos, Finset.mem_filter, List.length_append]
  constructor
  · rintro ⟨hle, hsub⟩
    have h1 : sub S i w.length = w := by
      have := congrArg (List.take w.length) hsub
      rw [← sub_append (by omega : i + (w.length + u.length) ≤ S.length),
        List.take_left' (sub_length (by omega)), List.take_left] at this
      exact this
    have h2 : sub S (i + w.length) u.length = u := by
      have := congrArg (List.drop w.length) hsub
      rw [← sub_append (by omega : i + (w.length + u.length) ≤ S.length),
        List.drop_left' (sub_length (by omega)), List.drop_left] at this
      exact this
    exact ⟨⟨by omega, h1⟩, by omega, h2⟩
  · rintro ⟨⟨_, h1⟩, hle, h2⟩
    refine ⟨by omega, ?_⟩
    rw [← sub_append (by omega : i + (w.length + u.length) ≤ S.length), h1, h2]

theorem occursPos_append_singleton {S : List ℕ} {sentinel : ℕ}
    {w : List ℕ} {c : ℕ} (hc : c ≠ sentinel) :
    occursPos S (w ++ [c]) =
      (occursPos S w).filter (fun i => rightExtChar S sentinel (i + w.length) = c) := by
  rw [occursPos_append_right]
  ext i; simp only [Finset.mem_filter, List.length_singleton]
  refine and_congr_right fun hi => ?_
  have hle := (mem_occursPos.mp hi).1
  unfold rightExtChar
  by_cases hlt : i + w.length < S.length
  · rw [dite_eq_left hlt]
    constructor
    · rintro ⟨_, hsub⟩
      have := congrArg (fun l => l[0]?) hsub
      rw [List.getElem?_eq_getElem (by rw [sub_length (by omega)]; omega),
        sub_getElem (by omega) (by omega)] at this
      simpa using this
    · intro heq
      refine ⟨by omega, ?_⟩
      apply List.ext_getElem
      · rw [sub_length (by omega)]; rfl
      · intro j hj1 _
        have hj0 : j = 0 := by rw [sub_length (by omega)] at hj1; omega
        subst hj0; rw [sub_getElem (by omega) (by omega)]; simpa using heq
  · rw [dite_eq_right hlt]
    constructor
    · rintro ⟨h1, _⟩; omega
    · intro heq; exact absurd heq.symm hc

theorem occursPos_cons {S : List ℕ} {sentinel : ℕ}
    {w : List ℕ} {c : ℕ} (hc : c ≠ sentinel) :
    endPos S (c :: w) =
      (endPos S w).filter (fun e => leftExtChar S sentinel (e - w.length) = c) := by
  ext e
  simp only [mem_endPos, Finset.mem_filter, List.length_cons]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have ⟨hle, hsub⟩ := mem_occursPos.mp hi
    simp only [List.length_cons] at hle hsub
    have hw : i + 1 ∈ occursPos S w := by
      rw [mem_occursPos]; refine ⟨by omega, ?_⟩
      have := congrArg List.tail hsub
      have h1 : (sub S i (w.length + 1)).tail = sub S (i + 1) w.length := by
        apply List.ext_getElem
        · rw [List.length_tail, sub_length hle, sub_length (by omega)]; omega
        · intro j hj1 _
          have hj : j < w.length := by rw [List.length_tail, sub_length hle] at hj1; omega
          rw [List.getElem_tail, sub_getElem hle (by omega), sub_getElem (by omega) hj]
          congr 1; omega
      simpa [h1] using this
    refine ⟨⟨i + 1, hw, by omega⟩, ?_⟩
    have hidx : i + (w.length + 1) - w.length = i + 1 := by omega
    rw [hidx]; unfold leftExtChar; rw [dite_eq_left (by omega)]
    have := congrArg (fun l => l[0]?) hsub
    rw [List.getElem?_eq_getElem (by rw [sub_length hle]; omega),
      sub_getElem hle (by omega)] at this
    simpa using this
  · rintro ⟨⟨j, hj, rfl⟩, hleft⟩
    have ⟨hle, hsub⟩ := mem_occursPos.mp hj
    have hj_sub : j + w.length - w.length = j := by omega
    rw [hj_sub] at hleft
    unfold leftExtChar at hleft
    by_cases hpos : 0 < j ∧ j ≤ S.length
    · rw [dite_eq_left hpos] at hleft
      refine ⟨j - 1, ?_, by omega⟩
      rw [mem_occursPos]; simp only [List.length_cons]; refine ⟨by omega, ?_⟩
      apply List.ext_getElem
      · rw [sub_length (by omega)]; simp
      · intro k hk1 _
        have hk : k < w.length + 1 := by rw [sub_length (by omega)] at hk1; exact hk1
        rw [sub_getElem (by omega) hk]
        cases k with
        | zero => simpa using hleft
        | succ k' =>
          have hk' : k' < w.length := by omega
          have := congrArg (fun l => l[k']?) hsub
          rw [List.getElem?_eq_getElem (by rw [sub_length hle]; exact hk'),
            List.getElem?_eq_getElem hk', Option.some.injEq, sub_getElem hle hk'] at this
          have hi : j - 1 + (k' + 1) = j + k' := by omega
          simpa [hi] using this
    · rw [dite_eq_right hpos] at hleft; exact absurd hleft.symm hc

theorem occursPos_unique_right_sentinel {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {w : List ℕ} {i₁ i₂ : ℕ} (h1 : i₁ ∈ occursPos S w) (h2 : i₂ ∈ occursPos S w)
    (hs1 : rightExtChar S sentinel (i₁ + w.length) = sentinel)
    (hs2 : rightExtChar S sentinel (i₂ + w.length) = sentinel) : i₁ = i₂ := by
  have hi1 := (mem_occursPos.mp h1).1
  have hi2 := (mem_occursPos.mp h2).1
  unfold rightExtChar at hs1 hs2
  have hge1 : ¬ i₁ + w.length < S.length := fun h => by
    rw [dite_eq_left h] at hs1; exact hno (hs1 ▸ List.getElem_mem h)
  have hge2 : ¬ i₂ + w.length < S.length := fun h => by
    rw [dite_eq_left h] at hs2; exact hno (hs2 ▸ List.getElem_mem h)
  omega

theorem occursPos_unique_left_sentinel {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {w : List ℕ} {i₁ i₂ : ℕ} (h1 : i₁ ∈ occursPos S w) (h2 : i₂ ∈ occursPos S w)
    (hs1 : leftExtChar S sentinel i₁ = sentinel)
    (hs2 : leftExtChar S sentinel i₂ = sentinel) : i₁ = i₂ := by
  have hi1 := (mem_occursPos.mp h1).1
  have hi2 := (mem_occursPos.mp h2).1
  unfold leftExtChar at hs1 hs2
  have hge1 : ¬ (0 < i₁ ∧ i₁ ≤ S.length) := fun h => by
    rw [dite_eq_left h] at hs1; exact hno (hs1 ▸ List.getElem_mem (by omega))
  have hge2 : ¬ (0 < i₂ ∧ i₂ ≤ S.length) := fun h => by
    rw [dite_eq_left h] at hs2; exact hno (hs2 ▸ List.getElem_mem (by omega))
  omega

theorem isMaximal_nil {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length) :
    IsMaximal S sentinel [] := by
  constructor
  · unfold IsRightMaximal
    have h0 : S[0]'hpos ∈ rightExts S sentinel [] := by
      refine Finset.mem_image.mpr ⟨0, by simp [occursPos_nil], ?_⟩
      simp [rightExtChar, hpos]
    have h1 : sentinel ∈ rightExts S sentinel [] := by
      refine Finset.mem_image.mpr ⟨S.length, by simp [occursPos_nil], ?_⟩
      simp [rightExtChar]
    have hne : S[0]'hpos ≠ sentinel := fun h => hno (h ▸ List.getElem_mem hpos)
    have hsub : ({S[0]'hpos, sentinel} : Finset ℕ) ⊆ rightExts S sentinel [] := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({S[0]'hpos, sentinel} : Finset ℕ).card := by rw [Finset.card_pair hne]
      _ ≤ (rightExts S sentinel []).card := Finset.card_le_card hsub
  · unfold IsLeftMaximal
    have h0 : sentinel ∈ leftExts S sentinel [] := by
      refine Finset.mem_image.mpr ⟨0, by simp [occursPos_nil], ?_⟩
      simp [leftExtChar]
    have h1 : S[S.length - 1]'(by omega) ∈ leftExts S sentinel [] := by
      refine Finset.mem_image.mpr ⟨S.length, by simp [occursPos_nil], ?_⟩
      unfold leftExtChar; rw [dite_eq_left (by omega)]
    have hne : sentinel ≠ S[S.length - 1]'(by omega) := fun h =>
      hno (h.symm ▸ List.getElem_mem (by omega))
    have hsub : ({sentinel, S[S.length - 1]'(by omega)} : Finset ℕ) ⊆ leftExts S sentinel [] := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({sentinel, S[S.length - 1]'(by omega)} : Finset ℕ).card := by
          rw [Finset.card_pair hne]
      _ ≤ (leftExts S sentinel []).card := Finset.card_le_card hsub

/-- If `w` occurs `≥ 2` times and has a unique right-extension `c`, then `c ≠ sentinel` and
`occursPos S (w ++ [c]) = occursPos S w`. -/
theorem unique_rightExt_append {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {w : List ℕ} (h2 : 2 ≤ (occursPos S w).card) {c : ℕ}
    (hcard : rightExts S sentinel w = {c}) :
    c ≠ sentinel ∧ occursPos S (w ++ [c]) = occursPos S w := by
  have hall : ∀ i ∈ occursPos S w, rightExtChar S sentinel (i + w.length) = c := by
    intro i hi
    have hmem : rightExtChar S sentinel (i + w.length) ∈ ({c} : Finset ℕ) :=
      hcard ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩
    exact Finset.mem_singleton.mp hmem
  have hc_ne : c ≠ sentinel := by
    intro hcs; subst hcs
    obtain ⟨i₁, hi1, i₂, hi2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (occursPos S w).card)
    exact hne (occursPos_unique_right_sentinel hno hi1 hi2 (hall i₁ hi1) (hall i₂ hi2))
  refine ⟨hc_ne, ?_⟩
  rw [occursPos_append_singleton hc_ne]
  exact Finset.filter_true_of_mem hall

/-- If `w` occurs `≥ 2` times and has a unique left-extension `c`, then `c ≠ sentinel` and
`endPos S (c :: w) = endPos S w`. -/
theorem unique_leftExt_cons {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {w : List ℕ} (h2 : 2 ≤ (occursPos S w).card) {c : ℕ}
    (hcard : leftExts S sentinel w = {c}) :
    c ≠ sentinel ∧ endPos S (c :: w) = endPos S w := by
  have hall : ∀ i ∈ occursPos S w, leftExtChar S sentinel i = c := by
    intro i hi
    have hmem : leftExtChar S sentinel i ∈ ({c} : Finset ℕ) :=
      hcard ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩
    exact Finset.mem_singleton.mp hmem
  have hc_ne : c ≠ sentinel := by
    intro hcs; subst hcs
    obtain ⟨i₁, hi1, i₂, hi2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (occursPos S w).card)
    exact hne (occursPos_unique_left_sentinel hno hi1 hi2 (hall i₁ hi1) (hall i₂ hi2))
  refine ⟨hc_ne, ?_⟩
  rw [occursPos_cons hc_ne]
  refine Finset.filter_true_of_mem ?_
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_endPos.mp he
  have : i + w.length - w.length = i := by omega
  rw [this]; exact hall i hi

/-- Computable fuel-bounded right closure: repeatedly appends the unique right-extension until `w`
becomes right-maximal. -/
@[expose] def rightClosureAux (S : List ℕ) (sentinel : ℕ) : ℕ → List ℕ → List ℕ
  | 0, w => w
  | fuel + 1, w =>
    let exts := rightExts S sentinel w
    if exts.card = 1 then
      match exts.sort (· ≤ ·) with
      | c :: _ => rightClosureAux S sentinel fuel (w ++ [c])
      | [] => w
    else w

/-- Right closure of `w`: the unique shortest right-maximal string having `w` as a prefix and the
same occurrence start set as `w` (whenever `2 ≤ (occursPos S w).card`). -/
@[expose] def rightClosure (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : List ℕ :=
  rightClosureAux S sentinel (S.length + 1 - w.length) w

/-- Computable fuel-bounded left closure: repeatedly prepends the unique left-extension until `w`
becomes left-maximal. -/
@[expose] def leftClosureAux (S : List ℕ) (sentinel : ℕ) : ℕ → List ℕ → List ℕ
  | 0, w => w
  | fuel + 1, w =>
    let exts := leftExts S sentinel w
    if exts.card = 1 then
      match exts.sort (· ≤ ·) with
      | c :: _ => leftClosureAux S sentinel fuel (c :: w)
      | [] => w
    else w

/-- Left closure of `w`: the unique shortest left-maximal string having `w` as a suffix and the
same ending position set as `w` (whenever `2 ≤ (occursPos S w).card`). -/
@[expose] def leftClosure (S : List ℕ) (sentinel : ℕ) (w : List ℕ) : List ℕ :=
  leftClosureAux S sentinel (S.length + 1 - w.length) w

private theorem finset_card_one_sort_head {s : Finset ℕ} (h : s.card = 1) :
    ∃ c, s.sort (· ≤ ·) = [c] ∧ s = {c} := by
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h
  refine ⟨c, ?_, rfl⟩
  have hlen : (({c} : Finset ℕ).sort (· ≤ ·)).length = 1 := by simp
  match hsort : ({c} : Finset ℕ).sort (· ≤ ·) with
  | [] => simp [hsort] at hlen
  | [x] =>
    have hx : x ∈ ({c} : Finset ℕ) := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; simp)
    rw [Finset.mem_singleton.mp hx]
  | _ :: _ :: _ => simp [hsort] at hlen

private theorem length_lt_of_two_occurs {S w : List ℕ} (h2 : 2 ≤ (occursPos S w).card) :
    w.length < S.length := by
  obtain ⟨i₁, hi1, i₂, hi2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (occursPos S w).card)
  have h1 := (mem_occursPos.mp hi1).1
  have h2' := (mem_occursPos.mp hi2).1
  omega

private theorem rightClosureAux_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) :
    ∀ fuel w, S.length - w.length ≤ fuel → 2 ≤ (occursPos S w).card →
      let r := rightClosureAux S sentinel fuel w
      w <+: r ∧ occursPos S r = occursPos S w ∧ IsRightMaximal S sentinel r := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hfuel h2
    have hlt := length_lt_of_two_occurs h2
    omega
  | succ fuel ih =>
    intro w hfuel h2
    dsimp only [rightClosureAux]
    by_cases hc1 : (rightExts S sentinel w).card = 1
    · rw [ite_eq_left hc1]
      obtain ⟨c, hsort, hsing⟩ := finset_card_one_sort_head hc1
      rw [hsort]
      have ⟨_, hocc⟩ := unique_rightExt_append hno h2 hsing
      have h2' : 2 ≤ (occursPos S (w ++ [c])).card := by rw [hocc]; exact h2
      have hlt := length_lt_of_two_occurs h2'
      have hrec := ih (w ++ [c]) (by simp; omega) h2'
      refine ⟨(List.prefix_append w [c]).trans hrec.1, hrec.2.1.trans hocc, hrec.2.2⟩
    · rw [ite_eq_right hc1]
      have hne : (rightExts S sentinel w).Nonempty :=
        (Finset.card_pos.mp (by omega : 0 < (occursPos S w).card)).image _
      have hge1 : 1 ≤ (rightExts S sentinel w).card := Finset.card_pos.mpr hne
      exact ⟨List.prefix_refl w, rfl, by unfold IsRightMaximal; omega⟩

theorem rightClosure_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {w : List ℕ} (h2 : 2 ≤ (occursPos S w).card) :
    let r := rightClosure S sentinel w
    w <+: r ∧ occursPos S r = occursPos S w ∧ IsRightMaximal S sentinel r :=
  rightClosureAux_spec hno _ w (by omega) h2

private theorem leftClosureAux_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) :
    ∀ fuel w, S.length - w.length ≤ fuel → 2 ≤ (occursPos S w).card →
      let l := leftClosureAux S sentinel fuel w
      w <:+ l ∧ endPos S l = endPos S w ∧ IsLeftMaximal S sentinel l := by
  intro fuel
  induction fuel with
  | zero =>
    intro w hfuel h2
    have hlt := length_lt_of_two_occurs h2
    omega
  | succ fuel ih =>
    intro w hfuel h2
    dsimp only [leftClosureAux]
    by_cases hc1 : (leftExts S sentinel w).card = 1
    · rw [ite_eq_left hc1]
      obtain ⟨c, hsort, hsing⟩ := finset_card_one_sort_head hc1
      rw [hsort]
      have ⟨_, hend⟩ := unique_leftExt_cons hno h2 hsing
      have h2' : 2 ≤ (occursPos S (c :: w)).card := by
        rw [← card_endPos, hend, card_endPos]; exact h2
      have hrec := ih (c :: w) (by simp; omega) h2'
      refine ⟨(List.suffix_cons c w).trans hrec.1, hrec.2.1.trans hend, hrec.2.2⟩
    · rw [ite_eq_right hc1]
      have hne : (leftExts S sentinel w).Nonempty :=
        (Finset.card_pos.mp (by omega : 0 < (occursPos S w).card)).image _
      have hge1 : 1 ≤ (leftExts S sentinel w).card := Finset.card_pos.mpr hne
      exact ⟨List.suffix_refl w, rfl, by unfold IsLeftMaximal; omega⟩

theorem leftClosure_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {w : List ℕ} (h2 : 2 ≤ (occursPos S w).card) :
    let l := leftClosure S sentinel w
    w <:+ l ∧ endPos S l = endPos S w ∧ IsLeftMaximal S sentinel l :=
  leftClosureAux_spec hno _ w (by omega) h2

theorem leftClosure_isMaximal_of_rightMax {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {w : List ℕ} (hr : IsRightMaximal S sentinel w) :
    IsMaximal S sentinel (leftClosure S sentinel w) := by
  have hsp := leftClosure_spec hno (card_occursPos_ge_two_of_rightMax hr)
  refine ⟨?_, hsp.2.2⟩
  unfold IsRightMaximal at hr ⊢
  rw [rightExts_eq_endPos_image, hsp.2.1, ← rightExts_eq_endPos_image]
  exact hr

theorem rightClosure_isMaximal_of_leftMax {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {w : List ℕ} (hl : IsLeftMaximal S sentinel w) :
    IsMaximal S sentinel (rightClosure S sentinel w) := by
  have hsp := rightClosure_spec hno (card_occursPos_ge_two_of_leftMax hl)
  refine ⟨hsp.2.2, ?_⟩
  unfold IsLeftMaximal leftExts at hl ⊢
  rw [hsp.2.1]
  exact hl

theorem leftClosure_eq_of_endPos_eq {S : List ℕ} {sentinel : ℕ}
    {w₁ w₂ : List ℕ} (h1 : IsLeftMaximal S sentinel w₁) (h2 : IsLeftMaximal S sentinel w₂)
    (hend : endPos S w₁ = endPos S w₂) : w₁ = w₂ := by
  have hsub_eq : ∀ {a b : List ℕ}, IsLeftMaximal S sentinel a → endPos S a = endPos S b →
      a.length ≤ b.length → a = b := by
    intro a b ha heab hle
    have hlen_eq : a.length = b.length := by
      by_contra hlt
      have hlt' : a.length < b.length := by omega
      have hall : ∀ i ∈ occursPos S a, leftExtChar S sentinel i =
          b[b.length - a.length - 1]'(by omega) := by
        intro i hi
        have he_b : i + a.length ∈ endPos S b := heab ▸ mem_endPos.mpr ⟨i, hi, rfl⟩
        obtain ⟨j, hj, hje⟩ := mem_endPos.mp he_b
        have hj_mem := mem_occursPos.mp hj
        have hj_lt : j < i := by omega
        unfold leftExtChar; rw [dite_eq_left (by omega)]
        have hget := congrArg (fun l => l[b.length - a.length - 1]?) hj_mem.2
        rw [List.getElem?_eq_getElem (by rw [sub_length hj_mem.1]; omega),
          List.getElem?_eq_getElem (by omega), Option.some.injEq,
          sub_getElem hj_mem.1 (by omega)] at hget
        have hidx : j + (b.length - a.length - 1) = i - 1 := by omega
        simpa [hidx] using hget
      have hsub : leftExts S sentinel a ⊆ {b[b.length - a.length - 1]'(by omega)} := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_singleton.mpr (hall i hi)
      have hle1 : (leftExts S sentinel a).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (by simp)
      unfold IsLeftMaximal at ha; omega
    obtain ⟨ea, hea⟩ : (endPos S a).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      have := card_occursPos_ge_two_of_leftMax ha
      rw [← card_endPos] at this; intro hz; simp [hz] at this
    obtain ⟨ia, hia, rfl⟩ := mem_endPos.mp hea
    obtain ⟨ib, hib, hibe⟩ := mem_endPos.mp (heab ▸ hea)
    have hi_eq : ia = ib := by omega
    subst hi_eq
    rw [← (mem_occursPos.mp hia).2, ← (mem_occursPos.mp hib).2, hlen_eq]
  rcases le_total w₁.length w₂.length with hle | hle
  · exact hsub_eq h1 hend hle
  · exact (hsub_eq h2 hend.symm hle).symm

theorem rightClosure_eq_of_occursPos_eq {S : List ℕ} {sentinel : ℕ}
    {w₁ w₂ : List ℕ} (h1 : IsRightMaximal S sentinel w₁) (h2 : IsRightMaximal S sentinel w₂)
    (hocc : occursPos S w₁ = occursPos S w₂) : w₁ = w₂ := by
  have hsub_eq : ∀ {a b : List ℕ}, IsRightMaximal S sentinel a → occursPos S a = occursPos S b →
      a.length ≤ b.length → a = b := by
    intro a b ha hoab hle
    have hlen_eq : a.length = b.length := by
      by_contra hlt
      have hlt' : a.length < b.length := by omega
      have hall : ∀ i ∈ occursPos S a,
          rightExtChar S sentinel (i + a.length) = b[a.length]'hlt' := by
        intro i hi
        have hib : i ∈ occursPos S b := hoab ▸ hi
        have hb_mem := mem_occursPos.mp hib
        unfold rightExtChar; rw [dite_eq_left (by omega)]
        have hget := congrArg (fun l => l[a.length]?) hb_mem.2
        rw [List.getElem?_eq_getElem (by rw [sub_length hb_mem.1]; exact hlt'),
          List.getElem?_eq_getElem hlt', Option.some.injEq,
          sub_getElem hb_mem.1 hlt'] at hget
        exact hget
      have hsub : rightExts S sentinel a ⊆ {b[a.length]'hlt'} := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_singleton.mpr (hall i hi)
      have hle1 : (rightExts S sentinel a).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (by simp)
      unfold IsRightMaximal at ha; omega
    obtain ⟨ia, hia⟩ : (occursPos S a).Nonempty :=
      Finset.card_pos.mp (by have := card_occursPos_ge_two_of_rightMax ha; omega)
    have hib : ia ∈ occursPos S b := hoab ▸ hia
    rw [← (mem_occursPos.mp hia).2, ← (mem_occursPos.mp hib).2, hlen_eq]
  rcases le_total w₁.length w₂.length with hle | hle
  · exact hsub_eq h1 hocc hle
  · exact (hsub_eq h2 hocc.symm hle).symm

/-- Reversal symmetry of `occursPos` and `endPos`. -/
theorem sub_reverse {S : List ℕ} {i len : ℕ} (h : i + len ≤ S.length) :
    sub S.reverse (S.length - (i + len)) len = (sub S i len).reverse := by
  apply List.ext_getElem
  · simp [sub_length (by simp; omega : S.length - (i + len) + len ≤ S.reverse.length),
      sub_length h]
  · intro j hj1 _
    have hj : j < len := by
      rw [sub_length (by simp; omega)] at hj1; exact hj1
    rw [sub_getElem (by simp; omega) hj, List.getElem_reverse, List.getElem_reverse,
      sub_getElem h (by rw [sub_length h]; omega)]
    congr 1; simp [sub_length h]; omega

theorem mem_occursPos_reverse_iff {S w : List ℕ} {j : ℕ} :
    j ∈ occursPos S.reverse w.reverse ↔
      j + w.length ≤ S.length ∧ (S.length - (j + w.length)) ∈ occursPos S w := by
  simp only [mem_occursPos, List.length_reverse]
  constructor
  · rintro ⟨hle, hsub⟩
    refine ⟨hle, by omega, ?_⟩
    have h1 := sub_reverse (S := S) (i := S.length - (j + w.length)) (len := w.length) (by omega)
    have hidx : S.length - (S.length - (j + w.length) + w.length) = j := by omega
    rw [hidx, hsub] at h1
    exact List.reverse_injective h1.symm
  · rintro ⟨hle, _, hsub⟩
    refine ⟨hle, ?_⟩
    have h1 := sub_reverse (S := S) (i := S.length - (j + w.length)) (len := w.length) (by omega)
    have hidx : S.length - (S.length - (j + w.length) + w.length) = j := by omega
    rw [hidx, hsub] at h1
    exact h1

theorem rightExts_reverse (S : List ℕ) (sentinel : ℕ) (w : List ℕ) :
    rightExts S.reverse sentinel w.reverse = leftExts S sentinel w := by
  ext c
  simp only [rightExts, leftExts, Finset.mem_image, List.length_reverse]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hle, hi⟩ := mem_occursPos_reverse_iff.mp hj
    refine ⟨S.length - (j + w.length), hi, ?_⟩
    unfold leftExtChar rightExtChar
    by_cases hpos : 0 < S.length - (j + w.length)
    · rw [dite_eq_left (by omega), dite_eq_left (by simp; omega), List.getElem_reverse]
      congr 1; omega
    · rw [dite_eq_right (by omega), dite_eq_right (by simp; omega)]
  · rintro ⟨i, hi, rfl⟩
    have hle := (mem_occursPos.mp hi).1
    refine ⟨S.length - (i + w.length), ?_, ?_⟩
    · rw [mem_occursPos_reverse_iff]
      exact ⟨by omega, by convert hi using 1; omega⟩
    · unfold rightExtChar leftExtChar
      by_cases hpos : 0 < i
      · rw [dite_eq_left (by simp; omega), dite_eq_left (by omega), List.getElem_reverse]
        congr 1; omega
      · rw [dite_eq_right (by simp; omega), dite_eq_right (by omega)]

theorem leftExts_reverse (S : List ℕ) (sentinel : ℕ) (w : List ℕ) :
    leftExts S.reverse sentinel w.reverse = rightExts S sentinel w := by
  have h := rightExts_reverse S.reverse sentinel w.reverse
  simpa using h.symm

theorem isMaximal_reverse_iff (S : List ℕ) (sentinel : ℕ) (w : List ℕ) :
    IsMaximal S.reverse sentinel w.reverse ↔ IsMaximal S sentinel w := by
  unfold IsMaximal IsRightMaximal IsLeftMaximal
  rw [rightExts_reverse, leftExts_reverse, and_comm]

/-- Finite set of all substrings of `S`. -/
@[expose] def allSubstrings (S : List ℕ) : Finset (List ℕ) :=
  ((Finset.range (S.length + 1)).product (Finset.range (S.length + 1))).image
    (fun p => sub S p.1 p.2)

theorem mem_allSubstrings_of_occursPos {S w : List ℕ} (h : (occursPos S w).Nonempty) :
    w ∈ allSubstrings S := by
  obtain ⟨i, hi⟩ := h
  have ⟨hle, hsub⟩ := mem_occursPos.mp hi
  exact Finset.mem_image.mpr ⟨(i, w.length), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hsub⟩

/-- Finite set of all maximal substrings of `S` (with respect to `sentinel`). -/
@[expose] def maximalFinset (S : List ℕ) (sentinel : ℕ) : Finset (List ℕ) :=
  (allSubstrings S).filter (IsMaximal S sentinel)

theorem mem_maximalFinset {S : List ℕ} {sentinel : ℕ} {w : List ℕ} :
    w ∈ maximalFinset S sentinel ↔ IsMaximal S sentinel w := by
  unfold maximalFinset
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  intro hm
  exact mem_allSubstrings_of_occursPos
    (Finset.card_pos.mp (by have := card_occursPos_ge_two_of_rightMax hm.1; omega))

end Substrings

end Papers.arxiv_2606_31030.Strings
