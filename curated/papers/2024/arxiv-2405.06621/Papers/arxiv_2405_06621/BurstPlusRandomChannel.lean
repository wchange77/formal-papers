module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, "On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures", arXiv:2405.06621 (v1),
https://arxiv.org/abs/2405.06621v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.StreamingCode.DiagonalEmbedding
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2405_06621.SublinearConstruction

import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Burst-Plus-Random SW Channel and Optimal DE Streaming Rate (`arXiv:2405.06621v1`)

Formalization of Section I/II-B (the $(a, (b, e), w)$-SW channel model, $(a, (b, e), w, \tau)$
streaming codes, and diagonal embedding), Section II-C (Lemma 1 parity-check column criterion),
and Section III Theorem 1 (optimal rate of $(a, (b, e), w, \tau = w - 1)$ streaming codes
constructed via diagonal embedding, tightness against [7] [Bhatnagar–Chakraborty–Kumar ITW 2021],
and Figure 3 periodic pattern showing universal rate optimality for $e \ge b - 1$) of Shobhit
Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, *On Streaming Codes for Simultaneously
Correcting Burst and Random Erasures*, `extended_v1.tex`
(`arXiv:2405.06621v1`, lines 194, 204–212, 232–290, and 303–338).

## Main declarations

* `Papers.arxiv_2405_06621.IsBurstPlusRandomWindowPattern`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomSWChannelPattern`,
  `Papers.arxiv_2405_06621.figOneErasurePattern`,
  `Papers.arxiv_2405_06621.isBurstPlusRandomSWChannelPattern_figOneErasurePattern`,
  `Papers.arxiv_2405_06621.not_isDCSWChannelPattern_figOneErasurePattern`:
  the $(a, (b, e), w)$-SW channel model and the Figure 1 $(2, (3, 1), 5)$-SW erasure witness.
* `Papers.arxiv_2405_06621.IsBurstPlusRandomStreamingCode`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomStreamingCode.mono_τ`,
  `Papers.arxiv_2405_06621.isBurstPlusRandomStreamingCode_diagonalEmbed`,
  `Papers.arxiv_2405_06621.isBurstPlusRandomStreamingCode_diagonalEmbed_of_le_hammingMinDist`,
  `Papers.arxiv_2405_06621.figTwo_diagonalEmbed_codeword`:
  $(a, (b, e), w, \tau)$ streaming codes, diagonal-embedding sufficiency, and Figure 2.
* Lemma 1: parity-check column criterion
  (`isSubsetRecoverableFromCompl_iff_linearIndepOn_col_of_isParityCheckMatrix`, characterizing
  erasure recovery via parity-check columns).
* `Papers.arxiv_2405_06621.burstPlusRandomOptRate`,
  `Papers.arxiv_2405_06621.thmOneErasurePattern`,
  `Papers.arxiv_2405_06621.add_le_of_isBurstPlusRandomStreamingCode_diagonalEmbed`,
  `Papers.arxiv_2405_06621.div_lt_burstPlusRandomOptRate_of_lt`,
  `Papers.arxiv_2405_06621.le_sub_of_isBurstPlusRandomStreamingCode_diagonalEmbed`,
  `Papers.arxiv_2405_06621.rate_le_burstPlusRandomOptRate_of_diagonalEmbed`,
  `Papers.arxiv_2405_06621.eq_and_eq_of_rate_eq_burstPlusRandomOptRate`,
  `Papers.arxiv_2405_06621.isBurstPlusRandomStreamingCode_diagonalEmbed_of_isMDS`,
  `Papers.arxiv_2405_06621.exists_diagonalEmbed_burstPlusRandomStreamingCode_optRate`,
  `Papers.arxiv_2405_06621.exists_primeField_diagonalEmbed_burstPlusRandomStreamingCode_optRate`:
  Theorem 1, $O(w)$
  prime-field achievability, and its parameter-uniqueness corollary ($n = w$, $k = w - (b + e)$).
* `Papers.arxiv_2405_06621.priorBurstPlusRandomUpperBound`,
  `Papers.arxiv_2405_06621.burstPlusRandomOptRate_le_priorBurstPlusRandomUpperBound`,
  `Papers.arxiv_2405_06621.burstPlusRandomOptRate_lt_priorBurstPlusRandomUpperBound`,
  `Papers.arxiv_2405_06621.periodicBurstPlusRandomPattern`,
  `Papers.arxiv_2405_06621.isBurstPlusRandomSWChannelPattern_periodicBurstPlusRandomPattern`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomStreamingCode.mul_le_of_finite`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomStreamingCode.rate_le_burstPlusRandomOptRate`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomStreamingCode.mul_le_of_linear`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomStreamingCode.linear_rate_le_burstPlusRandomOptRate`,
  `Papers.arxiv_2405_06621.IsBurstPlusRandomStreamingCode.universal_optRate_of_le_add_one`:
  comparison against [7], Figure 3, and universal
  rate optimality for $e \ge b - 1$.

## Source correspondence

* `extended_v1.tex` (`arXiv:2405.06621v1`):
  Section I & Fig. 1 (`\label{fig:erasure_pattern_fig}`, lines 194, 204–212),
  Section II-B & Fig. 2 (`\label{fi:DE}`, lines 233–267),
  Section II-C Lemma 1 (`\label{lem:basic}`, lines 283–286),
  Section III Theorem 1 (`\label{thm:streaming_code_rate}`,
  lines 307–323, 337), and Remark & Fig. 3 (`\label{fig:periodic_erasure_pattern_fig}`,
  lines 325–333).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_06621

open PaperLib.InformationTheory
open scoped Matrix

/-! ### 1. The `(a, (b, e), w)`-SW channel model and `(a, (b, e), w, τ)` streaming codes -/

section ChannelAndStreamingCodes

/-- Single-window `(a, (b, e), w)` erasure condition at start time `s : ℕ`: in `Set.Ico s (s + w)`,
`E` is either a burst of length at most `b` plus at most `e` random erasures, or at most `a`
random erasures. -/
def IsBurstPlusRandomWindowPattern (a b e w s : ℕ) (E : Set ℕ) : Prop :=
  (∃ s₀ : ℕ, ((E ∩ Set.Ico s (s + w)) \ Set.Ico s₀ (s₀ + b)).ncard ≤ e) ∨
    (E ∩ Set.Ico s (s + w)).ncard ≤ a

/-- Explicit unfolding equation for `IsBurstPlusRandomWindowPattern`. -/
theorem isBurstPlusRandomWindowPattern_def (a b e w s : ℕ) (E : Set ℕ) :
    IsBurstPlusRandomWindowPattern a b e w s E =
      ((∃ s₀ : ℕ, ((E ∩ Set.Ico s (s + w)) \ Set.Ico s₀ (s₀ + b)).ncard ≤ e) ∨
        (E ∩ Set.Ico s (s + w)).ncard ≤ a) := rfl

@[simp, grind =]
theorem isBurstPlusRandomWindowPattern_iff {a b e w s : ℕ} {E : Set ℕ} :
    IsBurstPlusRandomWindowPattern a b e w s E ↔
      (∃ s₀ : ℕ, ((E ∩ Set.Ico s (s + w)) \ Set.Ico s₀ (s₀ + b)).ncard ≤ e) ∨
        (E ∩ Set.Ico s (s + w)).ncard ≤ a := Iff.rfl

/-- The empty erasure set satisfies `IsBurstPlusRandomWindowPattern a b e w s`. -/
theorem isBurstPlusRandomWindowPattern_empty (a b e w s : ℕ) :
    IsBurstPlusRandomWindowPattern a b e w s ∅ := Or.inr (by simp)

/-- Monotonicity of `IsBurstPlusRandomWindowPattern` in `a`. -/
theorem IsBurstPlusRandomWindowPattern.mono_a {a₁ a₂ b e w s : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomWindowPattern a₁ b e w s E) (ha : a₁ ≤ a₂) :
    IsBurstPlusRandomWindowPattern a₂ b e w s E := h.imp id fun hc ↦ hc.trans ha

/-- Monotonicity of `IsBurstPlusRandomWindowPattern` in `b`. -/
theorem IsBurstPlusRandomWindowPattern.mono_b {a b₁ b₂ e w s : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomWindowPattern a b₁ e w s E) (hb : b₁ ≤ b₂) :
    IsBurstPlusRandomWindowPattern a b₂ e w s E := by
  refine h.imp (fun ⟨s₀, hs₀⟩ ↦ ⟨s₀, ?_⟩) id
  have hsub : (E ∩ Set.Ico s (s + w)) \ Set.Ico s₀ (s₀ + b₂) ⊆
      (E ∩ Set.Ico s (s + w)) \ Set.Ico s₀ (s₀ + b₁) :=
    Set.sdiff_subset_sdiff_right (Set.Ico_subset_Ico_right (Nat.add_le_add_left hb s₀))
  exact (Set.ncard_le_ncard hsub
    (((Set.finite_Ico s (s + w)).subset Set.inter_subset_right).sdiff)).trans hs₀

/-- Monotonicity of `IsBurstPlusRandomWindowPattern` in `e`. -/
theorem IsBurstPlusRandomWindowPattern.mono_e {a b e₁ e₂ w s : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomWindowPattern a b e₁ w s E) (he : e₁ ≤ e₂) :
    IsBurstPlusRandomWindowPattern a b e₂ w s E :=
  h.imp (fun ⟨s₀, hs₀⟩ ↦ ⟨s₀, hs₀.trans he⟩) id

/-- Antitonicity of `IsBurstPlusRandomWindowPattern` in `w`. -/
theorem IsBurstPlusRandomWindowPattern.anti_w {a b e w₁ w₂ s : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomWindowPattern a b e w₂ s E) (hw : w₁ ≤ w₂) :
    IsBurstPlusRandomWindowPattern a b e w₁ s E := by
  have hsub : E ∩ Set.Ico s (s + w₁) ⊆ E ∩ Set.Ico s (s + w₂) :=
    Set.inter_subset_inter_right E (Set.Ico_subset_Ico_right (Nat.add_le_add_left hw s))
  have hfin : (E ∩ Set.Ico s (s + w₂)).Finite :=
    (Set.finite_Ico s (s + w₂)).subset Set.inter_subset_right
  exact h.imp
    (fun ⟨s₀, hs₀⟩ ↦ ⟨s₀,
      (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left hsub) hfin.sdiff).trans hs₀⟩)
    fun hc ↦ (Set.ncard_le_ncard hsub hfin).trans hc

/-- Hereditary closure of `IsBurstPlusRandomWindowPattern` under subsets. -/
theorem IsBurstPlusRandomWindowPattern.subset {a b e w s : ℕ} {E' E : Set ℕ}
    (h : IsBurstPlusRandomWindowPattern a b e w s E) (hsub : E' ⊆ E) :
    IsBurstPlusRandomWindowPattern a b e w s E' := by
  have hinter : E' ∩ Set.Ico s (s + w) ⊆ E ∩ Set.Ico s (s + w) :=
    Set.inter_subset_inter_left _ hsub
  have hfin : (E ∩ Set.Ico s (s + w)).Finite :=
    (Set.finite_Ico s (s + w)).subset Set.inter_subset_right
  exact h.imp
    (fun ⟨s₀, hs₀⟩ ↦ ⟨s₀,
      (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left hinter) hfin.sdiff).trans hs₀⟩)
    fun hc ↦ (Set.ncard_le_ncard hinter hfin).trans hc

/-- When `a ≤ b + e`, any `(a, (b, e), w)` window pattern at `s` has at most `b + e` erasures in
`Set.Ico s (s + w)`. -/
theorem IsBurstPlusRandomWindowPattern.ncard_inter_le {a b e w s : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomWindowPattern a b e w s E) (ha : a ≤ b + e) :
    (E ∩ Set.Ico s (s + w)).ncard ≤ b + e := by
  rcases h with ⟨s₀, hs₀⟩ | hc
  · let W := E ∩ Set.Ico s (s + w)
    have hW_fin : W.Finite := (Set.finite_Ico s (s + w)).subset Set.inter_subset_right
    have hB_card : (Set.Ico s₀ (s₀ + b)).ncard = b := by
      rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left]
    calc W.ncard
        ≤ ((W \ Set.Ico s₀ (s₀ + b)) ∪ Set.Ico s₀ (s₀ + b)).ncard :=
          Set.ncard_le_ncard (Set.subset_sdiff_union W _)
            (hW_fin.sdiff.union (Set.finite_Ico _ _))
      _ ≤ (W \ Set.Ico s₀ (s₀ + b)).ncard + (Set.Ico s₀ (s₀ + b)).ncard := Set.ncard_union_le _ _
      _ ≤ e + b := Nat.add_le_add hs₀ hB_card.le
      _ = b + e := Nat.add_comm e b
  · exact hc.trans ha

/-- Stream-wide `(a, (b, e), w)` sliding-window (SW) channel pattern. -/
def IsBurstPlusRandomSWChannelPattern (a b e w : ℕ) (E : Set ℕ) : Prop :=
  ∀ s : ℕ, IsBurstPlusRandomWindowPattern a b e w s E

/-- Explicit unfolding equation for `IsBurstPlusRandomSWChannelPattern`. -/
theorem isBurstPlusRandomSWChannelPattern_def (a b e w : ℕ) (E : Set ℕ) :
    IsBurstPlusRandomSWChannelPattern a b e w E =
      ∀ s : ℕ, IsBurstPlusRandomWindowPattern a b e w s E := rfl

@[simp, grind =]
theorem isBurstPlusRandomSWChannelPattern_iff {a b e w : ℕ} {E : Set ℕ} :
    IsBurstPlusRandomSWChannelPattern a b e w E ↔
      ∀ s : ℕ, IsBurstPlusRandomWindowPattern a b e w s E := Iff.rfl

/-- The empty erasure set is an admissible `(a, (b, e), w)`-SW channel pattern. -/
theorem isBurstPlusRandomSWChannelPattern_empty (a b e w : ℕ) :
    IsBurstPlusRandomSWChannelPattern a b e w ∅ :=
  fun s ↦ isBurstPlusRandomWindowPattern_empty a b e w s

/-- Monotonicity of `IsBurstPlusRandomSWChannelPattern` in `a`. -/
theorem IsBurstPlusRandomSWChannelPattern.mono_a {a₁ a₂ b e w : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomSWChannelPattern a₁ b e w E) (ha : a₁ ≤ a₂) :
    IsBurstPlusRandomSWChannelPattern a₂ b e w E := fun s ↦ (h s).mono_a ha

/-- Monotonicity of `IsBurstPlusRandomSWChannelPattern` in `b`. -/
theorem IsBurstPlusRandomSWChannelPattern.mono_b {a b₁ b₂ e w : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomSWChannelPattern a b₁ e w E) (hb : b₁ ≤ b₂) :
    IsBurstPlusRandomSWChannelPattern a b₂ e w E := fun s ↦ (h s).mono_b hb

/-- Monotonicity of `IsBurstPlusRandomSWChannelPattern` in `e`. -/
theorem IsBurstPlusRandomSWChannelPattern.mono_e {a b e₁ e₂ w : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomSWChannelPattern a b e₁ w E) (he : e₁ ≤ e₂) :
    IsBurstPlusRandomSWChannelPattern a b e₂ w E := fun s ↦ (h s).mono_e he

/-- Antitonicity of `IsBurstPlusRandomSWChannelPattern` in `w`. -/
theorem IsBurstPlusRandomSWChannelPattern.anti_w {a b e w₁ w₂ : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomSWChannelPattern a b e w₂ E) (hw : w₁ ≤ w₂) :
    IsBurstPlusRandomSWChannelPattern a b e w₁ E := fun s ↦ (h s).anti_w hw

/-- Hereditary closure of `IsBurstPlusRandomSWChannelPattern` under subsets. -/
theorem IsBurstPlusRandomSWChannelPattern.subset {a b e w : ℕ} {E' E : Set ℕ}
    (h : IsBurstPlusRandomSWChannelPattern a b e w E) (hsub : E' ⊆ E) :
    IsBurstPlusRandomSWChannelPattern a b e w E' := fun s ↦ (h s).subset hsub

/-- When `a ≤ b + e`, every window of length `w` in an `(a, (b, e), w)`-SW channel pattern contains
at most `b + e` erasures. -/
theorem IsBurstPlusRandomSWChannelPattern.ncard_inter_le {a b e w : ℕ} {E : Set ℕ}
    (h : IsBurstPlusRandomSWChannelPattern a b e w E) (ha : a ≤ b + e) (s : ℕ) :
    (E ∩ Set.Ico s (s + w)).ncard ≤ b + e := (h s).ncard_inter_le ha

/-- Equivalence of `IsBurstPlusRandomWindowPattern a b 0 (τ + 1) s E` and
`IsDCSWWindowPattern a b τ s E`. -/
theorem isBurstPlusRandomWindowPattern_zero_iff_isDCSWWindowPattern
    (a b τ s : ℕ) (E : Set ℕ) :
    IsBurstPlusRandomWindowPattern a b 0 (τ + 1) s E ↔ IsDCSWWindowPattern a b τ s E := by
  have hIco : Set.Ico s (s + (τ + 1)) = Set.Icc s (s + τ) := by
    ext t; simp only [Set.mem_Ico, Set.mem_Icc]; omega
  rw [isBurstPlusRandomWindowPattern_def, isDCSWWindowPattern_def, hIco]
  refine or_congr (exists_congr fun s₀ ↦ ?_) Iff.rfl
  have hfin : ((E ∩ Set.Icc s (s + τ)) \ Set.Ico s₀ (s₀ + b)).Finite :=
    ((Set.finite_Icc s (s + τ)).subset Set.inter_subset_right).sdiff
  rw [Nat.le_zero, Set.ncard_eq_zero hfin, Set.sdiff_eq_empty]

/-- Equivalence of the `(a, (b, 0), τ + 1)`-SW and `(a, b, τ)` DCSW channel models. -/
theorem isBurstPlusRandomSWChannelPattern_zero_iff_isDCSWChannelPattern
    (a b τ : ℕ) (E : Set ℕ) :
    IsBurstPlusRandomSWChannelPattern a b 0 (τ + 1) E ↔ IsDCSWChannelPattern a b τ E :=
  forall_congr' fun s ↦ isBurstPlusRandomWindowPattern_zero_iff_isDCSWWindowPattern a b τ s E

/-- Every `(a, b, τ)` DCSW channel pattern is an `(a, (b, e), τ + 1)`-SW channel pattern. -/
theorem isBurstPlusRandomSWChannelPattern_of_isDCSWChannelPattern {a b τ : ℕ} (e : ℕ)
    {E : Set ℕ} (h : IsDCSWChannelPattern a b τ E) :
    IsBurstPlusRandomSWChannelPattern a b e (τ + 1) E :=
  ((isBurstPlusRandomSWChannelPattern_zero_iff_isDCSWChannelPattern a b τ E).mpr h).mono_e
    (Nat.zero_le e)

/-- Any global erasure pattern `E` differing from `Set.Ico s₀ (s₀ + b)` by at most `e` finite
erasures is admissible in the `(a, (b, e), w)`-SW channel for all `a` and `w`. -/
theorem isBurstPlusRandomSWChannelPattern_of_ncard_diff_Ico_le (a b e w s₀ : ℕ) {E : Set ℕ}
    (hfin : (E \ Set.Ico s₀ (s₀ + b)).Finite) (hcard : (E \ Set.Ico s₀ (s₀ + b)).ncard ≤ e) :
    IsBurstPlusRandomSWChannelPattern a b e w E := fun _ ↦
  Or.inl ⟨s₀, (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left Set.inter_subset_left) hfin).trans
    hcard⟩

/-- Every contiguous interval `Set.Ico s₀ (s₀ + (b + e))` is an `(a, (b, e), w)`-SW pattern. -/
theorem isBurstPlusRandomSWChannelPattern_Ico (a b e w s₀ : ℕ) :
    IsBurstPlusRandomSWChannelPattern a b e w (Set.Ico s₀ (s₀ + (b + e))) := by
  have hsub : Set.Ico s₀ (s₀ + (b + e)) \ Set.Ico s₀ (s₀ + b) ⊆
      Set.Ico (s₀ + b) (s₀ + b + e) := fun t ⟨ht1, ht2⟩ ↦ by
    simp only [Set.mem_Ico] at ht1 ht2 ⊢; omega
  refine isBurstPlusRandomSWChannelPattern_of_ncard_diff_Ico_le a b e w s₀
    ((Set.finite_Ico _ _).sdiff) ?_
  calc (Set.Ico s₀ (s₀ + (b + e)) \ Set.Ico s₀ (s₀ + b)).ncard
      ≤ (Set.Ico (s₀ + b) (s₀ + b + e)).ncard := Set.ncard_le_ncard hsub (Set.finite_Ico _ _)
    _ = e := by rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Concrete erasure pattern `{0, 1, 2, 4}` of Figure 1 (`\label{fig:erasure_pattern_fig}`,
lines 204–212): the referenced image file `burst_plus_random_eg` is omitted from the source
tarball; `{0, 1, 2, 4}` witnesses the `(2, (3, 1), 5)`-SW pattern separating that channel from
the `(2, 3, 4)`-DCSW channel. -/
def figOneErasurePattern : Set ℕ := {0, 1, 2, 4}

/-- Explicit unfolding equation for `figOneErasurePattern`. -/
theorem figOneErasurePattern_def : figOneErasurePattern = ({0, 1, 2, 4} : Set ℕ) := rfl

/-- **Figure 1 admissibility**: `figOneErasurePattern` is
admissible in the `(2, (3, 1), 5)`-SW channel. -/
theorem isBurstPlusRandomSWChannelPattern_figOneErasurePattern :
    IsBurstPlusRandomSWChannelPattern 2 3 1 5 figOneErasurePattern := by
  have hsub : figOneErasurePattern \ Set.Ico 0 (0 + 3) ⊆ ({4} : Set ℕ) := fun t ⟨ht1, ht2⟩ ↦ by
    simp only [figOneErasurePattern, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Ico] at ht1 ht2 ⊢; omega
  exact isBurstPlusRandomSWChannelPattern_of_ncard_diff_Ico_le 2 3 1 5 0
    ((Set.finite_singleton 4).subset hsub)
    ((Set.ncard_le_ncard hsub (Set.finite_singleton 4)).trans (Set.ncard_singleton 4).le)

/-- **Figure 1 strict separation from the `(2, 3, 4)` DCSW channel**: `figOneErasurePattern` is not
admissible in the `(2, 3, 4)` DCSW channel (`e = 0`, window length `w = 5`). -/
theorem not_isDCSWChannelPattern_figOneErasurePattern :
    ¬ IsDCSWChannelPattern 2 3 4 figOneErasurePattern := by
  intro h
  have h0 := h 0
  have hinter : figOneErasurePattern ∩ Set.Icc 0 (0 + 4) = ({0, 1, 2, 4} : Set ℕ) := by
    ext t
    simp only [figOneErasurePattern, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc]; omega
  rw [isDCSWWindowPattern_def, hinter] at h0
  rcases h0 with ⟨s₀, hs₀⟩ | hcard
  · have hmem0 : (0 : ℕ) ∈ Set.Ico s₀ (s₀ + 3) := hs₀ (by simp)
    have hmem4 : (4 : ℕ) ∈ Set.Ico s₀ (s₀ + 3) := hs₀ (by simp)
    simp only [Set.mem_Ico] at hmem0 hmem4; omega
  · have hcoe : ({0, 1, 2, 4} : Set ℕ) = (({0, 1, 2, 4} : Finset ℕ) : Set ℕ) := by simp
    rw [hcoe, Set.ncard_coe_finset] at hcard
    exact absurd hcard (by decide)

/-- An `(a, (b, e), w, τ)` streaming code is a causal packet-stream encoder that is delay-`τ`
recoverable against every admissible `(a, (b, e), w)`-SW channel erasure pattern. -/
def IsBurstPlusRandomStreamingCode {M X : Type*} (a b e w τ : ℕ)
    (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  IsCausalPacketEncoder enc ∧
    ∀ E : Set ℕ, IsBurstPlusRandomSWChannelPattern a b e w E → IsDelayRecoverable τ E enc

/-- Explicit unfolding equation for `IsBurstPlusRandomStreamingCode`. -/
theorem isBurstPlusRandomStreamingCode_def {M X : Type*} (a b e w τ : ℕ)
    (enc : (ℕ → M) → (ℕ → X)) :
    IsBurstPlusRandomStreamingCode a b e w τ enc =
      (IsCausalPacketEncoder enc ∧
        ∀ E : Set ℕ, IsBurstPlusRandomSWChannelPattern a b e w E → IsDelayRecoverable τ E enc) :=
  rfl

@[simp, grind =]
theorem isBurstPlusRandomStreamingCode_iff {M X : Type*} {a b e w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} :
    IsBurstPlusRandomStreamingCode a b e w τ enc ↔
      IsCausalPacketEncoder enc ∧
        ∀ E : Set ℕ, IsBurstPlusRandomSWChannelPattern a b e w E → IsDelayRecoverable τ E enc :=
  Iff.rfl

/-- Causal-encoder projection of `IsBurstPlusRandomStreamingCode`. -/
theorem IsBurstPlusRandomStreamingCode.causal {M X : Type*} {a b e w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsBurstPlusRandomStreamingCode a b e w τ enc) :
    IsCausalPacketEncoder enc := h.1

/-- Delay-`τ` recoverability projection of `IsBurstPlusRandomStreamingCode`. -/
theorem IsBurstPlusRandomStreamingCode.delayRecoverable {M X : Type*} {a b e w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsBurstPlusRandomStreamingCode a b e w τ enc)
    {E : Set ℕ} (hE : IsBurstPlusRandomSWChannelPattern a b e w E) :
    IsDelayRecoverable τ E enc := h.2 E hE

/-- Monotonicity of `IsBurstPlusRandomStreamingCode` in the decoding delay `τ`. -/
theorem IsBurstPlusRandomStreamingCode.mono_τ {M X : Type*} {a b e w τ₁ τ₂ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsBurstPlusRandomStreamingCode a b e w τ₁ enc)
    (hτ : τ₁ ≤ τ₂) :
    IsBurstPlusRandomStreamingCode a b e w τ₂ enc :=
  ⟨h.1, fun _ hE ↦ (h.2 _ hE).mono_τ hτ⟩

/-- Equivalence of `IsBurstPlusRandomStreamingCode a b 0 (τ + 1) τ` and `IsStreamingCode a b τ`. -/
theorem isBurstPlusRandomStreamingCode_zero_iff_isStreamingCode {M X : Type*} (a b τ : ℕ)
    (enc : (ℕ → M) → (ℕ → X)) :
    IsBurstPlusRandomStreamingCode a b 0 (τ + 1) τ enc ↔ IsStreamingCode a b τ enc := by
  simp only [isBurstPlusRandomStreamingCode_def, isStreamingCode_def,
    isBurstPlusRandomSWChannelPattern_zero_iff_isDCSWChannelPattern]

/-- Every `(a, (b, e), τ + 1, τ)` streaming code is an `(a, b, τ)` streaming code. -/
theorem IsBurstPlusRandomStreamingCode.to_isStreamingCode {M X : Type*} {a b e τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsBurstPlusRandomStreamingCode a b e (τ + 1) τ enc) :
    IsStreamingCode a b τ enc :=
  ⟨h.1, fun E hE ↦ h.2 E (isBurstPlusRandomSWChannelPattern_of_isDCSWChannelPattern e hE)⟩

end ChannelAndStreamingCodes

/-! ### 2. Diagonal embedding, Figure 2, and Lemma 1 -/

section DiagonalEmbeddingAndLemmaOne

/-- **Lemma 1 (`\label{lem:basic}`, Section II-C, lines 283–286)**: for any linear code
`C : TauCeti.LinearCode F ι` with parity-check matrix `H` and any erased coordinate set `E : Set ι`,
`C` recovers `E` from `Eᶜ` iff the columns `{H.col i | i ∈ E}` are linearly independent. -/
theorem isSubsetRecoverableFromCompl_iff_linearIndepOn_col_of_isParityCheckMatrix
    {F ι ρ : Type*} [Field F] [Fintype ι] {C : TauCeti.LinearCode F ι}
    {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (E : Set ι) :
    IsSubsetRecoverableFromCompl C E ↔ LinearIndepOn F H.col E := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hH; subst hH
  exact isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col

/-- Every erasure set `A` with `A.ncard + 1 ≤ (C : Set (ι → F)).hammingMinDist` is recoverable from
`Aᶜ`. -/
theorem isSubsetRecoverableFromCompl_of_ncard_add_one_le_hammingMinDist
    {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {C : TauCeti.LinearCode F ι}
    {A : Set ι} (hA : A.ncard + 1 ≤ (C : Set (ι → F)).hammingMinDist) :
    IsSubsetRecoverableFromCompl C A := by
  rw [isSubsetRecoverableFromCompl_iff_ker]
  intro c hc hcompl; by_contra hc0
  have hsupp : Function.support c ⊆ A := fun i hi ↦ by by_contra hiA; exact hi (hcompl i hiA)
  have hwt : hammingNorm c ≤ A.ncard := by
    rw [TauCeti.hammingNorm_eq_ncard_support]; exact Set.ncard_le_ncard hsupp (Set.toFinite A)
  have hd := Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0; omega

/-- **Diagonal-embedding block-to-streaming sufficiency for the `(a, (b, e), w)`-SW channel**
(Section II-B, line 243): if `C : TauCeti.LinearCode F (Fin n)` with `n ≤ w` recovers from every
`(b, e)` burst-plus-random pattern and every `a`-random pattern, and `σ` is a systematic linear
encoder into `C`, then `diagonalEmbed σ` is an `(a, (b, e), w, w - 1)` streaming code. -/
theorem isBurstPlusRandomStreamingCode_diagonalEmbed {F : Type*} [Field F]
    {a b e w k n : ℕ} {hkn : k ≤ n} (hnw : n ≤ w)
    {C : TauCeti.LinearCode F (Fin n)} {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hbe : IsBurstPlusRandomRecoverable b e C)
    (ha : ∀ A : Set (Fin n), A.ncard ≤ a → IsSubsetRecoverableFromCompl C A)
    (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i) :
    IsBurstPlusRandomStreamingCode a b e w (w - 1) (diagonalEmbed σ) := by
  have hcausal := isCausalPacketEncoder_diagonalEmbed hsys
  have hsys_pkt := isSystematicPacketEncoder_diagonalEmbed hsys
  refine ⟨hcausal, fun E hE ↦ ?_⟩
  rw [isDelayRecoverable_linear_iff]
  intro T u hobs
  suffices h_all : ∀ t ≤ T, u t = 0 ∧ diagonalEmbed σ u t = 0 from (h_all T le_rfl).1
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htT
    suffices hu_t : u t = 0 by
      refine ⟨hu_t, ?_⟩
      have heq0 : diagonalEmbed σ u t = diagonalEmbed σ 0 t := hcausal t u 0 fun s hst ↦ by
        rcases eq_or_lt_of_le hst with rfl | hlt
        · exact hu_t
        · exact (ih s hlt (hlt.le.trans htT)).1
      simpa using heq0
    ext r
    let r' : Fin n := Fin.castLE hkn r
    let d : ℤ := (t : ℤ) - (r.1 : ℤ)
    let c : Fin n → F := diagonalCodeword σ d u
    have hc_mem : c ∈ C := diagonalCodeword_mem hmem d u
    have hcr_eq : u t r = c r' := by
      have h1 := diagonalCodeword_apply_eq_diagonalEmbed σ d u (i := r')
        (by dsimp only [d, r', Fin.val_castLE]; omega)
      rw [show (d + (r'.1 : ℤ)).toNat = t by dsimp only [d, r', Fin.val_castLE]; omega,
        hsys_pkt t u r] at h1
      exact h1.symm
    rw [Pi.zero_apply, hcr_eq]
    have hc_lt : ∀ i : Fin n, i.1 < r.1 → c i = 0 := fun i hi_lt ↦ by
      by_cases hd_i : 0 ≤ d + (i.1 : ℤ)
      · have hs_lt : (d + (i.1 : ℤ)).toNat < t := by dsimp only [d] at hd_i ⊢; omega
        rw [show c i = diagonalCodeword σ d u i from rfl,
          diagonalCodeword_apply_eq_diagonalEmbed σ d u hd_i,
          (ih _ hs_lt (hs_lt.le.trans htT)).2, Pi.zero_apply]
      · push Not at hd_i
        have hi_eq : i = Fin.castLE hkn ⟨i.1, hi_lt.trans r.2⟩ := Fin.ext rfl
        rw [show c i = diagonalCodeword σ d u i from rfl, hi_eq]
        exact diagonalCodeword_apply_castLE_of_lt hsys u hd_i
    let A : Set (Fin n) := {i : Fin n | r.1 ≤ i.1 ∧ t + (i.1 - r.1) ∈ E}
    have hc_compl : ∀ i : Fin n, i ∉ A → c i = 0 := fun i hiA ↦ by
      by_cases hi_lt : i.1 < r.1
      · exact hc_lt i hi_lt
      · have hri : r.1 ≤ i.1 := by omega
        have hnotE : t + (i.1 - r.1) ∉ E := fun hE' ↦ hiA ⟨hri, hE'⟩
        have hle_w : t + (i.1 - r.1) ≤ T + (w - 1) := by have := i.2; omega
        rw [show c i = diagonalCodeword σ d u i from rfl,
          diagonalCodeword_apply_eq_diagonalEmbed σ d u (by dsimp only [d]; omega),
          show (d + (i.1 : ℤ)).toNat = t + (i.1 - r.1) by dsimp only [d]; omega,
          hobs (t + (i.1 - r.1)) hle_w hnotE, Pi.zero_apply]
    let φ : Fin n → ℕ := fun i ↦ t + (i.1 - r.1)
    have hφ_inj : Set.InjOn φ A := fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext (by
      have := hi₁.1; have := hi₂.1; dsimp only [φ] at heq; omega)
    have hrecA : IsSubsetRecoverableFromCompl C A := by
      rcases hE t with ⟨s₀, hs₀⟩ | hcard
      · refine hbe A ⟨r.1 + (s₀ - t), ?_⟩
        have hφ_diff_inj : Set.InjOn φ (A \ burstSet n (r.1 + (s₀ - t)) b) :=
          hφ_inj.mono Set.sdiff_subset
        have hφ_sub : φ '' (A \ burstSet n (r.1 + (s₀ - t)) b) ⊆
            (E ∩ Set.Ico t (t + w)) \ Set.Ico s₀ (s₀ + b) := by
          rintro _ ⟨i, ⟨⟨hri, hiE⟩, hib⟩, rfl⟩
          simp only [mem_burstSet_iff] at hib
          refine ⟨⟨hiE, ?_⟩, ?_⟩ <;> { simp only [Set.mem_Ico, φ]; have := i.2; omega }
        rw [← hφ_diff_inj.ncard_image]
        exact (Set.ncard_le_ncard hφ_sub
          (((Set.finite_Ico t (t + w)).subset Set.inter_subset_right).sdiff)).trans hs₀
      · refine ha A ?_
        have hφ_sub : φ '' A ⊆ E ∩ Set.Ico t (t + w) := by
          rintro _ ⟨i, ⟨hri, hiE⟩, rfl⟩
          refine ⟨hiE, ?_⟩; simp only [Set.mem_Ico, φ]; have := i.2; omega
        rw [← hφ_inj.ncard_image]
        exact (Set.ncard_le_ncard hφ_sub
          ((Set.finite_Ico t (t + w)).subset Set.inter_subset_right)).trans hcard
    rw [hrecA.eq_zero hc_mem hc_compl, Pi.zero_apply]

/-- Minimum-distance specialization of `isBurstPlusRandomStreamingCode_diagonalEmbed`. -/
theorem isBurstPlusRandomStreamingCode_diagonalEmbed_of_le_hammingMinDist
    {F : Type*} [Field F] [DecidableEq F] {a b e w k n : ℕ} {hkn : k ≤ n} (hnw : n ≤ w)
    {C : TauCeti.LinearCode F (Fin n)} {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hbe : IsBurstPlusRandomRecoverable b e C)
    (hd : a + 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i) :
    IsBurstPlusRandomStreamingCode a b e w (w - 1) (diagonalEmbed σ) :=
  isBurstPlusRandomStreamingCode_diagonalEmbed hnw hbe
    (fun _ hA ↦ isSubsetRecoverableFromCompl_of_ncard_add_one_le_hammingMinDist
      ((Nat.add_le_add_right hA 1).trans hd))
    hmem hsys

/-- **Figure 2 (`\label{fi:DE}`, lines 244–267)**: `[6, 3]` diagonal codeword identity. -/
theorem figTwo_diagonalEmbed_codeword {F : Type*} [Semiring F]
    {C : Submodule F (Fin 6 → F)} {σ : (Fin 3 → F) →ₗ[F] (Fin 6 → F)}
    (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin 3 → F) (i : Fin 3), σ m (Fin.castLE (by decide : 3 ≤ 6) i) = m i)
    (u : ℕ → Fin 3 → F) (t : ℕ) :
    (fun i : Fin 6 ↦ diagonalEmbed σ u (t + i.1) i) ∈ C ∧
      diagonalEmbed σ u t 0 = u t 0 ∧
      diagonalEmbed σ u (t + 1) 1 = u (t + 1) 1 ∧
      diagonalEmbed σ u (t + 2) 2 = u (t + 2) 2 := by
  have hsys_pkt := isSystematicPacketEncoder_diagonalEmbed hsys
  exact ⟨diagonalEmbed_add_val_mem hmem u t,
    hsys_pkt t u 0, hsys_pkt (t + 1) u 1, hsys_pkt (t + 2) u 2⟩

end DiagonalEmbeddingAndLemmaOne

/-! ### 3. Section III: Theorem 1 — optimal rate of `(a, (b, e), w, w - 1)` DE streaming codes -/

section TheoremOne

private lemma ncard_range_fin_le {α : Type*} {m : ℕ} (φ : Fin m → α) :
    (Set.range φ).ncard ≤ m := by
  rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

/-- Optimal rate `((w - (b + e) : ℕ) : ℚ) / (w : ℚ)`
(Equation `\label{eq:streaming_code_bound}`). -/
def burstPlusRandomOptRate (w b e : ℕ) : ℚ :=
  ((w - (b + e) : ℕ) : ℚ) / (w : ℚ)

/-- Explicit unfolding equation for `burstPlusRandomOptRate`. -/
theorem burstPlusRandomOptRate_def (w b e : ℕ) :
    burstPlusRandomOptRate w b e = ((w - (b + e) : ℕ) : ℚ) / (w : ℚ) := rfl

/-- Nonnegativity of `burstPlusRandomOptRate`. -/
theorem burstPlusRandomOptRate_nonneg (w b e : ℕ) : 0 ≤ burstPlusRandomOptRate w b e :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `burstPlusRandomOptRate w b e ≤ 1`. -/
theorem burstPlusRandomOptRate_le_one (w b e : ℕ) : burstPlusRandomOptRate w b e ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le w (b + e)) (Nat.cast_nonneg _)

/-- Strict positivity `0 < burstPlusRandomOptRate w b e` when `b + e < w`. -/
theorem burstPlusRandomOptRate_pos {w b e : ℕ} (h : b + e < w) :
    0 < burstPlusRandomOptRate w b e := by
  rw [burstPlusRandomOptRate_def]
  exact div_pos (by exact_mod_cast (show 0 < w - (b + e) by omega))
    (by exact_mod_cast (show 0 < w by omega))

/-- Strict upper bound `burstPlusRandomOptRate w b e < 1` when `0 < b + e` and `0 < w`. -/
theorem burstPlusRandomOptRate_lt_one {w b e : ℕ} (hbe : 0 < b + e) (hw : 0 < w) :
    burstPlusRandomOptRate w b e < 1 := by
  rw [burstPlusRandomOptRate_def, div_lt_one (by exact_mod_cast hw)]
  exact_mod_cast (show w - (b + e) < w by omega)

/-- Any `(b, e)` burst-plus-random recoverable block code `C` of length `n ≥ b + e` has dimension
at most `n - (b + e)` (Theorem 1 proof, line 316). -/
theorem finrank_le_sub_of_isBurstPlusRandomRecoverable {F : Type*} [Field F] {n b e : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (h : IsBurstPlusRandomRecoverable b e C)
    (hle : b + e ≤ n) :
    Module.finrank F C ≤ n - (b + e) := by
  let E : Set (Fin n) := {i : Fin n | i.1 < b + e}
  have hpat : IsBurstPlusRandomPattern n b e E := by
    refine ⟨0, ?_⟩
    let φ : Fin e → Fin n := fun r ↦ ⟨b + r.1, by omega⟩
    have hsub : E \ burstSet n 0 b ⊆ Set.range φ := fun i ⟨hiE, hib⟩ ↦ by
      simp only [E, Set.mem_ofPred_eq, mem_burstSet_iff] at hiE hib
      exact ⟨⟨i.1 - b, by omega⟩, Fin.ext (by dsimp only [φ]; omega)⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_range_fin_le φ)
  have hrec : IsSubsetRecoverableFromCompl C E := h E hpat
  let proj : C →ₗ[F] (Fin (n - (b + e)) → F) :=
    { toFun := fun c i ↦ c.1 ⟨b + e + i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc; rw [LinearMap.mem_ker] at hc; apply Subtype.ext
    refine hrec.eq_zero c.2 fun i hi ↦ ?_
    have hi_ge : b + e ≤ i.1 := by simpa [E] using hi
    have hidx : (⟨b + e + (i.1 - (b + e)), by have := i.2; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp only; omega)
    simpa [proj, hidx] using congr_fun hc ⟨i.1 - (b + e), by have := i.2; omega⟩
  calc Module.finrank F C = Module.finrank F (LinearMap.range proj) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank F (Fin (n - (b + e)) → F) := Submodule.finrank_le _
    _ = n - (b + e) := by simp

/-- **Redundancy necessity for diagonal-embedding streaming codes** (Theorem 1 proof, line 316):
if `1 ≤ k`, `hkn : k ≤ n`, `σ` is systematic, and `diagonalEmbed σ` is an `(a, (b, e), w, τ)`
streaming code, then `k + (b + e) ≤ n`. -/
theorem add_le_of_isBurstPlusRandomStreamingCode_diagonalEmbed {F : Type*} [Ring F] [Nontrivial F]
    {a b e w τ k n : ℕ} (hk : 1 ≤ k) {hkn : k ≤ n}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i)
    (hcode : IsBurstPlusRandomStreamingCode a b e w τ (diagonalEmbed σ)) :
    k + (b + e) ≤ n := by
  by_contra hlt
  let E : Set ℕ := Set.Ico (k - 1) (k - 1 + (b + e))
  have hrec := (isDelayRecoverable_linear_iff τ E (diagonalEmbed σ)).mp
    (hcode.delayRecoverable (isBurstPlusRandomSWChannelPattern_Ico a b e w (k - 1)))
  let i₀ : Fin k := ⟨k - 1, by omega⟩
  let u : ℕ → Fin k → F := fun s i ↦ if s = k - 1 ∧ i = i₀ then 1 else 0
  have hu0 : u (k - 1) = 0 := by
    refine hrec (k - 1) u fun s _ hsE ↦ ?_
    ext r; rw [diagonalEmbed_apply, Pi.zero_apply]
    by_cases hdiag : (s : ℤ) - (r.1 : ℤ) = 0
    · have hs_lt : s < k - 1 := by simp only [E, Set.mem_Ico] at hsE; have := r.2; omega
      have hr_lt : r.1 < k := by omega
      have hr_eq : r = Fin.castLE hkn ⟨r.1, hr_lt⟩ := Fin.ext rfl
      rw [hr_eq, hsys, diagonalMsg_apply_of_nonneg u (by simp)]
      have hto : ((s : ℤ) - ((Fin.castLE hkn ⟨r.1, hr_lt⟩).1 : ℤ) + (r.1 : ℤ)).toNat = s := by simp
      rw [hto]; have hne : s ≠ k - 1 := by omega
      simp [u, hne]
    · have hmsg0 : diagonalMsg ((s : ℤ) - (r.1 : ℤ)) u = 0 := by
        ext i; rw [Pi.zero_apply, diagonalMsg_apply]
        split_ifs with hd
        · dsimp only [u]; rw [ite_eq_right_iff]
          rintro ⟨ht, rfl⟩; exfalso; dsimp only [i₀] at ht hd; omega
        · rfl
      rw [hmsg0, map_zero, Pi.zero_apply]
  have h10 := congr_fun hu0 i₀; simp [u, i₀] at h10

/-- **Case 1 of Theorem 1 (`n < w`, line 318)**: if `0 < b + e`, `n < w`, and `k + (b + e) ≤ n`,
then `(k : ℚ) / (n : ℚ) < burstPlusRandomOptRate w b e`. -/
theorem div_lt_burstPlusRandomOptRate_of_lt {w b e k n : ℕ}
    (hbe : 0 < b + e) (hnw : n < w) (hkn : k + (b + e) ≤ n) :
    (k : ℚ) / (n : ℚ) < burstPlusRandomOptRate w b e := by
  rw [burstPlusRandomOptRate_def, div_lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast (show 0 < w by omega))]
  have hmul : k * w < (w - (b + e)) * n := by
    calc k * w ≤ (n - (b + e)) * w := Nat.mul_le_mul_right w (by omega)
      _ = n * w - (b + e) * w := Nat.sub_mul n (b + e) w
      _ < n * w - (b + e) * n := by
          have h1 : (b + e) * n < (b + e) * w := Nat.mul_lt_mul_of_pos_left hnw hbe
          have h2 : (b + e) * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
          omega
      _ = (w - (b + e)) * n := by rw [Nat.sub_mul, Nat.mul_comm w n]
  exact_mod_cast hmul

/-- The erasure pattern `J = {0} ∪ [w - (b + e) + 1, w)` of Theorem 1 Case 2 (line 319). -/
def thmOneErasurePattern (w b e : ℕ) : Set ℕ :=
  {0} ∪ Set.Ico (w - (b + e) + 1) w

/-- Explicit unfolding equation for `thmOneErasurePattern`. -/
theorem thmOneErasurePattern_def (w b e : ℕ) :
    thmOneErasurePattern w b e = {0} ∪ Set.Ico (w - (b + e) + 1) w := rfl

@[simp, grind =]
theorem mem_thmOneErasurePattern_iff {w b e t : ℕ} :
    t ∈ thmOneErasurePattern w b e ↔ t = 0 ∨ (w - (b + e) + 1 ≤ t ∧ t < w) := by
  simp [thmOneErasurePattern]

/-- Admissibility of `thmOneErasurePattern w b e` in the `(a, (b, e), w)`-SW channel whenever
`1 ≤ e` and `b + e ≤ w` (Theorem 1 proof, line 319). -/
theorem isBurstPlusRandomSWChannelPattern_thmOneErasurePattern (a : ℕ) {w b e : ℕ}
    (he : 1 ≤ e) (hbew : b + e ≤ w) :
    IsBurstPlusRandomSWChannelPattern a b e w (thmOneErasurePattern w b e) := by
  have hsub : thmOneErasurePattern w b e \ Set.Ico (w - b) (w - b + b) ⊆
      insert 0 (Set.Ico (w - (b + e) + 1) (w - b)) := fun t ⟨ht1, ht2⟩ ↦ by
    simp only [mem_thmOneErasurePattern_iff, Set.mem_Ico, Set.mem_insert_iff] at ht1 ht2 ⊢
    rcases ht1 with rfl | ⟨h1, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, by omega⟩
  have hfin : (insert 0 (Set.Ico (w - (b + e) + 1) (w - b))).Finite :=
    (Set.finite_Ico _ _).insert 0
  refine isBurstPlusRandomSWChannelPattern_of_ncard_diff_Ico_le a b e w (w - b)
    (hfin.subset hsub) ?_
  calc (thmOneErasurePattern w b e \ Set.Ico (w - b) (w - b + b)).ncard
      ≤ (insert 0 (Set.Ico (w - (b + e) + 1) (w - b))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (Set.Ico (w - (b + e) + 1) (w - b)).ncard + 1 := Set.ncard_insert_le _ _
    _ = e := by rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]; omega

/-- **Case 2 dimension bound of Theorem 1 (line 319)**: if `1 ≤ e`, `b + e ≤ w`, `hkn : k ≤ n`,
`σ` is systematic, and `diagonalEmbed σ` is an `(a, (b, e), w, w - 1)` streaming code, then
`k ≤ w - (b + e)`. -/
theorem le_sub_of_isBurstPlusRandomStreamingCode_diagonalEmbed {F : Type*} [Ring F] [Nontrivial F]
    {a b e w k n : ℕ} (he : 1 ≤ e) (hbew : b + e ≤ w) {hkn : k ≤ n}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i)
    (hcode : IsBurstPlusRandomStreamingCode a b e w (w - 1) (diagonalEmbed σ)) :
    k ≤ w - (b + e) := by
  by_contra hlt
  let J : Set ℕ := thmOneErasurePattern w b e
  have hrec := (isDelayRecoverable_linear_iff (w - 1) J (diagonalEmbed σ)).mp
    (hcode.delayRecoverable (isBurstPlusRandomSWChannelPattern_thmOneErasurePattern a he hbew))
  let i₀ : Fin k := ⟨0, by omega⟩
  let u : ℕ → Fin k → F := fun s i ↦ if s = 0 ∧ i = i₀ then 1 else 0
  have hu0 : u 0 = 0 := by
    refine hrec 0 u fun s hs hsJ ↦ ?_
    simp only [zero_add] at hs
    simp only [J, mem_thmOneErasurePattern_iff, not_or, not_and, not_lt] at hsJ
    ext r; rw [diagonalEmbed_apply, Pi.zero_apply]
    by_cases hdiag : (s : ℤ) - (r.1 : ℤ) = 0
    · have hr_lt : r.1 < k := by omega
      have hr_eq : r = Fin.castLE hkn ⟨r.1, hr_lt⟩ := Fin.ext rfl
      rw [hr_eq, hsys, diagonalMsg_apply_of_nonneg u (by simp)]
      have hto : ((s : ℤ) - ((Fin.castLE hkn ⟨r.1, hr_lt⟩).1 : ℤ) + (r.1 : ℤ)).toNat = s := by simp
      rw [hto]; have hne : s ≠ 0 := hsJ.1; simp [u, hne]
    · have hmsg0 : diagonalMsg ((s : ℤ) - (r.1 : ℤ)) u = 0 := by
        ext i; rw [Pi.zero_apply, diagonalMsg_apply]
        split_ifs with hd
        · dsimp only [u]; rw [ite_eq_right_iff]
          rintro ⟨ht, rfl⟩; exfalso; dsimp only [i₀] at ht hd; omega
        · rfl
      rw [hmsg0, map_zero, Pi.zero_apply]
  have h10 := congr_fun hu0 i₀; simp [u, i₀] at h10

/-- **Theorem 1 Converse (`\label{thm:streaming_code_rate}`, lines 307–320)**: for any systematic
linear encoder `σ : (Fin k → F) →ₗ[F] (Fin n → F)` (`hkn : k ≤ n`) with `1 ≤ e` and `b + e ≤ w`,
if `diagonalEmbed σ` is an `(a, (b, e), w, w - 1)` streaming code, then
`(k : ℚ) / (n : ℚ) ≤ burstPlusRandomOptRate w b e`. -/
theorem rate_le_burstPlusRandomOptRate_of_diagonalEmbed {F : Type*} [Ring F] [Nontrivial F]
    {a b e w k n : ℕ} (he : 1 ≤ e) (hbew : b + e ≤ w) {hkn : k ≤ n}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i)
    (hcode : IsBurstPlusRandomStreamingCode a b e w (w - 1) (diagonalEmbed σ)) :
    (k : ℚ) / (n : ℚ) ≤ burstPlusRandomOptRate w b e := by
  by_cases hk : k = 0
  · subst hk; simpa using burstPlusRandomOptRate_nonneg w b e
  · have hadd := add_le_of_isBurstPlusRandomStreamingCode_diagonalEmbed
      (Nat.pos_of_ne_zero hk) hsys hcode
    have hle := le_sub_of_isBurstPlusRandomStreamingCode_diagonalEmbed he hbew hsys hcode
    rw [burstPlusRandomOptRate_def, div_le_div_iff₀ (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast (show 0 < w by omega))]
    have hmul : k * w ≤ (w - (b + e)) * n := by
      calc k * w = k * ((w - (b + e)) + (b + e)) := by rw [Nat.sub_add_cancel hbew]
        _ = k * (w - (b + e)) + k * (b + e) := Nat.mul_add k _ _
        _ ≤ k * (w - (b + e)) + (w - (b + e)) * (b + e) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right (b + e) hle) _
        _ = (w - (b + e)) * (k + (b + e)) := by ring
        _ ≤ (w - (b + e)) * n := Nat.mul_le_mul_left _ hadd
    exact_mod_cast hmul

/-- **Theorem 1 Equality Characterization (Section III, line 337)**: if diagonal embedding of a
systematic `[n, k]` code (`hkn : k ≤ n`, `1 ≤ e`, `b + e < w`) yields an `(a, (b, e), w, w - 1)`
streaming code achieving rate `burstPlusRandomOptRate w b e`, then `n = w` and `k = w - (b + e)`. -/
theorem eq_and_eq_of_rate_eq_burstPlusRandomOptRate {F : Type*} [Ring F] [Nontrivial F]
    {a b e w k n : ℕ} (he : 1 ≤ e) (hbew : b + e < w) {hkn : k ≤ n}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i)
    (hcode : IsBurstPlusRandomStreamingCode a b e w (w - 1) (diagonalEmbed σ))
    (hrate : (k : ℚ) / (n : ℚ) = burstPlusRandomOptRate w b e) :
    n = w ∧ k = w - (b + e) := by
  have hpos_rate := burstPlusRandomOptRate_pos hbew
  have hk_ne : k ≠ 0 := fun hk0 ↦ by
    rw [hk0, Nat.cast_zero, zero_div] at hrate; exact hpos_rate.ne hrate
  have hadd := add_le_of_isBurstPlusRandomStreamingCode_diagonalEmbed
    (Nat.pos_of_ne_zero hk_ne) hsys hcode
  have hle := le_sub_of_isBurstPlusRandomStreamingCode_diagonalEmbed he hbew.le hsys hcode
  rw [burstPlusRandomOptRate_def, div_eq_div_iff (by exact_mod_cast (show n ≠ 0 by omega))
    (by exact_mod_cast (show w ≠ 0 by omega))] at hrate
  have hmul_eq : k * w = (w - (b + e)) * n := by exact_mod_cast hrate
  have hchain1 : k * w = k * (w - (b + e)) + k * (b + e) := by
    calc k * w = k * ((w - (b + e)) + (b + e)) := by rw [Nat.sub_add_cancel hbew.le]
      _ = k * (w - (b + e)) + k * (b + e) := Nat.mul_add k _ _
  have hchain2 : k * (w - (b + e)) + (w - (b + e)) * (b + e) = (w - (b + e)) * (k + (b + e)) := by
    ring
  have hle1 : k * (b + e) ≤ (w - (b + e)) * (b + e) := Nat.mul_le_mul_right (b + e) hle
  have hle2 : (w - (b + e)) * (k + (b + e)) ≤ (w - (b + e)) * n := Nat.mul_le_mul_left _ hadd
  have heq1 : k * (b + e) = (w - (b + e)) * (b + e) := by omega
  have heq2 : (w - (b + e)) * (k + (b + e)) = (w - (b + e)) * n := by omega
  have hk_eq : k = w - (b + e) := Nat.eq_of_mul_eq_mul_right (by omega) heq1
  have hn_eq : k + (b + e) = n := Nat.eq_of_mul_eq_mul_left (by omega) heq2
  exact ⟨by omega, hk_eq⟩

/-- Every `(b, e)` burst-plus-random erasure pattern `E : Set (Fin n)` has `E.ncard ≤ b + e`. -/
theorem IsBurstPlusRandomPattern.ncard_le {n b e : ℕ} {E : Set (Fin n)}
    (h : IsBurstPlusRandomPattern n b e E) : E.ncard ≤ b + e := by
  obtain ⟨i₀, hi₀⟩ := h
  have hburst : (burstSet n i₀ b).ncard ≤ b := by
    let φ : Fin n → ℕ := fun i ↦ i.1 - i₀
    have hφ_inj : Set.InjOn φ (burstSet n i₀ b) := fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext (by
      simp only [mem_burstSet_iff] at hi₁ hi₂; dsimp only [φ] at heq; omega)
    have hφ_sub : φ '' burstSet n i₀ b ⊆ (Finset.range b : Set ℕ) := by
      rintro _ ⟨i, hi, rfl⟩
      simp only [mem_burstSet_iff] at hi; simp only [Finset.coe_range, Set.mem_Iio, φ]; omega
    rw [← hφ_inj.ncard_image]
    exact (Set.ncard_le_ncard hφ_sub (Finset.finite_toSet _)).trans
      (by rw [Set.ncard_coe_finset, Finset.card_range])
  calc E.ncard
      ≤ ((E \ burstSet n i₀ b) ∪ burstSet n i₀ b).ncard :=
        Set.ncard_le_ncard (Set.subset_sdiff_union E _) (Set.toFinite _)
    _ ≤ (E \ burstSet n i₀ b).ncard + (burstSet n i₀ b).ncard := Set.ncard_union_le _ _
    _ ≤ e + b := Nat.add_le_add hi₀ hburst
    _ = b + e := Nat.add_comm e b

/-- **Theorem 1 Achievability via MDS Diagonal Embedding (line 321)**: for any MDS linear code
`C : TauCeti.LinearCode F (Fin w)` of dimension `w - (b + e)` (`b + e < w`, `a ≤ b + e`), diagonal
embedding of the systematic encoder of `C` yields an `(a, (b, e), w, w - 1)` streaming code of rate
`burstPlusRandomOptRate w b e`. -/
theorem isBurstPlusRandomStreamingCode_diagonalEmbed_of_isMDS
    {F : Type*} [Field F] [DecidableEq F] {a b e w : ℕ} (ha : a ≤ b + e) (hbew : b + e < w)
    {C : TauCeti.LinearCode F (Fin w)} (hmds : TauCeti.IsMDS C)
    (hdim : Module.finrank F C = w - (b + e)) :
    ∃ hrec : IsSubsetRecoverableFromCompl C {i : Fin w | w - (b + e) ≤ i.1},
      IsBurstPlusRandomStreamingCode a b e w (w - 1)
        (diagonalEmbed (systematicScalarEncoder (Nat.sub_le w (b + e)) hdim.ge hrec)) ∧
      ((w - (b + e) : ℕ) : ℚ) / (w : ℚ) = burstPlusRandomOptRate w b e := by
  have hd : (C : Set (Fin w → F)).hammingMinDist = b + e + 1 := by
    rw [hmds.hammingMinDist_eq, Fintype.card_fin, hdim]; omega
  have hrec_all : ∀ E : Set (Fin w), E.ncard ≤ b + e → IsSubsetRecoverableFromCompl C E :=
    fun _ hE ↦ isSubsetRecoverableFromCompl_of_ncard_add_one_le_hammingMinDist (by rw [hd]; omega)
  let φ : Fin (b + e) → Fin w := fun r ↦ ⟨w - (b + e) + r.1, by omega⟩
  have hsub : ({i : Fin w | w - (b + e) ≤ i.1} : Set (Fin w)) ⊆ Set.range φ := fun i hi ↦
    ⟨⟨i.1 - (w - (b + e)), by simp only [Set.mem_ofPred_eq] at hi; have := i.2; omega⟩,
      Fin.ext (by simp only [Set.mem_ofPred_eq] at hi; dsimp only [φ]; omega)⟩
  have hrec : IsSubsetRecoverableFromCompl C {i : Fin w | w - (b + e) ≤ i.1} :=
    hrec_all _ ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_range_fin_le φ))
  exact ⟨hrec, isBurstPlusRandomStreamingCode_diagonalEmbed le_rfl
    (fun E hE ↦ hrec_all E hE.ncard_le) (fun A hA ↦ hrec_all A (hA.trans ha))
    (systematicScalarEncoder_mem _ _ _) (systematicScalarEncoder_apply_castLE _ _ _), rfl⟩

/-- **Theorem 1 Explicit MDS Achievability (`O(w)` field size, lines 196, 321, 338)**:
over any field `F` with `(w : ENat) ≤ ENat.card F`, when `a ≤ b + e` and `b + e < w`, there exists
a systematic linear block encoder `σ : (Fin (w - (b + e)) → F) →ₗ[F] (Fin w → F)` whose diagonal
embedding `diagonalEmbed σ` is a causal, systematic `(a, (b, e), w, w - 1)` streaming code
achieving rate `burstPlusRandomOptRate w b e`. -/
theorem exists_diagonalEmbed_burstPlusRandomStreamingCode_optRate
    {F : Type*} [Field F] {a b e w : ℕ} (ha : a ≤ b + e) (hbew : b + e < w)
    (hcard : (w : ENat) ≤ ENat.card F) :
    ∃ σ : (Fin (w - (b + e)) → F) →ₗ[F] (Fin w → F),
      (∀ (m : Fin (w - (b + e)) → F) (i : Fin (w - (b + e))),
        σ m (Fin.castLE (Nat.sub_le w (b + e)) i) = m i) ∧
      IsCausalPacketEncoder (diagonalEmbed σ) ∧
      IsSystematicPacketEncoder (Nat.sub_le w (b + e)) (diagonalEmbed σ) ∧
      IsBurstPlusRandomStreamingCode a b e w (w - 1) (diagonalEmbed σ) ∧
      ((w - (b + e) : ℕ) : ℚ) / (w : ℚ) = burstPlusRandomOptRate w b e := by
  have hα_nonempty : Nonempty (Fin (w - 1) ↪ F) := by
    rcases finite_or_infinite F with _ | _
    · let _ := Fintype.ofFinite F
      rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hcard
      exact ⟨(Fin.castLEEmb (by omega : w - 1 ≤ Fintype.card F)).trans
        (Fintype.equivFin F).symm.toEmbedding⟩
    · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding F)⟩
  obtain ⟨emb⟩ := hα_nonempty
  let emb' : Fin ((b + e) + ((w - 1) - (b + e))) ↪ F :=
    (finCongr (by omega)).toEmbedding.trans emb
  let M : Matrix (Fin (b + e)) (Fin ((w - 1) + 1 - (b + e))) F :=
    (PaperLib.Matrix.explicitSuperregularMatrix emb').reindex (Equiv.refl (Fin (b + e)))
      (finCongr (by omega : ((w - 1) - (b + e)) + 1 = (w - 1) + 1 - (b + e)))
  have hM : PaperLib.Matrix.IsTotallyNonsingular M :=
    (PaperLib.Matrix.isTotallyNonsingular_explicitSuperregularMatrix emb').reindex _ _
  have hbe_le : b + e ≤ w - 1 := by omega
  let H : Matrix (Fin (b + e)) (Fin w) F :=
    (eqBurstParityCheck hbe_le M).submatrix id (finCongr (by omega : w = (w - 1) + 1))
  have hrec_all : ∀ s : Set (Fin w), s.ncard ≤ b + e →
      IsSubsetRecoverableFromCompl H.checkedBy s := by
    intro s hs; rw [isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col]
    let e_w : Fin w ≃ Fin ((w - 1) + 1) := finCongr (by omega)
    have hli := (isSubsetRecoverableFromCompl_checkedBy_iff_linearIndepOn_col).mp
      (isSubsetRecoverableFromCompl_checkedBy_eqBurstParityCheck hbe_le hM (s := e_w '' s)
        (by rwa [Set.ncard_image_of_injective s e_w.injective]))
    exact hli.comp_of_image e_w.injective.injOn
  let φ : Fin (b + e) → Fin w := fun r ↦ ⟨w - (b + e) + r.1, by omega⟩
  have hsub : ({i : Fin w | w - (b + e) ≤ i.1} : Set (Fin w)) ⊆ Set.range φ := fun i hi ↦
    ⟨⟨i.1 - (w - (b + e)), by simp only [Set.mem_ofPred_eq] at hi; have := i.2; omega⟩,
      Fin.ext (by simp only [Set.mem_ofPred_eq] at hi; dsimp only [φ]; omega)⟩
  have htail_card : ({i : Fin w | w - (b + e) ≤ i.1} : Set (Fin w)).ncard ≤ b + e :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_range_fin_le φ)
  let σ := systematicScalarEncoder (Nat.sub_le w (b + e)) (sub_le_finrank_checkedBy H)
    (hrec_all _ htail_card)
  exact ⟨σ, systematicScalarEncoder_apply_castLE _ _ _,
    isCausalPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _),
    isSystematicPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _),
    isBurstPlusRandomStreamingCode_diagonalEmbed le_rfl
      (fun E hE ↦ hrec_all E hE.ncard_le) (fun A hA ↦ hrec_all A (hA.trans ha))
      (systematicScalarEncoder_mem _ _ _) (systematicScalarEncoder_apply_castLE _ _ _), rfl⟩

/-- **Theorem 1 Explicit $O(w)$ Prime-Field Achievability (Section III, line 338)**:
whenever `a ≤ b + e` and `b + e < w`, Bertrand's postulate gives a prime field `F` with
`w ≤ Fintype.card F ≤ 2 * w` and a systematic linear encoder `σ` whose diagonal embedding is a
causal, systematic `(a, (b, e), w, w - 1)` streaming code of optimal rate
`burstPlusRandomOptRate w b e`. -/
theorem exists_primeField_diagonalEmbed_burstPlusRandomStreamingCode_optRate
    {a b e w : ℕ} (ha : a ≤ b + e) (hbew : b + e < w) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Nat.Prime (Fintype.card F) ∧
      w ≤ Fintype.card F ∧
      Fintype.card F ≤ 2 * w ∧
      ∃ σ : (Fin (w - (b + e)) → F) →ₗ[F] (Fin w → F),
        (∀ (m : Fin (w - (b + e)) → F) (i : Fin (w - (b + e))),
          σ m (Fin.castLE (Nat.sub_le w (b + e)) i) = m i) ∧
        IsCausalPacketEncoder (diagonalEmbed σ) ∧
        IsSystematicPacketEncoder (Nat.sub_le w (b + e)) (diagonalEmbed σ) ∧
        IsBurstPlusRandomStreamingCode a b e w (w - 1) (diagonalEmbed σ) ∧
        ((w - (b + e) : ℕ) : ℚ) / (w : ℚ) = burstPlusRandomOptRate w b e := by
  obtain ⟨p, hp_prime, hwp, hp2w⟩ : ∃ p : ℕ, Nat.Prime p ∧ w ≤ p ∧ p ≤ 2 * w := by
    rcases le_or_gt w 1 with hw1 | hw2
    · exact ⟨2, Nat.prime_two, by omega, by omega⟩
    · obtain ⟨p, hp_prime, _, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (w - 1) (by omega)
      exact ⟨p, hp_prime, by omega, by omega⟩
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hcard : (w : ENat) ≤ ENat.card (ZMod p) := by
    rw [ENat.card_eq_coe_fintype_card, ZMod.card, Nat.cast_le]
    exact hwp
  obtain ⟨σ, hsys, hcaus, hsyspkt, hcode, hrate⟩ :=
    exists_diagonalEmbed_burstPlusRandomStreamingCode_optRate (F := ZMod p) ha hbew hcard
  refine ⟨ZMod p, inferInstance, inferInstance, by rwa [ZMod.card], by simpa [ZMod.card] using hwp,
    by simpa [ZMod.card] using hp2w, σ, hsys, hcaus, hsyspkt, hcode, hrate⟩

end TheoremOne

/-! ### 4. Remark after Theorem 1, comparison with [7], and Figure 3 periodic erasure pattern -/

section RemarkAndPeriodicPattern

/-- Rate upper bound `(w - a) / (w - a + b + e + e / m)` with `m = ⌈(w - (b + e)) / (b + e - a)⌉`
derived in [7] (Bhatnagar–Chakraborty–Kumar ITW 2021; Section III Remark, line 325). -/
def priorBurstPlusRandomUpperBound (w a b e : ℕ) : ℚ :=
  ((w - a : ℕ) : ℚ) /
    (((w - a + b + e : ℕ) : ℚ) + (e : ℚ) / (ceilDiv (w - (b + e)) (b + e - a) : ℚ))

/-- Explicit unfolding equation for `priorBurstPlusRandomUpperBound`. -/
theorem priorBurstPlusRandomUpperBound_def (w a b e : ℕ) :
    priorBurstPlusRandomUpperBound w a b e =
      ((w - a : ℕ) : ℚ) /
        (((w - a + b + e : ℕ) : ℚ) + (e : ℚ) / (ceilDiv (w - (b + e)) (b + e - a) : ℚ)) := rfl

private lemma priorBurstPlusRandomUpperBound_cross_sub {w a b e : ℕ}
    (ha : a < b + e) (hbew : b + e < w) :
    ((b + e - a : ℕ) : ℚ) * (b : ℚ) ≤
      ((w - a : ℕ) : ℚ) * (w : ℚ) -
        ((w - (b + e) : ℕ) : ℚ) *
          (((w - a + b + e : ℕ) : ℚ) +
            (e : ℚ) / (ceilDiv (w - (b + e)) (b + e - a) : ℚ)) := by
  let k := w - (b + e); let d := b + e - a; let m := ceilDiv k d
  have hk_pos : 0 < k := by dsimp only [k]; omega
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast ceilDiv_pos hk_pos hd_pos
  have hkm : k ≤ d * m := le_mul_ceilDiv hd_pos
  have hw_eq : (w : ℚ) = (k : ℚ) + (b : ℚ) + (e : ℚ) := by
    exact_mod_cast (show w = k + b + e by dsimp only [k]; omega)
  have hwa_eq : ((w - a : ℕ) : ℚ) = (k : ℚ) + (d : ℚ) := by
    exact_mod_cast (show w - a = k + d by dsimp only [k, d]; omega)
  have hwabe_eq : ((w - a + b + e : ℕ) : ℚ) = (k : ℚ) + (d : ℚ) + (b : ℚ) + (e : ℚ) := by
    exact_mod_cast (show w - a + b + e = k + d + b + e by dsimp only [k, d]; omega)
  have hke_le : (k : ℚ) * ((e : ℚ) / (m : ℚ)) ≤ (d : ℚ) * (e : ℚ) := by
    rw [mul_div_assoc', div_le_iff₀ hm_q]
    exact_mod_cast (calc k * e ≤ (d * m) * e := Nat.mul_le_mul_right e hkm
      _ = d * e * m := by ring)
  change (d : ℚ) * (b : ℚ) ≤
    ((w - a : ℕ) : ℚ) * (w : ℚ) - (k : ℚ) * (((w - a + b + e : ℕ) : ℚ) + (e : ℚ) / (m : ℚ))
  rw [hw_eq, hwa_eq, hwabe_eq]; linarith

/-- **Comparison with the bound of [7] (line 325)**: whenever `a < b + e` and `b + e < w`,
`burstPlusRandomOptRate w b e ≤ priorBurstPlusRandomUpperBound w a b e`. -/
theorem burstPlusRandomOptRate_le_priorBurstPlusRandomUpperBound {w a b e : ℕ}
    (ha : a < b + e) (hbew : b + e < w) :
    burstPlusRandomOptRate w b e ≤ priorBurstPlusRandomUpperBound w a b e := by
  have hm_q : (0 : ℚ) < (ceilDiv (w - (b + e)) (b + e - a) : ℚ) := by
    exact_mod_cast ceilDiv_pos (by omega) (by omega)
  have hw_q : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (show 0 < w by omega)
  have hden_pos : (0 : ℚ) <
      ((w - a + b + e : ℕ) : ℚ) + (e : ℚ) / (ceilDiv (w - (b + e)) (b + e - a) : ℚ) :=
    add_pos_of_pos_of_nonneg (by exact_mod_cast (show 0 < w - a + b + e by omega))
      (div_nonneg (Nat.cast_nonneg e) hm_q.le)
  rw [burstPlusRandomOptRate_def, priorBurstPlusRandomUpperBound_def, div_le_div_iff₀ hw_q hden_pos]
  have hcross := priorBurstPlusRandomUpperBound_cross_sub ha hbew
  have hdb : (0 : ℚ) ≤ ((b + e - a : ℕ) : ℚ) * (b : ℚ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- **Strict tightness against the bound of [7] (line 325)**: whenever `0 < b`, `a < b + e`, and
`b + e < w`, `burstPlusRandomOptRate w b e < priorBurstPlusRandomUpperBound w a b e`. -/
theorem burstPlusRandomOptRate_lt_priorBurstPlusRandomUpperBound {w a b e : ℕ}
    (hb : 0 < b) (ha : a < b + e) (hbew : b + e < w) :
    burstPlusRandomOptRate w b e < priorBurstPlusRandomUpperBound w a b e := by
  have hm_q : (0 : ℚ) < (ceilDiv (w - (b + e)) (b + e - a) : ℚ) := by
    exact_mod_cast ceilDiv_pos (by omega) (by omega)
  have hw_q : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (show 0 < w by omega)
  have hden_pos : (0 : ℚ) <
      ((w - a + b + e : ℕ) : ℚ) + (e : ℚ) / (ceilDiv (w - (b + e)) (b + e - a) : ℚ) :=
    add_pos_of_pos_of_nonneg (by exact_mod_cast (show 0 < w - a + b + e by omega))
      (div_nonneg (Nat.cast_nonneg e) hm_q.le)
  rw [burstPlusRandomOptRate_def, priorBurstPlusRandomUpperBound_def, div_lt_div_iff₀ hw_q hden_pos]
  have hcross := priorBurstPlusRandomUpperBound_cross_sub ha hbew
  have hdb : (0 : ℚ) < ((b + e - a : ℕ) : ℚ) * (b : ℚ) :=
    mul_pos (by exact_mod_cast (show 0 < b + e - a by omega)) (by exact_mod_cast hb)
  linarith

/-- Periodic burst-plus-random erasure pattern of period `w` erasing the first `b + e` time slots
of each period (Figure 3, lines 325–333). -/
def periodicBurstPlusRandomPattern (w b e : ℕ) : Set ℕ :=
  {t : ℕ | t % w < b + e}

/-- Explicit unfolding equation for `periodicBurstPlusRandomPattern`. -/
theorem periodicBurstPlusRandomPattern_def (w b e : ℕ) :
    periodicBurstPlusRandomPattern w b e = {t : ℕ | t % w < b + e} := rfl

@[simp, grind =]
theorem mem_periodicBurstPlusRandomPattern_iff {w b e t : ℕ} :
    t ∈ periodicBurstPlusRandomPattern w b e ↔ t % w < b + e := Iff.rfl

private lemma eq_of_mem_Ico_of_mod_eq {s w x y : ℕ} (hx : x ∈ Set.Ico s (s + w))
    (hy : y ∈ Set.Ico s (s + w)) (hmod : x % w = y % w) : x = y := by
  simp only [Set.mem_Ico] at hx hy
  by_cases hxy : x ≤ y
  · have h0 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hxy).mp hmod) (by omega)
    omega
  · have h0 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' (by omega)).mp hmod.symm) (by omega)
    omega

/-- Every window `Set.Ico s (s + w)` (`b + e ≤ w`) contains `b + e` erasures of
`periodicBurstPlusRandomPattern w b e`. -/
theorem ncard_periodicBurstPlusRandomPattern_inter_Ico {w b e : ℕ} (hbew : b + e ≤ w) (s : ℕ) :
    (periodicBurstPlusRandomPattern w b e ∩ Set.Ico s (s + w)).ncard = b + e := by
  by_cases hbe0 : b + e = 0
  · have hemp : periodicBurstPlusRandomPattern w b e ∩ Set.Ico s (s + w) = ∅ := by
      ext t; simp [periodicBurstPlusRandomPattern, hbe0]
    rw [hemp, Set.ncard_empty, hbe0]
  · have hw_pos : 0 < w := by omega
    have hmod_lt : s % w < w := Nat.mod_lt s hw_pos
    have hs_div := Nat.div_add_mod s w
    let φ : Fin (b + e) → ℕ :=
      fun r ↦ if r.1 < s % w then w * (s / w + 1) + r.1 else w * (s / w) + r.1
    have hφ_mem : ∀ r : Fin (b + e), φ r ∈ Set.Ico s (s + w) := fun r ↦ by
      have hr : r.1 < w := lt_of_lt_of_le r.2 hbew
      dsimp only [φ]; split_ifs
      · simp only [Set.mem_Ico]; rw [Nat.mul_add, Nat.mul_one]; omega
      · simp only [Set.mem_Ico]; omega
    have hφ_mod : ∀ r : Fin (b + e), (φ r) % w = r.1 := fun r ↦ by
      have hr : r.1 < w := lt_of_lt_of_le r.2 hbew
      dsimp only [φ]; split_ifs <;> rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hφ_inj : Function.Injective φ := fun r₁ r₂ heq ↦ Fin.ext (by
      have := congrArg (· % w) heq; rwa [hφ_mod, hφ_mod] at this)
    have hrange : Set.range φ = periodicBurstPlusRandomPattern w b e ∩ Set.Ico s (s + w) := by
      ext t; simp only [Set.mem_range, Set.mem_inter_iff, mem_periodicBurstPlusRandomPattern_iff]
      refine ⟨fun ⟨r, hr⟩ ↦ ⟨hr ▸ (hφ_mod r).symm ▸ r.2, hr ▸ hφ_mem r⟩, fun ⟨ht_mod, htIco⟩ ↦
        ⟨⟨t % w, ht_mod⟩, eq_of_mem_Ico_of_mod_eq (hφ_mem ⟨t % w, ht_mod⟩) htIco (hφ_mod _)⟩⟩
    rw [← hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_fin]

/-- **Figure 3 Admissibility (`\label{fig:periodic_erasure_pattern_fig}`, lines 325–333)**: when
`b ≤ e + 1` (i.e. `e ≥ b - 1`) and `b + e ≤ w`, `periodicBurstPlusRandomPattern w b e` is
admissible in the `(a, (b, e), w)`-SW channel for every `a`. -/
theorem isBurstPlusRandomSWChannelPattern_periodicBurstPlusRandomPattern (a : ℕ) {w b e : ℕ}
    (hbe : b ≤ e + 1) (hbew : b + e ≤ w) :
    IsBurstPlusRandomSWChannelPattern a b e w (periodicBurstPlusRandomPattern w b e) := by
  intro s; left
  have hEW_fin : (periodicBurstPlusRandomPattern w b e ∩ Set.Ico s (s + w)).Finite :=
    (Set.finite_Ico s (s + w)).subset Set.inter_subset_right
  have hEW_card := ncard_periodicBurstPlusRandomPattern_inter_Ico hbew s
  by_cases hb0 : b = 0
  · refine ⟨s, ?_⟩; subst hb0; simpa using hEW_card.le
  · have hw_pos : 0 < w := by omega
    have hmod_lt : s % w < w := Nat.mod_lt s hw_pos
    have hdiv := Nat.div_add_mod s w
    suffices hburst : ∃ s₀ : ℕ,
        Set.Ico s₀ (s₀ + b) ⊆ periodicBurstPlusRandomPattern w b e ∩ Set.Ico s (s + w) by
      obtain ⟨s₀, hs₀⟩ := hburst; refine ⟨s₀, ?_⟩
      have hB_card : (Set.Ico s₀ (s₀ + b)).ncard = b := by
        rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left]
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hs₀ hEW_fin
      rw [hB_card, hEW_card] at hadd; omega
    by_cases hse : s % w ≤ e
    · refine ⟨s, fun t ht ↦ ?_⟩; simp only [Set.mem_Ico] at ht
      refine ⟨?_, ht.1, by omega⟩; simp only [mem_periodicBurstPlusRandomPattern_iff]
      have ht_eq : t = w * (s / w) + (s % w + (t - s)) := by omega
      rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    · refine ⟨s + (w - s % w), fun t ht ↦ ?_⟩; simp only [Set.mem_Ico] at ht
      refine ⟨?_, by omega, by omega⟩; simp only [mem_periodicBurstPlusRandomPattern_iff]
      have ht_eq : t = w * (s / w + 1) + (t - (s + (w - s % w))) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega

private lemma mul_le_of_forall_horizon_shift {x y c : ℕ}
    (h : ∀ M : ℕ, M * x ≤ (M + c) * y) : x ≤ y := by
  by_contra hlt; have hM := h (c * y + 1)
  have h1 : (c * y + 1) * (y + 1) ≤ (c * y + 1) * x :=
    Nat.mul_le_mul_left (c * y + 1) (by omega)
  have h2 : (c * y + 1 + c) * y < (c * y + 1) * (y + 1) := by
    calc (c * y + 1 + c) * y = (c * y + 1) * y + c * y := by ring
      _ < (c * y + 1) * y + (c * y + 1) := by omega
      _ = (c * y + 1) * (y + 1) := by ring
  omega

private lemma periodicBurstPlusRandom_windowEval_injective {A : Type*} {k n a b e w τ : ℕ}
    (a₀ : A) (hbe : b ≤ e + 1) (hbew : b + e ≤ w) (hw : 0 < w)
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)}
    (hcode : IsBurstPlusRandomStreamingCode a b e w τ enc) (M : ℕ) :
    Function.Injective (fun (v : Fin (M * w) → Fin k → A)
      (p : Fin (M + (τ / w + 1)) × Fin (w - (b + e))) ↦
      enc (fun t ↦ if h : t < M * w then v ⟨t, h⟩ else fun _ ↦ a₀)
        (p.1.1 * w + (b + e) + p.2.1)) := by
  have hrec := hcode.delayRecoverable
    (isBurstPlusRandomSWChannelPattern_periodicBurstPlusRandomPattern a hbe hbew)
  intro v₁ v₂ hEq; ext t i
  let ext₁ : ℕ → Fin k → A := fun s ↦ if h : s < M * w then v₁ ⟨s, h⟩ else fun _ ↦ a₀
  let ext₂ : ℕ → Fin k → A := fun s ↦ if h : s < M * w then v₂ ⟨s, h⟩ else fun _ ↦ a₀
  have ht_eq : ext₁ t.1 = ext₂ t.1 := by
    refine hrec t.1 ext₁ ext₂ fun s hs hsE ↦ ?_
    have hs_bound : s < w * (M + (τ / w + 1)) := by
      have ht_lt : t.1 < M * w := t.2
      have hτ_lt : τ < w * (τ / w + 1) := by
        have hdiv := Nat.div_add_mod τ w; have hmod := Nat.mod_lt τ hw
        rw [Nat.mul_add, Nat.mul_one]; omega
      calc s ≤ t.1 + τ := hs
        _ < M * w + w * (τ / w + 1) := by omega
        _ = w * (M + (τ / w + 1)) := by ring
    have hm_lt : s / w < M + (τ / w + 1) := Nat.div_lt_of_lt_mul hs_bound
    have hs_not_lt : ¬ s % w < b + e := hsE
    have hs_mod : s % w < w := Nat.mod_lt s hw
    have hr_lt : s % w - (b + e) < w - (b + e) := by omega
    have hval := congr_fun hEq (⟨s / w, hm_lt⟩, ⟨s % w - (b + e), hr_lt⟩)
    have hslot : (s / w) * w + (b + e) + (s % w - (b + e)) = s := by
      have hdm : (s / w) * w + s % w = s := by simpa [Nat.mul_comm] using Nat.div_add_mod s w
      omega
    dsimp only at hval; rwa [hslot] at hval
  have ht_lt : t.1 < M * w := t.2
  simp only [ext₁, ext₂, ht_lt, ↓reduceDIte] at ht_eq; exact congr_fun ht_eq i

/-- **Universal rate upper bound for `(a, (b, e), w, τ)` streaming codes when `e ≥ b - 1`**
(cross-multiplied finite-alphabet form, Section III Remark, line 325). -/
theorem IsBurstPlusRandomStreamingCode.mul_le_of_finite {A : Type*} [Finite A] [Nontrivial A]
    {k n a b e w τ : ℕ} {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)}
    (hcode : IsBurstPlusRandomStreamingCode a b e w τ enc) (hbe : b ≤ e + 1)
    (hbew : b + e ≤ w) :
    k * w ≤ n * (w - (b + e)) := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw
    cases nonempty_fintype A; obtain ⟨a₀, _, _⟩ := exists_pair_ne A
    have hcardA : 1 < Fintype.card A := Fintype.one_lt_card
    refine mul_le_of_forall_horizon_shift (c := τ / w + 1) fun M ↦ ?_
    have hinj := periodicBurstPlusRandom_windowEval_injective a₀ hbe hbew hw_pos hcode M
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, ← pow_mul] at hcard
    have hexp := (Nat.pow_le_pow_iff_right hcardA).mp hcard
    calc M * (k * w) = k * (M * w) := by ring
      _ ≤ n * ((M + (τ / w + 1)) * (w - (b + e))) := hexp
      _ = (M + (τ / w + 1)) * (n * (w - (b + e))) := by ring

/-- **Universal rate upper bound for `(a, (b, e), w, τ)` streaming codes when `e ≥ b - 1`**
(rational rate form for finite alphabets, Section III Remark, line 325). -/
theorem IsBurstPlusRandomStreamingCode.rate_le_burstPlusRandomOptRate
    {A : Type*} [Finite A] [Nontrivial A] {k n a b e w τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)}
    (hcode : IsBurstPlusRandomStreamingCode a b e w τ enc) (hbe : b ≤ e + 1)
    (hbew : b + e ≤ w) (hw : 0 < w) (hn : 0 < n) :
    (k : ℚ) / (n : ℚ) ≤ burstPlusRandomOptRate w b e := by
  rw [burstPlusRandomOptRate_def, div_le_div_iff₀ (by exact_mod_cast hn)
    (by exact_mod_cast hw), mul_comm _ (n : ℚ)]
  exact_mod_cast hcode.mul_le_of_finite hbe hbew

/-- **Universal rate upper bound for linear `(a, (b, e), w, τ)` streaming codes when `e ≥ b - 1`**
(cross-multiplied linear form over an arbitrary field, Section III Remark, line 325). -/
theorem IsBurstPlusRandomStreamingCode.mul_le_of_linear {F : Type*} [Field F]
    {k n a b e w τ : ℕ} {enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)}
    (hcode : IsBurstPlusRandomStreamingCode a b e w τ enc) (hbe : b ≤ e + 1)
    (hbew : b + e ≤ w) :
    k * w ≤ n * (w - (b + e)) := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw
    refine mul_le_of_forall_horizon_shift (c := τ / w + 1) fun M ↦ ?_
    let c := τ / w + 1; let g := w - (b + e)
    let φ : (Fin (M * w) → Fin k → F) →ₗ[F] (Fin (M + c) × Fin g → Fin n → F) :=
      { toFun := fun v p ↦
          enc (fun t ↦ if h : t < M * w then v ⟨t, h⟩ else 0) (p.1.1 * w + (b + e) + p.2.1)
        map_add' := fun v₁ v₂ ↦ by
          ext p j
          have hadd : (fun t ↦ if h : t < M * w then (v₁ + v₂) ⟨t, h⟩ else (0 : Fin k → F)) =
              (fun t ↦ if h : t < M * w then v₁ ⟨t, h⟩ else 0) +
                (fun t ↦ if h : t < M * w then v₂ ⟨t, h⟩ else 0) := by
            ext t i; by_cases h : t < M * w <;> simp [h]
          rw [hadd, map_add]; rfl
        map_smul' := fun r v ↦ by
          ext p j
          have hsmul : (fun t ↦ if h : t < M * w then (r • v) ⟨t, h⟩ else (0 : Fin k → F)) =
              r • (fun t ↦ if h : t < M * w then v ⟨t, h⟩ else 0) := by
            ext t i; by_cases h : t < M * w <;> simp [h]
          rw [hsmul, map_smul]; rfl }
    have hinj : Function.Injective φ :=
      periodicBurstPlusRandom_windowEval_injective (0 : F) hbe hbew hw_pos hcode M
    have hfinrank : Module.finrank F (Fin (M * w) → Fin k → F) ≤
        Module.finrank F (Fin (M + c) × Fin g → Fin n → F) :=
      (LinearMap.finrank_range_of_inj hinj).symm.trans_le
        (Submodule.finrank_le (LinearMap.range φ))
    simp only [Module.finrank_pi_fintype, CommSemiring.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_prod, smul_eq_mul, mul_one] at hfinrank
    calc M * (k * w) = M * w * k := by ring
      _ ≤ (M + c) * g * n := hfinrank
      _ = (M + c) * (n * g) := by ring

/-- **Universal rate upper bound for linear `(a, (b, e), w, τ)` streaming codes when `e ≥ b - 1`**
(rational rate form over an arbitrary field, Section III Remark, line 325). -/
theorem IsBurstPlusRandomStreamingCode.linear_rate_le_burstPlusRandomOptRate {F : Type*} [Field F]
    {k n a b e w τ : ℕ} {enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)}
    (hcode : IsBurstPlusRandomStreamingCode a b e w τ enc) (hbe : b ≤ e + 1)
    (hbew : b + e ≤ w) (hw : 0 < w) (hn : 0 < n) :
    (k : ℚ) / (n : ℚ) ≤ burstPlusRandomOptRate w b e := by
  rw [burstPlusRandomOptRate_def, div_le_div_iff₀ (by exact_mod_cast hn)
    (by exact_mod_cast hw), mul_comm _ (n : ℚ)]
  exact_mod_cast hcode.mul_le_of_linear hbe hbew

/-- **Universal optimal streaming rate for `e ≥ b - 1` (Section III Remark & Figure 3,
lines 325–333, 338)**: when `a ≤ b + e`, `b ≤ e + 1`, and `b + e < w`,
`burstPlusRandomOptRate w b e` is both universally achievable over a prime field of cardinality
`w ≤ p ≤ 2 * w` via diagonal embedding (delay `w - 1`) and a universal upper bound for every
finite-alphabet or linear `(a, (b, e), w, τ)` streaming code at arbitrary delay `τ`. -/
theorem IsBurstPlusRandomStreamingCode.universal_optRate_of_le_add_one
    {a b e w : ℕ} (ha : a ≤ b + e) (hbe : b ≤ e + 1) (hbew : b + e < w) :
    (∃ (F : Type) (_ : Field F) (_ : Fintype F),
        Nat.Prime (Fintype.card F) ∧
        w ≤ Fintype.card F ∧
        Fintype.card F ≤ 2 * w ∧
        ∃ σ : (Fin (w - (b + e)) → F) →ₗ[F] (Fin w → F),
          IsCausalPacketEncoder (diagonalEmbed σ) ∧
          IsSystematicPacketEncoder (Nat.sub_le w (b + e)) (diagonalEmbed σ) ∧
          IsBurstPlusRandomStreamingCode a b e w (w - 1) (diagonalEmbed σ) ∧
          ((w - (b + e) : ℕ) : ℚ) / (w : ℚ) = burstPlusRandomOptRate w b e) ∧
      (∀ {A : Type*} [Finite A] [Nontrivial A] {k n τ : ℕ}
        {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)},
        0 < n → IsBurstPlusRandomStreamingCode a b e w τ enc →
        (k : ℚ) / (n : ℚ) ≤ burstPlusRandomOptRate w b e) ∧
      (∀ {F : Type*} [Field F] {k n τ : ℕ}
        {enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)},
        0 < n → IsBurstPlusRandomStreamingCode a b e w τ enc →
        (k : ℚ) / (n : ℚ) ≤ burstPlusRandomOptRate w b e) := by
  have hw : 0 < w := by omega
  obtain ⟨F, _, _, hp, hwF, hF2w, σ, _, hcaus, hsyspkt, hcode, hrate⟩ :=
    exists_primeField_diagonalEmbed_burstPlusRandomStreamingCode_optRate (a := a) ha hbew
  exact ⟨⟨F, inferInstance, inferInstance, hp, hwF, hF2w, σ, hcaus, hsyspkt, hcode, hrate⟩,
    fun hn hc ↦ hc.rate_le_burstPlusRandomOptRate hbe hbew.le hw hn,
    fun hn hc ↦ hc.linear_rate_le_burstPlusRandomOptRate hbe hbew.le hw hn⟩

end RemarkAndPeriodicPattern

end Papers.arxiv_2405_06621
