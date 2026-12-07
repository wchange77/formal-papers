module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Niu, Yan Li, "Polar Coded Diversity on
   Block Fading Channels via Polar Spectrum", arXiv:2003.13320 (v1),
   https://arxiv.org/abs/2003.13320, DOI: https://doi.org/10.1109/TSP.2021.3094652. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_13320.PolarizedChannelBounds

/-!
# Polar Code Construction, Successive Cancellation Decoder, and BLER Upper Bound

This module formalizes the `(N, K, A)` polar code construction, successive cancellation (SC)
decoding, and Corollary 2 (Sections II.B & III.B) of Kai Niu and Yan Li, "Polar Coded Diversity
on Block Fading Channels via Polar Spectrum" (`arXiv:2003.13320v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_13320.polarCode` and `Papers.arxiv_2003_13320.finrank_polarCode`:
  the `(2^n, |A|)` binary polar code as a `TauCeti.LinearCode (ZMod 2) (Fin (2 ^ n))`.
* `Papers.arxiv_2003_13320.scDecodeStep`, `Papers.arxiv_2003_13320.scDecodePrefix`,
  `Papers.arxiv_2003_13320.scDecode`: Arıkan successive cancellation (SC) decoder.
* `Papers.arxiv_2003_13320.condScBlockErrorProb`,
  `Papers.arxiv_2003_13320.interleavedScBlockErrorProb`,
  `Papers.arxiv_2003_13320.scBlockErrorProb`: Rayleigh-averaged SC block error probabilities.
* `Papers.arxiv_2003_13320.interleavedScBlockErrorProb_le_sum`: SC BLER union bound under
  arbitrary coordinate permutations.
* `Papers.arxiv_2003_13320.scBlockErrorProb_le_sum_splitPolarSpectrum`: Corollary 2 (Eq. (15)).

## Source correspondence

* `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`):
  * Section II.B (lines 121–127): `polarCode`, `finrank_polarCode`, `scDecode`.
  * Section III.B (Corollary 2, Eq. (15)): `scBlockErrorProb`,
    `scBlockErrorProb_le_sum_splitPolarSpectrum`.
-/

public section

namespace Papers.arxiv_2003_13320

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti

/-- The `(2 ^ n, |A|)` binary polar code with information set `A : Finset (Fin (2 ^ n))`
(Section II.B, Eq. (1)). -/
def polarCode (n : ℕ) (A : Finset (Fin (2 ^ n))) : LinearCode (ZMod 2) (Fin (2 ^ n)) :=
  (Submodule.span (ZMod 2) { Pi.single r (1 : ZMod 2) | r ∈ A }).map
    (polarEncodeEquiv n).toLinearMap

/-- Definitional formula for `polarCode`. -/
theorem polarCode_def (n : ℕ) (A : Finset (Fin (2 ^ n))) :
    polarCode n A = (Submodule.span (ZMod 2) { Pi.single r (1 : ZMod 2) | r ∈ A }).map
      (polarEncodeEquiv n).toLinearMap := by rfl

/-- Membership in `polarCode n A`: the inverse polar transform vanishes outside `A`. -/
@[simp, grind =]
theorem mem_polarCode_iff {n : ℕ} {A : Finset (Fin (2 ^ n))} {x : Fin (2 ^ n) → ZMod 2} :
    x ∈ polarCode n A ↔ ∀ r : Fin (2 ^ n), r ∉ A → (x ᵥ* polarMatrix n) r = 0 := by
  rw [polarCode_def, Submodule.mem_map_equiv]; simp only [polarEncodeEquiv_symm_apply]
  have hspan : Submodule.span (ZMod 2)
      { (Pi.single r (1 : ZMod 2) : Fin (2 ^ n) → ZMod 2) | r ∈ A } =
      { carrier := { u | ∀ r, r ∉ A → u r = 0 }
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun ha hb r hr ↦ by simp [ha r hr, hb r hr]
        smul_mem' := fun _ _ ha r hr ↦ by simp [ha r hr] } := by
    ext u
    simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hu
      induction hu using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨a, ha, rfl⟩ := hy; intro r hr; simp [show r ≠ a from fun h ↦ hr (h ▸ ha)]
      | zero => simp
      | add _ _ _ _ ihy ihz => intro r hr; simp [ihy r hr, ihz r hr]
      | smul _ _ _ ihy => intro r hr; simp [ihy r hr]
    · intro hu
      have hdecomp : u = ∑ r ∈ A, u r • (Pi.single r (1 : ZMod 2) : Fin (2 ^ n) → ZMod 2) := by
        ext k; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hk : k ∈ A
        · rw [Finset.sum_eq_single k (fun r _ hr ↦ by simp [hr.symm]) (fun h ↦ absurd hk h)]; simp
        · rw [hu k hk]
          exact (Finset.sum_eq_zero fun r hr ↦ by simp [show k ≠ r from fun h ↦ hk (h ▸ hr)]).symm
      rw [hdecomp]
      exact Submodule.sum_mem _ fun r hr ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  rw [hspan]; rfl

/-- Dimension of `polarCode n A` equals `A.card` (`K = |A|`, line 121). -/
theorem finrank_polarCode (n : ℕ) (A : Finset (Fin (2 ^ n))) :
    Module.finrank (ZMod 2) (polarCode n A) = A.card := by
  rw [polarCode_def, LinearEquiv.finrank_map_eq]
  have hset : { (Pi.single r (1 : ZMod 2) : Fin (2 ^ n) → ZMod 2) | r ∈ A } =
      Set.range (fun r : A ↦ (Pi.single r.1 (1 : ZMod 2) : Fin (2 ^ n) → ZMod 2)) := by
    ext y; simp
  have hli : LinearIndependent (ZMod 2)
      (fun r : A ↦ (Pi.single r.1 (1 : ZMod 2) : Fin (2 ^ n) → ZMod 2)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc r
    have h := congrFun hc r.1
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single r] at h
    · simpa using h
    · intro r' _ hne; simp [show r.1 ≠ r'.1 from fun h' ↦ hne (Subtype.ext h'.symm)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hset, finrank_span_eq_card hli, Fintype.card_coe]

/-- One step of Arıkan SC decoding at bit index `k`, updating `uHat` with the ML bit decision on
$W_N^{(k+1)}$ (frozen bits forced to `0`). -/
noncomputable def scDecodeStep {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ) (uHat : Fin (2 ^ n) → ZMod 2)
    (k : Fin (2 ^ n)) : Fin (2 ^ n) → ZMod 2 :=
  Function.update uHat k
    (if k ∈ A ∧ polarizedLikelihood hN perm Es N0 α y k uHat 0 ≤
        polarizedLikelihood hN perm Es N0 α y k uHat 1
      then 1 else 0)

/-- Definitional formula for `scDecodeStep`. -/
theorem scDecodeStep_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ) (uHat : Fin (2 ^ n) → ZMod 2)
    (k : Fin (2 ^ n)) :
    scDecodeStep hN perm A Es N0 α y uHat k = Function.update uHat k
      (if k ∈ A ∧ polarizedLikelihood hN perm Es N0 α y k uHat 0 ≤
          polarizedLikelihood hN perm Es N0 α y k uHat 1
        then 1 else 0) := by rfl

/-- Prefix state after `t` sequential Arıkan SC decoding steps. -/
noncomputable def scDecodePrefix {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ) : (t : ℕ) → t ≤ 2 ^ n → (Fin (2 ^ n) → ZMod 2)
  | 0, _ => 0
  | t + 1, ht => scDecodeStep hN perm A Es N0 α y
      (scDecodePrefix hN perm A Es N0 α y t (Nat.le_of_succ_le ht)) ⟨t, ht⟩

/-- Arıkan successive cancellation (SC) decoder returning the estimated information vector
$\hat{u}_1^N$ (Section II.B & III.B, Corollary 2). -/
noncomputable def scDecode {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ) : Fin (2 ^ n) → ZMod 2 :=
  scDecodePrefix hN perm A Es N0 α y (2 ^ n) le_rfl

/-- Definitional formula for `scDecode`. -/
theorem scDecode_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ) :
    scDecode hN perm A Es N0 α y = scDecodePrefix hN perm A Es N0 α y (2 ^ n) le_rfl := by rfl

private lemma scDecodePrefix_eq_of_lt {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ) {t : ℕ} (ht : t ≤ 2 ^ n)
    {r : Fin (2 ^ n)} (hr : r.1 < t) :
    scDecode hN perm A Es N0 α y r = scDecodePrefix hN perm A Es N0 α y t ht r := by
  have hstep : ∀ (s : ℕ) (hs : s ≤ 2 ^ n), t ≤ s →
      scDecodePrefix hN perm A Es N0 α y s hs r =
        scDecodePrefix hN perm A Es N0 α y t ht r := by
    intro s
    induction s with
    | zero => intro _ hts; omega
    | succ s ih =>
      intro hs hts
      by_cases hts' : t = s + 1
      · subst hts'; rfl
      · simp only [scDecodePrefix, scDecodeStep_def]
        have hne : r ≠ ⟨s, hs⟩ := fun h ↦ by
          have hval : r.1 = s := congrArg Fin.val h; omega
        rw [Function.update_of_ne hne, ih (Nat.le_of_succ_le hs) (by omega)]
  exact hstep (2 ^ n) le_rfl ht

private lemma polarizedLikelihood_congr_prefix {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (Es N0 : ℝ) (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ)
    (j : Fin (2 ^ n)) {u1 u2 : Fin (2 ^ n) → ZMod 2}
    (hu : ∀ r : Fin (2 ^ n), r.1 < j.1 → u1 r = u2 r) (b : ZMod 2) :
    polarizedLikelihood hN perm Es N0 α y j u1 b =
      polarizedLikelihood hN perm Es N0 α y j u2 b := by
  simp only [polarizedLikelihood_def]; congr 1
  exact Finset.sum_bij (fun w _ ↦ ⟨w.1, fun r hr ↦ (w.2.1 r hr).trans (hu r hr), w.2.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _))
    (fun w _ ↦ ⟨⟨w.1, fun r hr ↦ (w.2.1 r hr).trans (hu r hr).symm, w.2.2⟩,
      Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- If SC decoding makes a block error on the transmitted all-zero codeword, then at least one
information bit `j ∈ A` falls in its genie-aided polarized bit-error event. -/
theorem scDecode_ne_zero_imp_exists_polarizedBitError {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) (y : Fin L × Fin M → ℝ) (herr : scDecode hN perm A Es N0 α y ≠ 0) :
    ∃ j ∈ A, y ∈ polarizedBitErrorSet hN perm Es N0 α j := by
  have hex : ∃ k : ℕ, ∃ hk : k < 2 ^ n, scDecode hN perm A Es N0 α y ⟨k, hk⟩ ≠ 0 := by
    by_contra! hall; exact herr (funext fun r ↦ hall r.1 r.2)
  classical
  set k := Nat.find hex
  obtain ⟨hk, hne⟩ := Nat.find_spec hex
  have hpref0 : ∀ r : Fin (2 ^ n), r.1 < k →
      scDecodePrefix hN perm A Es N0 α y k hk.le r = (0 : Fin (2 ^ n) → ZMod 2) r := fun r hr ↦ by
    rw [← scDecodePrefix_eq_of_lt hN perm A Es N0 α y hk.le hr]
    by_contra hne'; exact Nat.find_min hex hr ⟨r.2, hne'⟩
  have hval : scDecode hN perm A Es N0 α y ⟨k, hk⟩ =
      if ⟨k, hk⟩ ∈ A ∧
        polarizedLikelihood hN perm Es N0 α y ⟨k, hk⟩
          (scDecodePrefix hN perm A Es N0 α y k hk.le) 0 ≤
        polarizedLikelihood hN perm Es N0 α y ⟨k, hk⟩
          (scDecodePrefix hN perm A Es N0 α y k hk.le) 1
      then 1 else 0 := by
    rw [scDecodePrefix_eq_of_lt hN perm A Es N0 α y (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k)]
    simp only [scDecodePrefix, scDecodeStep_def]
    exact Function.update_self _ _ _
  rw [hval] at hne
  split_ifs at hne with hcond
  · refine ⟨⟨k, hk⟩, hcond.1, ?_⟩
    rw [mem_polarizedBitErrorSet_iff]
    rw [polarizedLikelihood_congr_prefix hN perm Es N0 α y ⟨k, hk⟩ hpref0 0,
      polarizedLikelihood_congr_prefix hN perm Es N0 α y ⟨k, hk⟩ hpref0 1] at hcond
    exact hcond.2
  · exact absurd rfl hne

private lemma measurable_scDecodePrefix_shift {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ) :
    ∀ (t : ℕ) (ht : t ≤ 2 ^ n),
      Measurable fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
        scDecodePrefix hN perm A Es N0 p.1
          (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ih := measurable_scDecodePrefix_shift hN perm A Es N0 t (Nat.le_of_succ_le ht)
    have hlik (b : ZMod 2) : Measurable fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
        polarizedLikelihood hN perm Es N0 p.1
          (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) ⟨t, ht⟩
          (scDecodePrefix hN perm A Es N0 p.1
            (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) t (Nat.le_of_succ_le ht)) b := by
      have hdecomp : (fun p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) ↦
          polarizedLikelihood hN perm Es N0 p.1
            (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) ⟨t, ht⟩
            (scDecodePrefix hN perm A Es N0 p.1
              (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) t (Nat.le_of_succ_le ht)) b) =
          fun p ↦ ∑ u : Fin (2 ^ n) → ZMod 2,
            (if scDecodePrefix hN perm A Es N0 p.1
                (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) t (Nat.le_of_succ_le ht) =
                u then (1 : ℝ) else 0) *
              polarizedLikelihood hN perm Es N0 p.1
                (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) ⟨t, ht⟩ u b := by
        funext p
        rw [Finset.sum_eq_single (scDecodePrefix hN perm A Es N0 p.1
              (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) t (Nat.le_of_succ_le ht))
          (fun u _ hu ↦ by simp only [bpskSymbol_zero] at hu; simp [hu.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hdecomp]
      refine Finset.measurable_sum _ fun u _ ↦ Measurable.mul ?_
        (measurable_polarizedLikelihood_shift hN perm Es N0 ⟨t, ht⟩ u b)
      exact Measurable.ite (ih (MeasurableSet.singleton u)) measurable_const measurable_const
    have hcond : MeasurableSet { p : (Fin L → ℝ) × (Fin L × Fin M → ℝ) |
        ⟨t, ht⟩ ∈ A ∧
          polarizedLikelihood hN perm Es N0 p.1
            (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) ⟨t, ht⟩
            (scDecodePrefix hN perm A Es N0 p.1
              (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) t (Nat.le_of_succ_le ht)) 0 ≤
          polarizedLikelihood hN perm Es N0 p.1
            (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q) ⟨t, ht⟩
            (scDecodePrefix hN perm A Es N0 p.1
              (fun q ↦ p.1 q.1 * bpskSymbol Es (0 : ZMod 2) + p.2 q)
              t (Nat.le_of_succ_le ht)) 1 } :=
      MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le (hlik 0) (hlik 1))
    refine Measurable.of_eval fun r ↦ ?_
    by_cases hr : r = ⟨t, ht⟩
    · subst hr; simp only [scDecodePrefix, scDecodeStep_def, Function.update_self]
      exact Measurable.ite hcond measurable_const measurable_const
    · simp only [scDecodePrefix, scDecodeStep_def, Function.update_of_ne hr]
      exact (measurable_pi_apply r).comp ih

private lemma measurable_scDecodePrefix_y {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ 2 ^ n),
      Measurable fun y : Fin L × Fin M → ℝ ↦ scDecodePrefix hN perm A Es N0 α y t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ih := measurable_scDecodePrefix_y hN perm A Es N0 α t (Nat.le_of_succ_le ht)
    have hlik (b : ZMod 2) : Measurable fun y : Fin L × Fin M → ℝ ↦
        polarizedLikelihood hN perm Es N0 α y ⟨t, ht⟩
          (scDecodePrefix hN perm A Es N0 α y t (Nat.le_of_succ_le ht)) b := by
      have hdecomp : (fun y : Fin L × Fin M → ℝ ↦
          polarizedLikelihood hN perm Es N0 α y ⟨t, ht⟩
            (scDecodePrefix hN perm A Es N0 α y t (Nat.le_of_succ_le ht)) b) =
          fun y ↦ ∑ u : Fin (2 ^ n) → ZMod 2,
            (if scDecodePrefix hN perm A Es N0 α y t (Nat.le_of_succ_le ht) = u then (1 : ℝ)
              else 0) * polarizedLikelihood hN perm Es N0 α y ⟨t, ht⟩ u b := by
        funext y
        rw [Finset.sum_eq_single (scDecodePrefix hN perm A Es N0 α y t (Nat.le_of_succ_le ht))
          (fun u _ hu ↦ by simp [hu.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hdecomp]
      refine Finset.measurable_sum _ fun u _ ↦ Measurable.mul ?_
        (measurable_polarizedLikelihood_y hN perm Es N0 α ⟨t, ht⟩ u b)
      exact Measurable.ite (ih (MeasurableSet.singleton u)) measurable_const measurable_const
    have hcond : MeasurableSet { y : Fin L × Fin M → ℝ |
        ⟨t, ht⟩ ∈ A ∧
          polarizedLikelihood hN perm Es N0 α y ⟨t, ht⟩
            (scDecodePrefix hN perm A Es N0 α y t (Nat.le_of_succ_le ht)) 0 ≤
          polarizedLikelihood hN perm Es N0 α y ⟨t, ht⟩
            (scDecodePrefix hN perm A Es N0 α y t (Nat.le_of_succ_le ht)) 1 } :=
      MeasurableSet.inter (MeasurableSet.const _) (measurableSet_le (hlik 0) (hlik 1))
    refine Measurable.of_eval fun r ↦ ?_
    by_cases hr : r = ⟨t, ht⟩
    · subst hr; simp only [scDecodePrefix, scDecodeStep_def, Function.update_self]
      exact Measurable.ite hcond measurable_const measurable_const
    · simp only [scDecodePrefix, scDecodeStep_def, Function.update_of_ne hr]
      exact (measurable_pi_apply r).comp ih

/-- Conditional SC block error probability given CSI `α` under permutation `perm`. -/
noncomputable def condScBlockErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) : ℝ :=
  (condReceivedMeasure hN Es N0 α 0).real { y | scDecode hN perm A Es N0 α y ≠ 0 }

/-- Definitional formula for `condScBlockErrorProb`. -/
theorem condScBlockErrorProb_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ)
    (α : Fin L → ℝ) :
    condScBlockErrorProb hN perm A Es N0 α =
      (condReceivedMeasure hN Es N0 α 0).real { y | scDecode hN perm A Es N0 α y ≠ 0 } := by rfl

/-- Rayleigh-averaged SC block error probability $P_e(N, K, \mathcal{A})$ under `perm`. -/
noncomputable def interleavedScBlockErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ) : ℝ :=
  ∫ α, condScBlockErrorProb hN perm A Es N0 α ∂rayleighBlockMeasure L

/-- Definitional formula for `interleavedScBlockErrorProb`. -/
theorem interleavedScBlockErrorProb_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ) :
    interleavedScBlockErrorProb hN perm A Es N0 =
      ∫ α, condScBlockErrorProb hN perm A Es N0 α ∂rayleighBlockMeasure L := by rfl

/-- Rayleigh-averaged SC block error probability $P_e(N, K, \mathcal{A})$ under block mapping. -/
noncomputable def scBlockErrorProb {n L M : ℕ} (hN : L * M = 2 ^ n)
    (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ) : ℝ :=
  interleavedScBlockErrorProb hN (Equiv.refl (Fin (2 ^ n))) A Es N0

/-- Definitional formula for `scBlockErrorProb`. -/
theorem scBlockErrorProb_def {n L M : ℕ} (hN : L * M = 2 ^ n)
    (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ) :
    scBlockErrorProb hN A Es N0 =
      interleavedScBlockErrorProb hN (Equiv.refl (Fin (2 ^ n))) A Es N0 := by rfl

/-- Union bound for SC block error probability under arbitrary coordinate permutation `perm`:
$P_e(N, K, \mathcal{A}) \le \sum_{j \in \mathcal{A}} P(W_N^{(j+1)})$. -/
theorem interleavedScBlockErrorProb_le_sum {n L M : ℕ} (hN : L * M = 2 ^ n)
    (perm : Equiv.Perm (Fin (2 ^ n))) (A : Finset (Fin (2 ^ n))) (Es N0 : ℝ) :
    interleavedScBlockErrorProb hN perm A Es N0 ≤
      ∑ j ∈ A, interleavedPolarizedErrorProb hN perm Es N0 j := by
  have hpoint (α : Fin L → ℝ) :
      condScBlockErrorProb hN perm A Es N0 α ≤
        ∑ j ∈ A, condPolarizedErrorProb hN perm Es N0 α j := by
    rw [condScBlockErrorProb_def]
    have hsub : { y | scDecode hN perm A Es N0 α y ≠ 0 } ⊆
        ⋃ j ∈ A, polarizedBitErrorSet hN perm Es N0 α j := fun y hy ↦ by
      obtain ⟨j, hjA, hjerr⟩ := scDecode_ne_zero_imp_exists_polarizedBitError hN perm A Es N0 α y hy
      exact Set.mem_biUnion hjA hjerr
    simp_rw [condPolarizedErrorProb_def]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le A _)
  have hint_lhs : Integrable (fun α : Fin L → ℝ ↦ condScBlockErrorProb hN perm A Es N0 α)
      (rayleighBlockMeasure L) := by
    let S : Set ((Fin L → ℝ) × (Fin L × Fin M → ℝ)) :=
      { p | scDecode hN perm A Es N0 p.1 (fun q ↦ p.1 q.1 * bpskSymbol Es 0 + p.2 q) ≠ 0 }
    have hS : MeasurableSet S :=
      ((measurable_scDecodePrefix_shift hN perm A Es N0 (2 ^ n) le_rfl)
        (MeasurableSet.singleton 0)).compl
    have hm : Measurable fun α : Fin L → ℝ ↦ condScBlockErrorProb hN perm A Es N0 α := by
      have hmeas_y (α : Fin L → ℝ) : MeasurableSet { y | scDecode hN perm A Es N0 α y ≠ 0 } :=
        ((measurable_scDecodePrefix_y hN perm A Es N0 α (2 ^ n) le_rfl)
          (MeasurableSet.singleton 0)).compl
      have hEq : (fun α : Fin L → ℝ ↦ condScBlockErrorProb hN perm A Es N0 α) =
          fun α ↦ (awgnNoiseMeasure L M N0 (Prod.mk α ⁻¹' S)).toReal := by
        funext α
        rw [condScBlockErrorProb_def, condReceivedMeasure_def, Measure.real,
          Measure.map_apply (measurable_shift_noise hN Es α 0) (hmeas_y α)]
        rfl
      rw [hEq]
      exact ENNReal.measurable_toReal.comp
        (measurable_measure_prodMk_left (ν := awgnNoiseMeasure L M N0) hS)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ ↦ ?_)
    rw [condScBlockErrorProb_def, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [interleavedScBlockErrorProb_def]
  calc ∫ α, condScBlockErrorProb hN perm A Es N0 α ∂rayleighBlockMeasure L
      ≤ ∫ α, (∑ j ∈ A, condPolarizedErrorProb hN perm Es N0 α j) ∂rayleighBlockMeasure L :=
        integral_mono hint_lhs
          (integrable_finsetSum A fun j _ ↦ integrable_condPolarizedErrorProb hN perm Es N0 j)
          hpoint
    _ = _ := by
        rw [integral_finsetSum A fun j _ ↦ integrable_condPolarizedErrorProb hN perm Es N0 j]
        simp_rw [interleavedPolarizedErrorProb_def]

/-- **Corollary 2** (Eq. (15)):
under block mapping on the $L$-block Rayleigh fading channel, the SC block error probability
$P_e(N, K, \mathcal{A})$ is upper bounded by summing the split-polar-spectrum bound of Corollary 1
over all information indices $j \in \mathcal{A}$. -/
theorem scBlockErrorProb_le_sum_splitPolarSpectrum {n L M : ℕ} (hN : L * M = 2 ^ n)
    (A : Finset (Fin (2 ^ n))) {Es N0 : ℝ} (hEs : 0 ≤ Es) (hN0 : 0 < N0) :
    scBlockErrorProb hN A Es N0 ≤
      ∑ j ∈ A, ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
            (fun w ↦ ∑ l : Fin L, w l = d),
          (splitPolarSpectrum n L M hN j w : ℝ) *
            ∏ l : Fin L, (1 / ((w l : ℝ) * (Es / N0) + 1)) := by
  rw [scBlockErrorProb_def]
  exact (interleavedScBlockErrorProb_le_sum hN (Equiv.refl _) A Es N0).trans
    (Finset.sum_le_sum fun j _ ↦ by
      rw [← polarizedChannelErrorProb_def]
      exact polarizedChannelErrorProb_le_splitPolarSpectrum hN hEs hN0 j)

end Papers.arxiv_2003_13320
