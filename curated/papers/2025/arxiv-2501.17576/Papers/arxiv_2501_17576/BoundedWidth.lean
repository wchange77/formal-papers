module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17576.EntailmentAlgo
public import Mathlib.Order.WellQuasiOrder
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# Well-Quasi-Orders, Bounded-Width Entailment (`⊑^b_M`), and Compound Model Checking (Appendix D)

This module formalizes:
1. **Well-quasi-ordering of configuration entailment and node products (`main.tex:797-810`)**:
   - Higman's lemma (`wellQuasiOrdered_sublistForall₂`) proved directly via Nash-Williams minimal
     bad sequences.
   - `wellQuasiOrdered_configEntails`: unconditional WQO of `ConfigEntails M` on `Config Q` for
     finite `Q`.
   - `wellQuasiOrdered_zoneNode_prod`: product WQO of `IA ⊆ IA'` with any zone-entailment WQO.
2. **Bounded-width entailment `⊑^b_M` (`main.tex:1239-1278`)**:
   - `BoundedNodeEntails`: identity-mapping region-simulation entailment on zones with identical
     variable sets.
   - `boundedNodeEntails_implies_valNodeEntails`,
     `boundedNodeEntails_implies_nodeEntails_of_separated`, and unconditional soundness
     `boundedNodeEntails_reaches_accepting`.
   - `wellQuasiOrdered_boundedNodeEntails` and `boundedWidth_termination`: unconditional WQO and
     termination on bounded-width zone nodes.
3. **Compound timed automaton × 1-ATA model checking (`sec:zg-mc`, `main.tex:1798-1832`)**:
   - `TimedAutomaton`, `CompoundConfig`, `CompoundStep`, `CompoundRun`, `CompoundAcceptsFrom`,
     `CompoundZoneNode`, `CompoundConfigEntails`, `CompoundRegionSim`, `CompoundNodeEntails`.
   - Soundness of compound entailment (`compoundConfigEntails_acceptsFrom`,
     `compoundNodeEntails_preserves_accepting`) and WQO (`wellQuasiOrdered_compoundConfigEntails`,
     `wellQuasiOrdered_compoundBoundedNodeEntails`).

## Main definitions

* `BoundedNodeEntails`: bounded-width entailment `⊑^b_M` (`main.tex:1248-1260`).
* `TimedAutomaton`, `CompoundConfig`, `CompoundStep`, `CompoundZoneNode`,
  `CompoundConfigEntails`, `CompoundNodeEntails`: Appendix D compound product semantics
  (`main.tex:1798-1832`).

## Main results

* `wellQuasiOrdered_configEntails`, `wellQuasiOrdered_zoneNode_prod`.
* `boundedNodeEntails_reaches_accepting`, `wellQuasiOrdered_boundedNodeEntails`,
  `boundedWidth_termination`.
* `compoundConfigEntails_acceptsFrom`, `compoundNodeEntails_preserves_accepting`,
  `wellQuasiOrdered_compoundConfigEntails`, `wellQuasiOrdered_compoundBoundedNodeEntails`.
-/

public section

namespace Papers.arxiv_2501_17576

/-! ### Part 1: Higman's Lemma and WQO of Configuration Entailment (`main.tex:797-810`) -/

private theorem sublistForall₂_trans {α : Type*} {r : α → α → Prop} [IsTrans α r] :
    ∀ {l₁ l₂ l₃ : List α},
      List.SublistForall₂ r l₁ l₂ → List.SublistForall₂ r l₂ l₃ → List.SublistForall₂ r l₁ l₃ := by
  intro l₁ l₂ l₃ h12 h23
  induction h23 generalizing l₁ with
  | nil =>
    cases h12
    exact List.SublistForall₂.nil
  | cons hr hrest ih =>
    cases h12 with
    | nil => exact List.SublistForall₂.nil
    | cons hr' hrest' => exact List.SublistForall₂.cons (IsTrans.trans _ _ _ hr' hr) (ih hrest')
    | cons_right hrest' => exact List.SublistForall₂.cons_right (ih hrest')
  | cons_right hrest ih =>
    exact List.SublistForall₂.cons_right (ih h12)

/-- **Higman's Lemma**: if `r` is a transitive well-quasi-order on `α`, then `List.SublistForall₂ r`
is a well-quasi-order on `List α`. Proved directly via a minimal bad sequence. -/
theorem wellQuasiOrdered_sublistForall₂ {α : Type*} {r : α → α → Prop} [IsTrans α r]
    (hr : WellQuasiOrdered r) : WellQuasiOrdered (List.SublistForall₂ r) := by
  classical
  by_contra hnot
  unfold WellQuasiOrdered at hnot
  push Not at hnot
  let IsBad (f : ℕ → List α) : Prop := ∀ m n, m < n → ¬ List.SublistForall₂ r (f m) (f n)
  have hexBad : ∃ f : ℕ → List α, IsBad f := hnot
  -- Construct a length-minimal bad sequence by strong recursion on `n`.
  let ExtendsBad (p : List (List α)) : Prop :=
    ∃ f : ℕ → List α, IsBad f ∧ ∀ i (hi : i < p.length), f i = p[i]
  have hExtNil : ExtendsBad [] := by
    rcases hexBad with ⟨f, hf⟩
    exact ⟨f, hf, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  let nextMinLen (p : List (List α)) (hp : ExtendsBad p) : ℕ :=
    Nat.find (show ∃ k, ∃ l : List α, l.length = k ∧ ExtendsBad (p ++ [l]) by
      rcases hp with ⟨f, hf, hpre⟩
      refine ⟨(f p.length).length, f p.length, rfl, f, hf, fun i hi ↦ ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < p.length
      · rw [List.getElem_append_left hlt]; exact hpre i hlt
      · have heq : i = p.length := by omega
        subst heq
        simp)
  let nextElem (p : List (List α)) (hp : ExtendsBad p) :
      {l : List α // l.length = nextMinLen p hp ∧ ExtendsBad (p ++ [l])} :=
    let hspec := Nat.find_spec (show ∃ k, ∃ l : List α, l.length = k ∧ ExtendsBad (p ++ [l]) by
      rcases hp with ⟨f, hf, hpre⟩
      refine ⟨(f p.length).length, f p.length, rfl, f, hf, fun i hi ↦ ?_⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < p.length
      · rw [List.getElem_append_left hlt]; exact hpre i hlt
      · have heq : i = p.length := by omega
        subst heq; simp)
    ⟨hspec.choose, hspec.choose_spec⟩
  let pref : ℕ → {p : List (List α) // p.length = 0 ∨ ExtendsBad p} := fun n ↦
    Nat.rec ⟨[], Or.inl rfl⟩
      (fun _ prev ↦
        have hp : ExtendsBad prev.1 := by
          rcases prev.2 with h0 | he
          · rw [List.eq_nil_of_length_eq_zero h0]; exact hExtNil
          · exact he
        ⟨prev.1 ++ [(nextElem prev.1 hp).1], Or.inr (nextElem prev.1 hp).2.2⟩) n
  have hprefLen : ∀ n, (pref n).1.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [pref, ih]
  have hprefExt : ∀ n, ExtendsBad (pref n).1 := by
    intro n
    cases n with
    | zero => exact hExtNil
    | succ n =>
      exact (pref (n + 1)).2.resolve_left (by have hl := hprefLen (n + 1); omega)
  have hprefSucc : ∀ n, (pref (n + 1)).1 = (pref n).1 ++ [(nextElem (pref n).1 (hprefExt n)).1] :=
    fun _ ↦ rfl
  let g : ℕ → List α := fun n ↦ (nextElem (pref n).1 (hprefExt n)).1
  have hprefGet : ∀ n i (hi : i < n), (pref n).1[i]'(by rw [hprefLen]; exact hi) = g i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases hlt : i < n
      · simp only [hprefSucc]
        rw [List.getElem_append_left (by rw [hprefLen]; exact hlt)]
        exact ih i hlt
      · have heq : i = n := by omega
        subst heq
        simp only [hprefSucc]
        have hlen : (pref i).1.length = i := hprefLen i
        rw [List.getElem_append_right (by omega)]
        simp [hlen, g]
  have hgBad : IsBad g := by
    intro m n hmn
    obtain ⟨f, hf, hpre⟩ := hprefExt (n + 1)
    have hlenN : (pref (n + 1)).1.length = n + 1 := hprefLen (n + 1)
    have hfm : f m = g m := by
      have hm := hpre m (by omega)
      rwa [hprefGet (n + 1) m (by omega)] at hm
    have hfn : f n = g n := by
      have hn := hpre n (by omega)
      rwa [hprefGet (n + 1) n (by omega)] at hn
    rw [← hfm, ← hfn]
    exact hf m n hmn
  have hgMin : ∀ n (l : List α), ExtendsBad ((pref n).1 ++ [l]) → (g n).length ≤ l.length := by
    intro n l hl
    have hle : nextMinLen (pref n).1 (hprefExt n) ≤ l.length :=
      Nat.find_min' _ ⟨l, rfl, hl⟩
    simpa [g, (nextElem (pref n).1 (hprefExt n)).2.1] using hle
  -- Every `g n` is non-empty (an empty list embeds in any subsequent list).
  have hne : ∀ n, g n ≠ [] := by
    intro n hnil
    exact hgBad n (n + 1) (Nat.lt_succ_self n) (hnil ▸ List.SublistForall₂.nil)
  let hd : ℕ → α := fun n ↦ (g n).head (hne n)
  let tl : ℕ → List α := fun n ↦ (g n).tail
  have hgEq : ∀ n, g n = hd n :: tl n := fun n ↦ (List.cons_head_tail (hne n)).symm
  -- By minimality of `g`, every strictly increasing subsequence of tails `tl` contains an
  -- embedding `SublistForall₂ r (tl (s i)) (tl (s j))`.
  have htlWQO : ∀ (s : ℕ → ℕ), StrictMono s →
      ∃ i j, i < j ∧ List.SublistForall₂ r (tl (s i)) (tl (s j)) := by
    intro s hs
    by_contra hno
    push Not at hno
    let n₀ := s 0
    let f' : ℕ → List α := fun k ↦ if k < n₀ then g k else tl (s (k - n₀))
    have hf'Bad : IsBad f' := by
      intro m n hmn
      dsimp only [f']
      split_ifs with hm hn hn
      · exact hgBad m n hmn
      · intro hsub
        have hlt : m < s (n - n₀) := lt_of_lt_of_le hm (hs.monotone (Nat.zero_le _))
        have hsub2 : List.SublistForall₂ r (g m) (g (s (n - n₀))) := by
          rw [hgEq (s (n - n₀))]
          exact List.SublistForall₂.cons_right hsub
        exact hgBad m (s (n - n₀)) hlt hsub2
      · omega
      · exact hno (m - n₀) (n - n₀) (by omega)
    have hExt' : ExtendsBad ((pref n₀).1 ++ [tl n₀]) := by
      refine ⟨f', hf'Bad, fun i hi ↦ ?_⟩
      simp only [List.length_append, List.length_singleton, hprefLen] at hi
      by_cases hlt : i < n₀
      · rw [List.getElem_append_left (by rw [hprefLen]; exact hlt)]
        rw [hprefGet n₀ i hlt]
        simp [f', hlt]
      · have heq : i = n₀ := by omega
        subst heq
        rw [List.getElem_append_right (by rw [hprefLen])]
        simp [hprefLen, f', n₀]
    have hle := hgMin n₀ (tl n₀) hExt'
    have hltLen : (tl n₀).length < (g n₀).length := by
      rw [hgEq n₀]; simp
    omega
  -- Extract a subsequence of tails that is either everywhere-increasing or everywhere-antichain.
  have : IsTrans (List α) (List.SublistForall₂ r) := ⟨fun _ _ _ ↦ sublistForall₂_trans⟩
  obtain ⟨s, hs1 | hs2⟩ :=
    exists_increasing_or_nonincreasing_subseq (List.SublistForall₂ r) tl
  · obtain ⟨i, j, hij, hrij⟩ := hr (fun k ↦ hd (s k))
    have hlt : s i < s j := s.strictMono hij
    have htl := hs1 i j hij
    have hsub : List.SublistForall₂ r (g (s i)) (g (s j)) := by
      rw [hgEq (s i), hgEq (s j)]
      exact List.SublistForall₂.cons hrij htl
    exact hgBad (s i) (s j) hlt hsub
  · obtain ⟨i, j, hij, htl⟩ := htlWQO s s.strictMono
    exact hs2 i j hij htl

/-- **Unconditional WQO of configuration entailment `ConfigEntails M`** on `Config Q` for finite
`Q` (`main.tex:802-805`). -/
theorem wellQuasiOrdered_configEntails {Q : Type*} [Finite Q] (M : ℕ) :
    WellQuasiOrdered (ConfigEntails (Q := Q) M) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  -- Encode each configuration `γ` by:
  -- (1) inactive locations `Finset Q`,
  -- (2) counts of unbounded (`> M`) active clocks per location `Q → ℕ`,
  -- (3) `fract = 0` bounded (`≤ M`) active states `Finset (Q × Fin (M + 1))`,
  -- (4) sorted list of nonempty `fract > 0` bounded blocks `List (Finset (Q × Fin (M + 1)))`.
  let Block := Finset (Q × Fin (M + 1))
  let inactOf (γ : Config Q) : Finset Q :=
    Finset.univ.filter fun q ↦ (q, ClockVal.inactive) ∈ γ
  let unbndOf (γ : Config Q) (q : Q) : ℕ :=
    (γ.filter fun s ↦ s.1 = q ∧ ∃ x : NNReal, s.2 = .active x ∧ (M : ℝ) < (x : ℝ)).card
  let zeroBlock (γ : Config Q) : Block :=
    Finset.univ.filter fun p : Q × Fin (M + 1) ↦
      (p.1, ClockVal.active ⟨(p.2.1 : ℝ), Nat.cast_nonneg _⟩) ∈ γ
  let posFracts (γ : Config Q) : List ℝ :=
    (γ.image fun s ↦ match s.2 with
      | .active x => if (x : ℝ) ≤ (M : ℝ) ∧ 0 < Int.fract (x : ℝ) then Int.fract (x : ℝ) else 0
      | .inactive => 0).filter (fun r ↦ 0 < r) |>.sort (· ≤ ·)
  let blockAt (γ : Config Q) (r : ℝ) : Block :=
    Finset.univ.filter fun p : Q × Fin (M + 1) ↦
      ∃ x : NNReal, (p.1, ClockVal.active x) ∈ γ ∧
        (x : ℝ) ≤ (M : ℝ) ∧ ⌊(x : ℝ)⌋ = (p.2.1 : ℤ) ∧ Int.fract (x : ℝ) = r
  let posBlocks (γ : Config Q) : List Block :=
    (posFracts γ).map (blockAt γ)
  let Enc := ((Finset Q × (Q → ℕ)) × Block) × List Block
  let relEnc : Enc → Enc → Prop := fun a b ↦
    ((a.1.1.1 ⊆ b.1.1.1 ∧ ∀ q, a.1.1.2 q ≤ b.1.1.2 q) ∧ a.1.2 ⊆ b.1.2) ∧
    List.SublistForall₂ (· ⊆ ·) a.2 b.2
  have hPreSub : IsPreorder (Finset Q) (· ⊆ ·) :=
    { refl := fun _ ↦ Finset.Subset.rfl, trans := fun _ _ _ ↦ Finset.Subset.trans }
  have hPreNat : ∀ _ : Q, IsPreorder ℕ (· ≤ ·) := fun _ ↦
    { refl := le_refl, trans := fun _ _ _ ↦ le_trans }
  have hWQO_inact : WellQuasiOrdered (fun A B : Finset Q ↦ A ⊆ B) := by
    have : Std.Refl (fun A B : Finset Q ↦ A ⊆ B) := ⟨fun _ ↦ Finset.Subset.rfl⟩
    exact Finite.wellQuasiOrdered _
  have hWQO_nat : WellQuasiOrdered (fun a b : ℕ ↦ a ≤ b) := by
    intro f
    by_contra h
    push Not at h
    have hdesc : ∀ n, f (n + 1) < f n := fun n ↦ h n (n + 1) (Nat.lt_succ_self n)
    have hle : ∀ n, f n + n ≤ f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := hdesc n; omega
    have := hle (f 0 + 1)
    omega
  have hWQO_unbnd : WellQuasiOrdered (fun f g : Q → ℕ ↦ ∀ q, f q ≤ g q) :=
    WellQuasiOrdered.pi fun _ ↦ hWQO_nat
  have hPreProd1 : IsPreorder (Finset Q × (Q → ℕ))
      (fun a b ↦ a.1 ⊆ b.1 ∧ ∀ q, a.2 q ≤ b.2 q) :=
    { refl := fun _ ↦ ⟨Finset.Subset.rfl, fun _ ↦ le_refl _⟩
      trans := fun _ _ _ h1 h2 ↦
        ⟨h1.1.trans h2.1, fun q ↦ le_trans (h1.2 q) (h2.2 q)⟩ }
  have hWQO_1 : WellQuasiOrdered (fun a b : Finset Q × (Q → ℕ) ↦ a.1 ⊆ b.1 ∧ ∀ q, a.2 q ≤ b.2 q) :=
    @WellQuasiOrdered.prod _ _ _ _ hPreSub hWQO_inact hWQO_unbnd
  have hWQO_blk : WellQuasiOrdered (fun A B : Block ↦ A ⊆ B) := by
    have : Std.Refl (fun A B : Block ↦ A ⊆ B) := ⟨fun _ ↦ Finset.Subset.rfl⟩
    exact Finite.wellQuasiOrdered _
  have hPreProd2 : IsPreorder ((Finset Q × (Q → ℕ)) × Block)
      (fun a b ↦ (a.1.1 ⊆ b.1.1 ∧ ∀ q, a.1.2 q ≤ b.1.2 q) ∧ a.2 ⊆ b.2) :=
    { refl := fun _ ↦ ⟨⟨Finset.Subset.rfl, fun _ ↦ le_refl _⟩, Finset.Subset.rfl⟩
      trans := fun _ _ _ h1 h2 ↦
        ⟨⟨h1.1.1.trans h2.1.1, fun q ↦ le_trans (h1.1.2 q) (h2.1.2 q)⟩, h1.2.trans h2.2⟩ }
  have hWQO_2 : WellQuasiOrdered
      (fun a b : (Finset Q × (Q → ℕ)) × Block ↦
        (a.1.1 ⊆ b.1.1 ∧ ∀ q, a.1.2 q ≤ b.1.2 q) ∧ a.2 ⊆ b.2) :=
    @WellQuasiOrdered.prod _ _ _ _ hPreProd1 hWQO_1 hWQO_blk
  have : IsTrans Block (fun A B : Block ↦ A ⊆ B) := ⟨fun _ _ _ ↦ Finset.Subset.trans⟩
  have hWQO_list : WellQuasiOrdered (List.SublistForall₂ (fun A B : Block ↦ A ⊆ B)) :=
    wellQuasiOrdered_sublistForall₂ hWQO_blk
  have hWQO_enc : WellQuasiOrdered relEnc :=
    @WellQuasiOrdered.prod _ _ _ _ hPreProd2 hWQO_2 hWQO_list
  -- Show that `relEnc (enc γ₁) (enc γ₂)` implies `ConfigEntails M γ₁ γ₂`.
  have hLift : ∀ γ₁ γ₂ : Config Q,
      relEnc (((inactOf γ₁, unbndOf γ₁), zeroBlock γ₁), posBlocks γ₁)
             (((inactOf γ₂, unbndOf γ₂), zeroBlock γ₂), posBlocks γ₂) →
      ConfigEntails M γ₁ γ₂ := by
    intro γ₁ γ₂ ⟨⟨⟨hIA, hUnb⟩, hZero⟩, hSubList⟩
    -- Extract a strictly increasing index embedding `idxMap : Fin l₁ ↪o Fin l₂` from `hSubList`.
    have hexMono : ∀ {l₁ l₂ : List ℝ},
        List.SublistForall₂ (· ⊆ ·) (l₁.map (blockAt γ₁)) (l₂.map (blockAt γ₂)) →
        ∃ φ : Fin l₁.length → Fin l₂.length,
          StrictMono φ ∧ ∀ i, blockAt γ₁ l₁[i.1] ⊆ blockAt γ₂ l₂[(φ i).1] := by
      intro l₁ l₂ hsf
      induction l₁ generalizing l₂ with
      | nil => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      | cons r₁ t₁ ih =>
        induction l₂ with
        | nil => cases hsf
        | cons r₂ t₂ ih₂ =>
          cases hsf with
          | cons hhead htail =>
            obtain ⟨φ, hφm, hφs⟩ := ih htail
            refine ⟨fun i ↦ Fin.cases ⟨0, by simp⟩ (fun j ↦ (φ j).succ) i, ?_, ?_⟩
            · intro a b hab
              cases a using Fin.cases with
              | zero =>
                cases b using Fin.cases with
                | zero => exact (lt_irrefl _ hab).elim
                | succ j => exact Nat.zero_lt_succ _
              | succ i =>
                cases b using Fin.cases with
                | zero => exact (Nat.not_lt_zero _ hab).elim
                | succ j =>
                  exact Nat.succ_lt_succ (hφm (Nat.lt_of_succ_lt_succ hab))
            · intro i
              cases i using Fin.cases with
              | zero => exact hhead
              | succ j => exact hφs j
          | cons_right hrest =>
            obtain ⟨φ, hφm, hφs⟩ := ih₂ hrest
            refine ⟨fun i ↦ (φ i).succ, fun a b hab ↦ Nat.succ_lt_succ (hφm hab),
              fun i ↦ hφs i⟩
    obtain ⟨φ, hφm, hφsub⟩ := hexMono hSubList
    -- For each `q`, pick an injection between unbounded clocks of `γ₁` and `γ₂` at `q`.
    let U₁ (q : Q) := γ₁.filter fun s ↦ s.1 = q ∧ ∃ x : NNReal, s.2 = .active x ∧ (M : ℝ) < x
    let U₂ (q : Q) := γ₂.filter fun s ↦ s.1 = q ∧ ∃ x : NNReal, s.2 = .active x ∧ (M : ℝ) < x
    have hunbInj : ∀ q, ∃ f : {s // s ∈ U₁ q} ↪ {s // s ∈ U₂ q}, True := by
      intro q
      have hcard : Fintype.card {s // s ∈ U₁ q} ≤ Fintype.card {s // s ∈ U₂ q} := by
        simpa [Fintype.card_coe, U₁, U₂, unbndOf] using hUnb q
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
      exact ⟨f, trivial⟩
    let uMap (q : Q) : {s // s ∈ U₁ q} ↪ {s // s ∈ U₂ q} := (hunbInj q).choose
    -- Every `s ∈ γ₁` with `0 < fract x` and `x ≤ M` has `fract x ∈ posFracts γ₁`.
    have hmemPosFracts : ∀ {q : Q} {x : NNReal},
        (q, ClockVal.active x) ∈ γ₁ → (x : ℝ) ≤ (M : ℝ) → 0 < Int.fract (x : ℝ) →
        Int.fract (x : ℝ) ∈ posFracts γ₁ := by
      intro q x hs hxM hfr
      rw [Finset.mem_sort, Finset.mem_filter]
      refine ⟨Finset.mem_image.2 ⟨(q, .active x), hs, ?_⟩, hfr⟩
      simp [hxM, hfr]
    -- `posFracts γ` is strictly increasing.
    have hposStrict' : ∀ γ : Config Q, ∀ i j : Fin (posFracts γ).length,
        i < j → (posFracts γ)[i.1] < (posFracts γ)[j.1] := by
      intro γ i j hij
      have hnd : (posFracts γ).Nodup := Finset.sort_nodup _ _
      have hsr : (posFracts γ).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hle : (posFracts γ)[i.1] ≤ (posFracts γ)[j.1] :=
        List.pairwise_iff_getElem.1 hsr i.1 j.1 i.2 j.2 hij
      have hne : (posFracts γ)[i.1] ≠ (posFracts γ)[j.1] :=
        fun h ↦ (ne_of_lt hij) (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h))
      exact lt_of_le_of_ne hle hne
    -- Define the injection `f : {s // s ∈ γ₁} → {s // s ∈ γ₂}` by cases on `s.1.2`.
    have hmap : ∀ s : {s // s ∈ γ₁}, ∃ t : {t // t ∈ γ₂},
        t.1.1 = s.1.1 ∧ ClockRegionEquiv M s.1.2 t.1.2 ∧
        (∀ (x y : NNReal), s.1.2 = .active x → t.1.2 = .active y → (x : ℝ) ≤ (M : ℝ) →
          0 < Int.fract (x : ℝ) →
          ∃ i : Fin (posFracts γ₁).length,
            Int.fract (x : ℝ) = (posFracts γ₁)[i.1] ∧
            Int.fract (y : ℝ) = (posFracts γ₂)[(φ i).1]) ∧
        (∀ (x : NNReal) (hx : s.1.2 = .active x) (hxM : (M : ℝ) < (x : ℝ)),
          t.1 = (uMap s.1.1 ⟨s.1, Finset.mem_filter.2 ⟨s.2, rfl, x, hx, hxM⟩⟩).1) := by
      rintro ⟨⟨q, cv⟩, hs⟩
      cases cv with
      | inactive =>
        have hq : q ∈ inactOf γ₂ := hIA (Finset.mem_filter.2 ⟨Finset.mem_univ q, hs⟩)
        have ht : (q, ClockVal.inactive) ∈ γ₂ := (Finset.mem_filter.1 hq).2
        refine ⟨⟨(q, .inactive), ht⟩, rfl, ClockRegionEquiv.refl M .inactive, ?_, ?_⟩
        · intro _ _ h; cases h
        · intro _ h _; cases h
      | active x =>
        by_cases hxM : (x : ℝ) ≤ (M : ℝ)
        · have hfl_nn : 0 ≤ ⌊(x : ℝ)⌋ := Int.floor_nonneg.2 x.coe_nonneg
          have hfl_lt : (⌊(x : ℝ)⌋).toNat < M + 1 := by
            have hleI : ⌊(x : ℝ)⌋ ≤ (M : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
            omega
          let flFin : Fin (M + 1) := ⟨(⌊(x : ℝ)⌋).toNat, hfl_lt⟩
          have hfl_eq : (flFin.1 : ℤ) = ⌊(x : ℝ)⌋ := Int.toNat_of_nonneg hfl_nn
          by_cases hfr0 : Int.fract (x : ℝ) = 0
          · let xFl : NNReal := ⟨(flFin.1 : ℝ), Nat.cast_nonneg _⟩
            have hx_eq : x = xFl := by
              apply NNReal.eq
              have hflr := Int.floor_add_fract (x : ℝ)
              rw [hfr0, add_zero, ← hfl_eq] at hflr
              change (x : ℝ) = (flFin.1 : ℝ)
              have hcast : ((flFin.1 : ℤ) : ℝ) = (flFin.1 : ℝ) := by norm_cast
              linarith
            have hmemZ : (q, flFin) ∈ zeroBlock γ₁ := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              change (q, ClockVal.active xFl) ∈ γ₁
              rwa [← hx_eq]
            have hmemZ2 : (q, flFin) ∈ zeroBlock γ₂ := hZero hmemZ
            have ht : (q, ClockVal.active xFl) ∈ γ₂ := (Finset.mem_filter.1 hmemZ2).2
            refine ⟨⟨(q, .active xFl), ht⟩, rfl, ?_, ?_, ?_⟩
            · change ClockRegionEquiv M (.active x) (.active xFl)
              rw [← hx_eq]; exact ClockRegionEquiv.refl M (.active x)
            · intro x' _ h1 _ _ hpos
              injection h1 with hx'; subst hx'; linarith
            · intro x' h1 hgt
              injection h1 with hx'; subst hx'; linarith
          · have hfrPos : 0 < Int.fract (x : ℝ) :=
              lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfr0)
            have hmemPF : Int.fract (x : ℝ) ∈ posFracts γ₁ := hmemPosFracts hs hxM hfrPos
            obtain ⟨i, hiLt, hiEq⟩ := List.mem_iff_getElem.1 hmemPF
            let iFin : Fin (posFracts γ₁).length := ⟨i, hiLt⟩
            have hmemBlk1 : (q, flFin) ∈ blockAt γ₁ (posFracts γ₁)[iFin.1] := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, x, hs, hxM, hfl_eq.symm, hiEq.symm⟩
            have hmemBlk2 := hφsub iFin hmemBlk1
            rcases (Finset.mem_filter.1 hmemBlk2).2 with ⟨y, hyMem, hyM, hyFl, hyFr⟩
            refine ⟨⟨(q, .active y), hyMem⟩, rfl, ?_, ?_, ?_⟩
            · refine ⟨by simp, by simp [hxM, hyM], fun x₁ y₁ h1 h2 _ ↦ ?_⟩
              injection h1 with hx1; injection h2 with hy1; subst hx1; subst hy1
              have hyFrPos : 0 < Int.fract (y : ℝ) := by
                rw [hyFr]
                have hmem2 : (posFracts γ₂)[(φ iFin).1] ∈ posFracts γ₂ :=
                  List.getElem_mem (φ iFin).2
                exact (Finset.mem_filter.1 ((Finset.mem_sort (· ≤ ·)).1 hmem2)).2
              exact ⟨by rw [← hfl_eq, hyFl], by simp [ne_of_gt hfrPos, ne_of_gt hyFrPos]⟩
            · intro x₁ y₁ h1 h2 _ _
              injection h1 with hx1; injection h2 with hy1; subst hx1; subst hy1
              exact ⟨iFin, hiEq.symm, hyFr⟩
            · intro x₁ h1 hgt
              injection h1 with hx1; subst hx1; linarith
        · push Not at hxM
          have hmemU : (q, ClockVal.active x) ∈ U₁ q :=
            Finset.mem_filter.2 ⟨hs, rfl, x, rfl, hxM⟩
          let t := uMap q ⟨(q, .active x), hmemU⟩
          have htU := Finset.mem_filter.1 t.2
          rcases htU.2 with ⟨htLoc, y, hyEq, hyM⟩
          refine ⟨⟨t.1, htU.1⟩, htLoc, ?_, ?_, ?_⟩
          · refine ⟨by rw [hyEq]; simp, ?_, fun x₁ _ h1 _ hle ↦ ?_⟩
            · rw [hyEq]; simp [not_le_of_gt hxM, not_le_of_gt hyM]
            · injection h1 with hx1; subst hx1; linarith
          · intro x₁ _ h1 _ hle _
            injection h1 with hx1; subst hx1; linarith
          · intro x₁ h1 _
            injection h1 with hx1; subst hx1; rfl
    let f : {s // s ∈ γ₁} → {t // t ∈ γ₂} := fun s ↦ (hmap s).choose
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ hEq
      have h1 := (hmap s₁).choose_spec
      have h2 := (hmap s₂).choose_spec
      change (f s₁).1.1 = s₁.1.1 ∧ _ at h1
      change (f s₂).1.1 = s₂.1.1 ∧ _ at h2
      have hlocEq : s₁.1.1 = s₂.1.1 := h1.1.symm.trans ((congrArg (fun u ↦ u.1.1) hEq).trans h2.1)
      have hreg : ClockRegionEquiv M s₁.1.2 s₂.1.2 := by
        have r1 : ClockRegionEquiv M s₁.1.2 (f s₁).1.2 := h1.2.1
        have r2 : ClockRegionEquiv M s₂.1.2 (f s₂).1.2 := h2.2.1
        rw [hEq] at r1
        exact ClockRegionEquiv.trans r1 r2.symm
      rcases s₁ with ⟨⟨q₁, c₁⟩, hs₁⟩
      rcases s₂ with ⟨⟨q₂, c₂⟩, hs₂⟩
      dsimp only at hlocEq hreg
      subst hlocEq
      cases c₁ with
      | inactive =>
        cases c₂ with
        | inactive => rfl
        | active _ => cases hreg.1.1 rfl
      | active x₁ =>
        cases c₂ with
        | inactive => cases hreg.1.2 rfl
        | active x₂ =>
          by_cases hx₁M : (x₁ : ℝ) ≤ (M : ℝ)
          · have hx₂M : (x₂ : ℝ) ≤ (M : ℝ) := (ClockVal.isBounded_active M x₂).1
              (hreg.2.1.1 ((ClockVal.isBounded_active M x₁).2 hx₁M))
            obtain ⟨hfl, hfr0⟩ := hreg.2.2 x₁ x₂ rfl rfl hx₁M
            by_cases hf0 : Int.fract (x₁ : ℝ) = 0
            · have hf0' : Int.fract (x₂ : ℝ) = 0 := hfr0.1 hf0
              have hxEq : x₁ = x₂ := by
                apply NNReal.eq
                have e1 := Int.floor_add_fract (x₁ : ℝ)
                have e2 := Int.floor_add_fract (x₂ : ℝ)
                rw [hf0, add_zero] at e1; rw [hf0', add_zero] at e2
                rw [← e1, ← e2, hfl]
              subst hxEq; rfl
            · have hf1Pos : 0 < Int.fract (x₁ : ℝ) :=
                lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hf0)
              have hf2Pos : 0 < Int.fract (x₂ : ℝ) :=
                lt_of_le_of_ne (Int.fract_nonneg _) (fun h ↦ hf0 (hfr0.2 h.symm))
              cases hy : (f ⟨(q₁, .active x₁), hs₁⟩).1.2 with
              | inactive => cases h1.2.1.1.2 hy
              | active y =>
                have hy2 : (f ⟨(q₁, .active x₂), hs₂⟩).1.2 = .active y := by rw [← hEq]; exact hy
                obtain ⟨i₁, hi₁, hφ₁⟩ := h1.2.2.1 x₁ y rfl hy hx₁M hf1Pos
                obtain ⟨i₂, hi₂, hφ₂⟩ := h2.2.2.1 x₂ y rfl hy2 hx₂M hf2Pos
                have hφEq : φ i₁ = φ i₂ := by
                  have hvalEq : (posFracts γ₂)[(φ i₁).1] = (posFracts γ₂)[(φ i₂).1] :=
                    hφ₁.symm.trans hφ₂
                  exact Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).1 hvalEq)
                have hiEq : i₁ = i₂ := hφm.injective hφEq
                have hfrEq : Int.fract (x₁ : ℝ) = Int.fract (x₂ : ℝ) := by
                  rw [hi₁, hi₂, hiEq]
                have hxEq : x₁ = x₂ := by
                  apply NNReal.eq
                  have e1 := Int.floor_add_fract (x₁ : ℝ)
                  have e2 := Int.floor_add_fract (x₂ : ℝ)
                  rw [← e1, ← e2, hfl, hfrEq]
                subst hxEq; rfl
          · push Not at hx₁M
            have hx₂M : (M : ℝ) < (x₂ : ℝ) := by
              by_contra hle; push Not at hle
              have := (ClockVal.isBounded_active M x₁).1
                (hreg.2.1.2 ((ClockVal.isBounded_active M x₂).2 hle))
              linarith
            have hu1 := h1.2.2.2 x₁ rfl hx₁M
            have hu2 := h2.2.2.2 x₂ rfl hx₂M
            have huEq :
                uMap q₁ ⟨(q₁, .active x₁), Finset.mem_filter.2 ⟨hs₁, rfl, x₁, rfl, hx₁M⟩⟩ =
                uMap q₁ ⟨(q₁, .active x₂), Finset.mem_filter.2 ⟨hs₂, rfl, x₂, rfl, hx₂M⟩⟩ :=
              Subtype.ext (hu1.symm.trans ((congrArg Subtype.val hEq).trans hu2))
            exact Subtype.ext
              (congrArg (Subtype.val : {s // s ∈ U₁ q₁} → State Q) ((uMap q₁).injective huEq))
    -- Construct `γ'' := image f ⊆ γ₂` and bijection `e : γ₁ ≃ γ''`.
    let γ'' : Config Q := γ₁.attach.image fun s ↦ (f s).1
    have hsub : γ'' ⊆ γ₂ := by
      intro t ht
      rcases Finset.mem_image.1 ht with ⟨s, _, rfl⟩
      exact (f s).2
    let toImg : {s // s ∈ γ₁} → {t // t ∈ γ''} := fun s ↦
      ⟨(f s).1, Finset.mem_image.2 ⟨s, Finset.mem_attach _ s, rfl⟩⟩
    have hbij : Function.Bijective toImg := by
      constructor
      · intro s₁ s₂ h
        exact hf_inj (Subtype.ext (congrArg (Subtype.val : {t // t ∈ γ''} → State Q) h))
      · rintro ⟨t, ht⟩
        rcases Finset.mem_image.1 ht with ⟨s, _, rfl⟩
        exact ⟨s, rfl⟩
    let e : {s // s ∈ γ₁} ≃ {t // t ∈ γ''} := Equiv.ofBijective toImg hbij
    refine ⟨γ'', hsub, e, fun s ↦ (hmap s).choose_spec.1, fun s ↦ (hmap s).choose_spec.2.1,
      fun s₁ s₂ x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hb₁ hb₂ ↦ ?_⟩
    have h1 := (hmap s₁).choose_spec
    have h2 := (hmap s₂).choose_spec
    have hfr0₁ : Int.fract (x₁ : ℝ) = 0 ↔ Int.fract (y₁ : ℝ) = 0 :=
      (h1.2.1.2.2 x₁ y₁ hx₁ hy₁ hb₁).2
    have hfr0₂ : Int.fract (x₂ : ℝ) = 0 ↔ Int.fract (y₂ : ℝ) = 0 :=
      (h2.2.1.2.2 x₂ y₂ hx₂ hy₂ hb₂).2
    by_cases hz₁ : Int.fract (x₁ : ℝ) = 0
    · simp [hz₁, hfr0₁.1 hz₁, Int.fract_nonneg]
    · by_cases hz₂ : Int.fract (x₂ : ℝ) = 0
      · have hy₁ne : Int.fract (y₁ : ℝ) ≠ 0 := fun h ↦ hz₁ (hfr0₁.2 h)
        have hpos1 : 0 < Int.fract (x₁ : ℝ) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hz₁)
        have hpos1' : 0 < Int.fract (y₁ : ℝ) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hy₁ne)
        simp [hz₂, hfr0₂.1 hz₂, not_le_of_gt hpos1, not_le_of_gt hpos1']
      · have hp1 : 0 < Int.fract (x₁ : ℝ) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hz₁)
        have hp2 : 0 < Int.fract (x₂ : ℝ) := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hz₂)
        obtain ⟨i₁, hi₁, hφ₁⟩ := h1.2.2.1 x₁ y₁ hx₁ hy₁ hb₁ hp1
        obtain ⟨i₂, hi₂, hφ₂⟩ := h2.2.2.1 x₂ y₂ hx₂ hy₂ hb₂ hp2
        rw [hi₁, hi₂, hφ₁, hφ₂]
        have hStrict₁ : StrictMono (fun i : Fin (posFracts γ₁).length ↦ (posFracts γ₁)[i.1]) :=
          fun a b hab ↦ hposStrict' γ₁ a b hab
        have hStrict₂ : StrictMono (fun i : Fin (posFracts γ₂).length ↦ (posFracts γ₂)[i.1]) :=
          fun a b hab ↦ hposStrict' γ₂ a b hab
        rw [hStrict₁.le_iff_le, hStrict₂.le_iff_le, hφm.le_iff_le]
  intro seq
  obtain ⟨m, n, hmn, hrel⟩ :=
    hWQO_enc (fun k ↦ (((inactOf (seq k), unbndOf (seq k)), zeroBlock (seq k)), posBlocks (seq k)))
  exact ⟨m, n, hmn, hLift (seq m) (seq n) hrel⟩

/-- **Product WQO on zone nodes (`main.tex:804-806`)**: for finite `Q` and any WQO `R_Z` on
`Zone Q`, pairing inactive-set inclusion `IA ⊆ IA'` with `R_Z` yields a WQO on `ZoneNode Q`. -/
theorem wellQuasiOrdered_zoneNode_prod {Q : Type*} [Finite Q]
    {R_Z : Zone Q → Zone Q → Prop} (hRZ : WellQuasiOrdered R_Z) :
    WellQuasiOrdered (fun N N' : ZoneNode Q ↦ N.inactive ⊆ N'.inactive ∧ R_Z N.zone N'.zone) := by
  have : Fintype Q := Fintype.ofFinite Q
  have : Std.Refl (fun A B : Finset Q ↦ A ⊆ B) := ⟨fun _ ↦ Finset.Subset.rfl⟩
  have hPre : IsPreorder (Finset Q) (· ⊆ ·) :=
    { refl := fun _ ↦ Finset.Subset.rfl, trans := fun _ _ _ ↦ Finset.Subset.trans }
  have hWQO_IA : WellQuasiOrdered (fun A B : Finset Q ↦ A ⊆ B) := Finite.wellQuasiOrdered _
  have hprod := @WellQuasiOrdered.prod (Finset Q) (Zone Q) (· ⊆ ·) R_Z hPre hWQO_IA hRZ
  intro seq
  obtain ⟨m, n, hmn, hIA, hZ⟩ := hprod (fun k ↦ ((seq k).inactive, (seq k).zone))
  exact ⟨m, n, hmn, hIA, hZ⟩

/-! ### Part 2: Bounded-Width Entailment `⊑^b_M` and Termination (`main.tex:1239-1278`) -/

/-- **Bounded-width entailment `(Z, IA) ⊑^b_M (Z', IA')`** (`main.tex:1248-1260`): `Z` and `Z'`
share the same variable set, `IA ⊆ IA'`, and every valuation `v'` of `Z'` is `M`-region equivalent
via the identity mapping to some valuation `v` of `Z`. -/
@[expose] def BoundedNodeEntails {Q : Type*} (M : ℕ) (N N' : ZoneNode Q) : Prop :=
  ∃ hvars : N.zone.vars = N'.zone.vars,
    N.inactive ⊆ N'.inactive ∧
    ∀ v' : {y // y ∈ N'.zone.vars} → ℝ, N'.zone.SatVal v' →
      ∃ v : {x // x ∈ N.zone.vars} → ℝ,
        N.zone.SatVal v ∧ ValRegionEquiv M v (fun x ↦ v' ⟨x.1, hvars ▸ x.2⟩)

theorem BoundedNodeEntails.refl {Q : Type*} (M : ℕ) (N : ZoneNode Q) :
    BoundedNodeEntails M N N :=
  ⟨rfl, Finset.Subset.rfl, fun v' hv' ↦
    ⟨v', hv', ValRegionEquiv.refl M ((Zone.satVal_iff N.zone v').1 hv').1⟩⟩

/-- `BoundedNodeEntails` implies valuation-level entailment `ValNodeEntails` (`main.tex:1267`). -/
theorem boundedNodeEntails_implies_valNodeEntails {Q : Type*} (M : ℕ) {N N' : ZoneNode Q}
    (h : BoundedNodeEntails M N N') : ValNodeEntails M N N' := by
  rcases h with ⟨hvars, hIA, hval⟩
  let rId : LocPresInj N N' :=
    ⟨⟨fun x ↦ ⟨x.1, hvars ▸ x.2⟩,
      fun a b hEq ↦ Subtype.ext (congrArg (Subtype.val : {y // y ∈ N'.zone.vars} → _) hEq)⟩,
     fun _ ↦ rfl⟩
  refine ⟨hIA, fun v' hv' ↦ ?_⟩
  obtain ⟨v, hv, hreq⟩ := hval v' hv'
  exact ⟨rId, v, hv, hreq⟩

/-- On separated non-empty zones, `BoundedNodeEntails` implies literal set-based `NodeEntails`
(`main.tex:1267-1268`). -/
theorem boundedNodeEntails_implies_nodeEntails_of_separated {Q : Type*} (M : ℕ) {N N' : ZoneNode Q}
    (hne' : N'.zone.IsNonempty)
    (hsep : N.zone.SeparatesSameLoc) (hsep' : N'.zone.SeparatesSameLoc)
    (h : BoundedNodeEntails M N N') : NodeEntails M N N' :=
  (nodeEntails_iff_valNodeEntails_of_separated M hne' hsep hsep').2
    (boundedNodeEntails_implies_valNodeEntails M h)

/-- **Unconditional soundness of bounded-width pruning (`main.tex:1267-1270`)**: if
`BoundedNodeEntails M N N'`, `N'` is non-empty, and `N'` reaches an accepting zone node in the
zone graph of a 1-ATA `A` with constants bounded by `M`, then `N` also reaches an accepting zone
node. -/
theorem boundedNodeEntails_reaches_accepting {Q S : Type*}
    (A : OneATA Q S) (M : ℕ) (hM : A.ConstBoundedBy M) {N N' : ZoneNode Q}
    (hne' : N'.zone.IsNonempty) (hb : BoundedNodeEntails M N N')
    (hreach' : ∃ Nf, ZoneGraph.Reachable A N' Nf ∧ Nf.IsAccepting A) :
    ∃ Nf, ZoneGraph.Reachable A N Nf ∧ Nf.IsAccepting A := by
  classical
  rcases hreach' with ⟨Nacc', hreach, haccN'⟩
  have hneAcc' : Nacc'.zone.IsNonempty := ZoneGraph.reachable_nonempty hne' hreach
  obtain ⟨γacc', hγacc'⟩ := (ZoneNode.semantics_nonempty_iff Nacc').2 hneAcc'
  obtain ⟨w, γ', γacc₀', hγ', hsub, hrun'⟩ := ZoneGraph.sound_aux hreach hγacc'
  have hfin' : Config.IsAccepting A.accepting γacc₀' :=
    Config.isAccepting_mono hsub ((ZoneNode.isAccepting_iff_of_mem hγacc').1 haccN')
  rw [ZoneNode.mem_semantics_iff, ZoneNode.satConfig_iff] at hγ'
  rcases hγ' with ⟨hAct', hsat', hmemγ'⟩
  rcases hb with ⟨hvars, hIA, hval⟩
  obtain ⟨v, hsat, hreq⟩ := hval (fun y ↦ (hAct' y : ℝ)) hsat'
  have hvnn := ((Zone.satVal_iff N.zone v).1 hsat).1
  let hAct : {x // x ∈ N.zone.vars} → NNReal := fun x ↦ ⟨v x, hvnn x⟩
  let γ : Config Q := N.configOf hAct
  -- Build a `RegionSim M γ γ'` directly from `hreq` and `hIA` (no separation needed!).
  have hsim : RegionSim M γ γ' := by
    have hpick : ∀ s : {s // s ∈ γ},
        ∃ (t : {t // t ∈ γ'}),
          t.1.1 = s.1.1 ∧
          ((s.1.2 = .inactive ∧ t.1.2 = .inactive) ∨
           ∃ x : {x // x ∈ N.zone.vars},
             s.1.2 = .active (hAct x) ∧
             t.1.2 = .active (hAct' ⟨x.1, hvars ▸ x.2⟩)) := by
      rintro ⟨s, hs⟩
      rcases (ZoneNode.mem_configOf_iff N hAct s).1 hs with ⟨x, rfl⟩ | ⟨q, hq, rfl⟩
      · let y : {y // y ∈ N'.zone.vars} := ⟨x.1, hvars ▸ x.2⟩
        have ht : (x.1.1, ClockVal.active (hAct' y)) ∈ γ' := (hmemγ' _).2 (Or.inl ⟨y, rfl⟩)
        exact ⟨⟨(x.1.1, .active (hAct' y)), ht⟩, rfl, Or.inr ⟨x, rfl, rfl⟩⟩
      · have ht : (q, ClockVal.inactive) ∈ γ' := (hmemγ' _).2 (Or.inr ⟨q, hIA hq, rfl⟩)
        exact ⟨⟨(q, .inactive), ht⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
    let f : {s // s ∈ γ} → {t // t ∈ γ'} := fun s ↦ (hpick s).choose
    refine ⟨f, fun s ↦ (hpick s).choose_spec.1, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
    · rcases (hpick s).choose_spec.2 with ⟨hs, hf⟩ | ⟨x, hs, hf⟩
      · rw [hs, hf]; exact ClockRegionEquiv.refl M .inactive
      · rw [hs, hf]
        refine ⟨by simp, ?_, fun x₁ x₂ h1 h2 hx₁ ↦ ?_⟩
        · rw [ClockVal.isBounded_active, ClockVal.isBounded_active]
          exact hreq.2.1 x
        · injection h1 with hx1; injection h2 with hx2; subst hx1; subst hx2
          exact hreq.2.2.1 x hx₁
    · intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hb₁ hb₂
      rcases (hpick s₁).choose_spec.2 with ⟨hs₁, _⟩ | ⟨z₁, hs₁, hf₁⟩
      · rw [hs₁] at hx₁; cases hx₁
      · rcases (hpick s₂).choose_spec.2 with ⟨hs₂, _⟩ | ⟨z₂, hs₂, hf₂⟩
        · rw [hs₂] at hx₂; cases hx₂
        · rw [hs₁] at hx₁; rw [hs₂] at hx₂; rw [hf₁] at hy₁; rw [hf₂] at hy₂
          injection hx₁ with h1; injection hx₂ with h2
          injection hy₁ with h3; injection hy₂ with h4
          subst h1; subst h2; subst h3; subst h4
          exact hreq.2.2.2 z₁ z₂ hb₁ hb₂
  obtain ⟨w₁, hacc₁⟩ := regionSim_acceptsFrom hM hsim
    ((OneATA.acceptsFrom_iff _ _ _).2 ⟨γacc₀', hrun', hfin'⟩)
  rw [OneATA.acceptsFrom_iff] at hacc₁
  rcases hacc₁ with ⟨γacc, hrun₁, hfin₁⟩
  obtain ⟨Nacc, hreach₁, hγacc⟩ :=
    ZoneGraph.complete_aux (ZoneNode.configOf_mem_semantics hsat) hrun₁
  exact ⟨Nacc, hreach₁, (ZoneNode.isAccepting_iff_of_mem hγacc).2 hfin₁⟩

/-! ### Finite `M`-Region Signatures and WQO for Bounded-Width Zones -/

/-- Discrete `M`-region signature of a non-negative valuation on a finite variable set `U`. -/
private noncomputable def valRegionSig {Q : Type*} (U : Finset (ZoneVar Q)) (M : ℕ)
    (v : {x // x ∈ U} → ℝ) :
    ({x // x ∈ U} → Option (Fin (M + 1) × Bool)) × ({x // x ∈ U} → {y // y ∈ U} → Bool) :=
  (fun x ↦
    if h : v x ≤ (M : ℝ) then
      if hnn : 0 ≤ v x then
        some (⟨(⌊v x⌋).toNat, by
          have hfl : ⌊v x⌋ ≤ (M : ℤ) := Int.floor_le_iff.2 (by push_cast; linarith)
          have hnn' : 0 ≤ ⌊v x⌋ := Int.floor_nonneg.2 hnn
          omega⟩, decide (Int.fract (v x) = 0))
      else none
    else none,
   fun x y ↦ decide (Int.fract (v x) ≤ Int.fract (v y)))

private theorem valRegionEquiv_of_sig_eq {Q : Type*} {U : Finset (ZoneVar Q)} {M : ℕ}
    {v₁ v₂ : {x // x ∈ U} → ℝ}
    (hnn₁ : ∀ x, 0 ≤ v₁ x) (hnn₂ : ∀ x, 0 ≤ v₂ x)
    (hsig : valRegionSig U M v₁ = valRegionSig U M v₂) :
    ValRegionEquiv M v₁ v₂ := by
  have h1 := congrArg Prod.fst hsig
  have h2 := congrArg Prod.snd hsig
  refine ⟨fun x ↦ ⟨hnn₁ x, hnn₂ x⟩, fun x ↦ ?_, fun x hx₁ ↦ ?_, fun x y _ _ ↦ ?_⟩
  · have hx := congrFun h1 x
    dsimp only [valRegionSig] at hx
    by_cases h1M : v₁ x ≤ (M : ℝ) <;> by_cases h2M : v₂ x ≤ (M : ℝ) <;>
      simp [h1M, h2M, hnn₁ x, hnn₂ x] at hx ⊢
  · have hx := congrFun h1 x
    dsimp only [valRegionSig] at hx
    have hx₂ : v₂ x ≤ (M : ℝ) := by
      by_cases h2M : v₂ x ≤ (M : ℝ)
      · exact h2M
      · simp [hx₁, h2M, hnn₁ x] at hx
    simp only [hx₁, hnn₁ x, hx₂, hnn₂ x, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
      Fin.mk.injEq, decide_eq_decide] at hx
    have hfl1 := Int.floor_nonneg.2 (hnn₁ x)
    have hfl2 := Int.floor_nonneg.2 (hnn₂ x)
    exact ⟨by omega, hx.2⟩
  · have hxy := congrFun (congrFun h2 x) y
    simpa [valRegionSig] using hxy

/-- **Unconditional WQO of `BoundedNodeEntails M` on any bounded-width family of zone nodes**
(`main.tex:1261-1277`): when `Q` is finite and all active variables stay within a finite variable
universe `U : Finset (ZoneVar Q)` (e.g. `Q × {1..k}` for a 1-ATA of width `k`),
`BoundedNodeEntails M` is a well-quasi-order. -/
theorem wellQuasiOrdered_boundedNodeEntails {Q : Type*} [Finite Q] (M : ℕ)
    (U : Finset (ZoneVar Q)) :
    WellQuasiOrdered (fun N N' : {N : ZoneNode Q // N.zone.vars ⊆ U} ↦
      BoundedNodeEntails M N.1 N'.1) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let Sig := ({x // x ∈ U} → Option (Fin (M + 1) × Bool)) × ({x // x ∈ U} → {y // y ∈ U} → Bool)
  let extVal (N : {N : ZoneNode Q // N.zone.vars ⊆ U}) (v : {x // x ∈ N.1.zone.vars} → ℝ) :
      {x // x ∈ U} → ℝ :=
    fun x ↦ if h : x.1 ∈ N.1.zone.vars then v ⟨x.1, h⟩ else 0
  let sigSet (N : {N : ZoneNode Q // N.zone.vars ⊆ U}) : Set Sig :=
    {s | ∃ v, N.1.zone.SatVal v ∧ valRegionSig U M (extVal N v) = s}
  let Key := U.powerset × Finset Q × Set Sig
  let keyOf (N : {N : ZoneNode Q // N.zone.vars ⊆ U}) : Key :=
    (⟨N.1.zone.vars, Finset.mem_powerset.2 N.2⟩, N.1.inactive, sigSet N)
  have : Finite Key := by
    have : Finite Sig := inferInstance
    infer_instance
  intro seq
  obtain ⟨m, n, hmn, hkeyEq⟩ :=
    Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun k ↦ keyOf (seq k))
      fun _ ↦ Set.mem_univ _
  refine ⟨m, n, hmn, ?_⟩
  have hvars : (seq m).1.zone.vars = (seq n).1.zone.vars :=
    congrArg (fun k : Key ↦ k.1.1) hkeyEq
  have hIA : (seq m).1.inactive = (seq n).1.inactive :=
    congrArg (fun k : Key ↦ k.2.1) hkeyEq
  have hSigs : sigSet (seq m) = sigSet (seq n) :=
    congrArg (fun k : Key ↦ k.2.2) hkeyEq
  refine ⟨hvars, hIA ▸ Finset.Subset.rfl, fun v' hv' ↦ ?_⟩
  have hmem : valRegionSig U M (extVal (seq n) v') ∈ sigSet (seq m) := by
    rw [hSigs]; exact ⟨v', hv', rfl⟩
  rcases hmem with ⟨v, hv, hsigEq⟩
  have hnn1 : ∀ x : {x // x ∈ U}, 0 ≤ extVal (seq m) v x := fun x ↦ by
    dsimp only [extVal]; split_ifs with h
    · exact ((Zone.satVal_iff _ v).1 hv).1 ⟨x.1, h⟩
    · exact le_rfl
  have hnn2 : ∀ x : {x // x ∈ U}, 0 ≤ extVal (seq n) v' x := fun x ↦ by
    dsimp only [extVal]; split_ifs with h
    · exact ((Zone.satVal_iff _ v').1 hv').1 ⟨x.1, h⟩
    · exact le_rfl
  have hregU := valRegionEquiv_of_sig_eq hnn1 hnn2 hsigEq
  refine ⟨v, hv, ?_⟩
  have hval1 : ∀ x : {x // x ∈ (seq m).1.zone.vars},
      extVal (seq m) v ⟨x.1, (seq m).2 x.2⟩ = v x := fun x ↦ by
    simp [extVal, x.2]
  have hval2 : ∀ x : {x // x ∈ (seq m).1.zone.vars},
      extVal (seq n) v' ⟨x.1, (seq m).2 x.2⟩ = v' ⟨x.1, hvars ▸ x.2⟩ := fun x ↦ by
    have hx' : x.1 ∈ (seq n).1.zone.vars := hvars ▸ x.2
    simp [extVal, hx']
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, fun x y hx hy ↦ ?_⟩
  · simpa only [hval1, hval2] using hregU.1 ⟨x.1, (seq m).2 x.2⟩
  · simpa only [hval1, hval2] using hregU.2.1 ⟨x.1, (seq m).2 x.2⟩
  · simpa only [hval1, hval2] using hregU.2.2.1 ⟨x.1, (seq m).2 x.2⟩ (by rwa [hval1])
  · simpa only [hval1, hval2] using
      hregU.2.2.2 ⟨x.1, (seq m).2 x.2⟩ ⟨y.1, (seq m).2 y.2⟩ (by rwa [hval1]) (by rwa [hval1])

/-- **Bounded-width zone-graph termination theorem (`main.tex:1271-1277`)**: any infinite path
of zone nodes over a finite location set `Q` whose active variable indices stay bounded by `k`
(i.e. `∀ x ∈ N.zone.vars, x.2 ≤ k`) contains `m < n` with `BoundedNodeEntails M (seq m) (seq n)`. -/
theorem boundedWidth_termination {Q : Type*} [Finite Q] (M k : ℕ) (seq : ℕ → ZoneNode Q)
    (hbnd : ∀ n, ∀ x ∈ (seq n).zone.vars, x.2 ≤ k) :
    ∃ m n, m < n ∧ BoundedNodeEntails M (seq m) (seq n) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let U : Finset (ZoneVar Q) := Finset.univ ×ˢ Finset.range (k + 1)
  have hsub : ∀ n, (seq n).zone.vars ⊆ U := fun n x hx ↦
    Finset.mem_product.2 ⟨Finset.mem_univ x.1, Finset.mem_range.2 (Nat.lt_succ_of_le (hbnd n x hx))⟩
  exact wellQuasiOrdered_boundedNodeEntails M U fun n ↦ ⟨seq n, hsub n⟩

/-! ### Part 3: Compound Timed Automaton × 1-ATA Model Checking (`sec:zg-mc`) -/

/-- A timed automaton `A` with locations `P`, clocks `C`, alphabet `S`, initial location `init`,
accepting predicate `accepting`, and transitions `(p, a, guard, reset, p')`
(`main.tex:1800-1813`). -/
structure TimedAutomaton (P C S : Type*) where
  /-- Initial location of the timed automaton. -/
  init : P
  /-- Accepting locations of the timed automaton. -/
  accepting : P → Prop
  /-- Transition relation: `trans p a g R p'` means location `p` can take an `a`-transition
  to `p'` when every clock `c` satisfies guard interval `g c`, resetting clocks `c ∈ R` to `0`. -/
  trans : P → S → (C → Interval) → (C → Bool) → P → Prop

/-- All guard constants appearing in a timed automaton `A` are bounded by `M`. -/
@[expose] def TimedAutomaton.ConstBoundedBy {P C S : Type*} (A : TimedAutomaton P C S) (M : ℕ) :
    Prop :=
  ∀ p a g R p', A.trans p a g R p' → ∀ c, (g c).maxConst ≤ M

/-- A compound configuration `{(p, ȳ), γ}` of `A × B` (`main.tex:1806-1809`). -/
structure CompoundConfig (P C Q : Type*) where
  /-- Current location of the timed automaton `A`. -/
  loc : P
  /-- Current clock valuation `ȳ : C → ℝ≥0` of the timed automaton `A`. -/
  clocks : C → NNReal
  /-- Current configuration `γ` of the 1-ATA `B`. -/
  ataCfg : Config Q

/-- Synchronized compound step `(p, ȳ, γ) —(t, a)→ (p', ȳ', γ')` in `A × B`
(`main.tex:1809-1811`): advance all clocks of `A` and `B` by `t : NNReal`, then fire a valid
`a`-edge of `A` and a discrete `a`-step of `B`. -/
@[expose] def CompoundStep {P C Q S : Type*}
    (A : TimedAutomaton P C S) (B : OneATA Q S)
    (c₁ : CompoundConfig P C Q) (t : NNReal) (a : S) (c₂ : CompoundConfig P C Q) : Prop :=
  (∃ g R, A.trans c₁.loc a g R c₂.loc ∧
    (∀ cl, (g cl).mem ((c₁.clocks cl + t : NNReal) : ℝ)) ∧
    ∀ cl, c₂.clocks cl = if R cl then 0 else c₁.clocks cl + t) ∧
  B.Step t a c₁.ataCfg c₂.ataCfg

/-- Acceptance of a finite timed word from a compound configuration (`main.tex:1811-1813`). -/
inductive CompoundAcceptsFrom {P C Q S : Type*}
    (A : TimedAutomaton P C S) (B : OneATA Q S) :
    CompoundConfig P C Q → TimedWord S → Prop
  | nil {c : CompoundConfig P C Q} :
      A.accepting c.loc → Config.IsAccepting B.accepting c.ataCfg → CompoundAcceptsFrom A B c []
  | cons {c₁ c₂ : CompoundConfig P C Q} {t : NNReal} {a : S} {w : TimedWord S} :
      CompoundStep A B c₁ t a c₂ → CompoundAcceptsFrom A B c₂ w →
      CompoundAcceptsFrom A B c₁ ((t, a) :: w)

/-- **Compound configuration entailment** (`main.tex:1831`):
`{(p, ȳ), γ} ⊑_M {(p', ȳ'), γ'}` iff `p = p'` and there exist `γ'' ⊆ γ'` and a location-preserving
bijection `h : γ ≃ γ''` such that `ȳ ∪ γ ≃_M ȳ' ∪ γ''` via `id` on `C` and `h` on `γ`. -/
@[expose] def CompoundConfigEntails {P C Q : Type*} (M : ℕ)
    (c₁ c₂ : CompoundConfig P C Q) : Prop :=
  c₁.loc = c₂.loc ∧
  ∃ (γ'' : Config Q), γ'' ⊆ c₂.ataCfg ∧
    ∃ h : {s // s ∈ c₁.ataCfg} ≃ {s // s ∈ γ''},
      (∀ s, (h s).1.1 = s.1.1) ∧
      (∀ cl, ClockRegionEquiv M (.active (c₁.clocks cl)) (.active (c₂.clocks cl))) ∧
      (∀ s, ClockRegionEquiv M s.1.2 (h s).1.2) ∧
      (∀ cl₁ cl₂, ClockFractOrderEq M (.active (c₁.clocks cl₁)) (.active (c₁.clocks cl₂))
        (.active (c₂.clocks cl₁)) (.active (c₂.clocks cl₂))) ∧
      (∀ cl s, ClockFractOrderEq M (.active (c₁.clocks cl)) s.1.2
        (.active (c₂.clocks cl)) (h s).1.2) ∧
      (∀ s cl, ClockFractOrderEq M s.1.2 (.active (c₁.clocks cl))
        (h s).1.2 (.active (c₂.clocks cl))) ∧
      (∀ s₁ s₂, ClockFractOrderEq M s₁.1.2 s₂.1.2 (h s₁).1.2 (h s₂).1.2)

/-- Function-based compound region simulation (`id` on `C`, function `f : γ₁ → γ₂` on `B`),
preserved by both timed and discrete compound transitions. -/
@[expose] def CompoundRegionSim {P C Q : Type*} (M : ℕ)
    (c₁ c₂ : CompoundConfig P C Q) : Prop :=
  c₁.loc = c₂.loc ∧
  ∃ f : {s // s ∈ c₁.ataCfg} → {s // s ∈ c₂.ataCfg},
    (∀ s, (f s).1.1 = s.1.1) ∧
    (∀ cl, ClockRegionEquiv M (.active (c₁.clocks cl)) (.active (c₂.clocks cl))) ∧
    (∀ s, ClockRegionEquiv M s.1.2 (f s).1.2) ∧
    (∀ cl₁ cl₂, ClockFractOrderEq M (.active (c₁.clocks cl₁)) (.active (c₁.clocks cl₂))
      (.active (c₂.clocks cl₁)) (.active (c₂.clocks cl₂))) ∧
    (∀ cl s, ClockFractOrderEq M (.active (c₁.clocks cl)) s.1.2
      (.active (c₂.clocks cl)) (f s).1.2) ∧
    (∀ s cl, ClockFractOrderEq M s.1.2 (.active (c₁.clocks cl))
      (f s).1.2 (.active (c₂.clocks cl))) ∧
    (∀ s₁ s₂, ClockFractOrderEq M s₁.1.2 s₂.1.2 (f s₁).1.2 (f s₂).1.2)

theorem CompoundConfigEntails.toRegionSim {P C Q : Type*} {M : ℕ}
    {c₁ c₂ : CompoundConfig P C Q} (h : CompoundConfigEntails M c₁ c₂) :
    CompoundRegionSim M c₁ c₂ := by
  rcases h with ⟨hloc, γ'', hsub, e, hL, hC, hS, hCC, hCS, hSC, hSS⟩
  exact ⟨hloc, fun s ↦ ⟨(e s).1, hsub (e s).2⟩, hL, hC, hS, hCC, hCS, hSC, hSS⟩

/-- Helper: `ClockFractOrderEq` when one or both clocks are `active 0` (which has `fract = 0`),
assuming individual `ClockRegionEquiv`. -/
private theorem clockFractOrderEq_of_eq_or_zero {M : ℕ} {v₁ v₂ w₁ w₂ : ClockVal}
    (hr₁ : ClockRegionEquiv M v₁ w₁)
    (h : (v₁ = .active 0 ∧ w₁ = .active 0) ∨ (v₂ = .active 0 ∧ w₂ = .active 0)) :
    ClockFractOrderEq M v₁ v₂ w₁ w₂ := by
  intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hb₁ _
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hx₁; rw [h2] at hy₁
    injection hx₁ with h1'; injection hy₁ with h2'; subst h1'; subst h2'
    simp [Int.fract_nonneg]
  · rw [h1] at hx₂; rw [h2] at hy₂
    injection hx₂ with h1'; injection hy₂ with h2'; subst h1'; subst h2'
    simp only [NNReal.coe_zero, Int.fract_zero]
    have hfr0 := (hr₁.2.2 x₁ y₁ hx₁ hy₁ hb₁).2
    constructor <;> intro hle
    · exact le_of_eq (hfr0.1 (le_antisymm hle (Int.fract_nonneg _)))
    · exact le_of_eq (hfr0.2 (le_antisymm hle (Int.fract_nonneg _)))

/-- **Soundness of compound entailment (`main.tex:1831`)**: if `c₁ ⊑_M c₂` (or even
`CompoundRegionSim M c₁ c₂`) and `c₂` accepts a timed word, then `c₁` accepts a timed word with
the same discrete actions. -/
theorem compoundRegionSim_acceptsFrom {P C Q S : Type*} [Finite C]
    (A : TimedAutomaton P C S) (B : OneATA Q S) (M : ℕ)
    (hMA : A.ConstBoundedBy M) (hMB : B.ConstBoundedBy M)
    {c₁ c₂ : CompoundConfig P C Q} (hsim : CompoundRegionSim M c₁ c₂)
    {w : TimedWord S} (hacc : CompoundAcceptsFrom A B c₂ w) :
    ∃ w' : TimedWord S, w'.map Prod.snd = w.map Prod.snd ∧ CompoundAcceptsFrom A B c₁ w' := by
  classical
  have : Fintype C := Fintype.ofFinite C
  induction hacc generalizing c₁ with
  | @nil c₂ hAccA hAccB =>
    rcases hsim with ⟨hloc, f, hL, _, hS, _, _, _, hSS⟩
    have hsimB : RegionSim M c₁.ataCfg c₂.ataCfg := ⟨f, hL, hS, hSS⟩
    exact ⟨[], rfl, CompoundAcceptsFrom.nil (hloc ▸ hAccA) (hsimB.isAccepting hAccB)⟩
  | @cons c₂ c₂' t a w hstep hrest ih =>
    rcases hsim with ⟨hloc, f, hL, hC, hS, hCC, hCS, hSC, hSS⟩
    -- Tag every `C`-clock and every element of `c₁.ataCfg` with a unique location in `Idx`
    -- so we can invoke `regionEquiv_timed_step` directly for the synchronized delay `t₁`.
    let Idx := C ⊕ {s // s ∈ c₁.ataCfg}
    let val₁ : Idx → ClockVal
      | .inl cl => .active (c₁.clocks cl)
      | .inr s => s.1.2
    let val₂ : Idx → ClockVal
      | .inl cl => .active (c₂.clocks cl)
      | .inr s => (f s).1.2
    let γ₁ : Config Idx := Finset.univ.image fun u : Idx ↦ (u, val₁ u)
    let γ₂ : Config Idx := Finset.univ.image fun u : Idx ↦ (u, val₂ u)
    let toγ₁ : Idx ≃ {p // p ∈ γ₁} :=
      Equiv.ofBijective (fun u ↦ ⟨(u, val₁ u), Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩⟩)
        ⟨fun a b h ↦ congrArg (fun p : {p // p ∈ γ₁} ↦ p.1.1) h,
         fun ⟨p, hp⟩ ↦ by rcases Finset.mem_image.1 hp with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩⟩
    let toγ₂ : Idx ≃ {p // p ∈ γ₂} :=
      Equiv.ofBijective (fun u ↦ ⟨(u, val₂ u), Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩⟩)
        ⟨fun a b h ↦ congrArg (fun p : {p // p ∈ γ₂} ↦ p.1.1) h,
         fun ⟨p, hp⟩ ↦ by rcases Finset.mem_image.1 hp with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩⟩
    have hreqγ : RegionEquiv M γ₁ γ₂ := by
      refine ⟨toγ₁.symm.trans toγ₂, fun p ↦ ?_, fun p ↦ ?_, fun p₁ p₂ ↦ ?_⟩
      · obtain ⟨u, rfl⟩ := toγ₁.surjective p
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl
      · obtain ⟨u, rfl⟩ := toγ₁.surjective p
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        cases u with
        | inl cl => exact hC cl
        | inr s => exact hS s
      · obtain ⟨u₁, rfl⟩ := toγ₁.surjective p₁
        obtain ⟨u₂, rfl⟩ := toγ₁.surjective p₂
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        cases u₁ with
        | inl cl₁ =>
          cases u₂ with
          | inl cl₂ => exact hCC cl₁ cl₂
          | inr s₂ => exact hCS cl₁ s₂
        | inr s₁ =>
          cases u₂ with
          | inl cl₂ => exact hSC s₁ cl₂
          | inr s₂ => exact hSS s₁ s₂
    obtain ⟨t₁, eT, hLT, hRegT, hOrdT⟩ := regionEquiv_timed_step hreqγ t
    -- Extract shifted region equivalence & fractional order per `Idx`.
    have hmem₁ : ∀ u : Idx, (u, (val₁ u).addDelay t₁) ∈ Config.shift t₁ γ₁ := fun u ↦
      (Config.mem_shift_iff t₁ γ₁ _).2 ⟨val₁ u, Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩, rfl⟩
    have hmem₂ : ∀ u : Idx, (u, (val₂ u).addDelay t) ∈ Config.shift t γ₂ := fun u ↦
      (Config.mem_shift_iff t γ₂ _).2 ⟨val₂ u, Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩, rfl⟩
    have heT_apply : ∀ u : Idx,
        (eT ⟨(u, (val₁ u).addDelay t₁), hmem₁ u⟩).1 = (u, (val₂ u).addDelay t) := by
      intro u
      have hlocU := hLT ⟨(u, (val₁ u).addDelay t₁), hmem₁ u⟩
      rcases (Config.mem_shift_iff t γ₂ _).1 (eT ⟨(u, (val₁ u).addDelay t₁), hmem₁ u⟩).2 with
        ⟨v, hv, hEq⟩
      rcases Finset.mem_image.1 hv with ⟨u', _, hu'⟩
      have huEq : u' = u := (congrArg Prod.fst hu').trans hlocU
      subst huEq
      have hvEq : v = val₂ u' := (congrArg Prod.snd hu').symm
      rw [hvEq] at hEq
      exact Prod.ext hlocU hEq
    have hRegIdx : ∀ u : Idx, ClockRegionEquiv M ((val₁ u).addDelay t₁) ((val₂ u).addDelay t) := by
      intro u
      have hr := hRegT ⟨(u, (val₁ u).addDelay t₁), hmem₁ u⟩
      rwa [heT_apply u] at hr
    have hOrdIdx : ∀ u₁ u₂ : Idx,
        ClockFractOrderEq M ((val₁ u₁).addDelay t₁) ((val₁ u₂).addDelay t₁)
          ((val₂ u₁).addDelay t) ((val₂ u₂).addDelay t) := by
      intro u₁ u₂
      have ho := hOrdT ⟨(u₁, (val₁ u₁).addDelay t₁), hmem₁ u₁⟩
        ⟨(u₂, (val₁ u₂).addDelay t₁), hmem₁ u₂⟩
      rw [heT_apply u₁, heT_apply u₂] at ho
      exact ho
    -- Lift the discrete step on `A` and on `B` simultaneously.
    rcases hstep with ⟨⟨g, R, htransA, hguardA, hresetA⟩, hstepB⟩
    -- Build shifted `B`-simulation `fS : Config.shift t₁ c₁.ataCfg → Config.shift t c₂.ataCfg`.
    let pre₁ : {r // r ∈ Config.shift t₁ c₁.ataCfg} → {s // s ∈ c₁.ataCfg} := fun r ↦
      let hex := (Config.mem_shift_iff t₁ c₁.ataCfg r.1).1 r.2
      ⟨(r.1.1, hex.choose), hex.choose_spec.1⟩
    have hpre₁_val : ∀ r, r.1.2 = (pre₁ r).1.2.addDelay t₁ := fun r ↦
      ((Config.mem_shift_iff t₁ c₁.ataCfg r.1).1 r.2).choose_spec.2
    let fS : {r // r ∈ Config.shift t₁ c₁.ataCfg} → {r // r ∈ Config.shift t c₂.ataCfg} := fun r ↦
      ⟨((f (pre₁ r)).1.1, (f (pre₁ r)).1.2.addDelay t),
        (Config.mem_shift_iff t c₂.ataCfg _).2 ⟨(f (pre₁ r)).1.2, (f (pre₁ r)).2, rfl⟩⟩
    have hfS_loc : ∀ r, (fS r).1.1 = r.1.1 := fun r ↦ hL (pre₁ r)
    have hfS_reg : ∀ r, ClockRegionEquiv M r.1.2 (fS r).1.2 := fun r ↦ by
      rw [hpre₁_val r]; exact hRegIdx (.inr (pre₁ r))
    rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstepB
    rcases hstepB with ⟨ch₂, hch₂Mem, hch₂Sat, hγ₂'⟩
    let ch₁ : State Q → Conjunct Q := fun s ↦
      if hs : s ∈ Config.shift t₁ c₁.ataCfg then ch₂ (fS ⟨s, hs⟩).1 else []
    let γ₁' : Config Q := (Config.shift t₁ c₁.ataCfg).biUnion fun s ↦ Conjunct.minModel (ch₁ s) s.2
    let c₁' : CompoundConfig P C Q :=
      { loc := c₂'.loc
        clocks := fun cl ↦ if R cl then 0 else c₁.clocks cl + t₁
        ataCfg := γ₁' }
    have hstep₁ : CompoundStep A B c₁ t₁ a c₁' := by
      refine ⟨⟨g, R, hloc ▸ htransA, fun cl ↦ ?_, fun _ ↦ rfl⟩, ?_⟩
      · have hclReg := hRegIdx (.inl cl)
        dsimp only [val₁, val₂] at hclReg
        rw [ClockVal.addDelay_active, ClockVal.addDelay_active] at hclReg
        have hsat := (hclReg.satInterval_iff (hMA _ _ _ _ _ htransA cl)).2
          ((ClockVal.satInterval_active _ _).2 (hguardA cl))
        exact (ClockVal.satInterval_active _ _).1 hsat
      · rw [OneATA.step_iff, OneATA.discreteStep_iff]
        refine ⟨ch₁, ?_, ?_, fun r ↦ by simp only [c₁', γ₁', Finset.mem_biUnion]⟩
        · intro s hs
          simp only [ch₁, hs, ↓reduceDIte]
          rw [← hfS_loc ⟨s, hs⟩]
          exact hch₂Mem (fS ⟨s, hs⟩).1 (fS ⟨s, hs⟩).2
        · intro s hs
          simp only [ch₁, hs, ↓reduceDIte]
          rw [Conjunct.satisfiableAt_iff]
          intro at0 hat0
          have hsat2 := (Conjunct.satisfiableAt_iff _ _).1
            (hch₂Sat (fS ⟨s, hs⟩).1 (fS ⟨s, hs⟩).2) at0 hat0
          cases at0 with
          | ff => exact hsat2
          | guard I =>
            dsimp only at hsat2 ⊢
            have hCMem := hch₂Mem (fS ⟨s, hs⟩).1 (fS ⟨s, hs⟩).2
            have hIM : I.maxConst ≤ M :=
              le_trans (Atom.maxConst_guard I ▸ Conjunct.maxConst_of_mem hat0)
                (le_trans (DNF.maxConst_of_mem hCMem) ((OneATA.constBoundedBy_iff B M).1 hMB _ a))
            exact ((hfS_reg ⟨s, hs⟩).satInterval_iff hIM).2 hsat2
          | _ => trivial
    -- Build the successor compound simulation `CompoundRegionSim M c₁' c₂'`.
    have hparent : ∀ r : {r // r ∈ γ₁'}, ∃ s : {s // s ∈ Config.shift t₁ c₁.ataCfg},
        r.1 ∈ Conjunct.minModel (ch₂ (fS s).1) s.1.2 := by
      intro r
      have hr := r.2
      simp only [γ₁', Finset.mem_biUnion] at hr
      rcases hr with ⟨s, hs, hmin⟩
      simp only [ch₁, hs, ↓reduceDIte] at hmin
      exact ⟨⟨s, hs⟩, hmin⟩
    have himg : ∀ r : {r // r ∈ γ₁'},
        ∃ (s₂ : State Q), s₂ ∈ c₂'.ataCfg ∧ s₂.1 = r.1.1 ∧
          ((r.1.2 = .inactive ∧ s₂.2 = .inactive) ∨
           (r.1.2 = .active 0 ∧ s₂.2 = .active 0) ∨
           ∃ u : Idx, r.1.2 = (val₁ u).addDelay t₁ ∧ s₂.2 = (val₂ u).addDelay t) := by
      intro r
      let s := (hparent r).choose
      have hmin := (hparent r).choose_spec
      rw [Conjunct.mem_minModel_iff] at hmin
      rcases hmin with ⟨hloc_a, hr2⟩ | ⟨hres_a, hr2⟩ | ⟨hdeact_a, hr2⟩
      · refine ⟨(r.1.1, (fS s).1.2), ?_, rfl, Or.inr (Or.inr ⟨.inr (pre₁ s), ?_, rfl⟩)⟩
        · exact (hγ₂' _).2 ⟨(fS s).1, (fS s).2,
            (Conjunct.mem_minModel_iff _ _ _).2 (Or.inl ⟨hloc_a, rfl⟩)⟩
        · rw [hr2, hpre₁_val s]
      · refine ⟨(r.1.1, .active 0), ?_, rfl, Or.inr (Or.inl ⟨hr2, rfl⟩)⟩
        exact (hγ₂' _).2 ⟨(fS s).1, (fS s).2,
          (Conjunct.mem_minModel_iff _ _ _).2 (Or.inr (Or.inl ⟨hres_a, rfl⟩))⟩
      · refine ⟨(r.1.1, .inactive), ?_, rfl, Or.inl ⟨hr2, rfl⟩⟩
        exact (hγ₂' _).2 ⟨(fS s).1, (fS s).2,
          (Conjunct.mem_minModel_iff _ _ _).2 (Or.inr (Or.inr ⟨hdeact_a, rfl⟩))⟩
    let f' : {r // r ∈ γ₁'} → {r // r ∈ c₂'.ataCfg} := fun r ↦
      ⟨(himg r).choose, (himg r).choose_spec.1⟩
    have hclkCase : ∀ cl : C,
        (ClockVal.active (c₁'.clocks cl) = .active 0 ∧
          ClockVal.active (c₂'.clocks cl) = .active 0) ∨
        ∃ u : Idx, ClockVal.active (c₁'.clocks cl) = (val₁ u).addDelay t₁ ∧
          ClockVal.active (c₂'.clocks cl) = (val₂ u).addDelay t := by
      intro cl
      dsimp only [c₁']
      rw [hresetA cl]
      by_cases hR : R cl = true
      · simp [hR]
      · simp only [hR, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨.inl cl, (ClockVal.addDelay_active _ _).symm,
          (ClockVal.addDelay_active _ _).symm⟩
    have hregFromCase : ∀ {v₁ v₂ : ClockVal},
        ((v₁ = .inactive ∧ v₂ = .inactive) ∨
         (v₁ = .active 0 ∧ v₂ = .active 0) ∨
         ∃ u : Idx, v₁ = (val₁ u).addDelay t₁ ∧ v₂ = (val₂ u).addDelay t) →
        ClockRegionEquiv M v₁ v₂ := by
      rintro v₁ v₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
      · exact ClockRegionEquiv.refl M .inactive
      · exact ClockRegionEquiv.refl M (.active 0)
      · exact hRegIdx u
    have hordFromCase : ∀ {v₁ v₂ w₁ w₂ : ClockVal},
        ((v₁ = .inactive ∧ w₁ = .inactive) ∨
         (v₁ = .active 0 ∧ w₁ = .active 0) ∨
         ∃ u : Idx, v₁ = (val₁ u).addDelay t₁ ∧ w₁ = (val₂ u).addDelay t) →
        ((v₂ = .inactive ∧ w₂ = .inactive) ∨
         (v₂ = .active 0 ∧ w₂ = .active 0) ∨
         ∃ u : Idx, v₂ = (val₁ u).addDelay t₁ ∧ w₂ = (val₂ u).addDelay t) →
        ClockFractOrderEq M v₁ v₂ w₁ w₂ := by
      intro v₁ v₂ w₁ w₂ h1 h2
      have hr1 := hregFromCase h1
      rcases h1 with ⟨rfl, rfl⟩ | h1z | ⟨u₁, rfl, rfl⟩
      · intro _ _ _ _ hx1; cases hx1
      · exact clockFractOrderEq_of_eq_or_zero hr1 (Or.inl h1z)
      · rcases h2 with ⟨rfl, rfl⟩ | h2z | ⟨u₂, rfl, rfl⟩
        · intro _ _ _ _ _ hx2; cases hx2
        · exact clockFractOrderEq_of_eq_or_zero hr1 (Or.inr h2z)
        · exact hOrdIdx u₁ u₂
    have hsim' : CompoundRegionSim M c₁' c₂' :=
      ⟨rfl, f', fun r ↦ (himg r).choose_spec.2.1,
       fun cl ↦ hregFromCase (Or.inr (hclkCase cl)),
       fun r ↦ hregFromCase (himg r).choose_spec.2.2,
       fun cl₁ cl₂ ↦ hordFromCase (Or.inr (hclkCase cl₁)) (Or.inr (hclkCase cl₂)),
       fun cl r ↦ hordFromCase (Or.inr (hclkCase cl)) (himg r).choose_spec.2.2,
       fun r cl ↦ hordFromCase (himg r).choose_spec.2.2 (Or.inr (hclkCase cl)),
       fun r₁ r₂ ↦ hordFromCase (himg r₁).choose_spec.2.2 (himg r₂).choose_spec.2.2⟩
    obtain ⟨w', hmap', hacc'⟩ := ih hsim'
    exact ⟨(t₁, a) :: w', by simp [hmap'], CompoundAcceptsFrom.cons hstep₁ hacc'⟩

/-- Compound configuration entailment preserves timed-word acceptance (`main.tex:1831`). -/
theorem compoundConfigEntails_acceptsFrom {P C Q S : Type*} [Finite C]
    (A : TimedAutomaton P C S) (B : OneATA Q S) (M : ℕ)
    (hMA : A.ConstBoundedBy M) (hMB : B.ConstBoundedBy M)
    {c₁ c₂ : CompoundConfig P C Q} (h : CompoundConfigEntails M c₁ c₂)
    {w : TimedWord S} (hacc : CompoundAcceptsFrom A B c₂ w) :
    ∃ w' : TimedWord S, w'.map Prod.snd = w.map Prod.snd ∧ CompoundAcceptsFrom A B c₁ w' :=
  compoundRegionSim_acceptsFrom A B M hMA hMB h.toRegionSim hacc

/-- A compound zone node `(p, Z_{AB}, IA)` of `A × B` (`main.tex:1815-1818`), where `Z_{AB}` is
a zone over variables `(Sum.inl cl, 0)` for `cl : C` and `(Sum.inr q, i)` for 1-ATA variables. -/
structure CompoundZoneNode (P C Q : Type*) where
  /-- Location `p` of the timed automaton `A`. -/
  loc : P
  /-- Joint zone `Z_{AB}` over clocks of `A` and active variables of `B`. -/
  zone : Zone (C ⊕ Q)
  /-- Inactive locations `IA` of the 1-ATA `B`. -/
  inactive : Finset Q

/-- Semantics of a compound zone node `(p, Z_{AB}, IA)` (`main.tex:1818`). -/
@[expose] def CompoundZoneNode.SatConfig {P C Q : Type*}
    (N : CompoundZoneNode P C Q) (c : CompoundConfig P C Q) : Prop :=
  c.loc = N.loc ∧
  ∃ v : {x // x ∈ N.zone.vars} → NNReal,
    N.zone.SatVal (fun x ↦ (v x : ℝ)) ∧
    (∀ cl : C, ∃ hx : (Sum.inl cl, 0) ∈ N.zone.vars, c.clocks cl = v ⟨(Sum.inl cl, 0), hx⟩) ∧
    (∀ s : State Q, s ∈ c.ataCfg ↔
      (∃ (x : {x // x ∈ N.zone.vars}) (q : Q), x.1.1 = Sum.inr q ∧ s = (q, .active (v x))) ∨
      (∃ q ∈ N.inactive, s = (q, .inactive)))

/-- **Compound zone-node entailment** (`main.tex:1831`):
`(p, Z_{AB}, IA) ⊑_M (p', Z'_{AB}, IA')` iff every compound configuration satisfying `N'` is
entailed by some compound configuration satisfying `N`. -/
@[expose] def CompoundNodeEntails {P C Q : Type*} (M : ℕ)
    (N N' : CompoundZoneNode P C Q) : Prop :=
  ∀ c', N'.SatConfig c' → ∃ c, N.SatConfig c ∧ CompoundConfigEntails M c c'

/-- **Compound node entailment preserves acceptance** (`main.tex:1831`). -/
theorem compoundNodeEntails_preserves_accepting {P C Q S : Type*} [Finite C]
    (A : TimedAutomaton P C S) (B : OneATA Q S) (M : ℕ)
    (hMA : A.ConstBoundedBy M) (hMB : B.ConstBoundedBy M)
    {N N' : CompoundZoneNode P C Q} (hent : CompoundNodeEntails M N N')
    {c' : CompoundConfig P C Q} (hc' : N'.SatConfig c')
    {w : TimedWord S} (hacc : CompoundAcceptsFrom A B c' w) :
    ∃ c, N.SatConfig c ∧ ∃ w', w'.map Prod.snd = w.map Prod.snd ∧ CompoundAcceptsFrom A B c w' := by
  obtain ⟨c, hc, hce⟩ := hent c' hc'
  exact ⟨c, hc, compoundConfigEntails_acceptsFrom A B M hMA hMB hce hacc⟩

/-- **Compound configuration entailment is a WQO** (`main.tex:1831`) for finite `P`, `C`, `Q`. -/
theorem wellQuasiOrdered_compoundConfigEntails {P C Q : Type*} [Finite P] [Finite C] [Finite Q]
    (M : ℕ) : WellQuasiOrdered (CompoundConfigEntails (P := P) (C := C) (Q := Q) M) := by
  classical
  have : Fintype C := Fintype.ofFinite C
  have : Fintype Q := Fintype.ofFinite Q
  -- Embed `(p, ȳ, γ)` into `P × Config (C ⊕ Q)`!
  let toCfg (c : CompoundConfig P C Q) : Config (C ⊕ Q) :=
    (Finset.univ.image fun cl ↦ (Sum.inl cl, ClockVal.active (c.clocks cl))) ∪
    (c.ataCfg.image fun s ↦ (Sum.inr s.1, s.2))
  have hPreP : IsPreorder P Eq := { refl := fun _ ↦ rfl, trans := fun _ _ _ ↦ Eq.trans }
  have : Std.Refl (Eq : P → P → Prop) := ⟨fun _ ↦ rfl⟩
  have hWQO_P : WellQuasiOrdered (Eq : P → P → Prop) := Finite.wellQuasiOrdered _
  have hWQO_C : WellQuasiOrdered (ConfigEntails (Q := C ⊕ Q) M) :=
    wellQuasiOrdered_configEntails M
  have hWQO_prod := @WellQuasiOrdered.prod P (Config (C ⊕ Q)) Eq (ConfigEntails M)
    hPreP hWQO_P hWQO_C
  intro seq
  obtain ⟨m, n, hmn, hloc, γ'', hsub, e, hL, hReg, hOrd⟩ :=
    hWQO_prod (fun k ↦ ((seq k).loc, toCfg (seq k)))
  -- Each `Sum.inl cl` in `toCfg (seq m)` maps to the unique `Sum.inl cl` in `toCfg (seq n)`.
  have hInl : ∀ cl : C,
      (e ⟨(Sum.inl cl, .active ((seq m).clocks cl)),
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨cl, Finset.mem_univ cl, rfl⟩)⟩).1 =
        (Sum.inl cl, .active ((seq n).clocks cl)) := by
    intro cl
    let s : {s // s ∈ toCfg (seq m)} :=
      ⟨(Sum.inl cl, .active ((seq m).clocks cl)),
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨cl, Finset.mem_univ cl, rfl⟩)⟩
    have himg : (e s).1 ∈ toCfg (seq n) := hsub (e s).2
    have hlocE : (e s).1.1 = Sum.inl cl := hL s
    rcases Finset.mem_union.1 himg with hl | hr
    · rcases Finset.mem_image.1 hl with ⟨cl', _, hcl'⟩
      have : cl' = cl := Sum.inl.inj ((congrArg Prod.fst hcl').trans hlocE)
      subst this; exact hcl'.symm
    · rcases Finset.mem_image.1 hr with ⟨q, _, hq⟩
      have := (congrArg Prod.fst hq).trans hlocE; cases this
  -- Each `Sum.inr s` in `toCfg (seq m)` maps to some `Sum.inr t` with `t ∈ (seq n).ataCfg`!
  have hInr : ∀ s : {s // s ∈ (seq m).ataCfg},
      ∃ t : {t // t ∈ (seq n).ataCfg},
        (e ⟨(Sum.inr s.1.1, s.1.2),
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨s.1, s.2, rfl⟩)⟩).1 =
          (Sum.inr t.1.1, t.1.2) := by
    intro s
    let s' : {u // u ∈ toCfg (seq m)} :=
      ⟨(Sum.inr s.1.1, s.1.2), Finset.mem_union_right _ (Finset.mem_image.2 ⟨s.1, s.2, rfl⟩)⟩
    have himg : (e s').1 ∈ toCfg (seq n) := hsub (e s').2
    have hlocE : (e s').1.1 = Sum.inr s.1.1 := hL s'
    rcases Finset.mem_union.1 himg with hl | hr
    · rcases Finset.mem_image.1 hl with ⟨cl, _, hcl⟩
      have := (congrArg Prod.fst hcl).trans hlocE; cases this
    · rcases Finset.mem_image.1 hr with ⟨t, ht, hEq⟩
      exact ⟨⟨t, ht⟩, hEq.symm⟩
  let f : {s // s ∈ (seq m).ataCfg} → {t // t ∈ (seq n).ataCfg} := fun s ↦ (hInr s).choose
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hEq
    have h1 := (hInr s₁).choose_spec
    have h2 := (hInr s₂).choose_spec
    change (e _).1 = (Sum.inr (f s₁).1.1, (f s₁).1.2) at h1
    change (e _).1 = (Sum.inr (f s₂).1.1, (f s₂).1.2) at h2
    rw [hEq] at h1
    have heEq := e.injective (Subtype.ext (h1.trans h2.symm))
    have hsEq := congrArg Subtype.val heEq
    rcases Prod.mk.inj hsEq with ⟨hl, hv⟩
    exact Subtype.ext (Prod.ext (Sum.inr.inj hl) hv)
  let γB : Config Q := (seq m).ataCfg.attach.image fun s ↦ (f s).1
  have hsubB : γB ⊆ (seq n).ataCfg := by
    intro t ht; rcases Finset.mem_image.1 ht with ⟨s, _, rfl⟩; exact (f s).2
  let toB : {s // s ∈ (seq m).ataCfg} → {t // t ∈ γB} := fun s ↦
    ⟨(f s).1, Finset.mem_image.2 ⟨s, Finset.mem_attach _ s, rfl⟩⟩
  have hbijB : Function.Bijective toB :=
    ⟨fun a b h ↦ hf_inj (Subtype.ext (congrArg (Subtype.val : {t // t ∈ γB} → _) h)),
     fun ⟨t, ht⟩ ↦ by rcases Finset.mem_image.1 ht with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩⟩
  let eB : {s // s ∈ (seq m).ataCfg} ≃ {t // t ∈ γB} := Equiv.ofBijective toB hbijB
  refine ⟨m, n, hmn, hloc, γB, hsubB, eB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have h1 := congrArg Prod.fst (hInr s).choose_spec
    have h2 := hL ⟨(Sum.inr s.1.1, s.1.2),
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨s.1, s.2, rfl⟩)⟩
    exact Sum.inr.inj (h1.symm.trans h2)
  · intro cl
    have hr := hReg ⟨(Sum.inl cl, .active ((seq m).clocks cl)),
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨cl, Finset.mem_univ cl, rfl⟩)⟩
    rwa [hInl cl] at hr
  · intro s
    have hr := hReg ⟨(Sum.inr s.1.1, s.1.2),
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨s.1, s.2, rfl⟩)⟩
    have hspec : (e _).1.2 = (eB s).1.2 := congrArg Prod.snd (hInr s).choose_spec
    simpa only [hspec] using hr
  · intro cl₁ cl₂
    have ho := hOrd
      ⟨(Sum.inl cl₁, .active ((seq m).clocks cl₁)),
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨cl₁, Finset.mem_univ cl₁, rfl⟩)⟩
      ⟨(Sum.inl cl₂, .active ((seq m).clocks cl₂)),
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨cl₂, Finset.mem_univ cl₂, rfl⟩)⟩
    rw [hInl cl₁, hInl cl₂] at ho; exact ho
  · intro cl s
    have ho := hOrd
      ⟨(Sum.inl cl, .active ((seq m).clocks cl)),
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨cl, Finset.mem_univ cl, rfl⟩)⟩
      ⟨(Sum.inr s.1.1, s.1.2),
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨s.1, s.2, rfl⟩)⟩
    have hspec : (e _).1.2 = (eB s).1.2 := congrArg Prod.snd (hInr s).choose_spec
    rw [hInl cl] at ho; simpa only [hspec] using ho
  · intro s cl
    have ho := hOrd
      ⟨(Sum.inr s.1.1, s.1.2),
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨s.1, s.2, rfl⟩)⟩
      ⟨(Sum.inl cl, .active ((seq m).clocks cl)),
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨cl, Finset.mem_univ cl, rfl⟩)⟩
    have hspec : (e _).1.2 = (eB s).1.2 := congrArg Prod.snd (hInr s).choose_spec
    rw [hInl cl] at ho; simpa only [hspec] using ho
  · intro s₁ s₂
    have ho := hOrd
      ⟨(Sum.inr s₁.1.1, s₁.1.2),
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨s₁.1, s₁.2, rfl⟩)⟩
      ⟨(Sum.inr s₂.1.1, s₂.1.2),
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨s₂.1, s₂.2, rfl⟩)⟩
    have hs1 : (e _).1.2 = (eB s₁).1.2 := congrArg Prod.snd (hInr s₁).choose_spec
    have hs2 : (e _).1.2 = (eB s₂).1.2 := congrArg Prod.snd (hInr s₂).choose_spec
    simpa only [hs1, hs2] using ho

/-- Bounded-width compound zone-node entailment (`main.tex:1831`). -/
@[expose] def CompoundBoundedNodeEntails {P C Q : Type*} (M : ℕ)
    (N N' : CompoundZoneNode P C Q) : Prop :=
  N.loc = N'.loc ∧
  ∃ hvars : N.zone.vars = N'.zone.vars,
    N.inactive ⊆ N'.inactive ∧
    ∀ v' : {y // y ∈ N'.zone.vars} → ℝ, N'.zone.SatVal v' →
      ∃ v : {x // x ∈ N.zone.vars} → ℝ,
        N.zone.SatVal v ∧ ValRegionEquiv M v (fun x ↦ v' ⟨x.1, hvars ▸ x.2⟩)

/-- **Compound bounded-width entailment is a WQO** (`main.tex:1831`) for finite `P`, `C`, `Q`. -/
theorem wellQuasiOrdered_compoundBoundedNodeEntails {P C Q : Type*} [Finite P] [Finite C]
    [Finite Q] (M : ℕ) (U : Finset (ZoneVar (C ⊕ Q))) :
    WellQuasiOrdered (fun N N' : {N : CompoundZoneNode P C Q // N.zone.vars ⊆ U} ↦
      CompoundBoundedNodeEntails M N.1 N'.1) := by
  classical
  have : Fintype C := Fintype.ofFinite C
  have : Fintype Q := Fintype.ofFinite Q
  have hPreP : IsPreorder P Eq := { refl := fun _ ↦ rfl, trans := fun _ _ _ ↦ Eq.trans }
  have : Std.Refl (Eq : P → P → Prop) := ⟨fun _ ↦ rfl⟩
  have hWQO_P : WellQuasiOrdered (Eq : P → P → Prop) := Finite.wellQuasiOrdered _
  have hWQO_Z := wellQuasiOrdered_boundedNodeEntails (Q := C ⊕ Q) M U
  have hWQO_prod := @WellQuasiOrdered.prod P {N : ZoneNode (C ⊕ Q) // N.zone.vars ⊆ U}
    Eq (fun a b ↦ BoundedNodeEntails M a.1 b.1) hPreP hWQO_P hWQO_Z
  intro seq
  let toZN (N : {N : CompoundZoneNode P C Q // N.zone.vars ⊆ U}) :
      {Z : ZoneNode (C ⊕ Q) // Z.zone.vars ⊆ U} :=
    ⟨{ zone := N.1.zone, inactive := N.1.inactive.image Sum.inr }, N.2⟩
  obtain ⟨m, n, hmn, hloc, hvars, hIAimg, hval⟩ :=
    hWQO_prod (fun k ↦ ((seq k).1.loc, toZN (seq k)))
  dsimp only [toZN] at hIAimg
  have hIA : (seq m).1.inactive ⊆ (seq n).1.inactive := by
    intro q hq
    have hmem := hIAimg (Finset.mem_image.2 ⟨q, hq, rfl⟩)
    rcases Finset.mem_image.1 hmem with ⟨q', hq', hEq⟩
    rwa [← Sum.inr.inj hEq]
  exact ⟨m, n, hmn, hloc, hvars, hIA, hval⟩

end Papers.arxiv_2501_17576
