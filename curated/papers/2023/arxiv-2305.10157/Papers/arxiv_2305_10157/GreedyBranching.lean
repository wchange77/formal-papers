module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Eiras, Adel Bibi, Rudy Bunel,
   Krishnamurthy Dj Dvijotham, Philip Torr, M. Pawan Kumar, "Efficient Error Certification for
   Physics-Informed Neural Networks", arXiv:2305.10157 (v1), https://arxiv.org/abs/2305.10157.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10157.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Greedy Input Branching and Squared-Error Interval Bounds (`arXiv:2305.10157v1`)

Formalizes squared-error interval bounds and Section 4.3 / Algorithm 1
(`\label{alg:greedy_input_branching}`, `main.tex:541-587`) of
*Efficient Error Certification for Physics-Informed Neural Networks* (`arXiv:2305.10157v1`) under
standard Lean axioms:

- **Squared-error interval bounds**: `sq_le_max_sq_of_mem_Icc` and `sq_add_sq_le_max_sq_of_mem_Icc`.
- **Algorithm 1 (`GreedyInputBranching`)**: `BranchEntry`, `sampleLb`, `sampleUb`, `empiricalGap`,
  `DomainSplit`, `IsValidDomainSplit`, `splitAllBoxes`, `popMaxGapAux`, `mkBranchEntry`,
  `greedyBranchStep`, `greedyBranches`, `branchExtrema`, `greedyInputBranching`, soundness
  (`greedyInputBranching_sound_on`, `greedyInputBranching_sound`), monotone tightening
  (`greedyInputBranching_monotone_tighten`, `greedyInputBranching_monotone_le`), greedy max-gap
  selection optimality (`popMaxGapAux_perm`, `popMaxGapAux_max`, `greedyBranchStep_splits_max_gap`,
  `greedyBranches_succ_splits_max_gap`), bridge to Definition 1
  (`isGloballyCorrectPINN_of_greedyBranching`), and concrete multi-branch witnesses
  (`exists_greedyInputBranching_strict_tighten`, `exists_greedyInputBranching_selects_max_gap`).

## Source notes

- Section 4.3 (`main.tex:555`, Algorithm 1 line 10): prints
  `\argmax_{\mathcal{C}'} \mathcal{B}[\mathcal{C}']` instead of maximizing the empirical gap
  `\mathcal{B}_\Delta[\mathcal{C}']` (`main.tex:549, 553, 560, 586`); `greedyInputBranching` pops
  the entry maximizing `e.gap`.
-/

public section

namespace Papers.arxiv_2305_10157

open NeuralNetwork NumericalAnalysis

noncomputable section

/-- Squared-error bound on `[lb, ub]`: if `lb ≤ v ≤ ub`, then `|v|^2 ≤ max (lb^2) (ub^2)`. -/
theorem sq_le_max_sq_of_mem_Icc {lb ub v : ℝ} (hlb : lb ≤ v) (hub : v ≤ ub) :
    |v| ^ 2 ≤ max (lb ^ 2) (ub ^ 2) := by
  rw [sq_abs]
  rcases le_total 0 v with hv | hv
  · exact le_trans (pow_le_pow_left₀ hv hub 2) (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [← neg_sq v, ← neg_sq lb]
    exact pow_le_pow_left₀ (neg_nonneg.mpr hv) (neg_le_neg hlb) 2

/-- Two-component squared-norm bound on `[lb₀, ub₀] × [lb₁, ub₁]`. -/
theorem sq_add_sq_le_max_sq_of_mem_Icc {lb₀ ub₀ lb₁ ub₁ v₀ v₁ : ℝ}
    (hlb₀ : lb₀ ≤ v₀) (hub₀ : v₀ ≤ ub₀) (hlb₁ : lb₁ ≤ v₁) (hub₁ : v₁ ≤ ub₁) :
    v₀ ^ 2 + v₁ ^ 2 ≤ max (lb₀ ^ 2) (ub₀ ^ 2) + max (lb₁ ^ 2) (ub₁ ^ 2) := by
  have h0 := sq_le_max_sq_of_mem_Icc hlb₀ hub₀
  have h1 := sq_le_max_sq_of_mem_Icc hlb₁ hub₁
  rw [sq_abs] at h0 h1; exact add_le_add h0 h1

/-! ### Section 4.3: Algorithm 1 — Greedy Input Branching -/

section GreedyInputBranching

/-- Active branch entry stored in Algorithm 1 (`main.tex:552-560`). -/
@[ext]
structure BranchEntry (d : ℕ) where
  /-- Sub-box `C' ⊆ C` represented by this branch. -/
  box : IntervalBox d
  /-- Certified lower bound `h_lb'` on `box`. -/
  lb : ℝ
  /-- Certified upper bound `h_ub'` on `box`. -/
  ub : ℝ
  /-- Empirical branching score `max (hHatLb - lb) (ub - hHatUb)`. -/
  gap : ℝ

namespace BranchEntry

/-- `BranchEntry d` is nontrivial for every dimension `d : ℕ`. -/
instance instNontrivial {d : ℕ} : Nontrivial (BranchEntry d) :=
  ⟨⟨⟨⟨0, 0, fun _ ↦ le_rfl⟩, 0, 0, 0⟩, ⟨⟨0, 0, fun _ ↦ le_rfl⟩, 1, 0, 0⟩, fun h ↦ by
    have h0 : (0 : ℝ) = 1 := congrArg lb h; norm_num at h0⟩⟩

end BranchEntry

/-- Minimum of `h` over a finite list of sample points (returning `0` on `[]`). -/
def sampleLb {d : ℕ} (h : (Fin d → ℝ) → ℝ) : List (Fin d → ℝ) → ℝ
  | [] => 0
  | [s] => h s
  | s :: s' :: rest => min (h s) (sampleLb h (s' :: rest))

/-- Maximum of `h` over a finite list of sample points (returning `0` on `[]`). -/
def sampleUb {d : ℕ} (h : (Fin d → ℝ) → ℝ) : List (Fin d → ℝ) → ℝ
  | [] => 0
  | [s] => h s
  | s :: s' :: rest => max (h s) (sampleUb h (s' :: rest))

/-- Every sample `s ∈ samples` satisfies `sampleLb h samples ≤ h s`. -/
theorem sampleLb_le_of_mem {d : ℕ} (h : (Fin d → ℝ) → ℝ) :
    ∀ {samples : List (Fin d → ℝ)} {s : Fin d → ℝ}, s ∈ samples → sampleLb h samples ≤ h s
  | [], _, hs => by simp at hs
  | [a], s, hs => by simp only [List.mem_singleton] at hs; subst hs; exact le_rfl
  | _ :: b :: rest, _, hs => by
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (sampleLb_le_of_mem h hmem)

/-- Every sample `s ∈ samples` satisfies `h s ≤ sampleUb h samples`. -/
theorem le_sampleUb_of_mem {d : ℕ} (h : (Fin d → ℝ) → ℝ) :
    ∀ {samples : List (Fin d → ℝ)} {s : Fin d → ℝ}, s ∈ samples → h s ≤ sampleUb h samples
  | [], _, hs => by simp at hs
  | [a], s, hs => by simp only [List.mem_singleton] at hs; subst hs; exact le_rfl
  | _ :: b :: rest, _, hs => by
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_sampleUb_of_mem h hmem) (le_max_right _ _)

/-- A nonempty sample list realizes `sampleLb h samples` at some member `s ∈ samples`. -/
theorem exists_eq_sampleLb {d : ℕ} (h : (Fin d → ℝ) → ℝ) :
    ∀ {samples : List (Fin d → ℝ)}, samples ≠ [] → ∃ s ∈ samples, h s = sampleLb h samples
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, by simp, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨s, hs_mem, hs_eq⟩ := exists_eq_sampleLb h (samples := b :: rest) (List.cons_ne_nil _ _)
    rw [sampleLb]
    rcases le_total (h a) (sampleLb h (b :: rest)) with hle | hle
    · exact ⟨a, by simp, (min_eq_left hle).symm⟩
    · exact ⟨s, by simp [hs_mem], hs_eq.trans (min_eq_right hle).symm⟩

/-- A nonempty sample list realizes `sampleUb h samples` at some member `s ∈ samples`. -/
theorem exists_eq_sampleUb {d : ℕ} (h : (Fin d → ℝ) → ℝ) :
    ∀ {samples : List (Fin d → ℝ)}, samples ≠ [] → ∃ s ∈ samples, h s = sampleUb h samples
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, by simp, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨s, hs_mem, hs_eq⟩ := exists_eq_sampleUb h (samples := b :: rest) (List.cons_ne_nil _ _)
    rw [sampleUb]
    rcases le_total (sampleUb h (b :: rest)) (h a) with hle | hle
    · exact ⟨a, by simp, (max_eq_left hle).symm⟩
    · exact ⟨s, by simp [hs_mem], hs_eq.trans (max_eq_right hle).symm⟩

/-- Empirical branching score `max (hHatLb - lb) (ub - hHatUb)` (`main.tex:553, 560`). -/
def empiricalGap (hHatLb hHatUb lb ub : ℝ) : ℝ := max (hHatLb - lb) (ub - hHatUb)

/-- Nonnegativity of `empiricalGap` when `samples ≠ []`, all samples lie in `B`, and
`lb ≤ h ≤ ub` on `B`. -/
theorem empiricalGap_nonneg_of_mem_all {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    {samples : List (Fin d → ℝ)} {B : IntervalBox d} {lb ub : ℝ}
    (hne : samples ≠ []) (hs_mem : ∀ s ∈ samples, B.mem s)
    (hsound : ∀ x, B.mem x → lb ≤ h x ∧ h x ≤ ub) :
    0 ≤ empiricalGap (sampleLb h samples) (sampleUb h samples) lb ub := by
  obtain ⟨s, hs_in, hs_eq⟩ := exists_eq_sampleLb h hne
  exact le_trans (sub_nonneg.mpr (hs_eq ▸ (hsound s (hs_mem s hs_in)).1)) (le_max_left _ _)

/-- Nonnegativity of `empiricalGap` whenever an in-box sample realizes `sampleLb` or `sampleUb`
and `lb ≤ h s ≤ ub`. -/
theorem empiricalGap_nonneg_of_realizes {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    {samples : List (Fin d → ℝ)} {B : IntervalBox d} {lb ub : ℝ}
    (hex : ∃ s ∈ samples, B.mem s ∧
      (h s = sampleLb h samples ∨ h s = sampleUb h samples) ∧ lb ≤ h s ∧ h s ≤ ub) :
    0 ≤ empiricalGap (sampleLb h samples) (sampleUb h samples) lb ub := by
  obtain ⟨s, _, _, hopt, hlb, hub⟩ := hex
  rcases hopt with hmin | hmax
  · exact le_trans (sub_nonneg.mpr (hmin ▸ hlb)) (le_max_left _ _)
  · exact le_trans (sub_nonneg.mpr (hmax ▸ hub)) (le_max_right _ _)

/-- A domain-splitting operator subdividing an `IntervalBox d` (`main.tex:557, 586`). -/
abbrev DomainSplit (d : ℕ) : Type := IntervalBox d → List (IntervalBox d)

/-- Soundness predicate for a `DomainSplit d`: nonempty, covering, and contained children. -/
@[expose] def IsValidDomainSplit {d : ℕ} (split : DomainSplit d) : Prop :=
  ∀ B : IntervalBox d, (split B ≠ []) ∧
    (∀ x : Fin d → ℝ, B.mem x → ∃ B' ∈ split B, B'.mem x) ∧
    (∀ B' ∈ split B, ∀ x : Fin d → ℝ, B'.mem x → B.mem x)

/-- Canonical `N_d = 2^d` equal bisection operator (`main.tex:586`) via `IntervalBox.splitAll`. -/
def splitAllBoxes {d : ℕ} : DomainSplit d := fun B ↦
  (Finset.univ : Finset (Fin d → Bool)).toList.map B.splitAll

/-- Characterization of child boxes produced by `splitAllBoxes`. -/
theorem mem_splitAllBoxes_iff {d : ℕ} (B B' : IntervalBox d) :
    B' ∈ splitAllBoxes B ↔ ∃ s : Fin d → Bool, B.splitAll s = B' := by simp [splitAllBoxes]

/-- `splitAllBoxes` produces exactly `2^d` sub-boxes (`main.tex:586`). -/
theorem splitAllBoxes_length {d : ℕ} (B : IntervalBox d) :
    (splitAllBoxes B).length = 2 ^ d := by simp [splitAllBoxes]

/-- `splitAllBoxes` satisfies `IsValidDomainSplit` in every dimension `d : ℕ`. -/
theorem isValidDomainSplit_splitAllBoxes (d : ℕ) : IsValidDomainSplit (@splitAllBoxes d) := by
  intro B; refine ⟨?_, ?_, ?_⟩
  · intro hnil; have hlen := splitAllBoxes_length B
    rw [hnil, List.length_nil] at hlen; exact absurd hlen.symm (by positivity)
  · intro x hx; obtain ⟨s, hs⟩ := (B.mem_iff_exists_splitAll x).mp hx
    exact ⟨B.splitAll s, (mem_splitAllBoxes_iff B _).mpr ⟨s, rfl⟩, hs⟩
  · intro B' hB' x hx; obtain ⟨s, rfl⟩ := (mem_splitAllBoxes_iff B B').mp hB'
    exact B.splitAll_sub s hx

/-- Pop the first branch entry achieving the maximum `gap` from `best :: rest`, returning
`(winner, remaining)` (`main.tex:555`). -/
def popMaxGapAux {d : ℕ} :
    BranchEntry d → List (BranchEntry d) → BranchEntry d × List (BranchEntry d)
  | best, [] => (best, [])
  | best, e :: rest =>
    if best.gap < e.gap then let p := popMaxGapAux e rest; (p.1, best :: p.2)
    else let p := popMaxGapAux best rest; (p.1, e :: p.2)

/-- `popMaxGapAux best rest` returns a permutation `(winner, rem)` of `best :: rest`. -/
theorem popMaxGapAux_perm {d : ℕ} (best : BranchEntry d) (rest : List (BranchEntry d)) :
    ((popMaxGapAux best rest).1 :: (popMaxGapAux best rest).2).Perm (best :: rest) := by
  induction rest generalizing best with
  | nil => simp [popMaxGapAux]
  | cons e rest ih =>
    rw [popMaxGapAux]
    split_ifs
    · exact List.Perm.trans (List.Perm.swap _ _ _) ((ih e).cons best)
    · exact List.Perm.trans (List.Perm.swap _ _ _)
        (List.Perm.trans ((ih best).cons e) (List.Perm.swap _ _ _))

/-- The entry returned by `popMaxGapAux best rest` achieves the maximum `gap` across
`best :: rest`. -/
theorem popMaxGapAux_max {d : ℕ} (best : BranchEntry d) (rest : List (BranchEntry d)) :
    ∀ e ∈ best :: rest, e.gap ≤ (popMaxGapAux best rest).1.gap := by
  induction rest generalizing best with
  | nil =>
    intro x hx
    rcases List.mem_singleton.mp hx with rfl
    simp [popMaxGapAux]
  | cons e rest ih =>
    intro x hx
    rw [popMaxGapAux]
    split_ifs with hlt
    · dsimp only
      have hbest : best.gap ≤ (popMaxGapAux e rest).1.gap :=
        le_trans (le_of_lt hlt) (ih e e List.mem_cons_self)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hbest
      · exact ih e x hx'
    · dsimp only
      rcases List.mem_cons.mp hx with hxb | hx'
      · rw [hxb]; exact ih best best List.mem_cons_self
      · rcases List.mem_cons.mp hx' with hxe | hx''
        · rw [hxe]; exact le_trans (not_lt.mp hlt) (ih best best List.mem_cons_self)
        · exact ih best x (List.mem_cons_of_mem _ hx'')

private lemma popMaxGapAux_mem {d : ℕ} (best : BranchEntry d) (rest : List (BranchEntry d)) :
    (popMaxGapAux best rest).1 ∈ best :: rest ∧
      ∀ e ∈ (popMaxGapAux best rest).2, e ∈ best :: rest := by
  have hperm := popMaxGapAux_perm best rest
  exact ⟨hperm.subset List.mem_cons_self, fun e he ↦ hperm.subset (List.mem_cons_of_mem _ he)⟩

private lemma mem_iff_popMaxGapAux {d : ℕ} (best : BranchEntry d) (rest : List (BranchEntry d))
    (e : BranchEntry d) :
    e ∈ best :: rest → e = (popMaxGapAux best rest).1 ∨ e ∈ (popMaxGapAux best rest).2 :=
  fun he ↦ List.mem_cons.mp ((popMaxGapAux_perm best rest).symm.subset he)

/-- Construct a `BranchEntry d` for sub-box `B'` using `bounder` and global sample extrema. -/
def mkBranchEntry {d : ℕ} (h : (Fin d → ℝ) → ℝ) (bounder : IntervalBox d → ℝ × ℝ)
    (samples : List (Fin d → ℝ)) (B' : IntervalBox d) : BranchEntry d :=
  let b := bounder B'
  ⟨B', b.1, b.2, empiricalGap (sampleLb h samples) (sampleUb h samples) b.1 b.2⟩

/-- One greedy branching iteration (lines 10–16 of Algorithm 1, `main.tex:554-562`). -/
def greedyBranchStep {d : ℕ} (mkEntry : IntervalBox d → BranchEntry d) (split : DomainSplit d) :
    List (BranchEntry d) → List (BranchEntry d)
  | [] => []
  | b :: rest => let p := popMaxGapAux b rest; (split p.1.box).map mkEntry ++ p.2

/-- One iteration of `greedyBranchStep` on a nonempty branch list `b :: rest` pops a branch `pStar`
achieving the maximum `gap`, leaves a permutation `rem` of the remaining branches, and replaces
`pStar` with its split children. -/
theorem greedyBranchStep_splits_max_gap {d : ℕ} (mkEntry : IntervalBox d → BranchEntry d)
    (split : DomainSplit d) (b : BranchEntry d) (rest : List (BranchEntry d)) :
    ∃ pStar ∈ b :: rest, ∃ rem : List (BranchEntry d),
      (pStar :: rem).Perm (b :: rest) ∧
      (∀ e ∈ b :: rest, e.gap ≤ pStar.gap) ∧
      greedyBranchStep mkEntry split (b :: rest) = (split pStar.box).map mkEntry ++ rem :=
  ⟨(popMaxGapAux b rest).1, (popMaxGapAux_mem b rest).1, (popMaxGapAux b rest).2,
    popMaxGapAux_perm b rest, popMaxGapAux_max b rest, rfl⟩

/-- Active branch list after `N_b` iterations of Algorithm 1 (`main.tex:551-562`). -/
def greedyBranches {d : ℕ} (h : (Fin d → ℝ) → ℝ) (bounder : IntervalBox d → ℝ × ℝ)
    (split : DomainSplit d) (samples : List (Fin d → ℝ)) (B : IntervalBox d) :
    ℕ → List (BranchEntry d)
  | 0 => [mkBranchEntry h bounder samples B]
  | n + 1 => greedyBranchStep (mkBranchEntry h bounder samples) split
      (greedyBranches h bounder split samples B n)

/-- Global lower and upper extrema `(min b.lb, max b.ub)` across an active branch list
(line 17 of Algorithm 1, `main.tex:563`). -/
def branchExtrema {d : ℕ} : List (BranchEntry d) → ℝ × ℝ
  | [] => (0, 0)
  | [e] => (e.lb, e.ub)
  | e :: e' :: rest => let p := branchExtrema (e' :: rest); (min e.lb p.1, max e.ub p.2)

private lemma branchExtrema_le_of_mem {d : ℕ} :
    ∀ {branches : List (BranchEntry d)} {e : BranchEntry d},
      e ∈ branches → (branchExtrema branches).1 ≤ e.lb ∧ e.ub ≤ (branchExtrema branches).2
  | [], _, he => by simp at he
  | [a], _, he => by simp only [List.mem_singleton] at he; subst he; exact ⟨le_rfl, le_rfl⟩
  | _ :: b :: rest, _, he => by
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · obtain ⟨hl, hu⟩ := branchExtrema_le_of_mem hmem
      exact ⟨le_trans (min_le_right _ _) hl, le_trans hu (le_max_right _ _)⟩

private lemma le_branchExtrema_of_forall {d : ℕ} {lb ub : ℝ} :
    ∀ {branches : List (BranchEntry d)}, branches ≠ [] →
      (∀ e ∈ branches, lb ≤ e.lb ∧ e.ub ≤ ub) →
      lb ≤ (branchExtrema branches).1 ∧ (branchExtrema branches).2 ≤ ub
  | [], hne, _ => absurd rfl hne
  | [a], _, hall => hall a List.mem_cons_self
  | a :: b :: rest, _, hall =>
    let ha := hall a List.mem_cons_self
    let htail := le_branchExtrema_of_forall (List.cons_ne_nil b rest)
      (fun e he ↦ hall e (List.mem_cons_of_mem _ he))
    ⟨le_min ha.1 htail.1, max_le ha.2 htail.2⟩

/-- **Algorithm 1: Greedy Input Branching** (`\label{alg:greedy_input_branching}`,
`main.tex:541-568`): runs `N_b` greedy split iterations starting from `B`. -/
def greedyInputBranching {d : ℕ} (h : (Fin d → ℝ) → ℝ) (bounder : IntervalBox d → ℝ × ℝ)
    (split : DomainSplit d) (samples : List (Fin d → ℝ)) (B : IntervalBox d)
    (N_b : ℕ) : ℝ × ℝ :=
  branchExtrema (greedyBranches h bounder split samples B N_b)

@[simp]
theorem greedyInputBranching_zero {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) (split : DomainSplit d) (samples : List (Fin d → ℝ))
    (B : IntervalBox d) :
    greedyInputBranching h bounder split samples B 0 = bounder B := by rfl

theorem greedyInputBranching_one_bounds {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) {split : DomainSplit d} (hsplit : IsValidDomainSplit split)
    (samples : List (Fin d → ℝ)) (B : IntervalBox d) {lb ub : ℝ}
    (hall : ∀ B' ∈ split B, lb ≤ (bounder B').1 ∧ (bounder B').2 ≤ ub) :
    lb ≤ (greedyInputBranching h bounder split samples B 1).1 ∧
      (greedyInputBranching h bounder split samples B 1).2 ≤ ub := by
  have hbr1 : greedyBranches h bounder split samples B 1 =
      (split B).map (mkBranchEntry h bounder samples) := by
    simp [greedyBranches, greedyBranchStep, popMaxGapAux, mkBranchEntry]
  have hne : ((split B).map (mkBranchEntry h bounder samples)) ≠ [] := by simp [(hsplit B).1]
  rw [greedyInputBranching, hbr1]
  refine le_branchExtrema_of_forall hne fun e he ↦ ?_
  obtain ⟨B', hB', rfl⟩ := List.mem_map.mp he; exact hall B' hB'

private lemma greedyBranches_invariants {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) {split : DomainSplit d}
    (hsplit : IsValidDomainSplit split) (samples : List (Fin d → ℝ)) (B : IntervalBox d) :
    ∀ n : ℕ,
      (greedyBranches h bounder split samples B n ≠ []) ∧
      (∀ x : Fin d → ℝ, B.mem x →
        ∃ e ∈ greedyBranches h bounder split samples B n, e.box.mem x) ∧
      (∀ e ∈ greedyBranches h bounder split samples B n,
        e = mkBranchEntry h bounder samples e.box ∧ ∀ x : Fin d → ℝ, e.box.mem x → B.mem x)
  | 0 => ⟨List.cons_ne_nil _ _, fun _ hx ↦ ⟨_, List.mem_cons_self, hx⟩, fun e he ↦ by
      simp only [greedyBranches, List.mem_singleton] at he; subst he; exact ⟨rfl, fun _ hx ↦ hx⟩⟩
  | n + 1 => by
    obtain ⟨hne, hcov, hsub⟩ := greedyBranches_invariants h bounder hsplit samples B n
    cases hbr : greedyBranches h bounder split samples B n with
    | nil => exact absurd hbr hne
    | cons b rest =>
      rw [hbr] at hcov hsub; dsimp only [greedyBranches, greedyBranchStep]; rw [hbr]
      set p := popMaxGapAux b rest
      have hwin_mem := (popMaxGapAux_mem b rest).1; have htail_mem := (popMaxGapAux_mem b rest).2
      obtain ⟨hsplit_ne, hsplit_cov, hsplit_sub⟩ := hsplit p.1.box
      refine ⟨?_, ?_, ?_⟩
      · intro hemp; rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at hemp
        exact hsplit_ne hemp.1
      · intro x hx; obtain ⟨e, he_mem, hx_e⟩ := hcov x hx
        rcases mem_iff_popMaxGapAux b rest e he_mem with rfl | he_tail
        · obtain ⟨B', hB', hxB'⟩ := hsplit_cov x hx_e
          exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨B', hB', rfl⟩), hxB'⟩
        · exact ⟨e, List.mem_append_right _ he_tail, hx_e⟩
      · intro e he; rcases List.mem_append.mp he with he_new | he_old
        · obtain ⟨B', hB', rfl⟩ := List.mem_map.mp he_new
          exact ⟨rfl, fun x hx ↦ (hsub p.1 hwin_mem).2 x (hsplit_sub B' hB' x hx)⟩
        · exact hsub e (htail_mem e he_old)

/-- At every iteration `n + 1` of Algorithm 1, the active branch list `branches := greedyBranches h
bounder split samples B n` is nonempty, and `greedyBranches h bounder split samples B (n + 1)`
pops an active branch `pStar ∈ branches` maximizing `gap`, leaves a permutation `rem` of the
remaining branches, and splits `pStar.box` into `(split pStar.box).map ... ++ rem`. -/
theorem greedyBranches_succ_splits_max_gap {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) {split : DomainSplit d}
    (hsplit : IsValidDomainSplit split) (samples : List (Fin d → ℝ)) (B : IntervalBox d)
    (n : ℕ) :
    let branches := greedyBranches h bounder split samples B n
    branches ≠ [] ∧
      ∃ pStar ∈ branches, ∃ rem : List (BranchEntry d),
        (pStar :: rem).Perm branches ∧
        (∀ e ∈ branches, e.gap ≤ pStar.gap) ∧
        greedyBranches h bounder split samples B (n + 1) =
          (split pStar.box).map (mkBranchEntry h bounder samples) ++ rem := by
  have hne : greedyBranches h bounder split samples B n ≠ [] :=
    (greedyBranches_invariants h bounder hsplit samples B n).1
  refine ⟨hne, ?_⟩
  cases hbr : greedyBranches h bounder split samples B n with
  | nil => exact absurd hbr hne
  | cons b rest =>
    rw [greedyBranches, hbr]
    exact greedyBranchStep_splits_max_gap (mkBranchEntry h bounder samples) split b rest

/-- Sub-box restricted soundness of Algorithm 1 (`greedyInputBranching`) for any `N_b : ℕ`. -/
theorem greedyInputBranching_sound_on {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) {split : DomainSplit d}
    (hsplit : IsValidDomainSplit split) (samples : List (Fin d → ℝ)) (B : IntervalBox d)
    (hsound : ∀ B' : IntervalBox d, (∀ y, B'.mem y → B.mem y) →
      ∀ x : Fin d → ℝ, B'.mem x → (bounder B').1 ≤ h x ∧ h x ≤ (bounder B').2)
    (N_b : ℕ) {x : Fin d → ℝ} (hx : B.mem x) :
    (greedyInputBranching h bounder split samples B N_b).1 ≤ h x ∧
      h x ≤ (greedyInputBranching h bounder split samples B N_b).2 := by
  obtain ⟨_, hcov, hsub⟩ := greedyBranches_invariants h bounder hsplit samples B N_b
  obtain ⟨e, he_mem, hxe⟩ := hcov x hx; obtain ⟨he_mk, he_sub⟩ := hsub e he_mem
  have heb := branchExtrema_le_of_mem he_mem; have hbx := hsound e.box he_sub x hxe
  exact ⟨le_trans heb.1 ((congrArg BranchEntry.lb he_mk) ▸ hbx.1),
    le_trans ((congrArg BranchEntry.ub he_mk) ▸ hbx.2) heb.2⟩

/-- Global soundness of Algorithm 1 (`greedyInputBranching`, `main.tex:541-587`). -/
theorem greedyInputBranching_sound {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) {split : DomainSplit d}
    (hsplit : IsValidDomainSplit split) (samples : List (Fin d → ℝ)) (B : IntervalBox d)
    (hsound : ∀ B' : IntervalBox d, ∀ x : Fin d → ℝ, B'.mem x →
      (bounder B').1 ≤ h x ∧ h x ≤ (bounder B').2)
    (N_b : ℕ) {x : Fin d → ℝ} (hx : B.mem x) :
    (greedyInputBranching h bounder split samples B N_b).1 ≤ h x ∧
      h x ≤ (greedyInputBranching h bounder split samples B N_b).2 :=
  greedyInputBranching_sound_on h bounder hsplit samples B (fun B' _ ↦ hsound B') N_b hx

/-- Monotone bound tightening for Algorithm 1 (`main.tex:586`). -/
theorem greedyInputBranching_monotone_tighten {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) {split : DomainSplit d}
    (hsplit : IsValidDomainSplit split) (samples : List (Fin d → ℝ)) (B : IntervalBox d)
    (hmono : ∀ B₁ B₂ : IntervalBox d, (∀ x, B₁.mem x → B₂.mem x) →
      (bounder B₂).1 ≤ (bounder B₁).1 ∧ (bounder B₁).2 ≤ (bounder B₂).2)
    (N_b : ℕ) :
    (greedyInputBranching h bounder split samples B N_b).1 ≤
        (greedyInputBranching h bounder split samples B (N_b + 1)).1 ∧
      (greedyInputBranching h bounder split samples B (N_b + 1)).2 ≤
        (greedyInputBranching h bounder split samples B N_b).2 := by
  obtain ⟨hne, _, hsub⟩ := greedyBranches_invariants h bounder hsplit samples B N_b
  obtain ⟨hne', _, _⟩ := greedyBranches_invariants h bounder hsplit samples B (N_b + 1)
  cases hbr : greedyBranches h bounder split samples B N_b with
  | nil => exact absurd hbr hne
  | cons b rest =>
    rw [hbr] at hsub; set p := popMaxGapAux b rest
    have hwin_mem := (popMaxGapAux_mem b rest).1
    have htail_mem := (popMaxGapAux_mem b rest).2
    have hwin_mk := (hsub p.1 hwin_mem).1; have hwin_ext := branchExtrema_le_of_mem hwin_mem
    refine le_branchExtrema_of_forall hne' fun e' he' ↦ ?_
    dsimp only [greedyBranches, greedyBranchStep] at he'; rw [hbr] at he'
    have hre : greedyInputBranching h bounder split samples B N_b =
        branchExtrema (b :: rest) := by rw [greedyInputBranching, hbr]
    rw [hre]; rcases List.mem_append.mp he' with he_new | he_old
    · obtain ⟨B', hB', rfl⟩ := List.mem_map.mp he_new
      have hm := hmono B' p.1.box ((hsplit p.1.box).2.2 B' hB')
      exact ⟨le_trans hwin_ext.1 ((congrArg BranchEntry.lb hwin_mk) ▸ hm.1),
        le_trans ((congrArg BranchEntry.ub hwin_mk) ▸ hm.2) hwin_ext.2⟩
    · exact branchExtrema_le_of_mem (htail_mem e' he_old)

/-- Monotone tightening over any `N₁ ≤ N₂` splits. -/
theorem greedyInputBranching_monotone_le {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) {split : DomainSplit d}
    (hsplit : IsValidDomainSplit split) (samples : List (Fin d → ℝ)) (B : IntervalBox d)
    (hmono : ∀ B₁ B₂ : IntervalBox d, (∀ x, B₁.mem x → B₂.mem x) →
      (bounder B₂).1 ≤ (bounder B₁).1 ∧ (bounder B₁).2 ≤ (bounder B₂).2)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    (greedyInputBranching h bounder split samples B N₁).1 ≤
        (greedyInputBranching h bounder split samples B N₂).1 ∧
      (greedyInputBranching h bounder split samples B N₂).2 ≤
        (greedyInputBranching h bounder split samples B N₁).2 := by
  induction hN with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step m _ ih =>
    have hstep := greedyInputBranching_monotone_tighten h bounder hsplit samples B hmono m
    exact ⟨le_trans ih.1 hstep.1, le_trans hstep.2 ih.2⟩

/-- At every iteration `N_b`, if `samples ≠ []` lies in `B` and `bounder` is sound on `B`,
some active branch has nonnegative empirical gap. -/
theorem exists_branch_nonneg_gap {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (bounder : IntervalBox d → ℝ × ℝ) {split : DomainSplit d}
    (hsplit : IsValidDomainSplit split) (samples : List (Fin d → ℝ)) (B : IntervalBox d)
    (hne : samples ≠ []) (hs_mem : ∀ s ∈ samples, B.mem s)
    (hsound : ∀ B' : IntervalBox d, (∀ y, B'.mem y → B.mem y) →
      ∀ x : Fin d → ℝ, B'.mem x → (bounder B').1 ≤ h x ∧ h x ≤ (bounder B').2)
    (N_b : ℕ) :
    ∃ e ∈ greedyBranches h bounder split samples B N_b, 0 ≤ e.gap := by
  obtain ⟨s, hs_in, hs_eq⟩ := exists_eq_sampleLb h hne
  obtain ⟨_, hcov, hsub⟩ := greedyBranches_invariants h bounder hsplit samples B N_b
  obtain ⟨e, he_mem, hse⟩ := hcov s (hs_mem s hs_in)
  obtain ⟨he_mk, he_sub⟩ := hsub e he_mem
  have hbx := hsound e.box he_sub s hse
  refine ⟨e, he_mem, ?_⟩
  have hgap : e.gap = empiricalGap (sampleLb h samples) (sampleUb h samples) e.lb e.ub := by
    rw [congrArg BranchEntry.gap he_mk, congrArg BranchEntry.lb he_mk,
      congrArg BranchEntry.ub he_mk]; rfl
  rw [hgap]
  exact empiricalGap_nonneg_of_realizes ⟨s, hs_in, hse, Or.inl hs_eq,
    (congrArg BranchEntry.lb he_mk).symm ▸ hbx.1, (congrArg BranchEntry.ub he_mk).symm ▸ hbx.2⟩

/-- Bridge certifying **Definition 1** (`IsGloballyCorrectPINN`)
from Algorithm 1 (`greedyInputBranching`) bounds on initial, boundary, and space-time boxes. -/
theorem isGloballyCorrectPINN_of_greedyBranching {D : ℕ} (P : PINNProblem D) (hT : 0 ≤ P.T)
    (δ0 δb ε : ℝ) (u : (Fin (D + 1) → ℝ) → ℝ)
    (B_spatial : IntervalBox D) (hD : P.D_set ⊆ {xHat | B_spatial.mem xHat})
    (bdBoxes : List (IntervalBox (D + 1)))
    (hBd : ∀ t ∈ Set.Icc 0 P.T, ∀ xHat ∈ P.boundaryD,
      ∃ Bb ∈ bdBoxes, Bb.mem (spaceTimeVec t xHat))
    (bounder0 : IntervalBox D → ℝ × ℝ) (split0 : DomainSplit D)
    (samples0 : List (Fin D → ℝ)) (N0 : ℕ) (hsplit0 : IsValidDomainSplit split0)
    (hsound0 : ∀ B' : IntervalBox D, (∀ y, B'.mem y → B_spatial.mem y) →
      ∀ xHat : Fin D → ℝ, B'.mem xHat →
        (bounder0 B').1 ≤ u (spaceTimeVec 0 xHat) - P.u0 xHat ∧
          u (spaceTimeVec 0 xHat) - P.u0 xHat ≤ (bounder0 B').2)
    (hcert0 :
      let res0 := greedyInputBranching (fun xHat ↦ u (spaceTimeVec 0 xHat) - P.u0 xHat)
        bounder0 split0 samples0 B_spatial N0
      max (res0.1 ^ 2) (res0.2 ^ 2) ≤ δ0)
    (bounderB : IntervalBox (D + 1) → ℝ × ℝ) (splitB : DomainSplit (D + 1))
    (samplesB : IntervalBox (D + 1) → List (Fin (D + 1) → ℝ)) (NB : ℕ)
    (hsplitB : IsValidDomainSplit splitB)
    (hsoundB : ∀ Bb ∈ bdBoxes, ∀ B' : IntervalBox (D + 1), (∀ y, B'.mem y → Bb.mem y) →
      ∀ x : Fin (D + 1) → ℝ, B'.mem x →
        let hb : (Fin (D + 1) → ℝ) → ℝ := fun z ↦
          P.a * u z + P.b * spatialNormalDeriv P.normalVec u (z 0) (Fin.tail z) -
            P.ub (z 0) (Fin.tail z)
        (bounderB B').1 ≤ hb x ∧ hb x ≤ (bounderB B').2)
    (hcertB : ∀ Bb ∈ bdBoxes,
      let hb : (Fin (D + 1) → ℝ) → ℝ := fun z ↦
        P.a * u z + P.b * spatialNormalDeriv P.normalVec u (z 0) (Fin.tail z) -
          P.ub (z 0) (Fin.tail z)
      let resB := greedyInputBranching hb bounderB splitB (samplesB Bb) Bb NB
      max (resB.1 ^ 2) (resB.2 ^ 2) ≤ δb)
    (bounderF : IntervalBox (D + 1) → ℝ × ℝ) (splitF : DomainSplit (D + 1))
    (samplesF : List (Fin (D + 1) → ℝ)) (NF : ℕ) (hsplitF : IsValidDomainSplit splitF)
    (hsoundF : ∀ B' : IntervalBox (D + 1),
      (∀ y, B'.mem y → (spaceTimeBox P.T hT B_spatial).mem y) →
      ∀ x : Fin (D + 1) → ℝ, B'.mem x →
        (bounderF B').1 ≤ pdeResidual P.N_op u x ∧ pdeResidual P.N_op u x ≤ (bounderF B').2)
    (hcertF :
      let resF := greedyInputBranching (pdeResidual P.N_op u) bounderF splitF samplesF
        (spaceTimeBox P.T hT B_spatial) NF
      max (resF.1 ^ 2) (resF.2 ^ 2) ≤ ε) :
    IsGloballyCorrectPINN P δ0 δb ε u := by
  rw [isGloballyCorrectPINN_def]
  refine ⟨?_, ?_, ?_⟩
  · intro xHat hxHat
    have hb := greedyInputBranching_sound_on (fun xHat ↦ u (spaceTimeVec 0 xHat) - P.u0 xHat)
      bounder0 hsplit0 samples0 B_spatial hsound0 N0 (hD hxHat)
    exact le_trans (sq_le_max_sq_of_mem_Icc hb.1 hb.2) hcert0
  · intro t ht xHat hxHat
    obtain ⟨Bb, hBb, hmem⟩ := hBd t ht xHat hxHat
    let hb : (Fin (D + 1) → ℝ) → ℝ := fun z ↦
      P.a * u z + P.b * spatialNormalDeriv P.normalVec u (z 0) (Fin.tail z) -
        P.ub (z 0) (Fin.tail z)
    have hb_res := greedyInputBranching_sound_on hb bounderB hsplitB (samplesB Bb) Bb
      (hsoundB Bb hBb) NB hmem
    have heq : hb (spaceTimeVec t xHat) =
        P.a * u (spaceTimeVec t xHat) + P.b * spatialNormalDeriv P.normalVec u t xHat -
          P.ub t xHat := by simp [hb, spaceTimeVec_zero, tail_spaceTimeVec]
    rw [← heq]
    exact le_trans (sq_le_max_sq_of_mem_Icc hb_res.1 hb_res.2) (hcertB Bb hBb)
  · intro x hx; rw [mem_spaceTimeDomain_iff] at hx
    have hmem_box := (mem_spaceTimeBox_iff P.T hT B_spatial x).mpr
      ((mem_spaceTimeDomain_iff).mpr ⟨hx.1, hD hx.2⟩)
    have hb := greedyInputBranching_sound_on (pdeResidual P.N_op u) bounderF hsplitF samplesF
      (spaceTimeBox P.T hT B_spatial) hsoundF NF hmem_box
    exact le_trans (sq_le_max_sq_of_mem_Icc hb.1 hb.2) hcertF

/-! #### Non-Vacuity, Strict Tightening, and Greedy Max-Gap Selection Witnesses -/

private lemma realInterval_mul_mono {I₁ I₂ J₁ J₂ : RealInterval}
    (hI : I₂.lo ≤ I₁.lo ∧ I₁.hi ≤ I₂.hi) (hJ : J₂.lo ≤ J₁.lo ∧ J₁.hi ≤ J₂.hi) :
    (I₂.mul J₂).lo ≤ (I₁.mul J₁).lo ∧ (I₁.mul J₁).hi ≤ (I₂.mul J₂).hi := by
  have hm {a b : ℝ} (ha : I₁.mem a) (hb : J₁.mem b) : (I₂.mul J₂).mem (a * b) :=
    RealInterval.mem_mul (RealInterval.mem_of_le hI.1 hI.2 ha) (RealInterval.mem_of_le hJ.1 hJ.2 hb)
  have h1 := hm I₁.mem_lo J₁.mem_lo; have h2 := hm I₁.mem_lo J₁.mem_hi
  have h3 := hm I₁.mem_hi J₁.mem_lo; have h4 := hm I₁.mem_hi J₁.mem_hi
  simp only [RealInterval.mul_lo, RealInterval.mul_hi] at h1 h2 h3 h4 ⊢
  exact ⟨le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1),
    max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)⟩

private def quadDiffInterval (B : IntervalBox 2) : RealInterval :=
  let I₀ := B.toInterval 0; let I₁ := B.toInterval 1; let one := RealInterval.singleton 1
  (I₀.mul (one.sub I₀)).sub (I₁.mul (one.sub I₁))

private lemma quadDiffInterval_sound (B : IntervalBox 2) {x : Fin 2 → ℝ} (hx : B.mem x) :
    (quadDiffInterval B).mem (x 0 * (1 - x 0) - x 1 * (1 - x 1)) := by
  have h0 := (B.mem_toInterval_iff x 0).mpr (hx 0); have h1 := (B.mem_toInterval_iff x 1).mpr (hx 1)
  have h1m : (RealInterval.singleton 1).mem 1 := (RealInterval.mem_singleton 1 1).mpr rfl
  exact RealInterval.mem_sub (RealInterval.mem_mul h0 (RealInterval.mem_sub h1m h0))
    (RealInterval.mem_mul h1 (RealInterval.mem_sub h1m h1))

private lemma quadDiffInterval_mono {B₁ B₂ : IntervalBox 2} (hsub : ∀ x, B₁.mem x → B₂.mem x) :
    (quadDiffInterval B₂).lo ≤ (quadDiffInterval B₁).lo ∧
      (quadDiffInterval B₁).hi ≤ (quadDiffInterval B₂).hi := by
  have hI : ∀ i : Fin 2, (B₂.toInterval i).lo ≤ (B₁.toInterval i).lo ∧
      (B₁.toInterval i).hi ≤ (B₂.toInterval i).hi := fun i ↦ by
    simp only [IntervalBox.toInterval_lo, IntervalBox.toInterval_hi]
    exact ⟨(hsub B₁.lo B₁.mem_lo i).1, (hsub B₁.hi B₁.mem_hi i).2⟩
  have h1s : ∀ i : Fin 2, ((RealInterval.singleton 1).sub (B₂.toInterval i)).lo ≤
      ((RealInterval.singleton 1).sub (B₁.toInterval i)).lo ∧
      ((RealInterval.singleton 1).sub (B₁.toInterval i)).hi ≤
      ((RealInterval.singleton 1).sub (B₂.toInterval i)).hi := fun i ↦ by
    simp only [RealInterval.sub_lo, RealInterval.sub_hi]
    exact ⟨sub_le_sub_left (hI i).2 _, sub_le_sub_left (hI i).1 _⟩
  have hm0 := realInterval_mul_mono (hI 0) (h1s 0); have hm1 := realInterval_mul_mono (hI 1) (h1s 1)
  simp only [quadDiffInterval, RealInterval.sub_lo, RealInterval.sub_hi]
  exact ⟨sub_le_sub hm0.1 hm1.2, sub_le_sub hm0.2 hm1.1⟩

private def witnessUnitBox2 : IntervalBox 2 where
  lo := ![0, 0]; hi := ![1, 1]; le := fun i ↦ by fin_cases i <;> norm_num

/-- Non-vacuity and strict bound-tightening witness for Algorithm 1 (`greedyInputBranching`)
on `h(x) = x₀ (1 - x₀) - x₁ (1 - x₁)` over `[0, 1]^2` (`(-1, 1)` to `(-1/2, 1/2)` in
`N_b = 1` step via `splitAllBoxes`). -/
theorem exists_greedyInputBranching_strict_tighten :
    ∃ (h : (Fin 2 → ℝ) → ℝ) (bounder : IntervalBox 2 → ℝ × ℝ)
      (samples : List (Fin 2 → ℝ)) (B : IntervalBox 2),
      samples ≠ [] ∧ (∀ s ∈ samples, B.mem s) ∧
      (∀ B' x, B'.mem x → (bounder B').1 ≤ h x ∧ h x ≤ (bounder B').2) ∧
      (∀ B₁ B₂, (∀ x, B₁.mem x → B₂.mem x) →
        (bounder B₂).1 ≤ (bounder B₁).1 ∧ (bounder B₁).2 ≤ (bounder B₂).2) ∧
      (greedyInputBranching h bounder splitAllBoxes samples B 0).1 <
        (greedyInputBranching h bounder splitAllBoxes samples B 1).1 ∧
      (greedyInputBranching h bounder splitAllBoxes samples B 1).2 <
        (greedyInputBranching h bounder splitAllBoxes samples B 0).2 := by
  let h : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * (1 - x 0) - x 1 * (1 - x 1)
  let bounder : IntervalBox 2 → ℝ × ℝ := fun B ↦ ((quadDiffInterval B).lo, (quadDiffInterval B).hi)
  let samples : List (Fin 2 → ℝ) := [![0, 0], ![1 / 2, 1 / 2]]
  refine ⟨h, bounder, samples, witnessUnitBox2, List.cons_ne_nil _ _, ?_,
    fun _ _ hx ↦ quadDiffInterval_sound _ hx, fun _ _ hsub ↦ quadDiffInterval_mono hsub, ?_⟩
  · intro s hs i; rcases List.mem_cons.mp hs with rfl | hs'
    · fin_cases i <;> norm_num [witnessUnitBox2]
    · simp only [List.mem_singleton] at hs'; subst hs'; fin_cases i <;> norm_num [witnessUnitBox2]
  · have h0_val : bounder witnessUnitBox2 = (-1, 1) := by
      dsimp only [bounder, quadDiffInterval]
      simp only [RealInterval.sub_lo, RealInterval.sub_hi, RealInterval.mul_lo, RealInterval.mul_hi,
        RealInterval.singleton_lo, RealInterval.singleton_hi, IntervalBox.toInterval_lo,
        IntervalBox.toInterval_hi, witnessUnitBox2, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hsplit_bnd : ∀ B' ∈ splitAllBoxes witnessUnitBox2,
        bounder B' = (-(1 / 2 : ℝ), (1 / 2 : ℝ)) := fun B' hB' ↦ by
      obtain ⟨s, rfl⟩ := (mem_splitAllBoxes_iff witnessUnitBox2 B').mp hB'
      have hp : ∀ i : Fin 2,
          let I := (witnessUnitBox2.splitAll s).toInterval i
          let P := I.mul ((RealInterval.singleton 1).sub I)
          P.lo = 0 ∧ P.hi = 1 / 2 := fun i ↦ by
        simp only [RealInterval.mul_lo, RealInterval.mul_hi, RealInterval.sub_lo,
          RealInterval.sub_hi, RealInterval.singleton_lo, RealInterval.singleton_hi,
          IntervalBox.toInterval_lo, IntervalBox.toInterval_hi, IntervalBox.splitAll_lo,
          IntervalBox.splitAll_hi, IntervalBox.mid_apply]
        fin_cases i <;> cases s _ <;> simp [witnessUnitBox2] <;> norm_num
      dsimp only [bounder, quadDiffInterval]
      rw [RealInterval.sub_lo, RealInterval.sub_hi, (hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2]
      norm_num
    have h1_eq := greedyInputBranching_one_bounds h bounder (isValidDomainSplit_splitAllBoxes 2)
      samples witnessUnitBox2 (lb := -(1 / 2)) (ub := 1 / 2)
      (fun B' hB' ↦ by rw [hsplit_bnd B' hB']; exact ⟨le_rfl, le_rfl⟩)
    rw [greedyInputBranching_zero, h0_val]; exact ⟨by linarith [h1_eq.1], by linarith [h1_eq.2]⟩

private def quad1DInterval (B : IntervalBox 1) : RealInterval :=
  let I := B.toInterval 0; I.mul ((RealInterval.singleton 1).sub I)

private lemma quad1DInterval_sound (B : IntervalBox 1) {x : Fin 1 → ℝ} (hx : B.mem x) :
    (quad1DInterval B).mem (x 0 * (1 - x 0)) := by
  have h0 := (B.mem_toInterval_iff x 0).mpr (hx 0)
  have h1m : (RealInterval.singleton 1).mem 1 := (RealInterval.mem_singleton 1 1).mpr rfl
  exact RealInterval.mem_mul h0 (RealInterval.mem_sub h1m h0)

private lemma quad1DInterval_mono {B₁ B₂ : IntervalBox 1} (hsub : ∀ x, B₁.mem x → B₂.mem x) :
    (quad1DInterval B₂).lo ≤ (quad1DInterval B₁).lo ∧
      (quad1DInterval B₁).hi ≤ (quad1DInterval B₂).hi := by
  have hI : (B₂.toInterval 0).lo ≤ (B₁.toInterval 0).lo ∧
      (B₁.toInterval 0).hi ≤ (B₂.toInterval 0).hi := by
    simp only [IntervalBox.toInterval_lo, IntervalBox.toInterval_hi]
    exact ⟨(hsub B₁.lo B₁.mem_lo 0).1, (hsub B₁.hi B₁.mem_hi 0).2⟩
  have h1s : ((RealInterval.singleton 1).sub (B₂.toInterval 0)).lo ≤
      ((RealInterval.singleton 1).sub (B₁.toInterval 0)).lo ∧
      ((RealInterval.singleton 1).sub (B₁.toInterval 0)).hi ≤
      ((RealInterval.singleton 1).sub (B₂.toInterval 0)).hi := by
    simp only [RealInterval.sub_lo, RealInterval.sub_hi]
    exact ⟨sub_le_sub_left hI.2 _, sub_le_sub_left hI.1 _⟩
  exact realInterval_mul_mono hI h1s

private lemma quad1DInterval_eq_of_bounds {B : IntervalBox 1} {l u : ℝ}
    (hlo : B.lo 0 = l) (hhi : B.hi 0 = u) :
    ((quad1DInterval B).lo, (quad1DInterval B).hi) =
      (min (min (l * (1 - u)) (l * (1 - l))) (min (u * (1 - u)) (u * (1 - l))),
       max (max (l * (1 - u)) (l * (1 - l))) (max (u * (1 - u)) (u * (1 - l)))) := by
  simp only [quad1DInterval, RealInterval.mul_lo, RealInterval.mul_hi, RealInterval.sub_lo,
    RealInterval.sub_hi, RealInterval.singleton_lo, RealInterval.singleton_hi,
    IntervalBox.toInterval_lo, IntervalBox.toInterval_hi, hlo, hhi]

private def witnessAsymBox1 : IntervalBox 1 where
  lo := ![-(1 / 2)]; hi := ![1]; le := fun i ↦ by fin_cases i; norm_num

/-- Concrete multi-branch greedy selection witness for Algorithm 1 (`greedyInputBranching`) on
`h(x) = x₀ (1 - x₀)` over `[-1/2, 1]` with `samples = [![-1/2]]` and `splitAllBoxes`:
1. At `N_b = 1`, the active branch list has two branches `eLow` (`[-1/2, 1/4]`, `gap = 9/8`) and
   `eHigh` (`[1/4, 1]`, `gap = 3/2`) with `eLow.gap < eHigh.gap`.
2. `popMaxGapAux eLow [eHigh] = (eHigh, [eLow])`, swapping from `eLow` to `eHigh`.
3. At `N_b = 2`, Algorithm 1 splits `eHigh.box` while retaining `eLow` unsplit
   (`eLow ∈ greedyBranches ... 2` and `eHigh ∉ greedyBranches ... 2`), and strictly tightens
   the global upper bound at both steps (`3/2 → 3/4 → 15/32`). -/
theorem exists_greedyInputBranching_selects_max_gap :
    ∃ (h : (Fin 1 → ℝ) → ℝ) (bounder : IntervalBox 1 → ℝ × ℝ)
      (samples : List (Fin 1 → ℝ)) (B : IntervalBox 1) (eLow eHigh : BranchEntry 1),
      samples ≠ [] ∧ (∀ s ∈ samples, B.mem s) ∧
      (∀ B' x, B'.mem x → (bounder B').1 ≤ h x ∧ h x ≤ (bounder B').2) ∧
      (∀ B₁ B₂, (∀ x, B₁.mem x → B₂.mem x) →
        (bounder B₂).1 ≤ (bounder B₁).1 ∧ (bounder B₁).2 ≤ (bounder B₂).2) ∧
      eLow ∈ greedyBranches h bounder splitAllBoxes samples B 1 ∧
      eHigh ∈ greedyBranches h bounder splitAllBoxes samples B 1 ∧
      eLow.gap < eHigh.gap ∧
      popMaxGapAux eLow [eHigh] = (eHigh, [eLow]) ∧
      eLow ∈ greedyBranches h bounder splitAllBoxes samples B 2 ∧
      eHigh ∉ greedyBranches h bounder splitAllBoxes samples B 2 ∧
      (∀ B' ∈ splitAllBoxes eHigh.box,
        mkBranchEntry h bounder samples B' ∈
          greedyBranches h bounder splitAllBoxes samples B 2) ∧
      (greedyInputBranching h bounder splitAllBoxes samples B 2).2 <
        (greedyInputBranching h bounder splitAllBoxes samples B 1).2 ∧
      (greedyInputBranching h bounder splitAllBoxes samples B 1).2 <
        (greedyInputBranching h bounder splitAllBoxes samples B 0).2 := by
  let h : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 * (1 - x 0)
  let bounder : IntervalBox 1 → ℝ × ℝ := fun B ↦ ((quad1DInterval B).lo, (quad1DInterval B).hi)
  let samples : List (Fin 1 → ℝ) := [![-(1 / 2)]]
  let bFalse : Fin 1 → Bool := fun _ ↦ false
  let bTrue : Fin 1 → Bool := fun _ ↦ true
  let B_L := witnessAsymBox1.splitAll bFalse
  let B_R := witnessAsymBox1.splitAll bTrue
  let B_RL := B_R.splitAll bFalse
  let B_RR := B_R.splitAll bTrue
  let eLow := mkBranchEntry h bounder samples B_L
  let eHigh := mkBranchEntry h bounder samples B_R
  have hsamp_mem : ∀ s ∈ samples, witnessAsymBox1.mem s := fun s hs i ↦ by
    rcases List.mem_singleton.mp hs with rfl
    fin_cases i; norm_num [witnessAsymBox1]
  have hsamp_lb : sampleLb h samples = -(3 / 4) := by
    simp only [samples, sampleLb, h, Matrix.cons_val_zero]; norm_num
  have hsamp_ub : sampleUb h samples = -(3 / 4) := by
    simp only [samples, sampleUb, h, Matrix.cons_val_zero]; norm_num
  have hB_lo : witnessAsymBox1.lo 0 = -(1 / 2) := by simp [witnessAsymBox1]
  have hB_hi : witnessAsymBox1.hi 0 = 1 := by simp [witnessAsymBox1]
  have hBL_lo : B_L.lo 0 = -(1 / 2) := by
    simp [B_L, bFalse, IntervalBox.splitAll_lo, witnessAsymBox1]
  have hBL_hi : B_L.hi 0 = 1 / 4 := by
    simp only [B_L, bFalse, IntervalBox.splitAll_hi, IntervalBox.mid_apply, Bool.false_eq_true,
      ↓reduceIte, witnessAsymBox1, Matrix.cons_val_zero]
    norm_num
  have hBR_lo : B_R.lo 0 = 1 / 4 := by
    simp only [B_R, bTrue, IntervalBox.splitAll_lo, IntervalBox.mid_apply, ↓reduceIte,
      witnessAsymBox1, Matrix.cons_val_zero]
    norm_num
  have hBR_hi : B_R.hi 0 = 1 := by
    simp [B_R, bTrue, IntervalBox.splitAll_hi, witnessAsymBox1]
  have hBRL_lo : B_RL.lo 0 = 1 / 4 := by
    simp only [B_RL, bFalse, IntervalBox.splitAll_lo, Bool.false_eq_true, ↓reduceIte, hBR_lo]
  have hBRL_hi : B_RL.hi 0 = 5 / 8 := by
    simp only [B_RL, bFalse, IntervalBox.splitAll_hi, IntervalBox.mid_apply, Bool.false_eq_true,
      ↓reduceIte, hBR_lo, hBR_hi]
    norm_num
  have hBRR_lo : B_RR.lo 0 = 5 / 8 := by
    simp only [B_RR, bTrue, IntervalBox.splitAll_lo, IntervalBox.mid_apply, ↓reduceIte, hBR_lo,
      hBR_hi]
    norm_num
  have hBRR_hi : B_RR.hi 0 = 1 := by
    simp only [B_RR, bTrue, IntervalBox.splitAll_hi, ↓reduceIte, hBR_hi]
  have hbnd_B : bounder witnessAsymBox1 = (-(3 / 4), 3 / 2) := by
    dsimp only [bounder]; rw [quad1DInterval_eq_of_bounds hB_lo hB_hi]; norm_num
  have hbnd_L : bounder B_L = (-(3 / 4), 3 / 8) := by
    dsimp only [bounder]; rw [quad1DInterval_eq_of_bounds hBL_lo hBL_hi]; norm_num
  have hbnd_R : bounder B_R = (0, 3 / 4) := by
    dsimp only [bounder]; rw [quad1DInterval_eq_of_bounds hBR_lo hBR_hi]; norm_num
  have hbnd_RL : bounder B_RL = (3 / 32, 15 / 32) := by
    dsimp only [bounder]; rw [quad1DInterval_eq_of_bounds hBRL_lo hBRL_hi]; norm_num
  have hbnd_RR : bounder B_RR = (0, 3 / 8) := by
    dsimp only [bounder]; rw [quad1DInterval_eq_of_bounds hBRR_lo hBRR_hi]; norm_num
  have hgap_L : eLow.gap = 9 / 8 := by
    dsimp only [eLow, mkBranchEntry]; rw [hbnd_L, hsamp_lb, hsamp_ub]; norm_num [empiricalGap]
  have hgap_R : eHigh.gap = 3 / 2 := by
    dsimp only [eHigh, mkBranchEntry]; rw [hbnd_R, hsamp_lb, hsamp_ub]; norm_num [empiricalGap]
  have hlt_gap : eLow.gap < eHigh.gap := by rw [hgap_L, hgap_R]; norm_num
  have hpop_swap : popMaxGapAux eLow [eHigh] = (eHigh, [eLow]) := by
    simp [popMaxGapAux, hlt_gap]
  have hpop_keep : popMaxGapAux eHigh [eLow] = (eHigh, [eLow]) := by
    have hnot : ¬ eHigh.gap < eLow.gap := not_lt.mpr (le_of_lt hlt_gap)
    simp [popMaxGapAux, hnot]
  let u := (Finset.univ : Finset (Fin 1 → Bool)).toList
  have hu_len : u.length = 2 := by simp [u]
  obtain ⟨s₀, s₁, hu⟩ := List.length_eq_two.mp hu_len
  have hbf_mem : bFalse ∈ u := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hbt_mem : bTrue ∈ u := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hne_ft : bFalse ≠ bTrue := fun heq ↦ Bool.false_ne_true (congrFun heq 0)
  have hs_cases : ∀ s : Fin 1 → Bool, s = bFalse ∨ s = bTrue := fun s ↦ by
    cases hb : s 0
    · exact Or.inl (funext fun i ↦ by fin_cases i; exact hb)
    · exact Or.inr (funext fun i ↦ by fin_cases i; exact hb)
  have hu_cases : u = [bFalse, bTrue] ∨ u = [bTrue, bFalse] := by
    rcases hs_cases s₀ with rfl | rfl
    · rw [hu] at hbt_mem
      rcases List.mem_cons.mp hbt_mem with h0 | h1
      · exact absurd h0.symm hne_ft
      · rcases List.mem_singleton.mp h1 with rfl; exact Or.inl hu
    · rw [hu] at hbf_mem
      rcases List.mem_cons.mp hbf_mem with h0 | h1
      · exact absurd h0 hne_ft
      · rcases List.mem_singleton.mp h1 with rfl; exact Or.inr hu
  let mkE := mkBranchEntry h bounder samples
  have hbr1_cases : greedyBranches h bounder splitAllBoxes samples witnessAsymBox1 1 =
      [eLow, eHigh] ∨
      greedyBranches h bounder splitAllBoxes samples witnessAsymBox1 1 = [eHigh, eLow] := by
    have hbr1 : greedyBranches h bounder splitAllBoxes samples witnessAsymBox1 1 =
        u.map (fun s ↦ mkE (witnessAsymBox1.splitAll s)) := by
      simp only [greedyBranches, greedyBranchStep, popMaxGapAux, splitAllBoxes, mkBranchEntry,
        List.append_nil, List.map_map]
      rfl
    rw [hbr1]
    rcases hu_cases with hft | htf
    · left; rw [hft]; rfl
    · right; rw [htf]; rfl
  have hsplitR_cases : (splitAllBoxes eHigh.box).map mkE = [mkE B_RL, mkE B_RR] ∨
      (splitAllBoxes eHigh.box).map mkE = [mkE B_RR, mkE B_RL] := by
    have hsp : (splitAllBoxes eHigh.box).map mkE = u.map (fun s ↦ mkE (B_R.splitAll s)) := by
      simp [splitAllBoxes, u, eHigh, mkBranchEntry, B_R]
    rw [hsp]
    rcases hu_cases with hft | htf
    · left; rw [hft]; rfl
    · right; rw [htf]; rfl
  have hbr2_cases : greedyBranches h bounder splitAllBoxes samples witnessAsymBox1 2 =
      [mkE B_RL, mkE B_RR, eLow] ∨
      greedyBranches h bounder splitAllBoxes samples witnessAsymBox1 2 =
        [mkE B_RR, mkE B_RL, eLow] := by
    have hstep2 : greedyBranches h bounder splitAllBoxes samples witnessAsymBox1 2 =
        (splitAllBoxes eHigh.box).map mkE ++ [eLow] := by
      rw [greedyBranches]
      rcases hbr1_cases with h1 | h1 <;> rw [h1, greedyBranchStep]
      · rw [hpop_swap]
      · rw [hpop_keep]
    rw [hstep2]
    rcases hsplitR_cases with hsp | hsp
    · left; rw [hsp]; rfl
    · right; rw [hsp]; rfl
  have heHigh_not_mem2 :
      eHigh ∉ greedyBranches h bounder splitAllBoxes samples witnessAsymBox1 2 := by
    have hne1 : eHigh ≠ mkE B_RL := fun heq ↦ by
      have hlb : eHigh.lb = (mkE B_RL).lb := congrArg BranchEntry.lb heq
      dsimp only [eHigh, mkE, mkBranchEntry] at hlb
      rw [hbnd_R, hbnd_RL] at hlb; norm_num at hlb
    have hne2 : eHigh ≠ mkE B_RR := fun heq ↦ by
      have hub : eHigh.ub = (mkE B_RR).ub := congrArg BranchEntry.ub heq
      dsimp only [eHigh, mkE, mkBranchEntry] at hub
      rw [hbnd_R, hbnd_RR] at hub; norm_num at hub
    have hne3 : eHigh ≠ eLow := fun heq ↦ by
      have hg := congrArg BranchEntry.gap heq; linarith [hlt_gap]
    rcases hbr2_cases with h2 | h2 <;> rw [h2] <;> simp [hne1, hne2, hne3]
  have hchildren_mem2 : ∀ B' ∈ splitAllBoxes eHigh.box,
      mkBranchEntry h bounder samples B' ∈
        greedyBranches h bounder splitAllBoxes samples witnessAsymBox1 2 := by
    intro B' hB'
    have hm : mkE B' ∈ (splitAllBoxes eHigh.box).map mkE := List.mem_map.mpr ⟨B', hB', rfl⟩
    change mkE B' ∈ _
    rcases hsplitR_cases with hsp | hsp <;> rw [hsp] at hm
    · rcases List.mem_cons.mp hm with hm0 | hm'
      · rw [hm0]; rcases hbr2_cases with h2 | h2 <;> rw [h2] <;> simp
      · rw [List.mem_singleton.mp hm']; rcases hbr2_cases with h2 | h2 <;> rw [h2] <;> simp
    · rcases List.mem_cons.mp hm with hm0 | hm'
      · rw [hm0]; rcases hbr2_cases with h2 | h2 <;> rw [h2] <;> simp
      · rw [List.mem_singleton.mp hm']; rcases hbr2_cases with h2 | h2 <;> rw [h2] <;> simp
  have hib0 : (greedyInputBranching h bounder splitAllBoxes samples witnessAsymBox1 0).2 =
    3 / 2 := by
    rw [greedyInputBranching_zero, hbnd_B]
  have hib1 : (greedyInputBranching h bounder splitAllBoxes samples witnessAsymBox1 1).2 =
    3 / 4 := by
    rw [greedyInputBranching]
    have hL_ub : eLow.ub = 3 / 8 := by dsimp only [eLow, mkBranchEntry]; rw [hbnd_L]
    have hR_ub : eHigh.ub = 3 / 4 := by dsimp only [eHigh, mkBranchEntry]; rw [hbnd_R]
    rcases hbr1_cases with h1 | h1 <;> rw [h1]
    · simp only [branchExtrema, hL_ub, hR_ub]; norm_num
    · simp only [branchExtrema, hL_ub, hR_ub]; norm_num
  have hib2 :
      (greedyInputBranching h bounder splitAllBoxes samples witnessAsymBox1 2).2 = 15 / 32 := by
    rw [greedyInputBranching]
    have hL_ub : eLow.ub = 3 / 8 := by dsimp only [eLow, mkBranchEntry]; rw [hbnd_L]
    have hRL_ub : (mkE B_RL).ub = 15 / 32 := by dsimp only [mkE, mkBranchEntry]; rw [hbnd_RL]
    have hRR_ub : (mkE B_RR).ub = 3 / 8 := by dsimp only [mkE, mkBranchEntry]; rw [hbnd_RR]
    rcases hbr2_cases with h2 | h2 <;> rw [h2]
    · simp only [branchExtrema, hRL_ub, hRR_ub, hL_ub]; norm_num
    · simp only [branchExtrema, hRL_ub, hRR_ub, hL_ub]; norm_num
  refine ⟨h, bounder, samples, witnessAsymBox1, eLow, eHigh, List.cons_ne_nil _ _, hsamp_mem,
    fun _ _ hx ↦ quad1DInterval_sound _ hx, fun _ _ hsub ↦ quad1DInterval_mono hsub, ?_, ?_,
    hlt_gap, hpop_swap, ?_, heHigh_not_mem2, hchildren_mem2, ?_, ?_⟩
  · rcases hbr1_cases with h1 | h1 <;> rw [h1] <;> simp
  · rcases hbr1_cases with h1 | h1 <;> rw [h1] <;> simp
  · rcases hbr2_cases with h2 | h2 <;> rw [h2] <;> simp
  · rw [hib2, hib1]; norm_num
  · rw [hib1, hib0]; norm_num

end GreedyInputBranching
end
end Papers.arxiv_2305_10157
