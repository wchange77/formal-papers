module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Han Hsieh, Ya-Chun Liang,
   "Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management",
   arXiv:2604.26349, https://arxiv.org/abs/2604.26349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26349.Defs
public import Papers.arxiv_2604_26349.Algorithms

import Papers.arxiv_2604_26349.OnlineBaselines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Remark 1 and Analysis of the Intuitive Algorithm (Algorithm 1)

Formalizes the asymptotic competitive-ratio comparison (`rmk:asymptotic equivalent formulation`,
`main.tex:667-689`) and Section 3 of Wen-Han Hsieh and Ya-Chun Liang,
*Asymptotically Robust Learning-Augmented Algorithms for Preemptive FIFO Buffer Management*
(`arXiv:2604.26349`):

- **Remark 1 (`rmk:asymptotic equivalent formulation`)**:
  - `asymptotic_liminf_imp_limsup`: the traditional `liminf` formulation implies the `limsup`
    formulation.
  - `asymptotic_iff_of_coercive`: the two formulations are equivalent whenever `v(ALG) → ∞` as
    `v(OPT) → ∞`.
  - `asymptotic_limsup_not_imp_liminf`: without coercivity, the backward implication fails even
    for a non-degenerate deterministic online algorithm whose output values are unbounded.
- **Theorem 1 (`thm:intuitive consistency`, `main.tex:897-924`)**:
  - `intuitiveAlg_perfect_prediction_eq` and `intuitiveAlg_one_consistent`: Algorithm 1 reproduces
    `OPT(σ)` verbatim under perfect predictions and is `1`-consistent.
- **Theorem 2 (`thm:intuitive robustness`, `main.tex:989-1052`)**:
  - `optVal_le_optVal_pred_add_error`: the paper's error bound
    `v(OPT(σ)) ≤ v(OPT(σ̂)) + η(σ, σ̂)`.
  - `intuitiveAlg_unbounded_robustness`, `intuitiveAlg_unbounded_asymptotic_robustness_limsup`,
    and `intuitiveAlg_unbounded_asymptotic_robustness_liminf`: for every `cap ≥ 1`, every oracle
    `opt`, and every `β : ℝ`, Algorithm 1 fails `β`-robustness (both strictly and asymptotically).
-/

public section

namespace Papers.arxiv_2604_26349

open scoped NNReal

/-! ### Helper Lemmas on Flushed Empty-Tail Sequences -/

/-- The all-empty schedule of length `n` has transmitted value `0`. -/
theorem scheduleVal_replicate_nil (n : ℕ) :
    scheduleVal (List.replicate n ([] : List Packet)) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, scheduleVal_cons, transmit_nil, optionVal_none, zero_add, ih]

/-- The all-empty schedule of length `n` is valid on `n` empty arrival steps from `[]`. -/
theorem validSchedule_replicate_nil (cap n : ℕ) :
    ValidSchedule cap [] (List.replicate n []) (List.replicate n []) := by
  induction n with
  | zero => exact validSchedule_nil cap []
  | succ k ih =>
      rw [List.replicate_succ, validSchedule_cons_iff]
      exact ⟨List.Sublist.slnil, Nat.zero_le cap, by simpa using ih⟩

/-- A valid schedule starting from an empty buffer on all-empty arrivals is all-empty. -/
theorem validSchedule_nil_replicate_nil {cap n : ℕ} {posts : List (List Packet)}
    (hv : ValidSchedule cap [] (List.replicate n []) posts) :
    posts = List.replicate n [] := by
  induction n generalizing posts with
  | zero =>
      cases posts with
      | nil => rfl
      | cons _ _ => exact absurd hv (not_validSchedule_nil_cons cap [] _ _)
  | succ k ih =>
      rw [List.replicate_succ] at hv ⊢
      cases posts with
      | nil => exact absurd hv (not_validSchedule_cons_nil cap [] [] _)
      | cons post rest =>
          rw [validSchedule_cons_iff] at hv
          rcases hv with ⟨hsub, _, htail⟩
          simp only [List.nil_append] at hsub
          have hnil : post = [] := List.sublist_nil.mp hsub
          subst hnil
          simp only [transmit_nil] at htail
          rw [ih htail]

/-- Every valid schedule on `[p] :: replicate cap []` when `cap ≥ 1` and `p.val > 0` that achieves
value `optVal` must retain `[p]` at step 1 and `[]` thereafter. -/
theorem optSchedule_single_packet {cap : ℕ} (hcap : 1 ≤ cap) (opt : OptOracle cap)
    (p : Packet) (hp : 0 < (p.val : ℝ)) :
    let σ : ArrivalSeq := [p] :: List.replicate cap []
    opt.schedule σ = [p] :: List.replicate cap [] ∧ optVal cap [] σ = (p.val : ℝ) := by
  intro σ
  have hvalid_cand : ValidSchedule cap [] σ ([p] :: List.replicate cap []) := by
    rw [validSchedule_cons_iff]
    refine ⟨List.Sublist.refl _, by simpa using hcap, ?_⟩
    rw [transmit_cons]
    exact validSchedule_replicate_nil cap cap
  have hval_cand : scheduleVal ([p] :: List.replicate cap []) = (p.val : ℝ) := by
    rw [scheduleVal_cons, transmit_cons, optionVal_some, scheduleVal_replicate_nil, add_zero]
  have hopt_ge : (p.val : ℝ) ≤ optVal cap [] σ := by
    rw [← hval_cand]
    exact scheduleVal_le_optVal hvalid_cand
  have hopt_v : ValidSchedule cap [] σ (opt.schedule σ) := opt.valid σ
  cases hsch : opt.schedule σ with
  | nil =>
      rw [hsch] at hopt_v
      exact absurd hopt_v (not_validSchedule_cons_nil cap [] [p] _)
  | cons post rest =>
      rw [hsch] at hopt_v
      rw [validSchedule_cons_iff] at hopt_v
      rcases hopt_v with ⟨hsub, _, htail⟩
      simp only [List.nil_append] at hsub
      rcases List.sublist_singleton.mp hsub with hpost | hpost
      · subst hpost
        simp only [transmit_nil] at htail
        have hrest : rest = List.replicate cap [] := validSchedule_nil_replicate_nil htail
        have hval0 : scheduleVal (opt.schedule σ) = 0 := by
          rw [hsch, hrest, scheduleVal_cons, transmit_nil, optionVal_none,
            scheduleVal_replicate_nil, zero_add]
        rw [opt.optimal σ] at hval0
        linarith
      · subst hpost
        simp only [transmit_cons] at htail
        have hrest : rest = List.replicate cap [] := validSchedule_nil_replicate_nil htail
        have hopt_eq : opt.schedule σ = [p] :: List.replicate cap [] := by
          rw [hsch, hrest]
        refine ⟨by rw [hrest], ?_⟩
        rw [← opt.optimal σ, hopt_eq, hval_cand]

/-! ### Remark 1: Relationship Between Asymptotic Formulations (`main.tex:667-689`) -/

/-- Forward direction of `rmk:asymptotic equivalent formulation` (`main.tex:667-689`): the
traditional `liminf` asymptotic competitive ratio implies the paper's `limsup` formulation. -/
theorem asymptotic_liminf_imp_limsup {cap : ℕ} {A : OnlineAlg cap} {c : ℝ}
    (h : IsAsymptoticallyCompetitiveLiminf cap A c) :
    IsAsymptoticallyCompetitiveLimsup cap A c := by
  rw [isAsymptoticallyCompetitiveLiminf_iff] at h
  rw [isAsymptoticallyCompetitiveLimsup_iff]
  rcases h with ⟨hc, hlim⟩
  intro ε hε
  have hcε : 0 < c + ε := by linarith
  have hδ : 0 < ε / (c * (c + ε)) := div_pos hε (mul_pos hc hcε)
  rcases hlim (ε / (c * (c + ε))) hδ with ⟨M, hM⟩
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
  intro σ hfl halg
  have hopt_ge_alg : scheduleVal (A.run σ) ≤ optVal cap [] σ :=
    scheduleVal_le_optVal (A.run_valid σ)
  have halg_pos : 0 < scheduleVal (A.run σ) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) halg
  have hopt_ge_M : M ≤ optVal cap [] σ :=
    le_trans (le_max_left M 1) (le_trans halg hopt_ge_alg)
  have hopt_pos : 0 < optVal cap [] σ := lt_of_lt_of_le halg_pos hopt_ge_alg
  have hratio := hM σ hfl hopt_ge_M hopt_pos
  have hdiff : 1 / c - ε / (c * (c + ε)) = 1 / (c + ε) := by
    field_simp
    ring
  rw [hdiff] at hratio
  rw [div_le_iff₀ halg_pos]
  rw [div_le_div_iff₀ hcε hopt_pos] at hratio
  linarith

/-- Coercivity-repaired equivalence for `rmk:asymptotic equivalent formulation`: when
`v(ALG(σ)) → ∞` as `v(OPT(σ)) → ∞` on flushed sequences, the `liminf` and `limsup` asymptotic
competitive-ratio formulations are equivalent. -/
theorem asymptotic_iff_of_coercive {cap : ℕ} {A : OnlineAlg cap} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ B : ℝ, ∃ M : ℝ, ∀ σ, IsFlushed cap σ → M ≤ optVal cap [] σ →
      B ≤ scheduleVal (A.run σ)) :
    IsAsymptoticallyCompetitiveLiminf cap A c ↔ IsAsymptoticallyCompetitiveLimsup cap A c := by
  constructor
  · exact asymptotic_liminf_imp_limsup
  · intro hsup
    rw [isAsymptoticallyCompetitiveLimsup_iff] at hsup
    rw [isAsymptoticallyCompetitiveLiminf_iff]
    refine ⟨hc, ?_⟩
    intro ε hε
    by_cases hnonpos : 1 / c - ε ≤ 0
    · refine ⟨0, ?_⟩
      intro σ _ _ hopt_pos
      have h0 : 0 ≤ scheduleVal (A.run σ) / optVal cap [] σ :=
        div_nonneg (scheduleVal_nonneg _) (le_of_lt hopt_pos)
      linarith
    · push Not at hnonpos
      set t : ℝ := 1 / c - ε
      have ht_pos : 0 < t := hnonpos
      have ht_lt : t < 1 / c := by linarith
      have hinv_gt : c < 1 / t := by
        rw [lt_div_iff₀ ht_pos]
        have h1 : t * c < (1 / c) * c := mul_lt_mul_of_pos_right ht_lt hc
        have h2 : (1 / c) * c = 1 := by field_simp
        linarith
      set δ : ℝ := 1 / t - c
      have hδ : 0 < δ := by linarith
      rcases hsup δ hδ with ⟨Malg, hMalg_pos, hMalg⟩
      rcases hcoerc Malg with ⟨Mopt, hMopt⟩
      refine ⟨Mopt, ?_⟩
      intro σ hfl hopt_ge hopt_pos
      have halg_ge : Malg ≤ scheduleVal (A.run σ) := hMopt σ hfl hopt_ge
      have halg_pos : 0 < scheduleVal (A.run σ) := lt_of_lt_of_le hMalg_pos halg_ge
      have hrat := hMalg σ hfl halg_ge
      have hcδ : c + δ = 1 / t := by
        dsimp only [δ]
        ring
      rw [hcδ, div_le_div_iff₀ halg_pos ht_pos] at hrat
      rw [le_div_iff₀ hopt_pos]
      linarith

/-- Non-degenerate deterministic online algorithm that runs `Greedy` whenever the first arrival
list starts with packet ID `0` and drops all packets otherwise. Used to show that the backward
implication of `rmk:asymptotic equivalent formulation` fails without coercivity. -/
private noncomputable def firstBitAlg (cap : ℕ) : OnlineAlg cap where
  Mem := Option Bool
  initMem := none
  step := fun m buf arr ↦
    match m with
    | none =>
        match arr with
        | p :: _ =>
            if p.id = 0 then
              (some true, ((greedyAlg cap).step (greedyAlg cap).initMem buf arr).2)
            else
              (some false, [])
        | [] => (some false, [])
    | some true => (some true, ((greedyAlg cap).step (greedyAlg cap).initMem buf arr).2)
    | some false => (some false, [])
  sublist_step := fun m buf arr ↦ by
    cases m with
    | none =>
        cases arr with
        | nil => exact List.nil_sublist _
        | cons p ps =>
            dsimp only
            split_ifs
            · exact (greedyAlg cap).sublist_step (greedyAlg cap).initMem buf (p :: ps)
            · exact List.nil_sublist _
    | some b =>
        cases b with
        | true => exact (greedyAlg cap).sublist_step (greedyAlg cap).initMem buf arr
        | false => exact List.nil_sublist _
  length_step := fun m buf arr hbuf ↦ by
    cases m with
    | none =>
        cases arr with
        | nil => exact Nat.zero_le cap
        | cons p ps =>
            dsimp only
            split_ifs
            · exact (greedyAlg cap).length_step (greedyAlg cap).initMem buf (p :: ps) hbuf
            · exact Nat.zero_le cap
    | some b =>
        cases b with
        | true => exact (greedyAlg cap).length_step (greedyAlg cap).initMem buf arr hbuf
        | false => exact Nat.zero_le cap

private def firstBitFalse (cap : ℕ) : (firstBitAlg cap).Mem := some false

private def firstBitTrue (cap : ℕ) : (firstBitAlg cap).Mem := some true

private theorem firstBitAlg_runFrom_false (cap : ℕ) (buf : List Packet) (σ : ArrivalSeq) :
    (firstBitAlg cap).runFrom (firstBitFalse cap) buf σ = List.replicate σ.length [] := by
  induction σ generalizing buf with
  | nil => exact OnlineAlg.runFrom_nil _ _ _
  | cons arr σs ih =>
      rw [OnlineAlg.runFrom_cons]
      have hstep : (firstBitAlg cap).step (firstBitFalse cap) buf arr =
          (firstBitFalse cap, []) := rfl
      rw [hstep]
      simp [List.replicate_succ, ih]

private theorem firstBitAlg_runFrom_true (cap : ℕ) (m : (greedyAlg cap).Mem)
    (buf : List Packet) (σ : ArrivalSeq) :
    (firstBitAlg cap).runFrom (firstBitTrue cap) buf σ = (greedyAlg cap).runFrom m buf σ := by
  induction σ generalizing m buf with
  | nil => rw [OnlineAlg.runFrom_nil, OnlineAlg.runFrom_nil]
  | cons arr σs ih =>
      rw [OnlineAlg.runFrom_cons, OnlineAlg.runFrom_cons]
      have hstep : (firstBitAlg cap).step (firstBitTrue cap) buf arr =
          (firstBitTrue cap, ((greedyAlg cap).step (greedyAlg cap).initMem buf arr).2) := rfl
      rw [hstep]
      have hsnd : ((greedyAlg cap).step (greedyAlg cap).initMem buf arr).2 =
          ((greedyAlg cap).step m buf arr).2 := by
        rw [greedyAlg_step_snd, greedyAlg_step_snd]
      rw [hsnd]
      congr 1
      exact ih _ _

/-- Disproof of the unqualified backward implication in `rmk:asymptotic equivalent formulation`
(`main.tex:667-689`): for every `cap ≥ 1`, there exists a valid deterministic online algorithm `A`
whose transmitted values are unbounded on flushed distinct-packet sequences and which satisfies
`IsAsymptoticallyCompetitiveLimsup cap A 2`, yet fails `IsAsymptoticallyCompetitiveLiminf cap A c`
for every `c : ℝ`. -/
theorem asymptotic_limsup_not_imp_liminf {cap : ℕ} (hcap : 1 ≤ cap) :
    ∃ A : OnlineAlg cap,
      (∀ B : ℝ, ∃ σ, IsFlushed cap σ ∧ HasDistinctPackets σ ∧ B ≤ scheduleVal (A.run σ)) ∧
      IsAsymptoticallyCompetitiveLimsup cap A 2 ∧
      ∀ c : ℝ, ¬ IsAsymptoticallyCompetitiveLiminf cap A c := by
  refine ⟨firstBitAlg cap, ?_, ?_, ?_⟩
  · intro B
    let v : ℝ≥0 := ⟨max B 1, le_trans zero_le_one (le_max_right B 1)⟩
    let p : Packet := ⟨0, v⟩
    let σ : ArrivalSeq := [p] :: List.replicate cap []
    have hfl : IsFlushed cap σ := isFlushed_iff.mpr ⟨[[p]], rfl⟩
    have hdist : HasDistinctPackets σ := by
      rw [hasDistinctPackets_iff]
      simp [σ]
    have hrun_eq : (firstBitAlg cap).run σ = (greedyAlg cap).run σ := by
      rw [OnlineAlg.run_eq_runFrom, OnlineAlg.run_eq_runFrom]
      rw [OnlineAlg.runFrom_cons, OnlineAlg.runFrom_cons]
      have hstep : (firstBitAlg cap).step (firstBitAlg cap).initMem [] [p] =
          (firstBitTrue cap, ((greedyAlg cap).step (greedyAlg cap).initMem [] [p]).2) := rfl
      rw [hstep]
      congr 1
      exact firstBitAlg_runFrom_true cap _ _ _
    have hgreedy_step : ((greedyAlg cap).step (greedyAlg cap).initMem [] [p]).2 = [p] := by
      rw [greedyAlg_step_snd]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [greedyInsert_of_lt (by simp; omega)]
      rfl
    have hval_ge : (p.val : ℝ) ≤ scheduleVal ((greedyAlg cap).run σ) := by
      rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_cons, hgreedy_step, scheduleVal_cons]
      simp only [transmit_cons, optionVal_some]
      linarith [scheduleVal_nonneg ((greedyAlg cap).runFrom
        ((greedyAlg cap).step (greedyAlg cap).initMem [] [p]).1 [] (List.replicate cap []))]
    refine ⟨σ, hfl, hdist, ?_⟩
    rw [hrun_eq]
    have hB : B ≤ (p.val : ℝ) := le_max_left B 1
    linarith
  · rw [isAsymptoticallyCompetitiveLimsup_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro σ hfl halg
    have hpos : 0 < scheduleVal ((firstBitAlg cap).run σ) := lt_of_lt_of_le zero_lt_one halg
    have heq : (firstBitAlg cap).run σ = (greedyAlg cap).run σ := by
      cases σ with
      | nil =>
          rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_nil, scheduleVal_nil] at hpos
          linarith
      | cons arr σs =>
          cases arr with
          | nil =>
              have hrun : (firstBitAlg cap).run ([] :: σs) =
                  [] :: List.replicate σs.length [] := by
                rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_cons]
                have hstep : (firstBitAlg cap).step (firstBitAlg cap).initMem [] [] =
                    (firstBitFalse cap, []) := rfl
                rw [hstep, transmit_nil, firstBitAlg_runFrom_false]
              rw [hrun, scheduleVal_cons, transmit_nil, optionVal_none,
                scheduleVal_replicate_nil, zero_add] at hpos
              linarith
          | cons p ps =>
              by_cases hid : p.id = 0
              · rw [OnlineAlg.run_eq_runFrom, OnlineAlg.run_eq_runFrom,
                  OnlineAlg.runFrom_cons, OnlineAlg.runFrom_cons]
                have hstep : (firstBitAlg cap).step (firstBitAlg cap).initMem [] (p :: ps) =
                    (firstBitTrue cap,
                      ((greedyAlg cap).step (greedyAlg cap).initMem [] (p :: ps)).2) := by
                  change (if p.id = 0 then
                    (firstBitTrue cap,
                      ((greedyAlg cap).step (greedyAlg cap).initMem [] (p :: ps)).2)
                    else (firstBitFalse cap, [])) = _
                  simp [hid]
                rw [hstep]
                congr 1
                exact firstBitAlg_runFrom_true cap _ _ _
              · have hrun : (firstBitAlg cap).run ((p :: ps) :: σs) =
                    [] :: List.replicate σs.length [] := by
                  rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_cons]
                  have hstep : (firstBitAlg cap).step (firstBitAlg cap).initMem [] (p :: ps) =
                      (firstBitFalse cap, []) := by
                    change (if p.id = 0 then
                      (firstBitTrue cap,
                        ((greedyAlg cap).step (greedyAlg cap).initMem [] (p :: ps)).2)
                      else (firstBitFalse cap, [])) = _
                    simp [hid]
                  rw [hstep, transmit_nil, firstBitAlg_runFrom_false]
                rw [hrun, scheduleVal_cons, transmit_nil, optionVal_none,
                  scheduleVal_replicate_nil, zero_add] at hpos
                linarith
    have hcomp := (isStrictlyCompetitive_iff.mp (greedy_strictly_two_competitive cap)) σ hfl
    rw [← heq] at hcomp
    rw [div_le_iff₀ hpos]
    nlinarith
  · intro c hlim
    rw [isAsymptoticallyCompetitiveLiminf_iff] at hlim
    rcases hlim with ⟨hc, hM⟩
    have hε : 0 < 1 / (2 * c) := div_pos zero_lt_one (by linarith)
    rcases hM (1 / (2 * c)) hε with ⟨M, hbound⟩
    let v : ℝ≥0 := ⟨max M 1, le_trans zero_le_one (le_max_right M 1)⟩
    let p : Packet := ⟨1, v⟩
    let σ : ArrivalSeq := [p] :: List.replicate cap []
    have hfl : IsFlushed cap σ := isFlushed_iff.mpr ⟨[[p]], rfl⟩
    have hp_pos : 0 < (p.val : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hopt_eq : optVal cap [] σ = (p.val : ℝ) :=
      (optSchedule_single_packet hcap (canonicalOptOracle cap) p hp_pos).2
    have hopt_ge : M ≤ optVal cap [] σ := by
      rw [hopt_eq]
      exact le_max_left M 1
    have hopt_pos : 0 < optVal cap [] σ := by
      rw [hopt_eq]
      exact hp_pos
    have hrun : (firstBitAlg cap).run σ = [] :: List.replicate cap [] := by
      rw [OnlineAlg.run_eq_runFrom, OnlineAlg.runFrom_cons]
      have hstep : (firstBitAlg cap).step (firstBitAlg cap).initMem [] [p] =
          (firstBitFalse cap, []) := rfl
      rw [hstep, transmit_nil, firstBitAlg_runFrom_false, List.length_replicate]
    have hval0 : scheduleVal ((firstBitAlg cap).run σ) = 0 := by
      rw [hrun, scheduleVal_cons, transmit_nil, optionVal_none, scheduleVal_replicate_nil, zero_add]
    have hineq := hbound σ hfl hopt_ge hopt_pos
    rw [hval0, zero_div] at hineq
    have hhalf : 1 / c - 1 / (2 * c) = 1 / (2 * c) := by
      field_simp
      ring
    linarith

/-! ### Theorem 1: Consistency of Algorithm 1 (`main.tex:897-924`) -/

/-- Whenever `posts` is already a valid schedule for `(B, σ)`, `intuitiveRun B σ posts` reproduces
`posts` identically. -/
theorem intuitiveRun_eq_of_valid {cap : ℕ} {B : List Packet} {σ : ArrivalSeq}
    {posts : List (List Packet)} (hv : ValidSchedule cap B σ posts) :
    intuitiveRun B σ posts = posts := by
  induction σ generalizing B posts with
  | nil =>
      cases posts with
      | nil => exact intuitiveRun_nil B []
      | cons _ _ => exact absurd hv (not_validSchedule_nil_cons cap B _ _)
  | cons arr σs ih =>
      cases posts with
      | nil => exact absurd hv (not_validSchedule_cons_nil cap B arr σs)
      | cons post rest =>
          rw [validSchedule_cons_iff] at hv
          rw [intuitiveRun_cons]
          simp only [List.headD_cons, List.tail_cons]
          rw [followOptPost_eq_of_sublist hv.1, ih hv.2.2]

/-- Under perfect predictions `σ̂ = σ`, Algorithm 1 reproduces `opt.schedule σ` identically. -/
theorem intuitiveAlg_perfect_prediction_eq {cap : ℕ} (opt : OptOracle cap) (σ : ArrivalSeq) :
    (intuitiveAlg cap opt).run σ σ = opt.schedule σ := by
  rw [intuitiveAlg_run]
  exact intuitiveRun_eq_of_valid (opt.valid σ)

/-- Theorem 1 (`thm:intuitive consistency`, `main.tex:897-924`): Algorithm 1 is `1`-consistent
for every buffer capacity `cap` and every optimal-schedule oracle `opt`. -/
theorem intuitiveAlg_one_consistent (cap : ℕ) (opt : OptOracle cap) :
    IsConsistent cap (intuitiveAlg cap opt) 1 := by
  rw [isConsistent_iff]
  intro σ _ _
  rw [intuitiveAlg_perfect_prediction_eq, one_mul, opt.optimal σ]

/-! ### Theorem 2: Unbounded Robustness of Algorithm 1 (`main.tex:989-1052`) -/

/-- Output-error upper bound used in Section 3 (`main.tex:1014-1033`):
`v(OPT(σ)) ≤ v(OPT(σ̂)) + η(σ, σ̂)` whenever `σ` and `σ̂` have distinct packets. -/
theorem optVal_le_optVal_pred_add_error {cap : ℕ} (opt : OptOracle cap)
    {σ σhat : ArrivalSeq} (hσ : HasDistinctPackets σ) (hσhat : HasDistinctPackets σhat) :
    optVal cap [] σ ≤ optVal cap [] σhat + predictionError opt σ σhat := by
  have habs := abs_optVal_sub_le_predictionError opt hσ hσhat
  linarith [(abs_le.mp habs).2]

/-- Explicit adversarial family refuting bounded robustness of Algorithm 1 for every `cap ≥ 1`,
every `opt : OptOracle cap`, and every positive parameters `M > 0`, `K > 0`:
`σ = [⟨0, M⟩] :: [⟨1, K * M⟩] :: replicate cap []` and `σ̂ = [⟨0, M⟩] :: replicate cap []`. -/
theorem intuitiveAlg_adversarial_family {cap : ℕ} (hcap : 1 ≤ cap) (opt : OptOracle cap)
    {M K : ℝ} (hM : 0 < M) (hK : 0 < K) :
    let p₀ : Packet := ⟨0, ⟨M, le_of_lt hM⟩⟩
    let p₁ : Packet := ⟨1, ⟨K * M, le_of_lt (mul_pos hK hM)⟩⟩
    let σ : ArrivalSeq := [p₀] :: [p₁] :: List.replicate cap []
    let σhat : ArrivalSeq := [p₀] :: List.replicate cap []
    IsFlushed cap σ ∧ IsFlushed cap σhat ∧
      HasDistinctPackets σ ∧ HasDistinctPackets σhat ∧
      scheduleVal ((intuitiveAlg cap opt).run σ σhat) = M ∧
      (1 + K) * M ≤ optVal cap [] σ := by
  intro p₀ p₁ σ σhat
  have hfl_σ : IsFlushed cap σ := isFlushed_iff.mpr ⟨[[p₀], [p₁]], rfl⟩
  have hfl_σhat : IsFlushed cap σhat := isFlushed_iff.mpr ⟨[[p₀]], rfl⟩
  have hdist_σ : HasDistinctPackets σ := by
    rw [hasDistinctPackets_iff]
    simp [σ, p₀, p₁]
  have hdist_σhat : HasDistinctPackets σhat := by
    rw [hasDistinctPackets_iff]
    simp [σhat, p₀]
  have hopt_hat : opt.schedule σhat = [p₀] :: List.replicate cap [] :=
    (optSchedule_single_packet hcap opt p₀ hM).1
  have hrun_nil : ∀ (n m : ℕ),
      intuitiveRun [] (List.replicate n []) (List.replicate m []) = List.replicate n [] := by
    intro n
    induction n with
    | zero =>
        intro m
        exact intuitiveRun_nil [] (List.replicate m [])
    | succ k ih =>
        intro m
        rw [List.replicate_succ, intuitiveRun_cons]
        have hhead : (List.replicate m ([] : List Packet)).headD [] = [] := by
          cases m with
          | zero => rfl
          | succ j => simp [List.replicate_succ]
        have htail : (List.replicate m ([] : List Packet)).tail = List.replicate (m - 1) [] := by
          cases m with
          | zero => rfl
          | succ j => simp [List.replicate_succ]
        rw [hhead, htail, List.nil_append, followOptPost_eq_of_sublist List.Sublist.slnil,
          transmit_nil, ih (m - 1)]
  have hrun : (intuitiveAlg cap opt).run σ σhat = [p₀] :: [] :: List.replicate cap [] := by
    rw [intuitiveAlg_run, hopt_hat]
    dsimp only [σ]
    rw [intuitiveRun_cons]
    simp only [List.headD_cons, List.tail_cons, List.nil_append]
    rw [followOptPost_eq_of_sublist (List.Sublist.refl [p₀]), transmit_cons]
    rw [intuitiveRun_cons]
    have hhead : (List.replicate cap ([] : List Packet)).headD [] = [] := by
      cases cap with
      | zero => omega
      | succ k => simp [List.replicate_succ]
    have htail : (List.replicate cap ([] : List Packet)).tail = List.replicate (cap - 1) [] := by
      cases cap with
      | zero => omega
      | succ k => simp [List.replicate_succ]
    rw [hhead, htail, List.nil_append, followOptPost_eq_of_sublist (List.nil_sublist _),
      transmit_nil, hrun_nil cap (cap - 1)]
  have hval_alg : scheduleVal ((intuitiveAlg cap opt).run σ σhat) = M := by
    rw [hrun, scheduleVal_cons, scheduleVal_cons, transmit_cons, transmit_nil, optionVal_some,
      optionVal_none, scheduleVal_replicate_nil]
    change M + (0 + 0) = M
    ring
  have hcand_valid : ValidSchedule cap [] σ ([p₀] :: [p₁] :: List.replicate cap []) := by
    rw [validSchedule_cons_iff]
    refine ⟨List.Sublist.refl _, by simpa using hcap, ?_⟩
    rw [transmit_cons, validSchedule_cons_iff]
    refine ⟨List.Sublist.refl _, by simpa using hcap, ?_⟩
    rw [transmit_cons]
    exact validSchedule_replicate_nil cap cap
  have hcand_val : scheduleVal ([p₀] :: [p₁] :: List.replicate cap []) = (1 + K) * M := by
    rw [scheduleVal_cons, scheduleVal_cons, transmit_cons, transmit_cons, optionVal_some,
      optionVal_some, scheduleVal_replicate_nil]
    change M + (K * M + 0) = (1 + K) * M
    ring
  have hopt_ge : (1 + K) * M ≤ optVal cap [] σ := by
    rw [← hcand_val]
    exact scheduleVal_le_optVal hcand_valid
  exact ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, hval_alg, hopt_ge⟩

/-- Theorem 2 (`thm:intuitive robustness`, `main.tex:989-1052`): for every buffer capacity
`cap ≥ 1`, every optimal-schedule oracle `opt`, and every `β : ℝ`, Algorithm 1 fails
`β`-robustness. -/
theorem intuitiveAlg_unbounded_robustness {cap : ℕ} (hcap : 1 ≤ cap) (opt : OptOracle cap)
    (β : ℝ) : ¬ IsRobust cap (intuitiveAlg cap opt) β := by
  intro hrob
  rw [isRobust_iff] at hrob
  set K : ℝ := max β 0 + 1
  have hK : 0 < K := by linarith [le_max_right β 0]
  have hfam := intuitiveAlg_adversarial_family hcap opt zero_lt_one hK
  rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, halg, hopt⟩
  have hineq := hrob _ _ hfl_σ hfl_σhat hdist_σ hdist_σhat
  rw [halg] at hineq
  have hβ : β ≤ max β 0 := le_max_left β 0
  linarith

/-- Strengthening of Theorem 2: Algorithm 1 also fails asymptotic `β`-robustness (`limsup`
formulation) for every `cap ≥ 1`, every `opt : OptOracle cap`, and every `β : ℝ`. -/
theorem intuitiveAlg_unbounded_asymptotic_robustness_limsup {cap : ℕ} (hcap : 1 ≤ cap)
    (opt : OptOracle cap) (β : ℝ) :
    ¬ IsAsymptoticallyRobustLimsup cap (intuitiveAlg cap opt) β := by
  intro hrob
  rw [isAsymptoticallyRobustLimsup_iff] at hrob
  rcases hrob 1 zero_lt_one with ⟨M, hM_pos, hbound⟩
  set K : ℝ := max β 0 + 2
  have hK : 0 < K := by linarith [le_max_right β 0]
  have hfam := intuitiveAlg_adversarial_family hcap opt hM_pos hK
  rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, halg, hopt⟩
  have hineq := hbound _ _ hfl_σ hfl_σhat hdist_σ hdist_σhat (by rw [halg])
  rw [halg, div_le_iff₀ hM_pos] at hineq
  have hβ : β ≤ max β 0 := le_max_left β 0
  nlinarith

/-- Strengthening of Theorem 2: Algorithm 1 also fails asymptotic `β`-robustness (`liminf`
formulation) for every `cap ≥ 1`, every `opt : OptOracle cap`, and every `β : ℝ`. -/
theorem intuitiveAlg_unbounded_asymptotic_robustness_liminf {cap : ℕ} (hcap : 1 ≤ cap)
    (opt : OptOracle cap) (β : ℝ) :
    ¬ IsAsymptoticallyRobustLiminf cap (intuitiveAlg cap opt) β := by
  intro hrob
  rw [isAsymptoticallyRobustLiminf_iff] at hrob
  rcases hrob with ⟨hβ, hbound⟩
  have hε : 0 < 1 / (2 * β) := div_pos zero_lt_one (by linarith)
  rcases hbound (1 / (2 * β)) hε with ⟨M, hM⟩
  set M₀ : ℝ := max M 1
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hK : 0 < 2 * β := by linarith
  let p₀ : Packet := ⟨0, ⟨M₀, le_of_lt hM₀⟩⟩
  let p₁ : Packet := ⟨1, ⟨2 * β * M₀, le_of_lt (mul_pos hK hM₀)⟩⟩
  let σ : ArrivalSeq := [p₀] :: [p₁] :: List.replicate cap []
  let σhat : ArrivalSeq := [p₀] :: List.replicate cap []
  have hfam := intuitiveAlg_adversarial_family hcap opt hM₀ hK
  rcases hfam with ⟨hfl_σ, hfl_σhat, hdist_σ, hdist_σhat, halg, hopt⟩
  have hopt_ge_M : M ≤ optVal cap [] σ := by
    have h1 : M ≤ M₀ := le_max_left M 1
    nlinarith
  have hopt_pos : 0 < optVal cap [] σ := by nlinarith
  have hineq := hM σ σhat hfl_σ hfl_σhat hdist_σ hdist_σhat hopt_ge_M hopt_pos
  rw [halg] at hineq
  have hhalf : 1 / β - 1 / (2 * β) = 1 / (2 * β) := by
    field_simp
    ring
  rw [hhalf, div_le_div_iff₀ (by linarith) hopt_pos] at hineq
  nlinarith

end Papers.arxiv_2604_26349

end
