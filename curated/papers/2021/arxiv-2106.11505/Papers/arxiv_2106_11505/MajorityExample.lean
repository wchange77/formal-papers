module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11505.Defs

/-!
# Section 2.3 Majority-Rule Collective Memory Example

This module formalizes the two-signal `{g, b}` majority-rule memory system of Section 2.3
(`main.tex:485–517`) of R. Ramanujam, *Reasoning about Emergence of Collective Memory*
(`arXiv:2106.11505`, TARK 2021), together with two concrete non-degenerate witnesses on `|N| > 2`:

- `majoritySystem_even_split_not_supports`: on `N = Fin 4` with an even `(G, G, B, B)` split and
  evenly-split pair neighbourhoods, neither signal emerges as collective memory
  (`main.tex:504–506`).
- `majoritySystem_predatory_bad_dominates`: on `N = Fin 5` with 3 of 5 agents initially signalling
  `good`, restricting interactions to `bad`-majority neighbourhoods forces `bad` to emerge as
  collective memory on every spanning history (`main.tex:508–513`).
-/

public section

namespace Papers.arxiv_2106_11505

/-- The two signals `{g, b}` ("good" and "bad") of Section 2.3 (`main.tex:487`). -/
inductive TwoSignal where
  /-- Good signal `g`. -/
  | good
  /-- Bad signal `b`. -/
  | bad
  deriving DecidableEq, Repr

instance instFintypeTwoSignal : Fintype TwoSignal where
  elems := {.good, .bad}
  complete x := by cases x <;> simp

/-- The two states `{G, B}` of Section 2.3 (`main.tex:488`). -/
inductive TwoState where
  /-- State `G` signalling `good`. -/
  | G
  /-- State `B` signalling `bad`. -/
  | B
  deriving DecidableEq, Repr

instance instFintypeTwoState : Fintype TwoState where
  elems := {.G, .B}
  complete x := by cases x <;> simp

/-- Signalling function `ω(G) = g`, `ω(B) = b` (`main.tex:488–489`). -/
def twoSignalOfState : TwoState → TwoSignal
  | .G => .good
  | .B => .bad

/-- Signal-based update sending every agent in the neighbourhood to `G`. -/
def toGoodChange : StateChange TwoSignal TwoState
  | .good => (.G, .G)
  | .bad => (.B, .G)

/-- Signal-based update sending every agent in the neighbourhood to `B`. -/
def toBadChange : StateChange TwoSignal TwoState
  | .good => (.G, .B)
  | .bad => (.B, .B)

/-- Signal-based identity update leaving every agent unchanged. -/
def keepChange : StateChange TwoSignal TwoState
  | .good => (.G, .G)
  | .bad => (.B, .B)

/-- The canonical two-signal distribution `(m, n)` with `m + n = k`. -/
def mkTwoDist {k : ℕ} (m n : ℕ) (h : m + n = k) : SignalDist TwoSignal k where
  count
    | .good => m
    | .bad => n
  sum_eq := by
    have hu : (Finset.univ : Finset TwoSignal) = {.good, .bad} := rfl
    rw [hu, Finset.sum_pair (by decide)]
    exact h

/-- Transition rules `δ_I` for the majority example (`main.tex:496–499`), optionally restricted
to a decidable predicate `allow : ℕ → ℕ → Prop` on `(m, n)` (default `fun _ _ ↦ True`). -/
def majorityRules (k : ℕ) (allow : ℕ → ℕ → Prop := fun _ _ ↦ True)
    [DecidableRel allow] : Finset (SignalDist TwoSignal k × StateChange TwoSignal TwoState) :=
  (Finset.range (k + 1)).biUnion fun m ↦
    if hm : m ≤ k then
      let n := k - m
      if allow m n then
        let d := mkTwoDist m n (Nat.add_sub_of_le hm)
        if m > n then {(d, toGoodChange)}
        else if m < n then {(d, toBadChange)}
        else {(d, keepChange)}
      else ∅
    else ∅

/-- Section 2.3 majority memory system (`main.tex:485–514`) parameterized by neighbourhoods `C`,
initial states `ι`, and an optional enablement predicate `allow m n` (encoding e.g. predatory
dominance when `allow m n := m < n`). -/
def majoritySystem {N : Type*} [Fintype N] [DecidableEq N]
    (C : Finset (Finset N)) (hC : C.Nonempty) (hIne : ∀ I ∈ C, I.Nonempty)
    (ι : Config N TwoState)
    (allow : ℕ → ℕ → Prop := fun _ _ ↦ True) [DecidableRel allow] :
    MemorySystem N TwoSignal TwoState where
  neighbourhoods := C
  neighbourhoods_nonempty := hC
  mem_neighbourhoods_nonempty := hIne
  init := ι
  signal := twoSignalOfState
  trans I := majorityRules I.card allow

/-- Applying `toGoodChange` sets every agent in `I` to `G`. -/
theorem applyUpdate_toGoodChange {N : Type*} [DecidableEq N]
    (I : Finset N) (χ : Config N TwoState) (j : N) :
    applyUpdate I twoSignalOfState toGoodChange χ j = if j ∈ I then .G else χ j := by
  by_cases hj : j ∈ I
  · cases hχ : χ j <;> simp [applyUpdate_apply, hj, hχ, twoSignalOfState, toGoodChange]
  · simp [applyUpdate_of_notMem, hj]

/-- Applying `toBadChange` sets every agent in `I` to `B`. -/
theorem applyUpdate_toBadChange {N : Type*} [DecidableEq N]
    (I : Finset N) (χ : Config N TwoState) (j : N) :
    applyUpdate I twoSignalOfState toBadChange χ j = if j ∈ I then .B else χ j := by
  by_cases hj : j ∈ I
  · cases hχ : χ j <;> simp [applyUpdate_apply, hj, hχ, twoSignalOfState, toBadChange]
  · simp [applyUpdate_of_notMem, hj]

/-- Applying `keepChange` leaves every configuration unchanged. -/
theorem applyUpdate_keepChange {N : Type*} [DecidableEq N]
    (I : Finset N) (χ : Config N TwoState) :
    applyUpdate I twoSignalOfState keepChange χ = χ := by
  funext j
  by_cases hj : j ∈ I
  · cases hχ : χ j <;> simp [applyUpdate_apply, hj, hχ, twoSignalOfState, keepChange]
  · simp [applyUpdate_of_notMem, hj]

private theorem signalDist_two_eq {k : ℕ} (d : SignalDist TwoSignal k) :
    d.count .good + d.count .bad = k := by
  have h := d.sum_eq
  have hu : (Finset.univ : Finset TwoSignal) = {.good, .bad} := rfl
  rw [hu, Finset.sum_pair (by decide)] at h
  exact h

/-- Section 2.3 (`main.tex:504–506`): on `N = Fin 4` (`|N| > 2`) with an even initial split
`(G, G, B, B)` and neighbourhoods restricted to evenly-split pairs, neither signal emerges as
collective memory. -/
theorem majoritySystem_even_split_not_supports :
    let C : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}
    let ι : Config (Fin 4) TwoState := fun i ↦ if i.val < 2 then .G else .B
    let M := majoritySystem C (by simp [C])
      (by
        intro I hI
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hI
        rcases hI with rfl | rfl <;> simp) ι
    2 < Fintype.card (Fin 4) ∧ ¬ M.SupportsCollectiveMemory := by
  dsimp only
  refine ⟨by decide, fun hsup ↦ ?_⟩
  let C : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}
  let ι : Config (Fin 4) TwoState := fun i ↦ if i.val < 2 then .G else .B
  let M := majoritySystem C (by simp [C])
    (by
      intro I hI
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl <;> simp) ι
  have hself0 : M.Step ι {0, 2} ι := by
    refine ⟨by simp [M, majoritySystem, C], keepChange, ?_, (applyUpdate_keepChange _ _).symm⟩
    simp only [M, majoritySystem, majorityRules, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨1, by decide, ?_⟩
    have hcard : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    simp only [hcard, show 1 ≤ 2 by decide, ↓reduceDIte, show ¬ 1 > 2 - 1 by decide,
      ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq, and_true]
    ext s
    cases s <;> (simp only [distOf_count, mkTwoDist, ι, twoSignalOfState]; decide)
  have hself1 : M.Step ι {1, 3} ι := by
    refine ⟨by simp [M, majoritySystem, C], keepChange, ?_, (applyUpdate_keepChange _ _).symm⟩
    simp only [M, majoritySystem, majorityRules, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨1, by decide, ?_⟩
    have hcard : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
    simp only [hcard, show 1 ≤ 2 by decide, ↓reduceDIte, show ¬ 1 > 2 - 1 by decide,
      ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq, and_true]
    ext s
    cases s <;> (simp only [distOf_count, mkTwoDist, ι, twoSignalOfState]; decide)
  have honly : ∀ I χ', M.Step ι I χ' → (I = {0, 2} ∨ I = {1, 3}) ∧ χ' = ι := by
    intro I χ' ⟨hI, σ, hmem, hχ'⟩
    simp only [M, majoritySystem, C, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · refine ⟨Or.inl rfl, ?_⟩
      simp only [M, majoritySystem, majorityRules, Finset.mem_biUnion, Finset.mem_range] at hmem
      rcases hmem with ⟨m, _, hmem⟩
      have hcard : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
      simp only [hcard] at hmem
      have h1 : (distOf {0, 2} twoSignalOfState ι).count .good = 1 := by
        simp only [distOf_count, ι, twoSignalOfState]; decide
      split_ifs at hmem with hle hgt hlt
      · exfalso
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        have hcg := congrArg (fun d ↦ d.count .good) hmem.1
        simp only [mkTwoDist] at hcg
        omega
      · exfalso
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        have hcg := congrArg (fun d ↦ d.count .good) hmem.1
        simp only [mkTwoDist] at hcg
        omega
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rw [hχ', hmem.2]
        exact applyUpdate_keepChange _ _
      · simp at hmem
    · refine ⟨Or.inr rfl, ?_⟩
      simp only [M, majoritySystem, majorityRules, Finset.mem_biUnion, Finset.mem_range] at hmem
      rcases hmem with ⟨m, _, hmem⟩
      have hcard : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
      simp only [hcard] at hmem
      have h1 : (distOf {1, 3} twoSignalOfState ι).count .good = 1 := by
        simp only [distOf_count, ι, twoSignalOfState]; decide
      split_ifs at hmem with hle hgt hlt
      · exfalso
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        have hcg := congrArg (fun d ↦ d.count .good) hmem.1
        simp only [mkTwoDist] at hcg
        omega
      · exfalso
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        have hcg := congrArg (fun d ↦ d.count .good) hmem.1
        simp only [mkTwoDist] at hcg
        omega
      · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
        rw [hχ', hmem.2]
        exact applyUpdate_keepChange _ _
      · simp at hmem
  let lbl : ℕ → Finset (Fin 4) := fun t ↦ if t % 2 = 0 then {0, 2} else {1, 3}
  let ρ : M.MaximalHistory := .infinite (fun _ ↦ ι) lbl rfl (fun t ↦ by
    simp only [lbl]
    split_ifs <;> assumption)
  have hsp : M.IsSpanning ρ := by
    intro χ χ' I hst hinf t₀
    obtain ⟨_, _, rfl⟩ := hinf 0
    obtain ⟨hI, rfl⟩ := honly I χ' hst
    rcases hI with rfl | rfl
    · refine ⟨2 * t₀, by omega, rfl, ?_, rfl⟩
      simp [lbl]
    · refine ⟨2 * t₀ + 1, by omega, rfl, ?_, rfl⟩
      simp [lbl]
  obtain ⟨γ, k, _, hstab⟩ := hsup ρ hsp
  have h0 : M.signal (ι 0) = γ := hstab k le_rfl ι rfl 0 (Finset.mem_univ _)
  have h2 : M.signal (ι 2) = γ := hstab k le_rfl ι rfl 2 (Finset.mem_univ _)
  have hne : M.signal (ι 0) ≠ M.signal (ι 2) := by
    simp [M, majoritySystem, ι, twoSignalOfState]
  exact hne (h0.trans h2.symm)

/-- Section 2.3 (`main.tex:508–513`): predatory dominance example on `N = Fin 5` (`|N| > 2`) where
3 of 5 agents initially signal `good`, yet restricting enabled interactions to `bad`-majority
neighbourhoods causes `bad` to emerge as collective memory on every spanning history. -/
theorem majoritySystem_predatory_bad_dominates :
    let C : Finset (Finset (Fin 5)) := {{0, 3, 4}, {1, 3, 4}, {2, 3, 4}}
    let ι : Config (Fin 5) TwoState := fun i ↦ if i.val < 3 then .G else .B
    let M := majoritySystem C (by simp [C])
      (by
        intro I hI
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hI
        rcases hI with rfl | rfl | rfl <;> simp)
      ι (allow := fun m n ↦ m < n)
    2 < Fintype.card (Fin 5) ∧
      (Finset.univ.filter fun i : Fin 5 ↦ M.signal (ι i) = .good).card = 3 ∧
      M.SupportsCollectiveMemory ∧
      ∀ ρ : M.MaximalHistory, M.IsSpanning ρ → M.InCollectiveMemory .bad ρ := by
  dsimp only
  let C : Finset (Finset (Fin 5)) := {{0, 3, 4}, {1, 3, 4}, {2, 3, 4}}
  let ι : Config (Fin 5) TwoState := fun i ↦ if i.val < 3 then .G else .B
  let M := majoritySystem C (by simp [C])
    (by
      intro I hI
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl <;> simp)
    ι (allow := fun m n ↦ m < n)
  have hstep_toB : ∀ (χ χ' : Config (Fin 5) TwoState) (I : Finset (Fin 5)),
      M.Step χ I χ' → χ' = fun j ↦ if j ∈ I then .B else χ j := by
    intro χ χ' I ⟨_, σ, hmem, hχ'⟩
    simp only [M, majoritySystem, majorityRules, Finset.mem_biUnion, Finset.mem_range] at hmem
    rcases hmem with ⟨m, _, hmem⟩
    by_cases hle : m ≤ I.card
    · simp only [hle, ↓reduceDIte] at hmem
      by_cases hlt : m < I.card - m
      · simp only [hlt, ↓reduceIte, show ¬ m > I.card - m by omega,
          Finset.mem_singleton, Prod.mk.injEq] at hmem
        rw [hχ', hmem.2]
        funext j
        exact applyUpdate_toBadChange I χ j
      · simp [hlt] at hmem
    · simp [hle] at hmem
  have hmono : ∀ (χ χ' : Config (Fin 5) TwoState) (I : Finset (Fin 5)),
      M.Step χ I χ' → ∀ j : Fin 5, χ j = .B → χ' j = .B := by
    intro χ χ' I hst j hj
    rw [hstep_toB χ χ' I hst]
    dsimp only
    split_ifs
    · rfl
    · exact hj
  have h34_B : ∀ (ρ : M.MaximalHistory) (t : ℕ) (χ : Config (Fin 5) TwoState),
      ρ.stateAt t = some χ → χ 3 = .B ∧ χ 4 = .B := by
    intro ρ t
    induction t with
    | zero =>
      intro χ hχ
      rw [ρ.stateAt_zero, Option.some.injEq] at hχ
      subst hχ
      simp [M, majoritySystem, ι]
    | succ t ih =>
      intro χ hχ
      have hv : ρ.validIdx t := ρ.validIdx_of_le (Nat.le_succ t)
        (MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some hχ)
      rcases Option.isSome_iff_exists.mp hv with ⟨χp, hχp⟩
      obtain ⟨I, _, hst⟩ := ρ.step_of_stateAt hχp hχ
      obtain ⟨h3, h4⟩ := ih χp hχp
      exact ⟨hmono χp χ I hst 3 h3, hmono χp χ I hst 4 h4⟩
  have hstep_enabled : ∀ (χ : Config (Fin 5) TwoState) (a : Fin 5),
      a ∈ ({0, 1, 2} : Finset (Fin 5)) → χ 3 = .B → χ 4 = .B →
      M.Step χ {a, 3, 4} (fun j ↦ if j ∈ ({a, 3, 4} : Finset (Fin 5)) then .B else χ j) := by
    intro χ a ha h3 h4
    have hI : ({a, 3, 4} : Finset (Fin 5)) ∈ M.neighbourhoods := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [M, majoritySystem, C]
    have hcard : ({a, 3, 4} : Finset (Fin 5)).card = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    refine ⟨hI, toBadChange, ?_, ?_⟩
    · simp only [M, majoritySystem, majorityRules, Finset.mem_biUnion, Finset.mem_range]
      let m := (distOf {a, 3, 4} twoSignalOfState χ).count .good
      have hm_le1 : m ≤ 1 := by
        have hsub : (({a, 3, 4} : Finset (Fin 5)).filter fun j ↦
            twoSignalOfState (χ j) = .good) ⊆ {a} := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
          rcases hj.1 with rfl | rfl | rfl
          · rfl
          · simp [h3, twoSignalOfState] at hj
          · simp [h4, twoSignalOfState] at hj
        have hcard1 : ({a} : Finset (Fin 5)).card = 1 := Finset.card_singleton a
        simpa [m, distOf_count, hcard1] using Finset.card_le_card hsub
      refine ⟨m, by omega, ?_⟩
      simp only [hcard, show m ≤ 3 by omega, ↓reduceDIte, show m < 3 - m by omega, ↓reduceIte,
        show ¬ m > 3 - m by omega, Finset.mem_singleton, Prod.mk.injEq, and_true]
      ext s
      have hsum : (distOf {a, 3, 4} twoSignalOfState χ).count .good +
          (distOf {a, 3, 4} twoSignalOfState χ).count .bad = 3 := by
        exact (signalDist_two_eq (distOf {a, 3, 4} twoSignalOfState χ)).trans hcard
      cases s
      · simp only [mkTwoDist, m]
      · simp only [mkTwoDist, m]
        omega
    · funext j
      exact (applyUpdate_toBadChange _ _ _).symm
  have hall_bad : ∀ ρ : M.MaximalHistory, M.IsSpanning ρ → M.InCollectiveMemory .bad ρ := by
    intro ρ hsp
    cases ρ with
    | finite len cfg lbl hinit hstep hdead =>
      exfalso
      have hstate : (MemorySystem.MaximalHistory.finite len cfg lbl hinit hstep hdead).stateAt len =
          some (cfg ⟨len, Nat.lt_succ_self len⟩) :=
        MemorySystem.MaximalHistory.stateAt_finite_of_le len cfg lbl hinit hstep hdead le_rfl
      obtain ⟨h3, h4⟩ := h34_B _ len _ hstate
      have hs := hstep_enabled (cfg ⟨len, Nat.lt_succ_self len⟩) 0 (by simp) h3 h4
      exact hdead {0, 3, 4} _ hs
    | infinite cfg lbl hinit hstep =>
      have hstay : ∀ (t₁ t₂ : ℕ), t₁ ≤ t₂ → ∀ j : Fin 5, cfg t₁ j = .B → cfg t₂ j = .B := by
        intro t₁ t₂ hle j hj
        induction hle with
        | refl => exact hj
        | step _ ih => exact hmono _ _ _ (hstep _) j ih
      have hhit : ∀ a : Fin 5, ∃ t : ℕ, cfg t a = .B := by
        intro a
        by_cases ha : a ∈ ({0, 1, 2} : Finset (Fin 5))
        · have hinf_cfg : ∃ χ : Config (Fin 5) TwoState, ∀ n : ℕ, ∃ t ≥ n, cfg t = χ := by
            by_contra hnone
            push Not at hnone
            choose f hf using hnone
            let N0 := Finset.univ.sup f
            have hle : f (cfg N0) ≤ N0 := Finset.le_sup (f := f) (Finset.mem_univ (cfg N0))
            exact hf (cfg N0) N0 hle rfl
          obtain ⟨χ, hχinf⟩ := hinf_cfg
          obtain ⟨t0, _, ht0⟩ := hχinf 0
          have hst0 : (MemorySystem.MaximalHistory.infinite cfg lbl hinit hstep).stateAt t0 =
              some χ := by rw [MemorySystem.MaximalHistory.stateAt_infinite, ht0]
          obtain ⟨h3, h4⟩ := h34_B _ t0 χ hst0
          have hs := hstep_enabled χ a ha h3 h4
          obtain ⟨t, _, _, _, hnext⟩ := hsp χ _ {a, 3, 4} hs hχinf 0
          refine ⟨t + 1, ?_⟩
          rw [hnext]
          simp
        · have h34 : a = 3 ∨ a = 4 := by
            fin_cases a <;> simp at ha ⊢
          refine ⟨0, ?_⟩
          rw [hinit]
          rcases h34 with rfl | rfl <;> simp [M, majoritySystem, ι]
      choose T hT using hhit
      refine ⟨Finset.univ.sup T,
        MemorySystem.MaximalHistory.validIdx_infinite cfg lbl hinit hstep _,
        fun l hl χ hχ j _ ↦ ?_⟩
      rw [MemorySystem.MaximalHistory.stateAt_infinite, Option.some.injEq] at hχ
      subst hχ
      have hTj : T j ≤ l := le_trans (Finset.le_sup (f := T) (Finset.mem_univ j)) hl
      have hB : cfg l j = .B := hstay (T j) l hTj j (hT j)
      simp [M, majoritySystem, hB, twoSignalOfState]
  refine ⟨by decide, ?_, fun ρ hsp ↦ ⟨.bad, hall_bad ρ hsp⟩, hall_bad⟩
  simp only [majoritySystem, twoSignalOfState]
  decide

end Papers.arxiv_2106_11505
