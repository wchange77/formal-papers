module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Automata.SmallProgress
public import Papers.arxiv_2207_09707.NashPunishment
import Mathlib.Tactic.Push

/-!
# Deterministic Parity Automata and Punishment-to-Parity-Game Bridge

Defines finite deterministic min-parity automata (`FinDPA`), builds the product parity game
`productParityGame` of a finite serial arena and a deterministic parity automaton, and proves that
coalition `-i` can punish player `i` from a finite history iff Even wins from the corresponding
product vertex (`coalitionCanPunish_iff_evenWins`).

## Main definitions

* `Papers.arxiv_2207_09707.FinDPA`: finite deterministic min-parity automaton on `Fin m`.
* `Papers.arxiv_2207_09707.productParityGame`: product parity game of an arena and a `FinDPA`.
* `Papers.arxiv_2207_09707.prodVertex`: pairing map `Fin sCard → Fin qCard → Fin (sCard * qCard)`.

## Main results

* `Papers.arxiv_2207_09707.coalitionCanPunish_iff_evenWins`: exact equivalence between
  `Arena.CoalitionCanPunish` and `FinParityGame.EvenWins` in `productParityGame`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* D. Fisman, O. Kupferman, Y. Lustig, *Rational Synthesis*, TACAS 2010.
-/

public section

namespace Papers.arxiv_2207_09707

/-! ### Finite Deterministic Min-Parity Automata -/

/-- A deterministic min-parity automaton over input alphabet `α` with state space `Fin m`,
emitting a priority `< bound` on each transition. -/
structure FinDPA (α : Type*) (m : ℕ) where
  /-- Initial state. -/
  init : Fin m
  /-- Deterministic transition `(nextState, emittedPriority)`. -/
  step : Fin m → α → Fin m × ℕ
  /-- Strict upper bound on emitted priorities. -/
  bound : ℕ
  /-- Every emitted priority is strictly below `bound`. -/
  prio_lt : ∀ q a, (step q a).2 < bound

/-- Deterministic state trace of `D : FinDPA α m` on a finite list of symbols. -/
def FinDPA.runList {α : Type*} {m : ℕ} (D : FinDPA α m) (q : Fin m) : List α → Fin m
  | [] => q
  | a :: l => D.runList (D.step q a).1 l

/-- Deterministic state trace of `D` on an infinite word `w : ℕ → α`. -/
def FinDPA.runWord {α : Type*} {m : ℕ} (D : FinDPA α m) (w : ℕ → α) : ℕ → Fin m
  | 0 => D.init
  | t + 1 => (D.step (D.runWord w t) (w t)).1

/-- Priority sequence emitted by `D` on `w : ℕ → α`. -/
def FinDPA.prioWord {α : Type*} {m : ℕ} (D : FinDPA α m) (w : ℕ → α) (t : ℕ) : ℕ :=
  (D.step (D.runWord w t) (w t)).2

/-- `D` accepts `w` iff its emitted priority sequence satisfies the min-even parity condition. -/
def FinDPA.Accepts {α : Type*} {m : ℕ} (D : FinDPA α m) (w : ℕ → α) : Prop :=
  ParityAccepts (D.prioWord w)

theorem FinDPA.accepts_iff {α : Type*} {m : ℕ} (D : FinDPA α m) (w : ℕ → α) :
    D.Accepts w ↔ ParityAccepts (D.prioWord w) := by
  rfl

theorem FinDPA.runWord_zero {α : Type*} {m : ℕ} (D : FinDPA α m) (w : ℕ → α) :
    D.runWord w 0 = D.init := by
  rfl

theorem FinDPA.runWord_succ {α : Type*} {m : ℕ} (D : FinDPA α m) (w : ℕ → α) (t : ℕ) :
    D.runWord w (t + 1) = (D.step (D.runWord w t) (w t)).1 := by
  rfl

theorem FinDPA.prioWord_eq {α : Type*} {m : ℕ} (D : FinDPA α m) (w : ℕ → α) (t : ℕ) :
    D.prioWord w t = (D.step (D.runWord w t) (w t)).2 := by
  rfl

theorem FinDPA.runList_nil {α : Type*} {m : ℕ} (D : FinDPA α m) (q : Fin m) :
    D.runList q [] = q := by
  rfl

theorem FinDPA.runList_cons {α : Type*} {m : ℕ} (D : FinDPA α m) (q : Fin m)
    (a : α) (l : List α) :
    D.runList q (a :: l) = D.runList (D.step q a).1 l := by
  rfl

theorem FinDPA.runList_append {α : Type*} {m : ℕ} (D : FinDPA α m) (q : Fin m)
    (l₁ l₂ : List α) : D.runList q (l₁ ++ l₂) = D.runList (D.runList q l₁) l₂ := by
  induction l₁ generalizing q with
  | nil => rfl
  | cons a l₁ ih => exact ih (D.step q a).1

theorem FinDPA.runWord_eq_runList {α : Type*} {m : ℕ} (D : FinDPA α m) (w : ℕ → α) (t : ℕ) :
    D.runWord w t = D.runList D.init ((List.range t).map w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, FinDPA.runList_append, ← ih]
    rfl

/-! ### Product Parity Game and Punishment Bridge -/

/-- Encode `(s, q) : Fin sCard × Fin qCard` into `Fin (sCard * qCard)`. -/
def prodVertex {sCard qCard : ℕ} (s : Fin sCard) (q : Fin qCard) : Fin (sCard * qCard) :=
  ⟨s.val * qCard + q.val, by
    have h1 : s.val * qCard + q.val < (s.val + 1) * qCard := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right qCard s.isLt)⟩

theorem prodVertex_val {sCard qCard : ℕ} (s : Fin sCard) (q : Fin qCard) :
    (prodVertex s q).val = s.val * qCard + q.val := by
  rfl

/-- Product parity game of a finite serial arena `G` on `Fin sCard` (with state labeling `lbl`)
and a deterministic parity automaton `D` on `Fin qCard` for coalition `-i` punishing player `i`.
Vertex `v : Fin (sCard * qCard)` encodes `(s = v / qCard, q = v % qCard)`. -/
def productParityGame {P AP α : Type*} [DecidableEq P] {sCard qCard : ℕ}
    (G : Arena (Fin sCard) P AP) [∀ s s', Decidable (G.edges s s')]
    (hser : G.IsSerial) (i : P) (lbl : Fin sCard → α) (D : FinDPA α qCard) :
    FinParityGame (sCard * qCard) where
  ownerEven v :=
    have hv : v.val < qCard * sCard := lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard)
    decide (G.owner ⟨v.val / qCard, Nat.div_lt_of_lt_mul hv⟩ ≠ i)
  edge v u :=
    have hq : 0 < qCard := Nat.pos_of_ne_zero fun h => by
      subst h; exact Fin.elim0 (v.cast (by simp))
    have hv : v.val < qCard * sCard := lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard)
    have hu : u.val < qCard * sCard := lt_of_lt_of_eq u.isLt (Nat.mul_comm sCard qCard)
    let s : Fin sCard := ⟨v.val / qCard, Nat.div_lt_of_lt_mul hv⟩
    let q : Fin qCard := ⟨v.val % qCard, Nat.mod_lt v.val hq⟩
    let s' : Fin sCard := ⟨u.val / qCard, Nat.div_lt_of_lt_mul hu⟩
    let q' : Fin qCard := ⟨u.val % qCard, Nat.mod_lt u.val hq⟩
    decide (G.edges s s' ∧ q' = (D.step q (lbl s)).1)
  prio v :=
    have hq : 0 < qCard := Nat.pos_of_ne_zero fun h => by
      subst h; exact Fin.elim0 (v.cast (by simp))
    have hv : v.val < qCard * sCard := lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard)
    let s : Fin sCard := ⟨v.val / qCard, Nat.div_lt_of_lt_mul hv⟩
    let q : Fin qCard := ⟨v.val % qCard, Nat.mod_lt v.val hq⟩
    (D.step q (lbl s)).2
  bound := D.bound
  prio_lt v := D.prio_lt _ _
  serial v := by
    have hq : 0 < qCard := Nat.pos_of_ne_zero fun h => by
      subst h; exact Fin.elim0 (v.cast (by simp))
    have hv : v.val < qCard * sCard := lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard)
    let s : Fin sCard := ⟨v.val / qCard, Nat.div_lt_of_lt_mul hv⟩
    let q : Fin qCard := ⟨v.val % qCard, Nat.mod_lt v.val hq⟩
    obtain ⟨s', hs'⟩ := hser.exists_edge s
    let q' := (D.step q (lbl s)).1
    refine ⟨prodVertex s' q', ?_⟩
    dsimp only [prodVertex]
    rw [decide_eq_true_eq]
    have hdiv : (s'.val * qCard + q'.val) / qCard = s'.val := by
      rw [Nat.mul_comm s'.val qCard, Nat.mul_add_div hq, Nat.div_eq_of_lt q'.isLt, Nat.add_zero]
    have hmod : (s'.val * qCard + q'.val) % qCard = q'.val := by
      rw [Nat.mul_comm s'.val qCard, Nat.mul_add_mod, Nat.mod_eq_of_lt q'.isLt]
    exact ⟨by simpa [Fin.ext_iff, hdiv] using hs', Fin.ext hmod⟩

theorem productParityGame_bound {P AP α : Type*} [DecidableEq P] {sCard qCard : ℕ}
    (G : Arena (Fin sCard) P AP) [∀ s s', Decidable (G.edges s s')]
    (hser : G.IsSerial) (i : P) (lbl : Fin sCard → α) (D : FinDPA α qCard) :
    (productParityGame G hser i lbl D).bound = D.bound := by
  rfl

theorem productParityGame_ownerEven {P AP α : Type*} [DecidableEq P] {sCard qCard : ℕ}
    (G : Arena (Fin sCard) P AP) [∀ s s', Decidable (G.edges s s')]
    (hser : G.IsSerial) (i : P) (lbl : Fin sCard → α) (D : FinDPA α qCard)
    (v : Fin (sCard * qCard)) :
    (productParityGame G hser i lbl D).ownerEven v =
      decide (G.owner ⟨v.val / qCard, Nat.div_lt_of_lt_mul
        (lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard))⟩ ≠ i) := by
  rfl

theorem productParityGame_prio {P AP α : Type*} [DecidableEq P] {sCard qCard : ℕ}
    (G : Arena (Fin sCard) P AP) [∀ s s', Decidable (G.edges s s')]
    (hser : G.IsSerial) (i : P) (lbl : Fin sCard → α) (D : FinDPA α qCard)
    (hq : 0 < qCard) (v : Fin (sCard * qCard)) :
    (productParityGame G hser i lbl D).prio v =
      (D.step ⟨v.val % qCard, Nat.mod_lt v.val hq⟩
        (lbl ⟨v.val / qCard, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard))⟩)).2 := by
  rfl

theorem productParityGame_edge {P AP α : Type*} [DecidableEq P] {sCard qCard : ℕ}
    (G : Arena (Fin sCard) P AP) [∀ s s', Decidable (G.edges s s')]
    (hser : G.IsSerial) (i : P) (lbl : Fin sCard → α) (D : FinDPA α qCard)
    (hq : 0 < qCard) (v u : Fin (sCard * qCard)) :
    (productParityGame G hser i lbl D).edge v u =
      decide (G.edges ⟨v.val / qCard, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard))⟩
        ⟨u.val / qCard, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq u.isLt (Nat.mul_comm sCard qCard))⟩ ∧
        (⟨u.val % qCard, Nat.mod_lt u.val hq⟩ : Fin qCard) =
          (D.step ⟨v.val % qCard, Nat.mod_lt v.val hq⟩
            (lbl ⟨v.val / qCard, Nat.div_lt_of_lt_mul
              (lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard))⟩)).1) := by
  rfl

/-- **Punishment-to-Parity-Game Bridge**: if `D` recognizes the complement of `obj_i` (on `lbl`),
then coalition `-i` can punish player `i` from a valid history `h ∈ G.Hist` if and only if Even
wins `productParityGame G hser i lbl D` from
`(G.histLast hh, D.runList D.init (h.dropLast.map lbl))`. -/
theorem coalitionCanPunish_iff_evenWins {P AP α : Type*} [DecidableEq P] {sCard qCard : ℕ}
    (G : Arena (Fin sCard) P AP) [∀ s s', Decidable (G.edges s s')]
    (hser : G.IsSerial) (i : P) (obj_i : Arena.Objective (Fin sCard))
    (lbl : Fin sCard → α) (D : FinDPA α qCard)
    (hD : ∀ π, π ∉ obj_i ↔ D.Accepts (fun t => lbl (π t)))
    {h : List (Fin sCard)} (hh : h ∈ G.Hist) :
    G.CoalitionCanPunish i obj_i h ↔
      (productParityGame G hser i lbl D).EvenWins
        (prodVertex (G.histLast hh) (D.runList D.init (h.dropLast.map lbl))) := by
  classical
  have hne : h ≠ [] := G.hist_ne_nil hh
  have hlast_eq : G.histLast hh = h.getLast hne := G.histLast_eq_getLast hh
  have hq : 0 < qCard := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 D.init
  set PG := productParityGame G hser i lbl D
  let fstV : Fin (sCard * qCard) → Fin sCard := fun v =>
    ⟨v.val / qCard, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm sCard qCard))⟩
  let sndV : Fin (sCard * qCard) → Fin qCard := fun v =>
    ⟨v.val % qCard, Nat.mod_lt v.val hq⟩
  have hfst_prod : ∀ s q, fstV (prodVertex s q) = s := fun s q => Fin.ext (by
    dsimp only [fstV, prodVertex]
    rw [Nat.mul_comm s.val qCard, Nat.mul_add_div hq, Nat.div_eq_of_lt q.isLt, Nat.add_zero])
  have hsnd_prod : ∀ s q, sndV (prodVertex s q) = q := fun s q => Fin.ext (by
    dsimp only [sndV, prodVertex]
    rw [Nat.mul_comm s.val qCard, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt])
  have hPG_own : ∀ v, PG.ownerEven v = decide (G.owner (fstV v) ≠ i) := fun _ => rfl
  have hPG_edge : ∀ v u, PG.edge v u = true ↔
      G.edges (fstV v) (fstV u) ∧ sndV u = (D.step (sndV v) (lbl (fstV v))).1 := fun _ _ => by
    simp [PG, productParityGame, fstV, sndV]
  have hPG_prio : ∀ v, PG.prio v = (D.step (sndV v) (lbl (fstV v))).2 := fun _ => rfl
  have hdrop_len : h.dropLast.length = h.length - 1 := List.length_dropLast
  constructor
  · -- `(⇒)` Lift coalition `-i`'s punishment strategy to an Even strategy in `PG`
    rw [G.coalitionCanPunish_iff, PG.evenWins_iff]
    rintro ⟨τ, hτ⟩
    have hmove : ∀ {j₁ j₂ : P} (_ : j₁ = j₂) (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
        {l₁ l₂ : List (Fin sCard)} (_ : l₁ = l₂) (p₁ : l₁ ∈ G.HistOf j₁) (p₂ : l₂ ∈ G.HistOf j₂),
        (τ j₁ h₁).move l₁ p₁ = (τ j₂ h₂).move l₂ p₂ := by
      rintro _ _ rfl _ _ _ _ rfl _ _; rfl
    let toGHist : List (Fin (sCard * qCard)) → List (Fin sCard) :=
      fun H => h.dropLast ++ H.map fstV
    let σ : List (Fin (sCard * qCard)) → Fin (sCard * qCard) := fun H =>
      if hneH : H ≠ [] then
        let v := H.getLast hneH
        let s := fstV v
        let q := sndV v
        if hown : G.owner s ≠ i then
          if hmem : toGHist H ∈ G.HistOf (G.owner s) then
            let s' := (τ (G.owner s) hown).move (toGHist H) hmem
            prodVertex s' (D.step q (lbl s)).1
          else prodVertex (Classical.choose (hser.exists_edge s)) (D.step q (lbl s)).1
        else v
      else prodVertex (G.histLast hh) D.init
    refine ⟨σ, fun H hneH hownH => ?_, fun V hV0 hVplay hVconf => ?_⟩
    · have hown : G.owner (fstV (H.getLast hneH)) ≠ i := by
        rw [hPG_own, decide_eq_true_eq] at hownH; exact hownH
      dsimp only [σ]
      split_ifs with hmem
      · rw [hPG_edge, hfst_prod, hsnd_prod]
        refine ⟨?_, rfl⟩
        have hvld := (τ (G.owner (fstV (H.getLast hneH))) hown).valid (toGHist H) hmem
        have hgl : G.histLast (G.mem_Hist_of_mem_HistOf hmem) = fstV (H.getLast hneH) := by
          rw [G.histLast_eq_getLast]
          have hne_map : H.map fstV ≠ [] := by simp [hneH]
          simp [toGHist, List.getLast_append_of_ne_nil _ hne_map, List.getLast_map]
        rwa [hgl] at hvld
      · rw [hPG_edge, hfst_prod, hsnd_prod]
        exact ⟨Classical.choose_spec (hser.exists_edge _), rfl⟩
    · let L := h.length - 1
      have hL1 : L + 1 = h.length := by have := List.length_pos_of_ne_nil hne; omega
      let π : ℕ → Fin sCard := fun k =>
        if hk : k < L then h[k]'(by omega) else fstV (V (k - L))
      have hπ_pref : ∀ k (hk : k < h.length), π k = h[k]'hk := by
        intro k hk
        by_cases hlt : k < L
        · simp only [π, hlt, ↓reduceDIte]
        · have hkeq : k = L := by omega
          subst hkeq
          simp only [π, show ¬ (L < L) by omega, ↓reduceDIte, Nat.sub_self, hV0, hfst_prod,
            hlast_eq]
          rw [List.getLast_eq_getElem]
      have hπ_plays : π ∈ G.Plays := by
        obtain ⟨πh, hπh_plays, kh, hpre_h⟩ := G.mem_Hist_iff.mp hh
        have hkh_eq : kh = L := by
          have := congrArg List.length hpre_h
          simp [Arena.length_prefixOf] at this
          omega
        rw [G.mem_Plays_iff]
        refine ⟨?_, fun k => ?_⟩
        · rw [hπ_pref 0 (by omega)]
          have h0 : h[0]'(by omega) = πh 0 := by
            have := congrArg (fun l => l[0]?) hpre_h
            simp only [List.getElem?_eq_getElem (show 0 < h.length by omega),
              List.getElem?_eq_getElem (show 0 < (Arena.prefixOf πh kh).length by simp),
              Arena.getElem_prefixOf] at this
            exact Option.some.inj this
          rw [h0]
          exact G.mem_Plays_init hπh_plays
        · by_cases hlt : k < L
          · rw [hπ_pref k (by omega), hπ_pref (k + 1) (by omega)]
            have h1 : h[k]'(by omega) = πh k := by
              have := congrArg (fun l => l[k]?) hpre_h
              simp only [List.getElem?_eq_getElem (show k < h.length by omega),
                List.getElem?_eq_getElem (show k < (Arena.prefixOf πh kh).length by simp; omega),
                Arena.getElem_prefixOf] at this
              exact Option.some.inj this
            have h2 : h[k + 1]'(by omega) = πh (k + 1) := by
              have := congrArg (fun l => l[k + 1]?) hpre_h
              simp only [List.getElem?_eq_getElem (show k + 1 < h.length by omega),
                List.getElem?_eq_getElem
                  (show k + 1 < (Arena.prefixOf πh kh).length by simp; omega),
                Arena.getElem_prefixOf] at this
              exact Option.some.inj this
            rw [h1, h2]
            exact G.mem_Plays_edge hπh_plays k
          · have hsub1 : k + 1 - L = (k - L) + 1 := by omega
            simp only [π, hlt, show ¬ (k + 1 < L) by omega, ↓reduceDIte, hsub1]
            exact ((hPG_edge (V (k - L)) (V (k - L + 1))).mp
              ((PG.isPlay_iff V).mp hVplay (k - L))).1
      have hpre_eq : ∀ m, L ≤ m →
          Arena.prefixOf π m = toGHist ((List.range (m - L + 1)).map V) := by
        intro m hm
        apply List.ext_getElem
        · simp [Arena.length_prefixOf, toGHist, hdrop_len]; omega
        · intro k hk1 hk2
          rw [Arena.getElem_prefixOf]
          by_cases hlt : k < L
          · rw [List.getElem_append_left (by omega)]
            simp only [π, hlt, ↓reduceDIte, List.getElem_dropLast]
          · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_map,
              List.getElem_range]
            simp only [π, hlt, ↓reduceDIte, hdrop_len]
            rfl
      have hπ_compat : ∀ (j : P) (hji : j ≠ i) (m : ℕ) (hm : Arena.prefixOf π m ∈ G.HistOf j),
          h.length ≤ m + 1 → (τ j hji).move (Arena.prefixOf π m) hm = π (m + 1) := by
        intro j hji m hm hmlen
        have hmL : L ≤ m := by omega
        set t := m - L
        have hlast_m : G.owner (fstV (V t)) = j := by
          have hown_j := G.owner_histLast_of_mem_HistOf hm
          have hgl : G.histLast (G.mem_Hist_of_mem_HistOf hm) = π m := by
            rw [G.histLast_eq_getLast]; simp [Arena.getLast_prefixOf]
          rw [hgl] at hown_j
          simpa [π, show ¬ (m < L) by omega, t] using hown_j
        have hownPG : PG.ownerEven (V t) = true := by
          rw [hPG_own, decide_eq_true_eq, hlast_m]; exact hji
        have hconf_t := (PG.conformsEven_iff σ V).mp hVconf t hownPG
        set H := (List.range (t + 1)).map V
        have hneH : H ≠ [] := by simp [H]
        have hlastH : H.getLast hneH = V t := by simp [H, List.range_succ]
        have htoG : toGHist H = Arena.prefixOf π m := (hpre_eq m hmL).symm
        have hmem_H : toGHist H ∈ G.HistOf (G.owner (fstV (H.getLast hneH))) := by
          rw [htoG, hlastH, hlast_m]; exact hm
        have hown_H : G.owner (fstV (H.getLast hneH)) ≠ i := by rw [hlastH, hlast_m]; exact hji
        have hstep_V : V (t + 1) = prodVertex
            ((τ (G.owner (fstV (H.getLast hneH))) hown_H).move (toGHist H) hmem_H)
            (D.step (sndV (V t)) (lbl (fstV (V t)))).1 := by
          rw [hconf_t]
          dsimp only [σ]
          split_ifs
          congr 1
          exact congrArg (fun x => (D.step (sndV x) (lbl (fstV x))).1) hlastH
        have hπ_m1 : π (m + 1) = fstV (V (t + 1)) := by
          simp only [π, show ¬ (m + 1 < L) by omega, ↓reduceDIte, show m + 1 - L = t + 1 by omega]
        rw [hπ_m1, hstep_V, hfst_prod]
        exact hmove (by rw [hlastH, hlast_m]) hji hown_H htoG.symm hm hmem_H
      have hfail : π ∉ obj_i := hτ π hπ_plays hπ_pref hπ_compat
      have hDacc : D.Accepts (fun k => lbl (π k)) := (hD π).mp hfail
      have hq_match : ∀ t, sndV (V t) = D.runWord (fun k => lbl (π k)) (L + t) := by
        intro t
        induction t with
        | zero =>
          rw [Nat.add_zero, hV0, hsnd_prod, FinDPA.runWord_eq_runList]
          congr 1
          apply List.ext_getElem
          · simp [L]
          · intro k hk1 hk2
            rw [List.getElem_map, List.getElem_map, List.getElem_dropLast, List.getElem_range]
            simp only [π, show k < L by rw [List.length_map, hdrop_len] at hk1; exact hk1,
              ↓reduceDIte]
        | succ t iht =>
          have hedge_t := (hPG_edge (V t) (V (t + 1))).mp ((PG.isPlay_iff V).mp hVplay t)
          rw [hedge_t.2, iht]
          have hπ_eq : fstV (V t) = π (L + t) := by
            simp [π, show ¬ (L + t < L) by omega]
          rw [hπ_eq]
          rfl
      have hprio_match : ∀ t, PG.prio (V t) = D.prioWord (fun k => lbl (π k)) (t + L) := by
        intro t
        rw [hPG_prio, hq_match t]
        have hπ_eq : fstV (V t) = π (t + L) := by
          simp [π, show ¬ (t + L < L) by omega]
        rw [Nat.add_comm L t, hπ_eq]
        rfl
      rw [PG.evenWinsPlay_iff]
      simp_rw [hprio_match]
      rw [D.accepts_iff] at hDacc
      exact (parityAccepts_shift_iff (D.prioWord fun k => lbl (π k)) L).mpr hDacc
  · -- `(⇐)` Extract a positional winning strategy in `PG` and project to coalition `-i`
    intro hEven
    rw [G.coalitionCanPunish_iff]
    obtain ⟨W₀, W₁, σ_pos, τ_pos, hWu, _, hσ0, hτ0, hσ1, hτ1, hwin0, hwin1⟩ :=
      zielonka_positional_determinacy PG
    let v₀ := prodVertex (G.histLast hh) (D.runList D.init (h.dropLast.map lbl))
    have hv₀W0 : v₀ ∈ W₀ := by
      by_contra hnot
      have hv₀W1 : v₀ ∈ W₁ :=
        (Finset.mem_union.mp (by rw [hWu]; exact Finset.mem_univ v₀)).resolve_left hnot
      have hodd : PG.OddWinsPositional v₀ := by
        rw [PG.oddWinsPositional_iff]
        let τ' : Fin (sCard * qCard) → Fin (sCard * qCard) := fun u =>
          if hu : u ∈ W₁ then τ_pos u else Classical.choose (PG.serial u)
        refine ⟨τ', fun u hown => ?_, fun V h0 hplay hconf => ?_⟩
        · dsimp only [τ']; split_ifs with hu
          · exact (hσ1 u hu hown).2
          · exact Classical.choose_spec (PG.serial u)
        · have hstay : ∀ t, V t ∈ W₁ := by
            intro t; induction t with
            | zero => rw [h0]; exact hv₀W1
            | succ t iht =>
              by_cases hown : PG.ownerEven (V t) = false
              · rw [hconf t hown]; simp only [τ', iht, ↓reduceDIte]; exact (hσ1 _ iht hown).1
              · exact hτ1 _ iht (Bool.eq_true_of_not_eq_false hown) _ ((PG.isPlay_iff V).mp hplay t)
          exact hwin1 v₀ hv₀W1 V h0 hplay fun t hown => by
            have hc := hconf t hown; simp only [τ', hstay t, ↓reduceDIte] at hc; exact hc
      exact PG.not_evenWins_of_oddWinsPositional hodd hEven
    let τ : (j : P) → j ≠ i → G.Strategy j := fun j hji =>
      { move := fun h' hh' =>
          let s := G.histLast (G.mem_Hist_of_mem_HistOf hh')
          let q := D.runList D.init (h'.dropLast.map lbl)
          let v := prodVertex s q
          if hv : v ∈ W₀ then fstV (σ_pos v)
          else Classical.choose (hser.exists_edge s)
        valid := fun h' hh' => by
          dsimp only
          split_ifs with hv
          · have hown_j : G.owner (G.histLast (G.mem_Hist_of_mem_HistOf hh')) = j :=
              G.owner_histLast_of_mem_HistOf hh'
            have hownPG : PG.ownerEven (prodVertex (G.histLast (G.mem_Hist_of_mem_HistOf hh'))
                (D.runList D.init (h'.dropLast.map lbl))) = true := by
              rw [hPG_own, hfst_prod, decide_eq_true_eq, hown_j]; exact hji
            have hedge := (hσ0 _ hv hownPG).2
            have h1 := ((hPG_edge _ _).mp hedge).1
            rwa [hfst_prod] at h1
          · exact Classical.choose_spec (hser.exists_edge _) }
    refine ⟨τ, fun π hπ hpref hcompat => ?_⟩
    let L := h.length - 1
    have hL1 : L + 1 = h.length := by have := List.length_pos_of_ne_nil hne; omega
    let V : ℕ → Fin (sCard * qCard) := fun t =>
      prodVertex (π (t + L)) (D.runWord (fun k => lbl (π k)) (t + L))
    have hV0 : V 0 = v₀ := by
      dsimp only [V, v₀]
      rw [Nat.zero_add, FinDPA.runWord_eq_runList]
      congr 1
      · rw [hpref L (by omega), hlast_eq, List.getLast_eq_getElem]
      · congr 1
        apply List.ext_getElem
        · simp [L]
        · intro k hk1 hk2
          rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_dropLast]
          rw [hpref k (by simp at hk1; omega)]
    have hVplay : PG.IsPlay V := by
      rw [PG.isPlay_iff]
      intro t
      rw [hPG_edge, hfst_prod, hfst_prod, hsnd_prod, hsnd_prod]
      refine ⟨?_, ?_⟩
      · have he := G.mem_Plays_edge hπ (t + L)
        simpa [show t + 1 + L = t + L + 1 by omega] using he
      · have hidx : t + 1 + L = (t + L) + 1 := by omega
        rw [hidx]; rfl
    have hstep_conf : ∀ k, V k ∈ W₀ → PG.ownerEven (V k) = true → V (k + 1) = σ_pos (V k) := by
      intro k hkW0 hown
      have hown_ne : G.owner (π (k + L)) ≠ i := by
        rw [hPG_own, hfst_prod, decide_eq_true_eq] at hown; exact hown
      set j := G.owner (π (k + L))
      have hmemH : Arena.prefixOf π (k + L) ∈ G.HistOf j :=
        G.prefixOf_mem_HistOf hπ rfl
      have hcm := hcompat j hown_ne (k + L) hmemH (by omega)
      have hlast_pre : G.histLast (G.mem_Hist_of_mem_HistOf hmemH) = π (k + L) := by
        rw [G.histLast_eq_getLast]; simp [Arena.getLast_prefixOf]
      have hdrop_pre : (Arena.prefixOf π (k + L)).dropLast.map lbl =
          (List.range (k + L)).map (fun u => lbl (π u)) := by
        apply List.ext_getElem
        · simp [Arena.length_prefixOf]
        · intro u hu1 hu2
          rw [List.getElem_map, List.getElem_dropLast, Arena.getElem_prefixOf,
            List.getElem_map, List.getElem_range]
      have hq_pre : D.runList D.init ((Arena.prefixOf π (k + L)).dropLast.map lbl) =
          D.runWord (fun u => lbl (π u)) (k + L) := by
        rw [hdrop_pre, FinDPA.runWord_eq_runList]
      have hv_eq : prodVertex (G.histLast (G.mem_Hist_of_mem_HistOf hmemH))
          (D.runList D.init ((Arena.prefixOf π (k + L)).dropLast.map lbl)) = V k := by
        dsimp only [V]; rw [hlast_pre, hq_pre]
      simp only [τ, hv_eq, hkW0, ↓reduceDIte] at hcm
      have hσedge := (hσ0 (V k) hkW0 hown).2
      have hσ_snd := ((hPG_edge (V k) (σ_pos (V k))).mp hσedge).2
      apply Fin.ext
      have h1 : fstV (V (k + 1)) = fstV (σ_pos (V k)) := by
        dsimp only [V]; rw [hfst_prod, show k + 1 + L = k + L + 1 by omega, ← hcm]
      have h2 : sndV (V (k + 1)) = sndV (σ_pos (V k)) := by
        rw [hσ_snd]
        dsimp only [V]
        rw [hsnd_prod, hsnd_prod, hfst_prod, show k + 1 + L = (k + L) + 1 by omega]
        rfl
      have hdiv1 := congrArg Fin.val h1
      have hmod1 := congrArg Fin.val h2
      dsimp only [fstV, sndV] at hdiv1 hmod1
      have ha := Nat.div_add_mod (V (k + 1)).val qCard
      have hb := Nat.div_add_mod (σ_pos (V k)).val qCard
      rw [← ha, ← hb, hdiv1, hmod1]
    have hVstay : ∀ t, V t ∈ W₀ := by
      intro t
      induction t with
      | zero => rw [hV0]; exact hv₀W0
      | succ t iht =>
        by_cases hown : PG.ownerEven (V t) = true
        · rw [hstep_conf t iht hown]; exact (hσ0 (V t) iht hown).1
        · exact hτ0 (V t) iht (Bool.eq_false_iff.mpr hown) (V (t + 1))
            ((PG.isPlay_iff V).mp hVplay t)
    have hVwin : PG.EvenWinsPlay V :=
      hwin0 v₀ hv₀W0 V hV0 hVplay fun t hown => hstep_conf t (hVstay t) hown
    have hprio_eq : ∀ t, PG.prio (V t) = D.prioWord (fun k => lbl (π k)) (t + L) := by
      intro t; dsimp only [V]; rw [hPG_prio, hfst_prod, hsnd_prod]; rfl
    rw [hD π, D.accepts_iff]
    rw [PG.evenWinsPlay_iff] at hVwin
    rw [← parityAccepts_shift_iff _ L]
    simpa only [← hprio_eq] using hVwin

end Papers.arxiv_2207_09707
