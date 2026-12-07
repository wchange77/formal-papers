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

public import Papers.arxiv_2207_09707.Defs

/-!
# Coalition-Punishment Characterization of Cooperative Nash Equilibria

Characterizes the existence of a Nash equilibrium whose outcome satisfies a global specification
on any serial multi-player arena in terms of an equilibrium play, a winning coalition `W`, and
coalition `-i` punishment strategies for losing players `i ∉ W`.

## Main definitions

* `Papers.arxiv_2207_09707.Arena.CoalitionCanPunish`: coalition `-i` can prevent player `i` from
  satisfying `obj_i` from a finite history `h`.

## Main results

* `Papers.arxiv_2207_09707.Arena.exists_nash_iff_exists_punishable_play`:
  punishment characterization of cooperative Nash equilibria on serial arenas.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* D. Fisman, O. Kupferman, Y. Lustig, *Rational Synthesis*, TACAS 2010.
-/

public section

namespace Papers.arxiv_2207_09707.Arena

variable {S P AP : Type*} (G : Arena S P AP)

/-- Coalition `-i` can punish player `i` from a finite history `h` if all players `j ≠ i` have a
joint strategy family ensuring that every play extending `h` and compatible with all `j ≠ i` from
step `h.length - 1` onward fails `obj_i`. -/
def CoalitionCanPunish (i : P) (obj_i : Objective S) (h : List S) : Prop :=
  ∃ τ : (j : P) → j ≠ i → G.Strategy j,
    ∀ π ∈ G.Plays,
      (∀ (k : ℕ) (hk : k < h.length), π k = h[k]) →
      (∀ (j : P) (hji : j ≠ i) (m : ℕ) (hm : prefixOf π m ∈ G.HistOf j),
        h.length ≤ m + 1 → (τ j hji).move (prefixOf π m) hm = π (m + 1)) →
      π ∉ obj_i

theorem coalitionCanPunish_iff (i : P) (obj_i : Objective S) (h : List S) :
    G.CoalitionCanPunish i obj_i h ↔
      ∃ τ : (j : P) → j ≠ i → G.Strategy j,
        ∀ π ∈ G.Plays,
          (∀ (k : ℕ) (hk : k < h.length), π k = h[k]) →
          (∀ (j : P) (hji : j ≠ i) (m : ℕ) (hm : prefixOf π m ∈ G.HistOf j),
            h.length ≤ m + 1 → (τ j hji).move (prefixOf π m) hm = π (m + 1)) →
          π ∉ obj_i := by
  rfl

private noncomputable def punishStrat {G : Arena S P AP} {i : P} {obj_i : Objective S}
    {h : List S} (hp : G.CoalitionCanPunish i obj_i h) :
    (j : P) → j ≠ i → G.Strategy j :=
  Classical.choose hp

private theorem punishStrat_spec {G : Arena S P AP} {i : P} {obj_i : Objective S}
    {h : List S} (hp : G.CoalitionCanPunish i obj_i h) :
    ∀ π ∈ G.Plays,
      (∀ (k : ℕ) (hk : k < h.length), π k = h[k]) →
      (∀ (j : P) (hji : j ≠ i) (m : ℕ) (hm : prefixOf π m ∈ G.HistOf j),
        h.length ≤ m + 1 → (punishStrat hp j hji).move (prefixOf π m) hm = π (m + 1)) →
      π ∉ obj_i :=
  Classical.choose_spec hp

/-- **Folk / Punishment Characterization of Cooperative Nash Equilibria**:
In a serial arena `G`, there exists a Nash equilibrium whose outcome satisfies `globalObj` if and
only if there exist a winning coalition `W ⊆ P` and a play `π ∈ Plys(G)` such that `π` satisfies
`globalObj` and `obj_i` for every `i ∈ W`, and at every deviation edge `(π t, u)` of any losing
player `i ∉ W`, coalition `-i` can punish `i` from `π[..t] ++ [u]`. -/
theorem exists_nash_iff_exists_punishable_play [DecidableEq P]
    (hser : G.IsSerial) (obj : P → Objective S) (globalObj : Objective S) :
    (∃ σ : G.Profile, G.IsNashEquilibrium obj σ ∧ G.outcome hser σ ∈ globalObj) ↔
      ∃ W : Set P, ∃ π ∈ G.Plays,
        π ∈ globalObj ∧
        (∀ i ∈ W, π ∈ obj i) ∧
        (∀ i ∉ W, ∀ (t : ℕ) (u : S),
          G.owner (π t) = i → G.edges (π t) u → u ≠ π (t + 1) →
          G.CoalitionCanPunish i (obj i) (prefixOf π t ++ [u])) := by
  classical
  constructor
  · rintro ⟨σ, hne, hglob⟩
    let π := G.outcome hser σ
    have hπ_out : G.IsOutcome σ π := G.isOutcome_outcome hser σ
    refine ⟨{i | π ∈ obj i}, π, hπ_out.mem_Plays, hglob, fun _ hi => hi, ?_⟩
    intro i hiW t u hown hedge hne_u
    refine ⟨fun j _ => σ j, fun π' hπ' hpref hcompat hobj' => ?_⟩
    let σ' : G.Strategy i :=
      { move := fun h hh =>
          if hex : ∃ m : ℕ, h = prefixOf π' m then
            π' (Classical.choose hex + 1)
          else
            Classical.choose (hser.exists_edge (G.histLast (G.mem_Hist_of_mem_HistOf hh)))
        valid := fun h hh => by
          split_ifs with hex
          · set m := Classical.choose hex
            have hm : h = prefixOf π' m := Classical.choose_spec hex
            have hlast : G.histLast (G.mem_Hist_of_mem_HistOf hh) = π' m := by
              rw [G.histLast_eq_getLast]
              simp [hm, getLast_prefixOf]
            rw [hlast]
            exact G.mem_Plays_edge hπ' m
          · exact Classical.choose_spec (hser.exists_edge _) }
    have hπ'_out : G.IsOutcome (G.updateProfile σ i σ') π' := by
      rw [G.isOutcome_iff_compatible]
      refine ⟨hπ', fun j => (G.compatible_iff _ _).mpr ⟨hπ', fun m hm => ?_⟩⟩
      by_cases hji : j = i
      · subst hji
        rw [G.updateProfile_same]
        have hex : ∃ m' : ℕ, prefixOf π' m = prefixOf π' m' := ⟨m, rfl⟩
        simp only [σ', hex, ↓reduceDIte]
        have hm' := Classical.choose_spec hex
        have hmeq : Classical.choose hex = m := by
          have := congrArg List.length hm'
          simp at this
          omega
        rw [hmeq]
      · rw [G.updateProfile_ne _ hji]
        by_cases hmlt : m < t
        · have hagree : ∀ r ≤ m, π' r = π r := by
            intro r hr
            have hlt : r < (prefixOf π t ++ [u]).length := by simp; omega
            have hlen : r < (prefixOf π t).length := by simp; omega
            have hpr := hpref r hlt
            rw [List.getElem_append_left hlen, getElem_prefixOf] at hpr
            exact hpr
          have hagree1 : π' (m + 1) = π (m + 1) := by
            have hlt : m + 1 < (prefixOf π t ++ [u]).length := by simp; omega
            have hlen : m + 1 < (prefixOf π t).length := by simp; omega
            have hpr := hpref (m + 1) hlt
            rw [List.getElem_append_left hlen, getElem_prefixOf] at hpr
            exact hpr
          have hpeq : prefixOf π' m = prefixOf π m := prefixOf_eq_iff.mpr hagree
          have hmove_eq : ∀ (h₁ h₂ : List S) (_ : h₁ = h₂) (p₁ : h₁ ∈ G.HistOf j)
              (p₂ : h₂ ∈ G.HistOf j), (σ j).move h₁ p₁ = (σ j).move h₂ p₂ := by
            rintro _ _ rfl _ _; rfl
          have hmπ : prefixOf π m ∈ G.HistOf j := by rw [← hpeq]; exact hm
          rw [hmove_eq _ _ hpeq hm hmπ, (hπ_out.compatible j).step m hmπ, hagree1]
        · by_cases hmt : m = t
          · subst hmt
            have hlt : m < (prefixOf π m ++ [u]).length := by simp; omega
            have hlen : m < (prefixOf π m).length := by simp
            have hπ'm : π' m = π m := by
              have hpr := hpref m hlt
              rw [List.getElem_append_left hlen, getElem_prefixOf] at hpr
              exact hpr
            have ho := G.owner_histLast_of_mem_HistOf hm
            rw [G.histLast_prefixOf hπ' m, hπ'm, hown] at ho
            exact (hji ho.symm).elim
          · have hge : (prefixOf π t ++ [u]).length ≤ m + 1 := by simp; omega
            exact hcompat j hji m hm hge
    have hwin_i : π ∈ obj i := by
      rw [G.isNashEquilibrium_iff_outcome hser] at hne
      have hπ'_eq : π' = G.outcome hser (G.updateProfile σ i σ') :=
        hπ'_out.unique (G.isOutcome_outcome hser _)
      rw [hπ'_eq] at hobj'
      exact hne i σ' hobj'
    exact hiW hwin_i
  · rintro ⟨W, π, hπ_play, hglob, hwinW, hpun⟩
    have hfirstDev_unique : ∀ {h : List S} {t₁ t₂ : ℕ}
        (ht₁ : t₁ + 1 < h.length) (ha₁ : ∀ (r : ℕ) (hr : r ≤ t₁), h[r]'(by omega) = π r)
        (hn₁ : h[t₁ + 1]'ht₁ ≠ π (t₁ + 1))
        (ht₂ : t₂ + 1 < h.length) (ha₂ : ∀ (r : ℕ) (hr : r ≤ t₂), h[r]'(by omega) = π r)
        (hn₂ : h[t₂ + 1]'ht₂ ≠ π (t₂ + 1)), t₁ = t₂ := by
      intro h t₁ t₂ ht₁ ha₁ hn₁ ht₂ ha₂ hn₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hn₁ (ha₂ (t₁ + 1) hlt)
      · exact hn₂ (ha₁ (t₂ + 1) hgt)
    let σ : G.Profile := fun j =>
      { move := fun h hh =>
          if hpref : h = prefixOf π (h.length - 1) then
            π h.length
          else if hex : ∃ t : ℕ, ∃ ht : t + 1 < h.length,
              (∀ (r : ℕ) (hr : r ≤ t), h[r]'(by omega) = π r) ∧
              h[t + 1]'ht ≠ π (t + 1) then
            let t := Classical.choose hex
            have hspec := Classical.choose_spec hex
            have ht : t + 1 < h.length := hspec.1
            let u := h[t + 1]'ht
            let i := G.owner (π t)
            if hpun_cond : i ∉ W ∧ G.edges (π t) u ∧ j ≠ i then
              (punishStrat (hpun i hpun_cond.1 t u rfl hpun_cond.2.1 hspec.2.2)
                j hpun_cond.2.2).move h hh
            else
              Classical.choose (hser.exists_edge (G.histLast (G.mem_Hist_of_mem_HistOf hh)))
          else
            Classical.choose (hser.exists_edge (G.histLast (G.mem_Hist_of_mem_HistOf hh)))
        valid := fun h hh => by
          dsimp only
          split_ifs with hpref hex hpun_cond
          · have hne' := G.hist_ne_nil (G.mem_Hist_of_mem_HistOf hh)
            have hlast : G.histLast (G.mem_Hist_of_mem_HistOf hh) = π (h.length - 1) := by
              rw [G.histLast_eq_getLast]
              have := congrArg List.getLast? hpref
              rw [List.getLast?_eq_some_getLast hne',
                List.getLast?_eq_some_getLast (prefixOf_ne_nil π _), getLast_prefixOf] at this
              exact Option.some.inj this
            have hpos : 0 < h.length := List.length_pos_of_ne_nil hne'
            rw [hlast, show h.length = (h.length - 1) + 1 by omega]
            exact G.mem_Plays_edge hπ_play (h.length - 1)
          · exact (punishStrat (hpun _ hpun_cond.1 _ _ rfl hpun_cond.2.1
              (Classical.choose_spec hex).2.2) j hpun_cond.2.2).valid h hh
          · exact Classical.choose_spec (hser.exists_edge _)
          · exact Classical.choose_spec (hser.exists_edge _) }
    have hπ_out : G.IsOutcome σ π := by
      rw [G.isOutcome_iff_compatible]
      refine ⟨hπ_play, fun j => (G.compatible_iff _ _).mpr ⟨hπ_play, fun m hm => ?_⟩⟩
      have hlen : (prefixOf π m).length = m + 1 := length_prefixOf π m
      have hpref : prefixOf π m = prefixOf π ((prefixOf π m).length - 1) := by simp [hlen]
      dsimp only [σ]
      rw [dite_eq_left_iff.mpr (fun h => (h hpref).elim), hlen]
    have hπ_eq : G.outcome hser σ = π := (hπ_out.unique (G.isOutcome_outcome hser σ)).symm
    refine ⟨σ, ?_, by rwa [hπ_eq]⟩
    rw [G.isNashEquilibrium_iff_outcome hser]
    intro i σ' hdev
    rw [hπ_eq]
    by_cases hiW : i ∈ W
    · exact hwinW i hiW
    · let π' := G.outcome hser (G.updateProfile σ i σ')
      have hπ'_out : G.IsOutcome (G.updateProfile σ i σ') π' := G.isOutcome_outcome hser _
      by_cases heq : π' = π
      · exact heq ▸ hdev
      · exfalso
        have hex_diff : ∃ k : ℕ, π' k ≠ π k := by
          by_contra hall
          push Not at hall
          exact heq (funext hall)
        let k0 := Nat.find hex_diff
        have hk0_ne : π' k0 ≠ π k0 := Nat.find_spec hex_diff
        have hk0_min : ∀ r < k0, π' r = π r := fun r hr => by
          by_contra hne
          exact Nat.find_min hex_diff hr hne
        have hk0_pos : 0 < k0 := by
          by_contra h0
          have hk00 : k0 = 0 := by omega
          apply hk0_ne
          rw [hk00, G.mem_Plays_init hπ'_out.mem_Plays, G.mem_Plays_init hπ_play]
        let t := k0 - 1
        have ht_succ : t + 1 = k0 := by omega
        have ht_agree : ∀ r ≤ t, π' r = π r := fun r hr => hk0_min r (by omega)
        have ht_ne : π' (t + 1) ≠ π (t + 1) := by rwa [ht_succ]
        have hown_t : G.owner (π t) = i := by
          by_contra hne_own
          have hj_comp := hπ'_out.compatible (G.owner (π t))
          rw [G.updateProfile_ne _ hne_own] at hj_comp
          have hpref_eq : prefixOf π' t = prefixOf π t := prefixOf_eq_iff.mpr ht_agree
          have hm : prefixOf π' t ∈ G.HistOf (G.owner (π t)) :=
            G.mk_mem_HistOf (G.prefixOf_mem_Hist hπ'_out.mem_Plays t)
              (by rw [G.histLast_prefixOf hπ'_out.mem_Plays t, ht_agree t le_rfl])
          have hstep := hj_comp.step t hm
          have hlen : (prefixOf π' t).length = t + 1 := length_prefixOf π' t
          have hpref_cond : prefixOf π' t = prefixOf π ((prefixOf π' t).length - 1) := by
            simpa [hlen] using hpref_eq
          dsimp only [σ] at hstep
          rw [dite_eq_left_iff.mpr (fun h => (h hpref_cond).elim), hlen] at hstep
          exact ht_ne hstep.symm
        have hedge_t : G.edges (π t) (π' (t + 1)) := by
          rw [← ht_agree t le_rfl]
          exact G.mem_Plays_edge hπ'_out.mem_Plays t
        set u := π' (t + 1)
        have hpun_i := hpun i hiW t u hown_t hedge_t ht_ne
        have hτ_spec := punishStrat_spec hpun_i
        apply hτ_spec π' hπ'_out.mem_Plays
        · intro r hr
          by_cases hrt : r ≤ t
          · have hlt : r < (prefixOf π t).length := by simp; omega
            rw [List.getElem_append_left hlt, getElem_prefixOf]
            exact ht_agree r hrt
          · have hreq : r = t + 1 := by simp at hr; omega
            subst hreq
            simp [u]
        · intro j hji m hm hmge
          have hmt : t + 1 ≤ m := by simp at hmge; omega
          have hcomp_j := (hπ'_out.compatible j).step m hm
          rw [G.updateProfile_ne _ hji] at hcomp_j
          have hlen_m : (prefixOf π' m).length = m + 1 := length_prefixOf π' m
          have hnotpref : prefixOf π' m ≠ prefixOf π ((prefixOf π' m).length - 1) := by
            intro hpeq
            simp only [hlen_m, Nat.add_sub_cancel] at hpeq
            exact ht_ne (prefixOf_eq_iff.mp hpeq (t + 1) hmt)
          have hex_m : ∃ t' : ℕ, ∃ ht' : t' + 1 < (prefixOf π' m).length,
              (∀ (r : ℕ) (hr : r ≤ t'), (prefixOf π' m)[r]'(by omega) = π r) ∧
              (prefixOf π' m)[t' + 1]'ht' ≠ π (t' + 1) := by
            refine ⟨t, by simp; omega, fun r hr => ?_, ?_⟩
            · rw [getElem_prefixOf]; exact ht_agree r hr
            · rw [getElem_prefixOf]; exact ht_ne
          have ht'_eq : Classical.choose hex_m = t := by
            have hspec_m := Classical.choose_spec hex_m
            exact hfirstDev_unique hspec_m.1 hspec_m.2.1 hspec_m.2.2
              (by simp; omega) (fun r hr => by rw [getElem_prefixOf]; exact ht_agree r hr)
              (by rw [getElem_prefixOf]; exact ht_ne)
          have hu_eq : (prefixOf π' m)[Classical.choose hex_m + 1]'(Classical.choose_spec hex_m).1 =
              u := by
            rw [getElem_prefixOf, ht'_eq]
          have hcond : G.owner (π (Classical.choose hex_m)) ∉ W ∧
              G.edges (π (Classical.choose hex_m))
                ((prefixOf π' m)[Classical.choose hex_m + 1]'(Classical.choose_spec hex_m).1) ∧
              j ≠ G.owner (π (Classical.choose hex_m)) := by
            rw [hu_eq, ht'_eq, hown_t]
            exact ⟨hiW, hedge_t, hji⟩
          dsimp only [σ] at hcomp_j
          by_cases h1 : prefixOf π' m = prefixOf π ((prefixOf π' m).length - 1)
          · exact (hnotpref h1).elim
          · rw [dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_left_of_eq_true (eq_true hex_m),
              dite_eq_left_of_eq_true (eq_true hcond)] at hcomp_j
            have hchoose_eq : ∀ {i₁ i₂ : P} (_ : i₁ = i₂) {t₁ t₂ : ℕ} (_ : t₁ = t₂)
                {u₁ u₂ : S} (_ : u₁ = u₂)
                (p₁ : i₁ ∉ W) (p₂ : i₂ ∉ W)
                (ho₁ : G.owner (π t₁) = i₁) (ho₂ : G.owner (π t₂) = i₂)
                (he₁ : G.edges (π t₁) u₁) (he₂ : G.edges (π t₂) u₂)
                (hn₁ : u₁ ≠ π (t₁ + 1)) (hn₂ : u₂ ≠ π (t₂ + 1))
                (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂),
                (punishStrat (hpun i₁ p₁ t₁ u₁ ho₁ he₁ hn₁) j hj₁).move (prefixOf π' m) hm =
                (punishStrat (hpun i₂ p₂ t₂ u₂ ho₂ he₂ hn₂) j hj₂).move (prefixOf π' m) hm := by
              rintro _ _ rfl _ _ rfl _ _ rfl _ _ _ _ _ _ _ _ _ _; rfl
            exact (hchoose_eq (by rw [ht'_eq, hown_t]) ht'_eq hu_eq
              hcond.1 hiW rfl hown_t hcond.2.1 hedge_t (Classical.choose_spec hex_m).2.2 ht_ne
              hcond.2.2 hji).symm.trans hcomp_j
        · exact hdev

end Papers.arxiv_2207_09707.Arena
