module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrunda Dave, Taylor Dohmen, Shankara
   Narayana Krishna, Ashutosh Trivedi, "Regular Model Checking with Regular Relations",
   arXiv:1910.09072, https://arxiv.org/abs/1910.09072. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_09072.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Büchi–Muller Equivalence for Streaming ω-String Transducers

Formalizes Proposition 1 (`thm:BMequal`) of Dave, Dohmen, Krishna, and Trivedi,
*"Regular Model Checking with Regular Relations"* (`arXiv:1910.09072`).

## Main definitions

* `OmegaNBT.toNMT`: direct conversion from Büchi to Muller acceptance.
* `MullerToBuchiState` and `OmegaNMT.toNBT`: subset-tracking McNaughton conversion from
  Muller to Büchi acceptance preserving variable updates and outputs verbatim.

## Main results

* `infOcc_nonempty_of_finite`, `eventually_mem_infOcc_of_finite`: basic properties of
  `Cslib.ωSequence.infOcc` on finite state spaces.
* `isNBTDefinable_iff_isNMTDefinable` (Proposition 1, `thm:BMequal`): a relation on
  ω-strings is NBT-definable if and only if it is NMT-definable.
-/

public section

namespace Papers.arxiv_1910_09072

open Cslib Cslib.ωSequence Filter

/-! ### Helper lemmas on `ωSequence.infOcc` over finite state spaces -/

section InfOccHelpers

universe u

theorem infOcc_nonempty_of_finite {S : Type u} [Finite S] (ss : ωSequence S) :
    ss.infOcc.Nonempty := by
  have hfreq : ∃ᶠ k in atTop, ss k ∈ (Set.univ : Set S) :=
    Filter.Frequently.of_forall fun _ => Set.mem_univ _
  obtain ⟨s, _, hs⟩ := ωSequence.frequently_in_finite_type.mp hfreq
  exact ⟨s, hs⟩

theorem eventually_mem_infOcc_of_finite {S : Type u} [Finite S] (ss : ωSequence S) :
    ∃ N : ℕ, ∀ n ≥ N, ss n ∈ ss.infOcc := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hnot : ∀ s : S, s ∉ ss.infOcc → ∃ N : ℕ, ∀ n ≥ N, ss n ≠ s := by
    intro s hs
    have h1 : ¬ ∃ᶠ n in atTop, ss n = s := hs
    rw [Filter.not_frequently, Filter.eventually_atTop] at h1
    exact h1
  choose bound hbound using fun s : { s : S // s ∉ ss.infOcc } => hnot s.1 s.2
  let M : ℕ := Finset.univ.sup bound
  refine ⟨M, fun n hn => ?_⟩
  by_contra hmem
  have hle : bound ⟨ss n, hmem⟩ ≤ M := Finset.le_sup (Finset.mem_univ _)
  exact hbound ⟨ss n, hmem⟩ n (le_trans hle hn) rfl

theorem exists_ge_of_mem_infOcc {S : Type u} {ss : ωSequence S} {s : S}
    (hs : s ∈ ss.infOcc) (N : ℕ) :
    ∃ n ≥ N, ss n = s :=
  Filter.frequently_atTop.mp hs N

theorem mem_infOcc_iff_forall_exists_ge {S : Type u} {ss : ωSequence S} {s : S} :
    s ∈ ss.infOcc ↔ ∀ N : ℕ, ∃ n ≥ N, ss n = s :=
  Filter.frequently_atTop

end InfOccHelpers

/-! ### Proposition 1 (`thm:BMequal`): NBT-definable iff NMT-definable -/

section BuchiMullerEquiv

universe u

/-- Convert an `OmegaNBT` into an equivalent `OmegaNMT` with the same state set, variables,
and updates. -/
@[expose] def OmegaNBT.toNMT {A B S X : Type u} (T : OmegaNBT A B S X) :
    OmegaNMT A B S X where
  init := T.init
  updates := T.updates
  trans := T.trans
  outVar := T.outVar
  trans_mem_updates := T.trans_mem_updates
  copyless := T.copyless
  appendOnly := T.appendOnly
  accept := { P : Set S | (P ∩ T.accept).Nonempty }

theorem OmegaNBT.toNMT_rel {A B S X : Type u} (T : OmegaNBT A B S X) :
    T.toNMT.rel = T.rel := by
  rfl

/-- State space for converting an `OmegaNMT` over `S` to an equivalent `OmegaNBT`:
`inl s` is the waiting phase, and `inr (F, s, seen)` tracks that the run stays inside the
accepting Muller set `F` while collecting visited states in `seen ⊆ F`. -/
abbrev MullerToBuchiState (S : Type u) : Type u :=
  S ⊕ (Finset S × S × Finset S)

/-- Convert an `OmegaNMT` into an equivalent `OmegaNBT` using the subset-tracking
McNaughton construction. -/
noncomputable def OmegaNMT.toNBT {A B S X : Type u} (T : OmegaNMT A B S X) :
    OmegaNBT A B (MullerToBuchiState S) X := by
  classical
  refine
    { init := Sum.inl '' T.init
      updates := T.updates
      outVar := T.outVar
      trans := fun q a =>
        match q with
        | Sum.inl s =>
          { p | (∃ s', p.2 = Sum.inl s' ∧ (p.1, s') ∈ T.trans s a) ∨
            (∃ (F : Finset S) (s' : S), p.2 = Sum.inr (F, s', ∅) ∧
              F.Nonempty ∧ (F : Set S) ∈ T.accept ∧ s' ∈ F ∧ (p.1, s') ∈ T.trans s a) }
        | Sum.inr (F, s, seen) =>
          { p | F.Nonempty ∧ (F : Set S) ∈ T.accept ∧ s ∈ F ∧
            ∃ s' ∈ F, (p.1, s') ∈ T.trans s a ∧
              p.2 = Sum.inr (F, s', if seen = F then {s'} else insert s' seen) }
      trans_mem_updates := ?_
      copyless := T.copyless
      appendOnly := T.appendOnly
      accept := { q | ∃ (F : Finset S) (s : S), q = Sum.inr (F, s, F) } }
  · intro q a u q' hq
    cases q with
    | inl s =>
      rcases hq with ⟨s', _, ht⟩ | ⟨F, s', _, _, _, _, ht⟩
      · exact T.trans_mem_updates s a u s' ht
      · exact T.trans_mem_updates s a u s' ht
    | inr st =>
      rcases st with ⟨F, s, seen⟩
      rcases hq with ⟨_, _, _, s', _, ht, _⟩
      exact T.trans_mem_updates s a u s' ht

private def projMullerState {S : Type u} : MullerToBuchiState S → S
  | Sum.inl s => s
  | Sum.inr (_, s, _) => s

private def seenTrack {S : Type u} [DecidableEq S]
    (F : Finset S) (ss : ωSequence S) (N : ℕ) : ℕ → Finset S
  | 0 => ∅
  | d + 1 =>
    let prev := seenTrack F ss N d
    if prev = F then {ss (N + d + 1)} else insert (ss (N + d + 1)) prev

theorem OmegaNMT.toNBT_rel {A B S X : Type u} [Finite S] (T : OmegaNMT A B S X) :
    T.toNBT.rel = T.rel := by
  classical
  ext ⟨w, w'⟩
  constructor
  · rintro ⟨ss', us, ⟨hr, ⟨qacc, hqinf, hqacc⟩⟩, hconv⟩
    rcases hqacc with ⟨F, sacc, rfl⟩
    let ss : ωSequence S := ss'.map projMullerState
    have hstart : ss 0 ∈ T.init := by
      rcases hr.start with ⟨s₀, hs₀, h0⟩
      change projMullerState (ss' 0) ∈ T.init
      rw [← h0]
      exact hs₀
    have hstep : ∀ k : ℕ, (us k, ss (k + 1)) ∈ T.trans (ss k) (w k) := by
      intro k
      have hk := hr.step k
      change (us k, projMullerState (ss' (k + 1))) ∈ T.trans (projMullerState (ss' k)) (w k)
      cases hsk : ss' k with
      | inl s =>
        rw [hsk] at hk
        rcases hk with ⟨s', hs', ht⟩ | ⟨F', s', hs', _, _, _, ht⟩
        · dsimp only at hs' ht; rw [hs']; exact ht
        · dsimp only at hs' ht; rw [hs']; exact ht
      | inr st =>
        rcases st with ⟨F', s, seen⟩
        rw [hsk] at hk
        rcases hk with ⟨_, _, _, s', _, ht, hs'⟩
        dsimp only at hs' ht; rw [hs']; exact ht
    have hrun : T.Run w ss us := ⟨hstart, hstep⟩
    obtain ⟨N, _, hN⟩ := exists_ge_of_mem_infOcc hqinf 0
    have hstay : ∀ n ≥ N, ∃ s ∈ F, ∃ seen : Finset S,
        ss' n = Sum.inr (F, s, seen) ∧ F.Nonempty ∧ (F : Set S) ∈ T.accept := by
      intro n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      clear hn
      induction d with
      | zero =>
        have hstepN := hr.step N
        rw [hN] at hstepN
        rcases hstepN with ⟨hFne, hFacc, hsaccF, _⟩
        exact ⟨sacc, hsaccF, F, by simpa using hN, hFne, hFacc⟩
      | succ d ih =>
        obtain ⟨s, hsF, seen, hsn, hFne, hFacc⟩ := ih
        have hstepd := hr.step (N + d)
        rw [hsn] at hstepd
        rcases hstepd with ⟨_, _, _, s', hs'F, _, hnext⟩
        exact ⟨s', hs'F, if seen = F then {s'} else insert s' seen,
          by simpa [Nat.add_assoc] using hnext, hFne, hFacc⟩
    obtain ⟨_, _, _, _, _, hFacc⟩ := hstay N le_rfl
    have hsub : ss.infOcc ⊆ (F : Set S) := by
      intro s hs
      obtain ⟨n, hn, hns⟩ := exists_ge_of_mem_infOcc hs N
      obtain ⟨s₁, hs₁F, seen, hsn, _, _⟩ := hstay n hn
      have : s = s₁ := by
        rw [← hns]
        change projMullerState (ss' n) = s₁
        simp [hsn, projMullerState]
      rw [this]
      exact hs₁F
    have hsup : (F : Set S) ⊆ ss.infOcc := by
      intro q hqF
      rw [mem_infOcc_iff_forall_exists_ge]
      intro M
      obtain ⟨k₁, hk₁M, hk₁⟩ := exists_ge_of_mem_infOcc hqinf (max N M)
      obtain ⟨k₂, hk₂, hk₂eq⟩ := exists_ge_of_mem_infOcc hqinf (k₁ + 1)
      have hseen_inv : ∀ d : ℕ,
          ∀ (s : S) (seen : Finset S), ss' (k₁ + 1 + d) = Sum.inr (F, s, seen) →
            ∀ x ∈ seen, ∃ j, k₁ + 1 ≤ j ∧ j ≤ k₁ + 1 + d ∧ ss j = x := by
        intro d
        induction d with
        | zero =>
          intro s seen hsm x hx
          have hstepk₁ := hr.step k₁
          rw [hk₁] at hstepk₁
          rcases hstepk₁ with ⟨_, _, _, s', _, _, hnext⟩
          simp only [↓reduceIte] at hnext
          have hpair : ss' (k₁ + 1) = Sum.inr (F, s', {s'}) := hnext
          have heq : (F, s, seen) = (F, s', {s'}) := Sum.inr.inj (hsm.symm.trans hpair)
          have hseen' : seen = {s'} := (Prod.mk.inj (Prod.mk.inj heq).2).2
          rw [hseen', Finset.mem_singleton] at hx
          refine ⟨k₁ + 1, le_rfl, le_rfl, ?_⟩
          change projMullerState (ss' (k₁ + 1)) = x
          rw [hpair, projMullerState, ← hx]
        | succ d ih =>
          intro s seen hsm x hx
          obtain ⟨s_prev, _, seen_prev, hprev, _, _⟩ := hstay (k₁ + 1 + d) (by omega)
          have hstepd := hr.step (k₁ + 1 + d)
          rw [hprev] at hstepd
          rcases hstepd with ⟨_, _, _, s', _, _, hnext⟩
          have hsm' : ss' (k₁ + 1 + d + 1) =
              Sum.inr (F, s', if seen_prev = F then {s'} else insert s' seen_prev) := hnext
          have heq : (F, s, seen) =
              (F, s', if seen_prev = F then {s'} else insert s' seen_prev) :=
            Sum.inr.inj (hsm.symm.trans hsm')
          have hseen' : seen = if seen_prev = F then {s'} else insert s' seen_prev :=
            (Prod.mk.inj (Prod.mk.inj heq).2).2
          rw [hseen'] at hx
          split_ifs at hx with hfull
          · rw [Finset.mem_singleton] at hx
            refine ⟨k₁ + 1 + d + 1, by omega, le_rfl, ?_⟩
            change projMullerState (ss' (k₁ + 1 + d + 1)) = x
            rw [hsm', projMullerState, ← hx]
          · rw [Finset.mem_insert] at hx
            rcases hx with rfl | hxprev
            · refine ⟨k₁ + 1 + d + 1, by omega, le_rfl, ?_⟩
              change projMullerState (ss' (k₁ + 1 + d + 1)) = x
              rw [hsm', projMullerState]
            · obtain ⟨j, hj1, hj2, hjs⟩ := ih s_prev seen_prev hprev x hxprev
              exact ⟨j, hj1, by omega, hjs⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk₂
      obtain ⟨j, hj1, _, hjs⟩ := hseen_inv d sacc F (by rw [← hd]; exact hk₂eq) q hqF
      exact ⟨j, by omega, hjs⟩
    have hinf_eq : ss.infOcc = (F : Set S) := Set.Subset.antisymm hsub hsup
    refine ⟨ss, us, ⟨hrun, ?_⟩, hconv⟩
    rw [hinf_eq]
    exact hFacc
  · rintro ⟨ss, us, ⟨hr, hacc⟩, hconv⟩
    have : Fintype S := Fintype.ofFinite S
    let F : Finset S := Set.toFinset ss.infOcc
    have hFcoe : (F : Set S) = ss.infOcc := Set.coe_toFinset _
    have hFne : F.Nonempty := by
      obtain ⟨s, hs⟩ := infOcc_nonempty_of_finite ss
      exact ⟨s, by rw [← Finset.mem_coe, hFcoe]; exact hs⟩
    have hFacc : (F : Set S) ∈ T.accept := by rw [hFcoe]; exact hacc
    obtain ⟨N₀, hN₀⟩ := eventually_mem_infOcc_of_finite ss
    let N : ℕ := N₀ + 1
    have hN : ∀ n ≥ N, ss n ∈ F := by
      intro n hn
      rw [← Finset.mem_coe, hFcoe]
      exact hN₀ n (by omega)
    let seenSeq : ℕ → Finset S := seenTrack F ss N
    have hseen_succ : ∀ d : ℕ, seenSeq (d + 1) =
        if seenSeq d = F then {ss (N + d + 1)} else insert (ss (N + d + 1)) (seenSeq d) :=
      fun _ => rfl
    let ss' : ωSequence (MullerToBuchiState S) :=
      ⟨fun n =>
        if n < N then Sum.inl (ss n)
        else Sum.inr (F, ss n, seenSeq (n - N))⟩
    have hstart' : ss' 0 ∈ T.toNBT.init := by
      refine ⟨ss 0, hr.start, ?_⟩
      simp [ss', N]
    have hstep' : ∀ k : ℕ, (us k, ss' (k + 1)) ∈ T.toNBT.trans (ss' k) (w k) := by
      intro k
      by_cases hk : k + 1 < N
      · have hk0 : k < N := by omega
        have hsk : ss' k = Sum.inl (ss k) := by simp [ss', hk0]
        have hsk1 : ss' (k + 1) = Sum.inl (ss (k + 1)) := by simp [ss', hk]
        rw [hsk, hsk1]
        exact Or.inl ⟨ss (k + 1), rfl, hr.step k⟩
      · by_cases hk0 : k < N
        · have heq : k + 1 = N := by omega
          have hsk : ss' k = Sum.inl (ss k) := by simp [ss', hk0]
          have hsk1 : ss' (k + 1) = Sum.inr (F, ss (k + 1), ∅) := by
            simp [ss', heq, seenSeq, seenTrack]
          rw [hsk, hsk1]
          exact Or.inr ⟨F, ss (k + 1), rfl, hFne, hFacc, hN (k + 1) (by omega), hr.step k⟩
        · have hge : N ≤ k := by omega
          have hge1 : N ≤ k + 1 := by omega
          have hsk : ss' k = Sum.inr (F, ss k, seenSeq (k - N)) := by simp [ss', hk0]
          have hsk1 : ss' (k + 1) = Sum.inr (F, ss (k + 1), seenSeq (k + 1 - N)) := by
            simp [ss', hk]
          have hsub_eq : k + 1 - N = (k - N) + 1 := by omega
          have hadd_eq : N + (k - N) + 1 = k + 1 := by omega
          rw [hsk, hsk1]
          refine ⟨hFne, hFacc, hN k hge, ss (k + 1), hN (k + 1) hge1, hr.step k, ?_⟩
          rw [hsub_eq, hseen_succ, hadd_eq]
    have hseen_sub : ∀ d : ℕ, seenSeq d ⊆ F := by
      intro d
      induction d with
      | zero => exact Finset.empty_subset F
      | succ d ih =>
        rw [hseen_succ]
        split_ifs
        · exact Finset.singleton_subset_iff.mpr (hN _ (by omega))
        · exact Finset.insert_subset_iff.mpr ⟨hN _ (by omega), ih⟩
    have hfreq_full : ∃ᶠ d in atTop, seenSeq d = F := by
      rw [Filter.frequently_atTop]
      intro d₀
      refine Classical.byContradiction fun hno => ?_
      have hno' : ∀ d ≥ d₀, seenSeq d ≠ F := fun d hd h => hno ⟨d, hd, h⟩
      have hmono : ∀ m, d₀ ≤ m → ∀ k : ℕ, seenSeq m ⊆ seenSeq (m + k) := by
        intro m hm k
        induction k with
        | zero => exact Finset.Subset.refl _
        | succ k ih =>
          have hstep_sub : seenSeq (m + k) ⊆ seenSeq (m + k + 1) := by
            have hne := hno' (m + k) (by omega)
            rw [hseen_succ]
            simp only [hne, ↓reduceIte]
            exact Finset.subset_insert _ _
          exact Finset.Subset.trans ih hstep_sub
      have hreach : ∀ s ∈ F, ∃ d ≥ d₀, s ∈ seenSeq d := by
        intro s hsF
        have hsinf : s ∈ ss.infOcc := by rw [← hFcoe]; exact hsF
        obtain ⟨n, hn, hns⟩ := exists_ge_of_mem_infOcc hsinf (N + d₀ + 1)
        refine ⟨n - N, by omega, ?_⟩
        obtain ⟨d', hd'⟩ : ∃ d', n - N = d' + 1 := ⟨n - N - 1, by omega⟩
        rw [hd']
        have hne := hno' d' (by omega)
        rw [hseen_succ]
        simp only [hne, ↓reduceIte]
        have heq : N + d' + 1 = n := by omega
        rw [heq, hns]
        exact Finset.mem_insert_self _ _
      choose idx hidx using fun s : { s : S // s ∈ F } => hreach s.1 s.2
      let D : ℕ := max d₀ (Finset.univ.sup idx)
      have hFsub : F ⊆ seenSeq D := by
        intro s hsF
        have h1 := (hidx ⟨s, hsF⟩).2
        have hle1 : d₀ ≤ idx ⟨s, hsF⟩ := (hidx ⟨s, hsF⟩).1
        have hle2 : idx ⟨s, hsF⟩ ≤ D :=
          le_trans (Finset.le_sup (Finset.mem_univ (⟨s, hsF⟩ : { s : S // s ∈ F })))
            (le_max_right _ _)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle2
        rw [hk]
        exact hmono (idx ⟨s, hsF⟩) hle1 k h1
      exact hno' D (le_max_left _ _) (Finset.Subset.antisymm (hseen_sub D) hFsub)
    have hfreq_acc : ∃ᶠ n in atTop, ss' n ∈ T.toNBT.accept := by
      rw [Filter.frequently_atTop] at hfreq_full ⊢
      intro M
      obtain ⟨d, hd, hfull⟩ := hfreq_full M
      refine ⟨N + d, by omega, F, ss (N + d), ?_⟩
      have hnot : ¬ N + d < N := by omega
      simp [ss', hnot, hfull]
    have hacc' : (ss'.infOcc ∩ T.toNBT.accept).Nonempty := by
      obtain ⟨q, hqacc, hqinf⟩ := ωSequence.frequently_in_finite_type.mp hfreq_acc
      exact ⟨q, hqinf, hqacc⟩
    exact ⟨ss', us, ⟨⟨hstart', hstep'⟩, hacc'⟩, hconv⟩

/-- **Proposition 1 (`thm:BMequal`)**: A relation on ω-strings is NBT-definable if and only if
it is NMT-definable. -/
theorem isNBTDefinable_iff_isNMTDefinable {A B : Type u}
    (R : Set (ωSequence A × ωSequence B)) :
    IsNBTDefinable R ↔ IsNMTDefinable R := by
  constructor
  · rintro ⟨S, X, hS, hX, T, hU, hrel⟩
    exact ⟨S, X, hS, hX, T.toNMT, hU, hrel⟩
  · rintro ⟨S, X, hS, hX, T, hU, hrel⟩
    have : Finite S := hS
    have : Fintype S := Fintype.ofFinite S
    exact ⟨MullerToBuchiState S, X, inferInstance, hX, T.toNBT, hU,
      (T.toNBT_rel).trans hrel⟩

end BuchiMullerEquiv

end Papers.arxiv_1910_09072
