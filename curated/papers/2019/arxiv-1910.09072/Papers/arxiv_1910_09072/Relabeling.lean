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

public import Papers.arxiv_1910_09072.BuchiMuller
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Relabeling Decompositions for ω-NSST and ω-NMSOT

Formalizes Lemma 1 (`lemma:nsst-relab`) and Lemma 2 (`lemma:msot-relab`) of
Dave, Dohmen, Krishna, and Trivedi, *"Regular Model Checking with Regular Relations"*
(`arXiv:1910.09072`).

## Main results

* `isNMTDefinable_iff_dmt_comp_relabeling` and `isNBTDefinable_iff_dbt_comp_relabeling`
  (Lemma 1, `lemma:nsst-relab`): `ω-NSST = ω-DSST ∘ RL`.
* `isRegularRelation_iff_dmsot_comp_relabeling` (Lemma 2, `lemma:msot-relab`):
  `ω-NMSOT = ω-DMSOT ∘ RL`.
-/

public section

namespace Papers.arxiv_1910_09072

open Cslib Cslib.ωSequence Filter

/-! ### Lemma 1 (`lemma:nsst-relab`): `ω-NSST = ω-DSST ∘ RL` -/

section NSSTRelabeling

universe u

/-- Right-composing an `OmegaNMT` with a relabeling yields an `OmegaNMT`. -/
@[expose] def OmegaNMT.compRelabeling {A B C S X : Type u}
    (T : OmegaNMT B C S X) (ρ' : Set (A × B)) : OmegaNMT A C S X where
  init := T.init
  updates := T.updates
  trans := fun s a => ⋃ b ∈ { b : B | (a, b) ∈ ρ' }, T.trans s b
  outVar := T.outVar
  trans_mem_updates := fun s a u s' h => by
    simp only [Set.mem_iUnion] at h
    rcases h with ⟨b, _, ht⟩
    exact T.trans_mem_updates s b u s' ht
  copyless := T.copyless
  appendOnly := T.appendOnly
  accept := T.accept

theorem OmegaNMT.compRelabeling_rel {A B C S X : Type u}
    (T : OmegaNMT B C S X) (ρ' : Set (A × B)) :
    (T.compRelabeling ρ').rel = relComp T.rel (relabelingLift ρ') := by
  ext ⟨w, z⟩
  constructor
  · rintro ⟨ss, us, ⟨⟨hstart, hstep⟩, hacc⟩, hconv⟩
    have hstep' : ∀ k : ℕ, ∃ b : B, (w k, b) ∈ ρ' ∧ (us k, ss (k + 1)) ∈ T.trans (ss k) b := by
      intro k
      have hk := hstep k
      simp only [compRelabeling, Set.mem_iUnion, Set.mem_ofPred_eq] at hk
      rcases hk with ⟨b, hb, ht⟩
      exact ⟨b, hb, ht⟩
    choose bf hbf using hstep'
    refine ⟨⟨bf⟩, fun k => (hbf k).1, ss, us, ⟨⟨hstart, fun k => (hbf k).2⟩, hacc⟩, hconv⟩
  · rintro ⟨v, hv, ss, us, ⟨⟨hstart, hstep⟩, hacc⟩, hconv⟩
    refine ⟨ss, us, ⟨⟨hstart, fun k => ?_⟩, hacc⟩, hconv⟩
    simp only [compRelabeling, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨v k, hv k, hstep k⟩

theorem IsNMTDefinable.comp_relabeling {A B C : Type u}
    {R : Set (ωSequence B × ωSequence C)} {ρ : Set (ωSequence A × ωSequence B)}
    (hR : IsNMTDefinable R) (hρ : IsRelabeling ρ) :
    IsNMTDefinable (relComp R ρ) := by
  rcases hR with ⟨S, X, hS, hX, T, hU, rfl⟩
  rcases hρ with ⟨ρ', rfl⟩
  exact ⟨S, X, hS, hX, T.compRelabeling ρ', hU, T.compRelabeling_rel ρ'⟩

/-- Shared deterministic simulation base for Lemma 1 (`lemma:nsst-relab`):
given `T : OmegaNSSTBase A B S X`, builds a total deterministic `OmegaNSSTBase` over the
enriched run-encoding alphabet `A × S × T.updates × S` with fresh initial state `none`
and absorbing sink state `some none`. -/
private noncomputable def detSimBase {A B S X : Type u} (T : OmegaNSSTBase A B S X) :
    OmegaNSSTBase (A × S × T.updates × S) B (Option (Option S)) X := by
  classical
  let stepFun : Option (Option S) → A × S × T.updates × S →
      VarUpdate X B × Option (Option S) := fun q c =>
    match q with
    | none =>
      if (c.2.1 ∈ T.init) ∧ (c.2.2.1.1, c.2.2.2) ∈ T.trans c.2.1 c.1 then
        (c.2.2.1.1, some (some c.2.2.2))
      else
        (VarUpdate.id, some none)
    | some none => (VarUpdate.id, some none)
    | some (some s) =>
      if (c.2.2.1.1, c.2.2.2) ∈ T.trans s c.1 then
        (c.2.2.1.1, some (some c.2.2.2))
      else
        (VarUpdate.id, some none)
  exact
    { init := { none }
      updates := insert VarUpdate.id T.updates
      trans := fun q c => { stepFun q c }
      outVar := T.outVar
      trans_mem_updates := fun q c u q' h => by
        have hu : u = (stepFun q c).1 := congrArg Prod.fst h
        rw [hu]
        cases q with
        | none =>
          dsimp only [stepFun]; split_ifs
          · exact Or.inr c.2.2.1.2
          · exact Or.inl rfl
        | some qs =>
          cases qs with
          | none => exact Or.inl rfl
          | some s =>
            dsimp only [stepFun]; split_ifs
            · exact Or.inr c.2.2.1.2
            · exact Or.inl rfl
      copyless := fun u hu => by
        rcases hu with rfl | hu
        · exact VarUpdate.isCopyless_id
        · exact T.copyless u hu
      appendOnly := fun u hu => by
        rcases hu with rfl | hu
        · exact VarUpdate.isAppendOnly_id T.outVar
        · exact T.appendOnly u hu }

private theorem detSimBase_isDeterministic {A B S X : Type u} (T : OmegaNSSTBase A B S X) :
    (detSimBase T).IsDeterministic := by
  classical
  refine ⟨⟨none, rfl, fun _ h => h⟩, fun q c => ?_⟩
  change ∃! p, p ∈ { _ }
  exact ⟨_, rfl, fun _ h => h⟩

private theorem detSimBase_sink_absorbing {A B S X : Type u} (T : OmegaNSSTBase A B S X)
    {v : ωSequence (A × S × T.updates × S)} {ss' : ωSequence (Option (Option S))}
    {us' : ωSequence (VarUpdate X B)} (hr' : (detSimBase T).Run v ss' us')
    {n : ℕ} (hsink : ss' n = some none) (d : ℕ) :
    ss' (n + d) = some none := by
  induction d with
  | zero => simpa using hsink
  | succ d ih =>
    have hk := hr'.step (n + d)
    rw [ih] at hk
    have : ss' (n + d + 1) = some none := congrArg Prod.snd hk
    simpa [Nat.add_assoc] using this

private theorem detSimBase_extract_run {A B S X : Type u} (T : OmegaNSSTBase A B S X)
    {w : ωSequence A} {v : ωSequence (A × S × T.updates × S)} (hv : ∀ n, (v n).1 = w n)
    {ss' : ωSequence (Option (Option S))} {us' : ωSequence (VarUpdate X B)}
    (hr' : (detSimBase T).Run v ss' us') (hne_sink : ∀ n, ss' n ≠ some none) :
    let ss : ωSequence S := ⟨fun n => match n with | 0 => (v 0).2.1 | k + 1 => (v k).2.2.2⟩
    T.Run w ss us' ∧ ∀ k : ℕ, ss' (k + 1) = some (some (ss (k + 1))) := by
  classical
  have hss'0 : ss' 0 = none := hr'.start
  have hstep0 : (v 0).2.1 ∈ T.init ∧
      ((v 0).2.2.1.1, (v 0).2.2.2) ∈ T.trans (v 0).2.1 (v 0).1 ∧
      us' 0 = (v 0).2.2.1.1 ∧ ss' 1 = some (some (v 0).2.2.2) := by
    have h0 := hr'.step 0
    rw [hss'0] at h0
    dsimp only [detSimBase, Set.mem_singleton_iff] at h0
    split_ifs at h0 with hcond
    · exact ⟨hcond.1, hcond.2, congrArg Prod.fst h0, congrArg Prod.snd h0⟩
    · exact absurd (congrArg Prod.snd h0) (hne_sink 1)
  have hsucc : ∀ k : ℕ, ss' (k + 1) = some (some (v k).2.2.2) ∧
      ((v (k + 1)).2.2.1.1, (v (k + 1)).2.2.2) ∈ T.trans (v k).2.2.2 (v (k + 1)).1 ∧
      us' (k + 1) = (v (k + 1)).2.2.1.1 := by
    intro k
    induction k with
    | zero =>
      have h1 := hr'.step 1
      rw [hstep0.2.2.2] at h1
      dsimp only [detSimBase, Set.mem_singleton_iff] at h1
      split_ifs at h1 with hcond
      · exact ⟨hstep0.2.2.2, hcond, congrArg Prod.fst h1⟩
      · exact absurd (congrArg Prod.snd h1) (hne_sink 2)
    | succ k ih =>
      have hk1 := hr'.step (k + 1)
      rw [ih.1] at hk1
      dsimp only [detSimBase, Set.mem_singleton_iff] at hk1
      simp only [ih.2.1, ↓reduceIte] at hk1
      have hss2 : ss' (k + 2) = some (some (v (k + 1)).2.2.2) := congrArg Prod.snd hk1
      have hk2 := hr'.step (k + 2)
      rw [hss2] at hk2
      dsimp only [detSimBase, Set.mem_singleton_iff] at hk2
      split_ifs at hk2 with hcond
      · exact ⟨hss2, hcond, congrArg Prod.fst hk2⟩
      · exact absurd (congrArg Prod.snd hk2) (hne_sink (k + 3))
  refine ⟨⟨hstep0.1, fun k => ?_⟩, fun k => (hsucc k).1⟩
  cases k with
  | zero => rw [← hv 0, hstep0.2.2.1]; exact hstep0.2.1
  | succ k => rw [← hv (k + 1), (hsucc k).2.2]; exact (hsucc k).2.1

private theorem detSimBase_lift_run {A B S X : Type u} (T : OmegaNSSTBase A B S X)
    {w : ωSequence A} {ss : ωSequence S} {us : ωSequence (VarUpdate X B)}
    (hr : T.Run w ss us) :
    let v : ωSequence (A × S × T.updates × S) :=
      ⟨fun n => (w n, ss 0, ⟨us n, T.trans_mem_updates _ _ _ _ (hr.step n)⟩, ss (n + 1))⟩
    let ss' : ωSequence (Option (Option S)) :=
      ⟨fun n => match n with | 0 => none | k + 1 => some (some (ss (k + 1)))⟩
    (∀ n, (v n).1 = w n) ∧ (detSimBase T).Run v ss' us := by
  classical
  refine ⟨fun _ => rfl, ⟨rfl, fun k => ?_⟩⟩
  cases k with
  | zero =>
    change (us 0, some (some (ss 1))) = _
    simp [hr.start, hr.step 0]
  | succ k =>
    change (us (k + 1), some (some (ss (k + 2)))) = _
    simp [hr.step (k + 1)]

/-- **Lemma 1 (`lemma:nsst-relab`)**: A relation on ω-strings is NMT-definable (`ω-NSST`)
if and only if it is the composition of a deterministic Muller streaming ω-string transducer
(`DMT` / `ω-DSST`) with a relabeling (`RL`). -/
theorem isNMTDefinable_iff_dmt_comp_relabeling {A B : Type u} [Finite A]
    (R : Set (ωSequence A × ωSequence B)) :
    IsNMTDefinable R ↔
      ∃ (C : Type u) (_ : Finite C) (D : Set (ωSequence C × ωSequence B))
        (ρ : Set (ωSequence A × ωSequence C)),
        IsDMTDefinable D ∧ IsRelabeling ρ ∧ R = relComp D ρ := by
  classical
  constructor
  · rintro ⟨S, X, hS, hX, T, hU, rfl⟩
    have : Finite S := hS
    have : Finite X := hX
    have : Finite T.updates := hU.to_subtype
    let C := A × S × T.updates × S
    let ρ' : Set (A × C) := { p | p.2.1 = p.1 }
    let T' : OmegaNMT C B (Option (Option S)) X :=
      { toOmegaNSSTBase := detSimBase T.toOmegaNSSTBase
        accept := { P | ∃ F ∈ T.accept, P = (fun s => some (some s)) '' F } }
    refine ⟨C, inferInstance, T'.rel, relabelingLift ρ',
      ⟨Option (Option S), X, inferInstance, hX, T', hU.insert _,
        detSimBase_isDeterministic T.toOmegaNSSTBase, rfl⟩, ⟨ρ', rfl⟩, ?_⟩
    ext ⟨w, w'⟩
    constructor
    · rintro ⟨ss, us, ⟨hr, hacc⟩, hconv⟩
      obtain ⟨hv, hr'⟩ := detSimBase_lift_run T.toOmegaNSSTBase hr
      let ss' : ωSequence (Option (Option S)) :=
        ⟨fun n => match n with | 0 => none | k + 1 => some (some (ss (k + 1)))⟩
      have hinf' : ss'.infOcc = (fun s => some (some s)) '' ss.infOcc := by
        ext q
        constructor
        · intro hq
          obtain ⟨n, hn, hqn⟩ := exists_ge_of_mem_infOcc hq 1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hqeq : q = some (some (ss (m + 1))) := hqn.symm
          subst hqeq
          refine ⟨ss (m + 1), ?_, rfl⟩
          rw [mem_infOcc_iff_forall_exists_ge]; intro M
          obtain ⟨k, hk, hkq⟩ := exists_ge_of_mem_infOcc hq (max M 1)
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          exact ⟨k' + 1, by omega, Option.some.inj (Option.some.inj hkq)⟩
        · rintro ⟨s, hs, rfl⟩
          rw [mem_infOcc_iff_forall_exists_ge]; intro M
          obtain ⟨k, hk, hks⟩ := exists_ge_of_mem_infOcc hs (max M 1)
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          exact ⟨k' + 1, by omega, by simp [ss', hks]⟩
      exact ⟨_, hv, ss', us, ⟨hr', ⟨ss.infOcc, hacc, hinf'⟩⟩, hconv⟩
    · rintro ⟨v, hv, ss', us', ⟨hr', ⟨F, hFacc, hinf'⟩⟩, hconv'⟩
      have hne_sink : ∀ n, ss' n ≠ some none := by
        intro n hsink
        have hinf_sink : some none ∈ ss'.infOcc := by
          rw [mem_infOcc_iff_forall_exists_ge]; intro M
          exact ⟨n + M, by omega, detSimBase_sink_absorbing T.toOmegaNSSTBase hr' hsink M⟩
        rw [hinf'] at hinf_sink
        rcases hinf_sink with ⟨s, _, hs⟩; cases hs
      obtain ⟨hr, hss'eq⟩ := detSimBase_extract_run T.toOmegaNSSTBase hv hr' hne_sink
      let ss : ωSequence S := ⟨fun n => match n with | 0 => (v 0).2.1 | k + 1 => (v k).2.2.2⟩
      have hinf_eq : ss.infOcc = F := by
        ext s
        constructor
        · intro hs
          have hq : some (some s) ∈ ss'.infOcc := by
            rw [mem_infOcc_iff_forall_exists_ge]; intro M
            obtain ⟨n, hn, hns⟩ := exists_ge_of_mem_infOcc hs (max M 1)
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            exact ⟨m + 1, by omega, by rw [hss'eq m]; exact congrArg (fun t => some (some t)) hns⟩
          rw [hinf'] at hq
          rcases hq with ⟨s₁, hs₁F, hs₁eq⟩
          exact (Option.some.inj (Option.some.inj hs₁eq)) ▸ hs₁F
        · intro hsF
          have hq : some (some s) ∈ ss'.infOcc := by rw [hinf']; exact ⟨s, hsF, rfl⟩
          rw [mem_infOcc_iff_forall_exists_ge]; intro M
          obtain ⟨n, hn, hqn⟩ := exists_ge_of_mem_infOcc hq (max M 1)
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          rw [hss'eq m] at hqn
          exact ⟨m + 1, by omega, Option.some.inj (Option.some.inj hqn)⟩
      exact ⟨ss, us', ⟨hr, by rw [hinf_eq]; exact hFacc⟩, hconv'⟩
  · rintro ⟨C, _, D, ρ, ⟨S, X, hS, hX, T, hU, _, rfl⟩, hρ, rfl⟩
    exact IsNMTDefinable.comp_relabeling ⟨S, X, hS, hX, T, hU, rfl⟩ hρ

/-- Büchi-acceptance version of **Lemma 1 (`lemma:nsst-relab`)**: `NBT = DBT ∘ RL`. -/
theorem isNBTDefinable_iff_dbt_comp_relabeling {A B : Type u} [Finite A]
    (R : Set (ωSequence A × ωSequence B)) :
    IsNBTDefinable R ↔
      ∃ (C : Type u) (_ : Finite C) (D : Set (ωSequence C × ωSequence B))
        (ρ : Set (ωSequence A × ωSequence C)),
        IsDBTDefinable D ∧ IsRelabeling ρ ∧ R = relComp D ρ := by
  classical
  constructor
  · rintro ⟨S, X, hS, hX, T, hU, rfl⟩
    have : Finite S := hS
    have : Finite X := hX
    have : Finite T.updates := hU.to_subtype
    let C := A × S × T.updates × S
    let ρ' : Set (A × C) := { p | p.2.1 = p.1 }
    let T' : OmegaNBT C B (Option (Option S)) X :=
      { toOmegaNSSTBase := detSimBase T.toOmegaNSSTBase
        accept := (fun s => some (some s)) '' T.accept }
    refine ⟨C, inferInstance, T'.rel, relabelingLift ρ',
      ⟨Option (Option S), X, inferInstance, hX, T', hU.insert _,
        detSimBase_isDeterministic T.toOmegaNSSTBase, rfl⟩, ⟨ρ', rfl⟩, ?_⟩
    ext ⟨w, w'⟩
    constructor
    · rintro ⟨ss, us, ⟨hr, ⟨sacc, hsacc_inf, hsacc⟩⟩, hconv⟩
      obtain ⟨hv, hr'⟩ := detSimBase_lift_run T.toOmegaNSSTBase hr
      let ss' : ωSequence (Option (Option S)) :=
        ⟨fun n => match n with | 0 => none | k + 1 => some (some (ss (k + 1)))⟩
      have hacc' : (ss'.infOcc ∩ T'.accept).Nonempty := by
        refine ⟨some (some sacc), ?_, ⟨sacc, hsacc, rfl⟩⟩
        rw [mem_infOcc_iff_forall_exists_ge]; intro M
        obtain ⟨k, hk, hks⟩ := exists_ge_of_mem_infOcc hsacc_inf (max M 1)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact ⟨k' + 1, by omega, by simp [ss', hks]⟩
      exact ⟨_, hv, ss', us, ⟨hr', hacc'⟩, hconv⟩
    · rintro ⟨v, hv, ss', us', ⟨hr', ⟨qacc, hqinf, ⟨sacc, hsacc, rfl⟩⟩⟩, hconv'⟩
      have hne_sink : ∀ n, ss' n ≠ some none := by
        intro n hsink
        obtain ⟨m, hm, hmq⟩ := exists_ge_of_mem_infOcc hqinf n
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [detSimBase_sink_absorbing T.toOmegaNSSTBase hr' hsink d] at hmq
        cases hmq
      obtain ⟨hr, hss'eq⟩ := detSimBase_extract_run T.toOmegaNSSTBase hv hr' hne_sink
      let ss : ωSequence S := ⟨fun n => match n with | 0 => (v 0).2.1 | k + 1 => (v k).2.2.2⟩
      have hacc : (ss.infOcc ∩ T.accept).Nonempty := by
        refine ⟨sacc, ?_, hsacc⟩
        rw [mem_infOcc_iff_forall_exists_ge]; intro M
        obtain ⟨n, hn, hqn⟩ := exists_ge_of_mem_infOcc hqinf (max M 1)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [hss'eq m] at hqn
        exact ⟨m + 1, by omega, Option.some.inj (Option.some.inj hqn)⟩
      exact ⟨ss, us', ⟨hr, hacc⟩, hconv'⟩
  · rintro ⟨C, _, D, ρ, hD, hρ, rfl⟩
    rw [isNBTDefinable_iff_isNMTDefinable]
    rcases hD with ⟨S, X, hS, hX, T, hU, _, rfl⟩
    exact IsNMTDefinable.comp_relabeling ⟨S, X, hS, hX, T.toNMT, hU, rfl⟩ hρ

end NSSTRelabeling

/-! ### Lemma 2 (`lemma:msot-relab`): `ω-NMSOT = ω-DMSOT ∘ RL` -/

section MSOTRelabeling

universe u

/-- Encode the first `p` second-order variables of an MSO formula into an enriched alphabet
`A × (Fin p → Bool)`: indices `< p` become letter disjunctions and indices `≥ p` shift down
by `p`. -/
noncomputable def encodeParamsFormula {A : Type u} [Fintype A] (p : ℕ) :
    {m k : ℕ} → OmegaMSOFormula A m k → OmegaMSOFormula (A × (Fin p → Bool)) m (k - p)
  | _, _, .letter a x =>
    OmegaMSOFormula.disjList
      ((Finset.univ : Finset (Fin p → Bool)).toList.map fun b =>
        OmegaMSOFormula.letter (a, b) x)
  | _, _, .lt x y => .lt x y
  | _, k, .mem x X =>
    if h : X.val < p then
      OmegaMSOFormula.disjList
        ((Finset.univ : Finset (A × (Fin p → Bool))).toList.filterMap fun ab =>
          if ab.2 ⟨X.val, h⟩ then some (OmegaMSOFormula.letter ab x) else none)
    else
      .mem x ⟨X.val - p, by omega⟩
  | _, _, .not φ => .not (encodeParamsFormula p φ)
  | _, _, .and φ ψ => .and (encodeParamsFormula p φ) (encodeParamsFormula p ψ)
  | _, _, .or φ ψ => .or (encodeParamsFormula p φ) (encodeParamsFormula p ψ)
  | _, _, .ex φ => .ex (encodeParamsFormula p φ)
  | _, k, .exSet φ =>
    if h : p ≤ k then
      .exSet ((encodeParamsFormula p φ).reindex id (Fin.cast (by omega)))
    else
      .exSet (OmegaMSOFormula.weaken le_rfl (by omega) (encodeParamsFormula p φ))

private theorem realize_encodeParamsFormula {A : Type u} [Fintype A] (p : ℕ)
    (w : ωSequence A) (wP : ωSequence (A × (Fin p → Bool))) (P : Fin p → Set ℕ)
    (hw1 : ∀ n, (wP n).1 = w n) (hw2 : ∀ n j, (wP n).2 j = true ↔ n ∈ P j) :
    ∀ {m k : ℕ} (φ : OmegaMSOFormula A m k) (hpk : p ≤ k)
      (v : Fin m → ℕ) (V : Fin (k - p) → Set ℕ),
      let PV : Fin k → Set ℕ :=
        fun i => if h : i.val < p then P ⟨i.val, h⟩ else V ⟨i.val - p, by omega⟩
      (encodeParamsFormula p φ).Realize wP v V ↔ φ.Realize w v PV := by
  classical
  intro m k φ hpk v V
  induction φ with
  | letter a x =>
    simp only [encodeParamsFormula, OmegaMSOFormula.realize_disjList, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and, OmegaMSOFormula.realize_letter]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, hab⟩
      exact (hw1 (v x)).symm.trans (congrArg Prod.fst hab)
    · intro ha
      exact ⟨_, ⟨(wP (v x)).2, rfl⟩, Prod.ext ((hw1 (v x)).trans ha) rfl⟩
  | lt x y => exact Iff.rfl
  | mem x X =>
    simp only [encodeParamsFormula]
    by_cases h : X.val < p
    · simp only [h, ↓reduceDIte, OmegaMSOFormula.realize_disjList, List.mem_filterMap,
        Finset.mem_toList, Finset.mem_univ, true_and, OmegaMSOFormula.realize_mem]
      constructor
      · rintro ⟨_, ⟨ab, hab⟩, hlab⟩
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hab
        rcases hab with ⟨hb, rfl⟩
        have h2 : (wP (v x)).2 = ab.2 := congrArg Prod.snd hlab
        exact (hw2 (v x) ⟨X.val, h⟩).mp (h2.symm ▸ hb)
      · intro hmem
        refine ⟨OmegaMSOFormula.letter (wP (v x)) x, ⟨wP (v x), ?_⟩, rfl⟩
        simp [(hw2 (v x) ⟨X.val, h⟩).mpr hmem]
    · simp [h]
  | not φ ih => simp only [encodeParamsFormula, OmegaMSOFormula.realize_not, ih hpk]
  | and φ ψ ih₁ ih₂ =>
    simp only [encodeParamsFormula, OmegaMSOFormula.realize_and, ih₁ hpk, ih₂ hpk]
  | or φ ψ ih₁ ih₂ =>
    simp only [encodeParamsFormula, OmegaMSOFormula.realize_or, ih₁ hpk, ih₂ hpk]
  | ex φ ih =>
    simp only [encodeParamsFormula, OmegaMSOFormula.realize_ex]
    exact exists_congr fun i => ih hpk (Fin.snoc v i) V
  | @exSet m k φ ih =>
    simp only [encodeParamsFormula, hpk, ↓reduceDIte, OmegaMSOFormula.realize_exSet]
    refine exists_congr fun S => ?_
    rw [OmegaMSOFormula.realize_reindex]
    have ih' := ih (by omega : p ≤ k + 1) v (Fin.snoc V S ∘ Fin.cast (by omega))
    have hPV :
        (fun i : Fin (k + 1) =>
          if h : i.val < p then P ⟨i.val, h⟩
          else (Fin.snoc V S ∘ Fin.cast (by omega))
            (⟨i.val - p, by have := i.isLt; omega⟩ : Fin (k + 1 - p))) =
        Fin.snoc
          (fun i : Fin k => if h : i.val < p then P ⟨i.val, h⟩ else V ⟨i.val - p, by omega⟩)
          S := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · have hnot : ¬ (k < p) := by omega
        simp only [Fin.val_last, Fin.snoc_last, Function.comp_apply, Fin.cast_mk, hnot, ↓reduceDIte]
        have heq : (⟨k - p, by omega⟩ : Fin (k - p + 1)) = Fin.last (k - p) := Fin.ext rfl
        rw [heq, Fin.snoc_last]
      · intro j
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Function.comp_apply, Fin.cast_mk]
        by_cases h : j.val < p
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          have hlt : j.val - p < k - p := by have := j.isLt; omega
          have heq : (⟨j.val - p, by omega⟩ : Fin (k - p + 1)) =
              (⟨j.val - p, hlt⟩ : Fin (k - p)).castSucc := Fin.ext rfl
          rw [heq, Fin.snoc_castSucc]
    rw [← hPV]
    exact ih'

/-- Substitute every atomic letter predicate `c(x)` in an MSO formula over `C` by the
second-order membership predicate `x ∈ X_{e c}` (where `e : C ≃ Fin p`), shifting bound
second-order variables upward by `p`. -/
def substLetterByParam {A C : Type u} {p : ℕ} (e : C ≃ Fin p) :
    {m k : ℕ} → OmegaMSOFormula C m k → OmegaMSOFormula A m (p + k)
  | _, _, .letter c x => .mem x ⟨(e c).val, by omega⟩
  | _, _, .lt x y => .lt x y
  | _, _, .mem x X => .mem x ⟨p + X.val, by omega⟩
  | _, _, .not φ => .not (substLetterByParam e φ)
  | _, _, .and φ ψ => .and (substLetterByParam e φ) (substLetterByParam e ψ)
  | _, _, .or φ ψ => .or (substLetterByParam e φ) (substLetterByParam e ψ)
  | _, _, .ex φ => .ex (substLetterByParam e φ)
  | _, _, .exSet φ => .exSet (substLetterByParam e φ)

private def appendFin {α : Type*} {p k : ℕ} (f : Fin p → α) (g : Fin k → α) : Fin (p + k) → α :=
  fun i => if h : i.val < p then f ⟨i.val, h⟩ else g ⟨i.val - p, by omega⟩

private theorem snoc_appendFin {α : Type*} {p k : ℕ} (f : Fin p → α) (g : Fin k → α) (a : α) :
    Fin.snoc (appendFin f g) a = appendFin f (Fin.snoc g a) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · have hnot : ¬ (p + k < p) := by omega
    simp only [Fin.snoc_last, appendFin, Fin.val_last, Nat.add_eq, hnot, ↓reduceDIte]
    have heq : (⟨p + k - p, by omega⟩ : Fin (k + 1)) = Fin.last k :=
      Fin.ext (show p + k - p = k by omega)
    rw [heq, Fin.snoc_last]
  · intro j
    simp only [Fin.snoc_castSucc, appendFin, Fin.val_castSucc, Nat.add_eq]
    by_cases h : j.val < p
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hlt : j.val - p < k := by have := j.isLt; simp only [Nat.add_eq] at this; omega
      have hcast : (⟨j.val - p, by omega⟩ : Fin (k + 1)) = (⟨j.val - p, hlt⟩ : Fin k).castSucc :=
        Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]

private theorem realize_substLetterByParam {A C : Type u} {p : ℕ} (e : C ≃ Fin p)
    (w : ωSequence A) (vseq : ωSequence C) (P : Fin p → Set ℕ)
    (hP : ∀ n c, n ∈ P (e c) ↔ vseq n = c) :
    ∀ {m k : ℕ} (φ : OmegaMSOFormula C m k) (v : Fin m → ℕ) (V : Fin k → Set ℕ),
      (substLetterByParam e φ).Realize w v (appendFin P V) ↔ φ.Realize vseq v V := by
  intro m k φ v V
  induction φ with
  | letter c x =>
    simp only [substLetterByParam, OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_letter,
      appendFin, (e c).isLt, ↓reduceDIte]
    exact hP (v x) c
  | lt x y => exact Iff.rfl
  | mem x X =>
    have hnot : ¬ (p + X.val < p) := by omega
    simp only [substLetterByParam, OmegaMSOFormula.realize_mem, appendFin, hnot, ↓reduceDIte]
    have hsub : (⟨p + X.val - p, by omega⟩ : Fin _) = X :=
      Fin.ext (show p + X.val - p = X.val by omega)
    rw [hsub]
  | not φ ih => simp only [substLetterByParam, OmegaMSOFormula.realize_not, ih]
  | and φ ψ ih₁ ih₂ => simp only [substLetterByParam, OmegaMSOFormula.realize_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp only [substLetterByParam, OmegaMSOFormula.realize_or, ih₁, ih₂]
  | ex φ ih =>
    simp only [substLetterByParam, OmegaMSOFormula.realize_ex]
    exact exists_congr fun i => ih (Fin.snoc v i) V
  | exSet φ ih =>
    simp only [substLetterByParam, OmegaMSOFormula.realize_exSet]
    refine exists_congr fun S => ?_
    rw [snoc_appendFin]
    exact ih v (Fin.snoc V S)

/-- **Lemma 2 (`lemma:msot-relab`)**: A relation on ω-strings over finite alphabets is
`ω-NMSOT`-definable (regular) if and only if it is the composition of a deterministic MSO
ω-string transducer (`ω-DMSOT`) with a relabeling (`RL`). -/
theorem isRegularRelation_iff_dmsot_comp_relabeling {A B : Type u} [Finite A]
    (R : Set (ωSequence A × ωSequence B)) :
    IsRegularRelation R ↔
      ∃ (C : Type u) (_ : Finite C) (F : Set (ωSequence C × ωSequence B))
        (ρ : Set (ωSequence A × ωSequence C)),
        IsRegularFunction F ∧ IsRelabeling ρ ∧ R = relComp F ρ := by
  classical
  have : Fintype A := Fintype.ofFinite A
  constructor
  · rintro ⟨T, rfl⟩
    let p := T.paramCount
    let C := A × (Fin p → Bool)
    let ρ' : Set (A × C) := { q | q.2.1 = q.1 }
    let cast0 : Fin (p - p) → Fin 0 := Fin.cast (Nat.sub_self p)
    let T' : OmegaDMSOT C B :=
      { copyCount := T.copyCount
        dom := (encodeParamsFormula p T.dom).reindex id cast0
        node := fun n b => (encodeParamsFormula p (T.node n b)).reindex id cast0
        edge := fun n m => (encodeParamsFormula p (T.edge n m)).reindex id cast0 }
    refine ⟨C, inferInstance, T'.rel, relabelingLift ρ', ⟨T', rfl⟩, ⟨ρ', rfl⟩, ?_⟩
    have heval : ∀ (w : ωSequence A) (wP : ωSequence C) (P : Fin p → Set ℕ)
        (hw1 : ∀ n, (wP n).1 = w n) (hw2 : ∀ n j, (wP n).2 j = true ↔ n ∈ P j)
        {m : ℕ} (φ : OmegaMSOFormula A m p) (v : Fin m → ℕ),
        ((encodeParamsFormula p φ).reindex id cast0).Realize wP v Fin.elim0 ↔
          φ.Realize w v P := by
      intro w wP P hw1 hw2 m φ v
      rw [OmegaMSOFormula.realize_reindex]
      have h := realize_encodeParamsFormula p w wP P hw1 hw2 φ le_rfl v (Fin.elim0 ∘ cast0)
      have hPV : (fun i : Fin p =>
          if h : i.val < p then P ⟨i.val, h⟩
          else (Fin.elim0 ∘ cast0) ⟨i.val - p, by omega⟩) = P := by
        ext i; simp [i.isLt]
      simpa [hPV] using h
    ext ⟨w, w'⟩
    constructor
    · rintro ⟨P, hdom, huniq, e, hlab, hedge⟩
      let wP : ωSequence C := ⟨fun n => (w n, fun j => decide (n ∈ P j))⟩
      have hw1 : ∀ n, (wP n).1 = w n := fun _ => rfl
      have hw2 : ∀ n j, (wP n).2 j = true ↔ n ∈ P j := fun n j => decide_eq_true_iff
      have hdom' : T'.dom.Realize wP Fin.elim0 Fin.elim0 :=
        (heval w wP P hw1 hw2 T.dom Fin.elim0).mpr hdom
      have hnode_iff : ∀ n b i,
          (T'.node n b).Realize wP ![i] Fin.elim0 ↔ (T.node n b).Realize w ![i] P :=
        fun n b i => heval w wP P hw1 hw2 (T.node n b) ![i]
      have hedge_iff : ∀ n m i j,
          (T'.edge n m).Realize wP ![i, j] Fin.elim0 ↔ (T.edge n m).Realize w ![i, j] P :=
        fun n m i j => heval w wP P hw1 hw2 (T.edge n m) ![i, j]
      refine ⟨wP, hw1, Fin.elim0, hdom', ?_, ?_⟩
      · intro n i b₁ b₂ h1 h2
        exact huniq n i b₁ b₂ ((hnode_iff n b₁ i).mp h1) ((hnode_iff n b₂ i).mp h2)
      · let eqv := Equiv.subtypeEquivRight
          (fun p : Fin T.copyCount × ℕ => exists_congr fun b => (hnode_iff p.1 b p.2).symm)
        refine ⟨e.trans eqv, fun j => (hnode_iff _ _ _).mpr (hlab j),
          fun j₁ j₂ => (hedge_iff _ _ _ _).trans (hedge j₁ j₂)⟩
    · rintro ⟨wP, hwP, V₀, hdom', huniq', e', hlab', hedge'⟩
      have hV₀ : V₀ = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hV₀
      let P : Fin p → Set ℕ := fun j => { n | (wP n).2 j = true }
      have hw1 : ∀ n, (wP n).1 = w n := hwP
      have hw2 : ∀ n j, (wP n).2 j = true ↔ n ∈ P j := fun _ _ => Iff.rfl
      have hdom : T.dom.Realize w Fin.elim0 P :=
        (heval w wP P hw1 hw2 T.dom Fin.elim0).mp hdom'
      have hnode_iff : ∀ n b i,
          (T'.node n b).Realize wP ![i] Fin.elim0 ↔ (T.node n b).Realize w ![i] P :=
        fun n b i => heval w wP P hw1 hw2 (T.node n b) ![i]
      have hedge_iff : ∀ n m i j,
          (T'.edge n m).Realize wP ![i, j] Fin.elim0 ↔ (T.edge n m).Realize w ![i, j] P :=
        fun n m i j => heval w wP P hw1 hw2 (T.edge n m) ![i, j]
      refine ⟨P, hdom, ?_, ?_⟩
      · intro n i b₁ b₂ h1 h2
        exact huniq' n i b₁ b₂ ((hnode_iff n b₁ i).mpr h1) ((hnode_iff n b₂ i).mpr h2)
      · let eqv := Equiv.subtypeEquivRight
          (fun p : Fin T.copyCount × ℕ => exists_congr fun b => hnode_iff p.1 b p.2)
        refine ⟨e'.trans eqv, fun j => (hnode_iff _ _ _).mp (hlab' j),
          fun j₁ j₂ => ((hedge_iff _ _ _ _).symm).trans (hedge' j₁ j₂)⟩
  · rintro ⟨C, hC, F, ρ, ⟨T, rfl⟩, ⟨ρ', rfl⟩, rfl⟩
    have : Fintype C := Fintype.ofFinite C
    let p := Fintype.card C
    let e : C ≃ Fin p := Fintype.equivFin C
    let validAtPos : OmegaMSOFormula A 1 p :=
      OmegaMSOFormula.disjList
        ((Finset.univ : Finset (A × C)).toList.filterMap fun ac =>
          if ac ∈ ρ' then
            some (OmegaMSOFormula.and
              (OmegaMSOFormula.and (.letter ac.1 0) (.mem 0 (e ac.2)))
              (OmegaMSOFormula.conjList
                ((Finset.univ.erase ac.2).toList.map fun c' =>
                  OmegaMSOFormula.not (.mem 0 (e c')))))
          else none)
    let T' : OmegaNMSOT A B :=
      { paramCount := p
        copyCount := T.copyCount
        dom := OmegaMSOFormula.and (.all validAtPos) (substLetterByParam e T.dom)
        node := fun n b => substLetterByParam e (T.node n b)
        edge := fun n m => substLetterByParam e (T.edge n m) }
    refine ⟨T', ?_⟩
    have hvalid_iff : ∀ (w : ωSequence A) (P : Fin p → Set ℕ),
        (OmegaMSOFormula.all validAtPos).Realize w Fin.elim0 P ↔
          ∃ vseq : ωSequence C, (w, vseq) ∈ relabelingLift ρ' ∧
            ∀ n c, n ∈ P (e c) ↔ vseq n = c := by
      intro w P
      constructor
      · intro h
        rw [OmegaMSOFormula.realize_all] at h
        have hpt : ∀ n : ℕ, ∃ c : C, (w n, c) ∈ ρ' ∧ n ∈ P (e c) ∧
            ∀ c' : C, c' ≠ c → n ∉ P (e c') := by
          intro n
          have hn := h n
          simp only [validAtPos, OmegaMSOFormula.realize_disjList, List.mem_filterMap,
            Finset.mem_toList, Finset.mem_univ, true_and] at hn
          rcases hn with ⟨_, ⟨⟨a, c⟩, hac⟩, hreal⟩
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hac
          rcases hac with ⟨hρac, rfl⟩
          simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_letter,
            OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_conjList, List.mem_map,
            Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true] at hreal
          rcases hreal with ⟨⟨hwa, hmem⟩, hother⟩
          have hsn0 : Fin.snoc (α := fun _ => ℕ) Fin.elim0 n (0 : Fin 1) = n := by
            simp [Fin.snoc]
          rw [hsn0] at hwa hmem
          refine ⟨c, by rw [hwa]; exact hρac, hmem, fun c' hc' => ?_⟩
          have ho := hother _ ⟨c', hc', rfl⟩
          simpa [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_mem, hsn0] using ho
        choose vfun hvfun using hpt
        refine ⟨⟨vfun⟩, fun n => (hvfun n).1, fun n c => ?_⟩
        constructor
        · intro hmem; by_contra hne; exact (hvfun n).2.2 c (Ne.symm hne) hmem
        · intro heq; rw [← heq]; exact (hvfun n).2.1
      · rintro ⟨vseq, hvρ, hP⟩
        rw [OmegaMSOFormula.realize_all]
        intro n
        simp only [validAtPos, OmegaMSOFormula.realize_disjList, List.mem_filterMap,
          Finset.mem_toList, Finset.mem_univ, true_and]
        refine ⟨_, ⟨(w n, vseq n), by simp only [hvρ n, ↓reduceIte]; rfl⟩, ?_⟩
        have hsn0 : Fin.snoc (α := fun _ => ℕ) Fin.elim0 n (0 : Fin 1) = n := by
          simp [Fin.snoc]
        simp only [OmegaMSOFormula.realize_and, OmegaMSOFormula.realize_letter,
          OmegaMSOFormula.realize_mem, OmegaMSOFormula.realize_conjList, List.mem_map,
          Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true, hsn0]
        refine ⟨⟨trivial, (hP n (vseq n)).mpr rfl⟩, ?_⟩
        rintro _ ⟨c', hc', rfl⟩
        simp only [OmegaMSOFormula.realize_not, OmegaMSOFormula.realize_mem, hsn0]
        exact fun hmem => hc' ((hP n c').mp hmem).symm
    ext ⟨w, w'⟩
    constructor
    · rintro ⟨P, ⟨hval, hdom'⟩, huniq', e', hlab', hedge'⟩
      obtain ⟨vseq, hvρ, hP⟩ := (hvalid_iff w P).mp hval
      have hP0 : appendFin P (Fin.elim0 : Fin 0 → Set ℕ) = P := by
        ext j; simp [appendFin]
      have hdom : T.dom.Realize vseq Fin.elim0 Fin.elim0 :=
        (realize_substLetterByParam e w vseq P hP T.dom Fin.elim0 Fin.elim0).mp
          (by simpa [T', hP0] using hdom')
      have hnode_iff : ∀ n b i,
          (T'.node n b).Realize w ![i] P ↔ (T.node n b).Realize vseq ![i] Fin.elim0 :=
        fun n b i => by
          simpa [T', hP0] using realize_substLetterByParam e w vseq P hP (T.node n b) ![i] Fin.elim0
      have hedge_iff : ∀ n m i j,
          (T'.edge n m).Realize w ![i, j] P ↔ (T.edge n m).Realize vseq ![i, j] Fin.elim0 :=
        fun n m i j => by
          simpa [T', hP0] using
            realize_substLetterByParam e w vseq P hP (T.edge n m) ![i, j] Fin.elim0
      refine ⟨vseq, hvρ, Fin.elim0, hdom, ?_, ?_⟩
      · intro n i b₁ b₂ h1 h2
        exact huniq' n i b₁ b₂ ((hnode_iff n b₁ i).mpr h1) ((hnode_iff n b₂ i).mpr h2)
      · let eqv := Equiv.subtypeEquivRight
          (fun p : Fin T.copyCount × ℕ => exists_congr fun b => hnode_iff p.1 b p.2)
        refine ⟨e'.trans eqv, fun j => (hnode_iff _ _ _).mp (hlab' j),
          fun j₁ j₂ => ((hedge_iff _ _ _ _).symm).trans (hedge' j₁ j₂)⟩
    · rintro ⟨vseq, hvρ, V₀, hdom, huniq, e'', hlab, hedge⟩
      have hV₀ : V₀ = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hV₀
      let P : Fin p → Set ℕ := fun j => { n | vseq n = e.symm j }
      have hP : ∀ n c, n ∈ P (e c) ↔ vseq n = c := fun n c => by simp [P]
      have hP0 : appendFin P (Fin.elim0 : Fin 0 → Set ℕ) = P := by
        ext j; simp [appendFin]
      have hval : (OmegaMSOFormula.all validAtPos).Realize w Fin.elim0 P :=
        (hvalid_iff w P).mpr ⟨vseq, hvρ, hP⟩
      have hdom' : (substLetterByParam e T.dom).Realize w Fin.elim0 P := by
        simpa [hP0] using
          (realize_substLetterByParam e w vseq P hP T.dom Fin.elim0 Fin.elim0).mpr hdom
      have hnode_iff : ∀ n b i,
          (T'.node n b).Realize w ![i] P ↔ (T.node n b).Realize vseq ![i] Fin.elim0 :=
        fun n b i => by
          simpa [T', hP0] using realize_substLetterByParam e w vseq P hP (T.node n b) ![i] Fin.elim0
      have hedge_iff : ∀ n m i j,
          (T'.edge n m).Realize w ![i, j] P ↔ (T.edge n m).Realize vseq ![i, j] Fin.elim0 :=
        fun n m i j => by
          simpa [T', hP0] using
            realize_substLetterByParam e w vseq P hP (T.edge n m) ![i, j] Fin.elim0
      refine ⟨P, ⟨hval, hdom'⟩, ?_, ?_⟩
      · intro n i b₁ b₂ h1 h2
        exact huniq n i b₁ b₂ ((hnode_iff n b₁ i).mp h1) ((hnode_iff n b₂ i).mp h2)
      · let eqv := Equiv.subtypeEquivRight
          (fun p : Fin T.copyCount × ℕ => exists_congr fun b => (hnode_iff p.1 b p.2).symm)
        refine ⟨e''.trans eqv, fun j => (hnode_iff _ _ _).mpr (hlab j),
          fun j₁ j₂ => (hedge_iff _ _ _ _).trans (hedge j₁ j₂)⟩

end MSOTRelabeling

end Papers.arxiv_1910_09072
