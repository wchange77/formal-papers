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

public import Papers.arxiv_1910_09072.MSOTypes

/-!
# Finite Path Partitions, Feferman–Vaught Stepping, and Maximal Intervals

This helper module collects the finite-graph path decomposition, ω-word Feferman–Vaught
stepping identities, and maximal contiguous interval primitives used by `MSOTToNSST.lean` to
construct the chunk-tracking streaming ω-string transducer for an `ω-DMSOT`.

## Main definitions

* `IsValidGraph`, `graphSources`, `pathOf`: functional, injective, acyclic partial graphs on
  a finite vertex set and their maximal forward paths from in-degree-0 sources.
* `IsMaxInterval`, `omegaSlice`: maximal contiguous intervals of finite subsets of `ℕ` and the
  corresponding slices of an ω-word.

## Main results

* `IsValidGraph.pathOf_getElem_inj`: maximal paths from distinct sources are pairwise disjoint
  and duplicate-free.
* `finType_take_succ`, `finType_take_succ_old`, `finType_take_succ_new`, `omegaType_at_t`,
  `omegaType_old_and_future`, `omegaType_old_and_t`: Feferman–Vaught stepping identities.
* `exists_maxInterval_of_mem`, `omegaSlice_append`: existence and concatenation of maximal
  intervals.
-/

public section

open Set Cslib

namespace Papers.arxiv_1910_09072

universe u

/-! ### Finite Functional-Injective Acyclic Path Partitions -/

section FinitePathPartition

variable {α : Type*}

/-- Iterate a partial successor function `next` `k` times from `v`. -/
@[expose] def iterateNext (next : α → Option α) : ℕ → α → Option α
  | 0, v => some v
  | k + 1, v => (iterateNext next k v).bind next

theorem iterateNext_zero (next : α → Option α) (v : α) :
    iterateNext next 0 v = some v := rfl

theorem iterateNext_add (next : α → Option α) (j d : ℕ) (v : α) :
    iterateNext next (j + d) v = (iterateNext next j v).bind (iterateNext next d) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, iterateNext]
    cases iterateNext next j v <;> rfl
  | succ d ih =>
    rw [← Nat.add_assoc, iterateNext, ih]
    cases iterateNext next j v <;> rfl

theorem iterateNext_succ_left (next : α → Option α) (k : ℕ) (v : α) :
    iterateNext next (k + 1) v = (next v).bind (iterateNext next k) := by
  have h := iterateNext_add next 1 k v
  rw [Nat.add_comm] at h
  simpa [iterateNext] using h

/-- A finite vertex set `verts` with a partial successor `next` is a valid path-partition graph
when `next` stays in `verts`, is injective on `verts`, and has no nonempty cycles. -/
structure IsValidGraph (verts : Finset α) (next : α → Option α) : Prop where
  /-- `next` maps vertices of `verts` into `verts`. -/
  closed : ∀ v ∈ verts, ∀ w, next v = some w → w ∈ verts
  /-- `next` is injective on `verts`. -/
  inj : ∀ v₁ ∈ verts, ∀ v₂ ∈ verts, ∀ w, next v₁ = some w → next v₂ = some w → v₁ = v₂
  /-- `next` has no nonempty cycles in `verts`. -/
  acyclic : ∀ v ∈ verts, ∀ k : ℕ, 1 ≤ k → iterateNext next k v ≠ some v

theorem IsValidGraph.iterateNext_mem {verts : Finset α} {next : α → Option α}
    (hg : IsValidGraph verts next) {v : α} (hv : v ∈ verts) :
    ∀ k x, iterateNext next k v = some x → x ∈ verts := by
  intro k
  induction k with
  | zero =>
    intro x hx; simp only [iterateNext, Option.some.injEq] at hx; exact hx ▸ hv
  | succ k ih =>
    intro x hx
    simp only [iterateNext] at hx
    cases h : iterateNext next k v with
    | none => simp [h] at hx
    | some y =>
      simp only [h, Option.bind_some] at hx
      exact hg.closed y (ih y h) x hx

theorem IsValidGraph.iterateNext_ne_of_lt {verts : Finset α} {next : α → Option α}
    (hg : IsValidGraph verts next) {v x : α} (hv : v ∈ verts) {j k : ℕ} (hjk : j < k)
    (hj : iterateNext next j v = some x) (hk : iterateNext next k v = some x) : False := by
  have hsub : k = j + (k - j) := by omega
  rw [hsub, iterateNext_add, hj, Option.bind_some] at hk
  exact hg.acyclic x (hg.iterateNext_mem hv j x hj) (k - j) (by omega) hk

theorem IsValidGraph.iterateNext_card_eq_none {verts : Finset α} {next : α → Option α}
    (hg : IsValidGraph verts next) {v : α} (hv : v ∈ verts) :
    iterateNext next verts.card v = none := by
  classical
  by_contra hne
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
  have hsome : ∀ j : Fin (verts.card + 1), ∃ x ∈ verts, iterateNext next j.val v = some x := by
    intro j
    have hle : j.val ≤ verts.card := Nat.lt_succ_iff.mp j.isLt
    have hsplit : verts.card = j.val + (verts.card - j.val) := by omega
    rw [hsplit, iterateNext_add] at hy
    cases hj : iterateNext next j.val v with
    | none => simp [hj] at hy
    | some x => exact ⟨x, hg.iterateNext_mem hv j.val x hj, rfl⟩
  choose f hf_mem hf_eq using hsome
  let f' : Fin (verts.card + 1) → verts := fun j => ⟨f j, hf_mem j⟩
  have hcard : Fintype.card verts < Fintype.card (Fin (verts.card + 1)) := by simp
  obtain ⟨j₁, j₂, hne_j, heq_f⟩ := Fintype.exists_ne_map_eq_of_card_lt f' hcard
  have hf_val : f j₁ = f j₂ := congrArg Subtype.val heq_f
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_j) with hlt | hgt
  · exact hg.iterateNext_ne_of_lt hv hlt (hf_eq j₁) (hf_val ▸ hf_eq j₂)
  · exact hg.iterateNext_ne_of_lt hv hgt (hf_eq j₂) (hf_val.symm ▸ hf_eq j₁)

/-- Bounded unfolding of the forward path starting at `v`. -/
@[expose] def pathFrom (next : α → Option α) : ℕ → α → List α
  | 0, _ => []
  | n + 1, v =>
    match next v with
    | none => [v]
    | some w => v :: pathFrom next n w

theorem pathFrom_ne_nil {next : α → Option α} {n : ℕ} (hn : 0 < n) (v : α) :
    pathFrom next n v ≠ [] := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [pathFrom]
    cases next v <;> simp

theorem pathFrom_getElem_eq {next : α → Option α} :
    ∀ (n : ℕ) (v : α) (k : ℕ) (hk : k < (pathFrom next n v).length),
      iterateNext next k v = some ((pathFrom next n v)[k]'hk)
  | 0, _, _, hk => by simp [pathFrom] at hk
  | n + 1, v, k, hk => by
    cases h : next v with
    | none =>
      simp only [pathFrom, h, List.length_singleton] at hk ⊢
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    | some w =>
      cases k with
      | zero => simp [pathFrom, h, iterateNext]
      | succ k =>
        simp only [pathFrom, h, List.length_cons, Nat.add_lt_add_iff_right] at hk
        rw [iterateNext_succ_left, h, Option.bind_some]
        simpa [pathFrom, h] using pathFrom_getElem_eq n w k hk

theorem pathFrom_head {next : α → Option α} {n : ℕ} (hn : 0 < n) (v : α) :
    (pathFrom next n v).head (pathFrom_ne_nil hn v) = v := by
  have hpos : 0 < (pathFrom next n v).length := List.length_pos_iff.mpr (pathFrom_ne_nil hn v)
  have h0 := pathFrom_getElem_eq n v 0 hpos
  simp only [iterateNext, Option.some.injEq] at h0
  rw [← List.getElem_zero hpos]
  exact h0.symm

theorem pathFrom_getLast_next {next : α → Option α} :
    ∀ (n : ℕ) (v : α) (hn : 0 < n) (_ : iterateNext next n v = none),
      next ((pathFrom next n v).getLast (pathFrom_ne_nil hn v)) = none
  | 0, _, hn, _ => by omega
  | n + 1, v, _, hnone => by
    cases h : next v with
    | none => simp [pathFrom, h]
    | some w =>
      rw [iterateNext_succ_left, h, Option.bind_some] at hnone
      cases n with
      | zero => simp [iterateNext] at hnone
      | succ n' =>
        have ih := pathFrom_getLast_next (n' + 1) w (Nat.succ_pos _) hnone
        have hne : pathFrom next (n' + 1) w ≠ [] := pathFrom_ne_nil (Nat.succ_pos _) w
        have hcons : pathFrom next (n' + 1 + 1) v = v :: pathFrom next (n' + 1) w := by
          simp [pathFrom, h]
        have hlast : (pathFrom next (n' + 1 + 1) v).getLast (pathFrom_ne_nil (Nat.succ_pos _) v) =
            (pathFrom next (n' + 1) w).getLast hne := by
          have := List.getLast_cons (a := v) hne
          simpa [hcons] using this
        rw [hlast]
        exact ih

theorem pathFrom_next_succ {next : α → Option α} :
    ∀ (n : ℕ) (v : α) (k : ℕ) (hk : k + 1 < (pathFrom next n v).length),
      next ((pathFrom next n v)[k]'(by omega)) = some ((pathFrom next n v)[k + 1]'hk)
  | 0, _, _, hk => by simp [pathFrom] at hk
  | n + 1, v, k, hk => by
    cases h : next v with
    | none => simp [pathFrom, h] at hk
    | some w =>
      cases k with
      | zero =>
        simp only [pathFrom, h, List.length_cons, Nat.add_lt_add_iff_right] at hk
        have h0 : (pathFrom next n w)[0]'hk = w := by
          have := pathFrom_getElem_eq n w 0 hk
          simp only [iterateNext, Option.some.injEq] at this
          exact this.symm
        simp [pathFrom, h, h0]
      | succ k =>
        simp only [pathFrom, h, List.length_cons, Nat.add_lt_add_iff_right] at hk
        simpa [pathFrom, h] using pathFrom_next_succ n w k hk

theorem mem_pathFrom_iff {next : α → Option α} :
    ∀ (n : ℕ) (v : α) (_ : iterateNext next n v = none) (x : α),
      x ∈ pathFrom next n v ↔ ∃ k, iterateNext next k v = some x
  | 0, _, hnone, _ => by simp [iterateNext] at hnone
  | n + 1, v, hnone, x => by
    cases h : next v with
    | none =>
      simp only [pathFrom, h, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, rfl⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simpa [iterateNext] using hk.symm
        | succ k => rw [iterateNext_succ_left, h] at hk; simp at hk
    | some w =>
      rw [iterateNext_succ_left, h, Option.bind_some] at hnone
      simp only [pathFrom, h, List.mem_cons, mem_pathFrom_iff n w hnone x]
      constructor
      · rintro (rfl | ⟨k, hk⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨k + 1, by rw [iterateNext_succ_left, h, Option.bind_some]; exact hk⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => left; simpa [iterateNext] using hk.symm
        | succ k =>
          right
          rw [iterateNext_succ_left, h, Option.bind_some] at hk
          exact ⟨k, hk⟩

/-- Sources (in-degree 0 vertices) of `(verts, next)`. -/
@[expose] noncomputable def graphSources (verts : Finset α) (next : α → Option α) : Finset α :=
  let _ := Classical.propDecidable
  verts.filter fun v => ∀ u ∈ verts, next u ≠ some v

theorem mem_graphSources {verts : Finset α} {next : α → Option α} {v : α} :
    v ∈ graphSources verts next ↔ v ∈ verts ∧ ∀ u ∈ verts, next u ≠ some v := by
  classical
  simp [graphSources]

/-- The maximal forward path starting at `v` in `(verts, next)`. -/
@[expose] def pathOf (verts : Finset α) (next : α → Option α) (v : α) : List α :=
  pathFrom next verts.card v

theorem IsValidGraph.pathOf_disjoint {verts : Finset α} {next : α → Option α}
    (hg : IsValidGraph verts next) {s₁ s₂ : α}
    (hs₁ : s₁ ∈ graphSources verts next) (hs₂ : s₂ ∈ graphSources verts next)
    {k₁ k₂ : ℕ} {x : α}
    (h₁ : iterateNext next k₁ s₁ = some x) (h₂ : iterateNext next k₂ s₂ = some x) :
    s₁ = s₂ ∧ k₁ = k₂ := by
  obtain ⟨hs₁v, hs₁n⟩ := mem_graphSources.mp hs₁
  obtain ⟨hs₂v, hs₂n⟩ := mem_graphSources.mp hs₂
  induction k₁ generalizing k₂ x with
  | zero =>
    simp only [iterateNext, Option.some.injEq] at h₁
    subst h₁
    cases k₂ with
    | zero =>
      simp only [iterateNext, Option.some.injEq] at h₂
      exact ⟨h₂.symm, rfl⟩
    | succ k₂ =>
      simp only [iterateNext] at h₂
      cases hu : iterateNext next k₂ s₂ with
      | none => simp [hu] at h₂
      | some u =>
        simp only [hu, Option.bind_some] at h₂
        exact absurd h₂ (hs₁n u (hg.iterateNext_mem hs₂v k₂ u hu))
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      simp only [iterateNext, Option.some.injEq] at h₂
      subst h₂
      simp only [iterateNext] at h₁
      cases hu : iterateNext next k₁ s₁ with
      | none => simp [hu] at h₁
      | some u =>
        simp only [hu, Option.bind_some] at h₁
        exact absurd h₁ (hs₂n u (hg.iterateNext_mem hs₁v k₁ u hu))
    | succ k₂ =>
      simp only [iterateNext] at h₁ h₂
      cases hu₁ : iterateNext next k₁ s₁ with
      | none => simp [hu₁] at h₁
      | some u₁ =>
        cases hu₂ : iterateNext next k₂ s₂ with
        | none => simp [hu₂] at h₂
        | some u₂ =>
          simp only [hu₁, hu₂, Option.bind_some] at h₁ h₂
          have heq := hg.inj u₁ (hg.iterateNext_mem hs₁v k₁ u₁ hu₁)
            u₂ (hg.iterateNext_mem hs₂v k₂ u₂ hu₂) x h₁ h₂
          subst heq
          obtain ⟨hs, hk⟩ := ih hu₁ hu₂
          exact ⟨hs, congrArg Nat.succ hk⟩

theorem IsValidGraph.pathOf_getElem_inj {verts : Finset α} {next : α → Option α}
    (hg : IsValidGraph verts next) {s₁ s₂ : α}
    (hs₁ : s₁ ∈ graphSources verts next) (hs₂ : s₂ ∈ graphSources verts next)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (pathOf verts next s₁).length)
    (hi₂ : i₂ < (pathOf verts next s₂).length)
    (heq : (pathOf verts next s₁)[i₁]'hi₁ = (pathOf verts next s₂)[i₂]'hi₂) :
    s₁ = s₂ ∧ i₁ = i₂ := by
  dsimp only [pathOf] at heq
  have h1 := pathFrom_getElem_eq verts.card s₁ i₁ hi₁
  have h2 := pathFrom_getElem_eq verts.card s₂ i₂ hi₂
  rw [heq] at h1
  exact hg.pathOf_disjoint hs₁ hs₂ h1 h2

end FinitePathPartition

/-! ### Feferman–Vaught Composition Helpers on `ωSequence` -/

section FefermanVaughtHelpers

private theorem appendω_get {A : Type u} (u : List A) (w : ωSequence A) (n : ℕ) :
    (u ++ω w) n = if h : n < u.length then u[n] else w (n - u.length) := by
  induction u generalizing n with
  | nil => simp [ωSequence.appendωSequence]
  | cons a rest ih =>
    cases n with
    | zero => simp [ωSequence.appendωSequence, ωSequence.cons]
    | succ k =>
      change (rest ++ω w) k = _
      rw [ih k]
      simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
        Nat.add_sub_add_right]

theorem take_succ_eq_append {A : Type u} (w : ωSequence A) (t : ℕ) :
    w.take (t + 1) = w.take t ++ [w t] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [ωSequence.length_take] at h1
    by_cases hlt : i < t
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · have hi : i = t := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp [hi]

theorem take_appendω_drop {A : Type u} (w : ωSequence A) (t : ℕ) :
    w.take t ++ω w.drop t = w := by
  ext i
  rw [appendω_get]
  simp only [ωSequence.length_take]
  split_ifs with hlt
  · simp
  · change w (i - t + t) = w i
    congr 1; omega

theorem singleton_appendω_drop_succ {A : Type u} (w : ωSequence A) (t : ℕ) :
    [w t] ++ω w.drop (t + 1) = w.drop t := by
  ext i
  rw [appendω_get]
  cases i with
  | zero => simp [ωSequence.drop]
  | succ i =>
    simp only [List.length_singleton, Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le i)),
      ↓reduceDIte, Nat.add_sub_cancel]
    change w (i + (t + 1)) = w (i + 1 + t)
    congr 1; omega

theorem finType_take_succ {A : Type u} [Fintype A] [DecidableEq A]
    (w : ωSequence A) (q t : ℕ) :
    finType (w.take (t + 1)) q Fin.elim0 Fin.elim0 =
      compType (finType (w.take t) q Fin.elim0 Fin.elim0)
        (finType [w t] q Fin.elim0 Fin.elim0) := by
  rw [take_succ_eq_append]
  have h := finType_append (w.take t) [w t] q Fin.elim0 (fun i => Fin.elim0 i)
    Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0
  have h1 : Fin.append (Fin.elim0 : Fin 0 → ℕ)
      (fun j : Fin 0 => (w.take t).length + Fin.elim0 j) = Fin.elim0 := by
    ext i; exact Fin.elim0 i
  have h2 : restrictLeft (w.take t).length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have h3 : shiftRightFin (w.take t).length [w t].length (Fin.elim0 : Fin 0 → Set ℕ) =
      Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rwa [h1, h2, h3] at h

theorem finType_take_succ_old {A : Type u} [Fintype A] [DecidableEq A]
    (w : ωSequence A) (q t i : ℕ) (hi : i < t) :
    finType (w.take (t + 1)) q ![i] Fin.elim0 =
      compType (finType (w.take t) q ![i] Fin.elim0)
        (finType [w t] q Fin.elim0 Fin.elim0) := by
  rw [take_succ_eq_append]
  have h := finType_append (w.take t) [w t] q ![i]
    (fun r => by fin_cases r; simp [hi])
    Fin.elim0 (fun j => Fin.elim0 j) Fin.elim0
  have h1 : Fin.append ![i] (fun j : Fin 0 => (w.take t).length + Fin.elim0 j) = ![i] := by
    ext r; fin_cases r; rfl
  have h2 : restrictLeft (w.take t).length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun r => Fin.elim0 r
  have h3 : shiftRightFin (w.take t).length [w t].length (Fin.elim0 : Fin 0 → Set ℕ) =
      Fin.elim0 :=
    funext fun r => Fin.elim0 r
  rwa [h1, h2, h3] at h

theorem finType_take_succ_new {A : Type u} [Fintype A] [DecidableEq A]
    (w : ωSequence A) (q t : ℕ) :
    finType (w.take (t + 1)) q ![t] Fin.elim0 =
      compType (finType (w.take t) q Fin.elim0 Fin.elim0)
        (finType [w t] q ![0] Fin.elim0) := by
  rw [take_succ_eq_append]
  have h := finType_append (w.take t) [w t] q Fin.elim0 (fun r => Fin.elim0 r)
    ![0] (fun j => by fin_cases j; simp) Fin.elim0
  have h1 : Fin.append (Fin.elim0 : Fin 0 → ℕ)
      (fun j : Fin 1 => (w.take t).length + ![0] j) = ![t] := by
    ext r; fin_cases r; simp
  have h2 : restrictLeft (w.take t).length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun r => Fin.elim0 r
  have h3 : shiftRightFin (w.take t).length [w t].length (Fin.elim0 : Fin 0 → Set ℕ) =
      Fin.elim0 :=
    funext fun r => Fin.elim0 r
  rwa [h1, h2, h3] at h

theorem omegaType_drop_zero_eq {A : Type u} [Fintype A] [DecidableEq A]
    (w : ωSequence A) (q t : ℕ) :
    omegaType (w.drop t) q ![0] Fin.elim0 =
      compType (finType [w t] q ![0] Fin.elim0)
        (omegaType (w.drop (t + 1)) q Fin.elim0 Fin.elim0) := by
  rw [← singleton_appendω_drop_succ w t]
  have h := omegaType_appendω [w t] (w.drop (t + 1)) q ![0]
    (fun r => by fin_cases r; simp) Fin.elim0 Fin.elim0
  have h1 : Fin.append ![0] (fun j : Fin 0 => [w t].length + Fin.elim0 j) = ![0] := by
    ext r; fin_cases r; rfl
  have h2 : restrictLeft [w t].length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun r => Fin.elim0 r
  have h3 : shiftRight [w t].length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun r => Fin.elim0 r
  rwa [h1, h2, h3] at h

theorem omegaType_at_t {A : Type u} [Fintype A] [DecidableEq A]
    (w : ωSequence A) (q t : ℕ) :
    omegaType w q ![t] Fin.elim0 =
      compType (finType (w.take t) q Fin.elim0 Fin.elim0)
        (compType (finType [w t] q ![0] Fin.elim0)
          (omegaType (w.drop (t + 1)) q Fin.elim0 Fin.elim0)) := by
  rw [← omegaType_drop_zero_eq w q t]
  conv_lhs => rw [← take_appendω_drop w t]
  have h := omegaType_appendω (w.take t) (w.drop t) q Fin.elim0 (fun r => Fin.elim0 r)
    ![0] Fin.elim0
  have h1 : Fin.append (Fin.elim0 : Fin 0 → ℕ)
      (fun j : Fin 1 => (w.take t).length + ![0] j) = ![t] := by
    ext r; fin_cases r; simp
  have h2 : restrictLeft (w.take t).length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun r => Fin.elim0 r
  have h3 : shiftRight (w.take t).length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun r => Fin.elim0 r
  rwa [h1, h2, h3] at h

theorem omegaType_old_and_future {A : Type u} [Fintype A] [DecidableEq A]
    (w : ωSequence A) (q t i j : ℕ) (hi : i < t) (hj : t ≤ j) :
    omegaType w q ![i, j] Fin.elim0 =
      compType (finType (w.take t) q ![i] Fin.elim0)
        (omegaType (w.drop t) q ![j - t] Fin.elim0) := by
  conv_lhs => rw [← take_appendω_drop w t]
  have h := omegaType_appendω (w.take t) (w.drop t) q ![i]
    (fun r => by fin_cases r; simp [hi]) ![j - t] Fin.elim0
  have h1 : Fin.append ![i] (fun r : Fin 1 => (w.take t).length + ![j - t] r) = ![i, j] := by
    ext r; fin_cases r
    · rfl
    · change Fin.append ![i] (fun r : Fin 1 => (w.take t).length + ![j - t] r) (Fin.natAdd 1 0) = j
      rw [Fin.append_right]
      simp only [ωSequence.length_take, Matrix.cons_val_zero]
      omega
  have h2 : restrictLeft (w.take t).length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun r => Fin.elim0 r
  have h3 : shiftRight (w.take t).length (Fin.elim0 : Fin 0 → Set ℕ) = Fin.elim0 :=
    funext fun r => Fin.elim0 r
  rwa [h1, h2, h3] at h

theorem omegaType_old_and_t {A : Type u} [Fintype A] [DecidableEq A]
    (w : ωSequence A) (q t i : ℕ) (hi : i < t) :
    omegaType w q ![i, t] Fin.elim0 =
      compType (finType (w.take t) q ![i] Fin.elim0)
        (compType (finType [w t] q ![0] Fin.elim0)
          (omegaType (w.drop (t + 1)) q Fin.elim0 Fin.elim0)) := by
  rw [← omegaType_drop_zero_eq w q t]
  simpa using omegaType_old_and_future w q t i t hi le_rfl

end FefermanVaughtHelpers

/-! ### Maximal Contiguous Intervals of Finite Subsets of `ℕ` -/

section MaxIntervalHelpers

/-- `(lo, hi)` is a maximal contiguous interval of `I : Set ℕ`. -/
structure IsMaxInterval (I : Set ℕ) (lo hi : ℕ) : Prop where
  /-- Lower endpoint is at most upper endpoint. -/
  le : lo ≤ hi
  /-- Every index in `[lo, hi]` lies in `I`. -/
  mem : ∀ k, lo ≤ k → k ≤ hi → k ∈ I
  /-- Left maximality: either `lo = 0` or `lo - 1 ∉ I`. -/
  left_max : lo = 0 ∨ lo - 1 ∉ I
  /-- Right maximality: `hi + 1 ∉ I`. -/
  right_max : hi + 1 ∉ I

theorem IsMaxInterval.disjoint_or_eq {I : Set ℕ} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h₁ : IsMaxInterval I lo₁ hi₁) (h₂ : IsMaxInterval I lo₂ hi₂) :
    (lo₁ = lo₂ ∧ hi₁ = hi₂) ∨ hi₁ < lo₂ ∨ hi₂ < lo₁ := by
  by_cases h12 : hi₁ < lo₂
  · exact Or.inr (Or.inl h12)
  · by_cases h21 : hi₂ < lo₁
    · exact Or.inr (Or.inr h21)
    · left
      have hlo : lo₁ = lo₂ := by
        rcases lt_trichotomy lo₁ lo₂ with hlt | heq | hgt
        · exfalso
          rcases h₂.left_max with h0 | hnot
          · omega
          · exact hnot (h₁.mem (lo₂ - 1) (by omega) (by omega))
        · exact heq
        · exfalso
          rcases h₁.left_max with h0 | hnot
          · omega
          · exact hnot (h₂.mem (lo₁ - 1) (by omega) (by omega))
      have hhi : hi₁ = hi₂ := by
        rcases lt_trichotomy hi₁ hi₂ with hlt | heq | hgt
        · exfalso; exact h₁.right_max (h₂.mem (hi₁ + 1) (by omega) (by omega))
        · exact heq
        · exfalso; exact h₂.right_max (h₁.mem (hi₂ + 1) (by omega) (by omega))
      exact ⟨hlo, hhi⟩

theorem exists_maxInterval_of_mem {I : Set ℕ} (hfin : I.Finite) {k : ℕ} (hk : k ∈ I) :
    ∃ lo hi, IsMaxInterval I lo hi ∧ lo ≤ k ∧ k ≤ hi := by
  classical
  have hlo_ex : ∃ lo ≤ k, (∀ j, lo ≤ j → j ≤ k → j ∈ I) ∧ (lo = 0 ∨ lo - 1 ∉ I) := by
    induction k with
    | zero =>
      exact ⟨0, le_rfl, fun j h1 h2 => (by omega : j = 0) ▸ hk, Or.inl rfl⟩
    | succ k ih =>
      by_cases hk' : k ∈ I
      · obtain ⟨lo, hle, hmem, hmax⟩ := ih hk'
        refine ⟨lo, by omega, fun j h1 h2 => ?_, hmax⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact hk
        · exact hmem j h1 (by omega)
      · exact ⟨k + 1, le_rfl, fun j h1 h2 => (by omega : j = k + 1) ▸ hk,
          Or.inr (by simpa using hk')⟩
  obtain ⟨lo, hlo_le, hlo_mem, hlo_max⟩ := hlo_ex
  have hbdd : ∃ M : ℕ, ∀ j ∈ I, j < M := by
    refine ⟨hfin.toFinset.sup id + 1, fun j hj => ?_⟩
    have := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hj)
    change j ≤ hfin.toFinset.sup id at this
    omega
  obtain ⟨M, hM⟩ := hbdd
  have hhi_ex : ∀ d : ℕ, ∀ m : ℕ, m ∈ I → m + d ≥ M →
      ∃ hi, m ≤ hi ∧ (∀ j, m ≤ j → j ≤ hi → j ∈ I) ∧ hi + 1 ∉ I := by
    intro d
    induction d with
    | zero =>
      intro m hm hge
      exfalso; have := hM m hm; omega
    | succ d ih =>
      intro m hm hge
      by_cases hnext : m + 1 ∈ I
      · obtain ⟨hi, hle, hmem, hrmax⟩ := ih (m + 1) hnext (by omega)
        refine ⟨hi, by omega, fun j h1 h2 => ?_, hrmax⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact hm
        · exact hmem j (by omega) h2
      · exact ⟨m, le_rfl, fun j h1 h2 => (by omega : j = m) ▸ hm, hnext⟩
  obtain ⟨hi, hhi_le, hhi_mem, hhi_max⟩ := hhi_ex M k hk (by omega)
  refine ⟨lo, hi, ⟨by omega, fun j h1 h2 => ?_, hlo_max, hhi_max⟩, hlo_le, hhi_le⟩
  by_cases hjk : j ≤ k
  · exact hlo_mem j h1 hjk
  · exact hhi_mem j (by omega) h2

/-- Contiguous slice `[lo, hi]` of an ω-word `w'`. -/
@[expose] def omegaSlice {B : Type u} (w' : ωSequence B) (lo hi : ℕ) : List B :=
  (List.range (hi - lo + 1)).map fun k => w' (lo + k)

theorem omegaSlice_single {B : Type u} (w' : ωSequence B) (j : ℕ) :
    omegaSlice w' j j = [w' j] := by
  simp [omegaSlice]

theorem omegaSlice_zero {B : Type u} (w' : ωSequence B) (hi : ℕ) :
    omegaSlice w' 0 hi = w'.take (hi + 1) := by
  apply List.ext_getElem
  · simp [omegaSlice]
  · intro i h1 h2
    simp [omegaSlice]

theorem omegaSlice_append {B : Type u} (w' : ωSequence B) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b + 1 ≤ c) :
    omegaSlice w' a b ++ omegaSlice w' (b + 1) c = omegaSlice w' a c := by
  apply List.ext_getElem
  · simp only [omegaSlice, List.length_append, List.length_map, List.length_range]
    omega
  · intro i h1 h2
    simp only [omegaSlice, List.length_append, List.length_map, List.length_range] at h1 h2
    by_cases hlt : i < b - a + 1
    · rw [List.getElem_append_left (by simp [omegaSlice, hlt])]
      simp [omegaSlice]
    · rw [List.getElem_append_right (by simp [omegaSlice]; omega)]
      simp only [omegaSlice, List.length_map, List.length_range, List.getElem_map,
        List.getElem_range]
      congr 1; omega

end MaxIntervalHelpers

end Papers.arxiv_1910_09072
