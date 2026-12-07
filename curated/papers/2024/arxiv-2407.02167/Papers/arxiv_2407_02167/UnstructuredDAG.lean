module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathalie Bertrand, Pranav Ghorpade, Sasha
   Rubin, Bernhard Scholz, Pavle Subotic, "Reusable Formal Verification of DAG-based Consensus
   Protocols", arXiv:2407.02167, https://arxiv.org/abs/2407.02167. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02167.Defs


/-!
# Unreliable Unstructured DAG Construction & Witness DAG Specification

Formalization of the third reusable DAG construction building block from Sections 2.1, 2.2, 3.1,
and 3.2 (Listings 5 and 6) of Bertrand, Ghorpade, Rubin, Scholz, and Subotić,
*Reusable Formal Verification of DAG-based Consensus Protocols* (`arXiv:2407.02167`):

**Unreliable Unstructured DAG Construction and Witness DAG** (`UnrelUnstruct`): Hashgraph-style
unstructured gossip DAG with fork-free honest chains, structural `Sees` / `StronglySees`,
`witnessFrame`, `IsWitness`, and `Witness` / `witnessDAG` (Listing 5), satisfying
`StronglyseenConsistency` (Listing 6), frame-quorum degree, and Property 1
(`ConsistentCausalHistory`).

## Main definitions

* `Papers.arxiv_2407_02167.UnrelUnstructState`, `Papers.arxiv_2407_02167.unrelUnstructLTS`:
  unstructured gossip DAG LTS with fork-free honest processes and Byzantine forking.
* `Papers.arxiv_2407_02167.Sees`, `Papers.arxiv_2407_02167.StronglySees`,
  `Papers.arxiv_2407_02167.witnessFrame`, `Papers.arxiv_2407_02167.IsWitness`.
* `Papers.arxiv_2407_02167.Witness`, `Papers.arxiv_2407_02167.witnessDAG`,
  `Papers.arxiv_2407_02167.StronglyseenConsistency`.

## Main results

* `Papers.arxiv_2407_02167.unrelUnstruct_stronglyseenConsistency`: Listing 6 safety invariant
  (Hashgraph Strongly Seeing Theorem) under `3 * f < Fintype.card P`.
* `Papers.arxiv_2407_02167.stronglySees_prev_frame_quorum_of_witnessFrame_pos`: every witness
  in frame `k + 1` strongly sees frame-`k` witnesses from at least `n - f` distinct sources.
-/


public section

namespace Papers.arxiv_2407_02167

open Cslib


/-! ### Building Block 3: Unreliable Unstructured DAG Construction & Witness DAG -/

/-- State of the unreliable unstructured DAG construction specification (`main.tex:184-186`,
`main.tex:229-230`, `main.tex:417-428`, Listing 5). -/
@[ext]
structure UnrelUnstructState (P B : Type*) where
  /-- Unstructured local DAG of each process `p`. -/
  dag : P → Set (Vertex P B)
  /-- Last vertex created by each honest process `p` (forming a fork-free self-parent chain). -/
  lastCreated : P → Option (Vertex P B)

/-- Initial state of the unreliable unstructured DAG construction specification. -/
def unrelUnstructInit {P B : Type*} : UnrelUnstructState P B where
  dag := fun _ ↦ ∅
  lastCreated := fun _ ↦ none

/-- Actions of the unreliable unstructured DAG construction LTS (`main.tex:184`, `main.tex:319`,
`main.tex:335`). -/
inductive UnrelUnstructAction (P B : Type*) : Type _
  /-- Honest process `p` creates its initial (genesis) event vertex with no parents. -/
  | honestCreateGenesis (p : P) (b : B)
  /-- Honest process `p` creates a new event referencing its `lastCreated` self-parent and a
  received vertex `other ∈ dag p` (`main.tex:184`). -/
  | honestCreateEvent (p : P) (b : B) (other : Vertex P B)
  /-- Process `p` copies vertex `v` from process `q`'s local DAG (`main.tex:319`). -/
  | receive (p : P) (v : Vertex P B) (q : P)
  /-- Faulty process `p ∈ F` creates/adds a faulty-signed vertex `v` (`v.creator ∈ F`), possibly
  forking its own history (`main.tex:335`). -/
  | faultyAdd (p : P) (v : Vertex P B)

/-- Single-step transition relation for unreliable unstructured DAG construction. -/
def unrelUnstructStep {P B : Type*} [DecidableEq P]
    (F : Finset P)
    (s : UnrelUnstructState P B) (a : UnrelUnstructAction P B)
    (s' : UnrelUnstructState P B) : Prop :=
  match a with
  | .honestCreateGenesis p b =>
      p ∉ F ∧ s.lastCreated p = none ∧
      let v : Vertex P B := Vertex.mk 0 p b []
      s' = {
        dag := fun q ↦ if q = p then insert v (s.dag q) else s.dag q
        lastCreated := fun q ↦ if q = p then some v else s.lastCreated q
      }
  | .honestCreateEvent p b other =>
      p ∉ F ∧ other ∈ s.dag p ∧
      ∃ selfParent, s.lastCreated p = some selfParent ∧ selfParent ∈ s.dag p ∧
      let v : Vertex P B := Vertex.mk 0 p b [selfParent, other]
      s' = {
        dag := fun q ↦ if q = p then insert v (s.dag q) else s.dag q
        lastCreated := fun q ↦ if q = p then some v else s.lastCreated q
      }
  | .receive p v q =>
      v ∉ s.dag p ∧ v ∈ s.dag q ∧
      (∀ u ∈ v.references, u ∈ s.dag p) ∧
      s' = {
        dag := fun p' ↦ if p' = p then insert v (s.dag p') else s.dag p'
        lastCreated := s.lastCreated
      }
  | .faultyAdd p v =>
      p ∈ F ∧ v.creator ∈ F ∧
      (∀ u ∈ v.references, u ∈ s.dag p) ∧
      s' = {
        dag := fun p' ↦ if p' = p then insert v (s.dag p') else s.dag p'
        lastCreated := s.lastCreated
      }

/-- Labeled transition system (`Cslib.LTS`) for unreliable unstructured DAG construction. -/
def unrelUnstructLTS {P B : Type*} [DecidableEq P] (F : Finset P) :
    LTS (UnrelUnstructState P B) (UnrelUnstructAction P B) where
  Tr := unrelUnstructStep F

/-- Transition characterization for `unrelUnstructLTS`. -/
theorem unrelUnstructLTS_tr_iff {P B : Type*} [DecidableEq P]
    {F : Finset P} {s s' : UnrelUnstructState P B} {a : UnrelUnstructAction P B} :
    (unrelUnstructLTS F).Tr s a s' ↔ unrelUnstructStep F s a s' := Iff.rfl

/-- Characterization of `unrelUnstructStep` on `UnrelUnstructAction.honestCreateGenesis`. -/
theorem unrelUnstructStep_honestCreateGenesis_iff {P B : Type*} [DecidableEq P]
    {F : Finset P} {s s' : UnrelUnstructState P B} {p : P} {b : B} :
    unrelUnstructStep F s (.honestCreateGenesis p b) s' ↔
      p ∉ F ∧ s.lastCreated p = none ∧
      s' = {
        dag := fun q ↦ if q = p then insert (Vertex.mk 0 p b []) (s.dag q) else s.dag q
        lastCreated := fun q ↦ if q = p then some (Vertex.mk 0 p b []) else s.lastCreated q
      } := Iff.rfl

/-- Characterization of `unrelUnstructStep` on `UnrelUnstructAction.honestCreateEvent`. -/
theorem unrelUnstructStep_honestCreateEvent_iff {P B : Type*} [DecidableEq P]
    {F : Finset P} {s s' : UnrelUnstructState P B} {p : P} {b : B} {other : Vertex P B} :
    unrelUnstructStep F s (.honestCreateEvent p b other) s' ↔
      p ∉ F ∧ other ∈ s.dag p ∧
      ∃ selfParent, s.lastCreated p = some selfParent ∧ selfParent ∈ s.dag p ∧
      s' = {
        dag := fun q ↦
          if q = p then insert (Vertex.mk 0 p b [selfParent, other]) (s.dag q) else s.dag q
        lastCreated := fun q ↦
          if q = p then some (Vertex.mk 0 p b [selfParent, other]) else s.lastCreated q
      } := Iff.rfl

/-- Characterization of `unrelUnstructStep` on `UnrelUnstructAction.receive`. -/
theorem unrelUnstructStep_receive_iff {P B : Type*} [DecidableEq P]
    {F : Finset P} {s s' : UnrelUnstructState P B} {p : P} {v : Vertex P B} {q : P} :
    unrelUnstructStep F s (.receive p v q) s' ↔
      v ∉ s.dag p ∧ v ∈ s.dag q ∧
      (∀ u ∈ v.references, u ∈ s.dag p) ∧
      s' = {
        dag := fun p' ↦ if p' = p then insert v (s.dag p') else s.dag p'
        lastCreated := s.lastCreated
      } := Iff.rfl

/-- Characterization of `unrelUnstructStep` on `UnrelUnstructAction.faultyAdd`. -/
theorem unrelUnstructStep_faultyAdd_iff {P B : Type*} [DecidableEq P]
    {F : Finset P} {s s' : UnrelUnstructState P B} {p : P} {v : Vertex P B} :
    unrelUnstructStep F s (.faultyAdd p v) s' ↔
      p ∈ F ∧ v.creator ∈ F ∧
      (∀ u ∈ v.references, u ∈ s.dag p) ∧
      s' = {
        dag := fun p' ↦ if p' = p then insert v (s.dag p') else s.dag p'
        lastCreated := s.lastCreated
      } := Iff.rfl

/-- `unrelUnstructInit` has empty local DAGs. -/
@[simp] theorem unrelUnstructInit_dag {P B : Type*} (p : P) :
    (unrelUnstructInit (P := P) (B := B)).dag p = ∅ := by rfl

/-- `unrelUnstructInit` has no last-created vertices recorded. -/
@[simp] theorem unrelUnstructInit_lastCreated {P B : Type*} (p : P) :
    (unrelUnstructInit (P := P) (B := B)).lastCreated p = none := by rfl

/-- Local DAG membership is monotone along `unrelUnstructStep`. -/
theorem unrelUnstructStep_dag_mono {P B : Type*} [DecidableEq P]
    {F : Finset P} {s s' : UnrelUnstructState P B} {a : UnrelUnstructAction P B}
    (htr : unrelUnstructStep F s a s') {p : P} {v : Vertex P B}
    (hv : v ∈ s.dag p) : v ∈ s'.dag p := by
  cases a with
  | honestCreateGenesis _ _ =>
    rcases htr with ⟨_, _, rfl⟩
    dsimp only
    split_ifs
    · exact Set.mem_insert_of_mem _ hv
    · exact hv
  | honestCreateEvent _ _ _ =>
    rcases htr with ⟨_, _, _, _, _, rfl⟩
    dsimp only
    split_ifs
    · exact Set.mem_insert_of_mem _ hv
    · exact hv
  | receive _ _ _ =>
    rcases htr with ⟨_, _, _, rfl⟩
    dsimp only
    split_ifs
    · exact Set.mem_insert_of_mem _ hv
    · exact hv
  | faultyAdd _ _ =>
    rcases htr with ⟨_, _, _, rfl⟩
    dsimp only
    split_ifs
    · exact Set.mem_insert_of_mem _ hv
    · exact hv

/-- Hashgraph **seeing** relation: vertex `y` sees `x` when `x` is in `y`'s causal history and `y`
observes no fork by `x.creator` (all vertices in `y.causalHistory` created by `x.creator` are
comparable under causal ancestry). -/
@[expose] def Sees {P B : Type*} [DecidableEq P] [DecidableEq B] (y x : Vertex P B) : Prop :=
  x ∈ y.causalHistory ∧
    ∀ z₁ ∈ y.causalHistory, ∀ z₂ ∈ y.causalHistory,
      z₁.creator = x.creator → z₂.creator = x.creator →
      z₁ ∈ z₂.causalHistory ∨ z₂ ∈ z₁.causalHistory

instance {P B : Type*} [DecidableEq P] [DecidableEq B] : DecidableRel (Sees (P := P) (B := B)) :=
  fun y x ↦ by
    unfold Sees
    infer_instance

/-- Hashgraph **strongly seeing** relation: vertex `y` strongly sees `x` when there are vertices in
`y.causalHistory` from at least `n - f` distinct creators that each see `x`. -/
@[expose] def StronglySees {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (y x : Vertex P B) : Prop :=
  Fintype.card P - f ≤
    (Finset.univ.filter fun w : P ↦ ∃ z ∈ y.causalHistory, z.creator = w ∧ Sees z x).card

instance {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B] (f : ℕ) :
    DecidableRel (StronglySees (P := P) (B := B) f) :=
  fun y x ↦ by
    unfold StronglySees
    infer_instance

/-- Upward monotonicity of `StronglySees` along causal ancestry. -/
theorem StronglySees.mono {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {f : ℕ} {u v x : Vertex P B}
    (huv : u ∈ v.causalHistory) (hss : StronglySees f u x) :
    StronglySees f v x := by
  refine le_trans hss (Finset.card_le_card fun w hw ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with ⟨z, hz, hzc, hzs⟩
  exact ⟨z, Vertex.mem_causalHistory_trans huv hz, hzc, hzs⟩

/-- Fuelled helper for computing `witnessFrame` by structural recursion on fuel `n`. -/
def witnessFrameFuel {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) : ℕ → Vertex P B → ℕ
  | 0, _ => 0
  | n + 1, v =>
    match v.references with
    | [] => 0
    | _ :: _ =>
      let m := (v.references.map (witnessFrameFuel f n)).foldr max 0
      let qc := Finset.univ.filter fun w : P ↦
        ∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧ witnessFrameFuel f n u = m ∧
          (∀ z ∈ u.causalHistory, z ≠ u → z.creator = w → witnessFrameFuel f n z < m) ∧
          StronglySees f v u
      if Fintype.card P - f ≤ qc.card then m + 1 else m

/-- Structural Hashgraph frame (round) number of a vertex `v` computed purely from `v`'s causal
history: `0` if `v` has no references; otherwise `m + 1` where `m` is the maximum frame among
`v.references` if `v` strongly sees frame-`m` witnesses from at least `n - f` distinct creators,
and `m` otherwise. -/
def witnessFrame {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (v : Vertex P B) : ℕ :=
  witnessFrameFuel f v.size v

/-- A vertex `v` is a Hashgraph **witness** if no strict ancestor created by `v.creator` has
frame greater than or equal to `witnessFrame f v` (equivalently, `v` is the first event by
`v.creator` in its frame). -/
@[expose] def IsWitness {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (v : Vertex P B) : Prop :=
  ∀ u ∈ v.causalHistory, u ≠ v → u.creator = v.creator → witnessFrame f u < witnessFrame f v

instance {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B] (f : ℕ) :
    DecidablePred (IsWitness (P := P) (B := B) f) :=
  fun v ↦ by
    unfold IsWitness
    infer_instance

private theorem witnessFrameFuel_eq_of_le {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) : ∀ n k (v : Vertex P B), v.size ≤ n → n ≤ k →
      witnessFrameFuel f n v = witnessFrameFuel f k v
  | 0, _, v, hsz, _ => absurd (le_trans v.one_le_size hsz) (by omega)
  | n + 1, k, v, hsz, hnk => by
    cases k with
    | zero => omega
    | succ k' =>
      have hnk' : n ≤ k' := Nat.le_of_succ_le_succ hnk
      simp only [witnessFrameFuel]
      cases hrefs : v.references with
      | nil => rfl
      | cons hd tl =>
        have hmap : v.references.map (witnessFrameFuel f n) =
            v.references.map (witnessFrameFuel f k') := by
          refine List.map_congr_left fun u hu ↦ ?_
          have hlt : u.size < v.size := Vertex.size_lt_of_mem_references hu
          exact witnessFrameFuel_eq_of_le f n k' u (by omega) hnk'
        rw [hrefs] at hmap
        have hm : ((hd :: tl).map (witnessFrameFuel f n)).foldr max 0 =
            ((hd :: tl).map (witnessFrameFuel f k')).foldr max 0 := by rw [hmap]
        have hqc :
            (Finset.univ.filter fun w : P ↦
              ∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧
                witnessFrameFuel f n u = ((hd :: tl).map (witnessFrameFuel f n)).foldr max 0 ∧
                (∀ z ∈ u.causalHistory, z ≠ u → z.creator = w →
                  witnessFrameFuel f n z < ((hd :: tl).map (witnessFrameFuel f n)).foldr max 0) ∧
                StronglySees f v u) =
            (Finset.univ.filter fun w : P ↦
              ∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧
                witnessFrameFuel f k' u = ((hd :: tl).map (witnessFrameFuel f k')).foldr max 0 ∧
                (∀ z ∈ u.causalHistory, z ≠ u → z.creator = w →
                  witnessFrameFuel f k' z < ((hd :: tl).map (witnessFrameFuel f k')).foldr max 0) ∧
                StronglySees f v u) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm]
          refine exists_congr fun u ↦ and_congr_right fun hu ↦ and_congr_right fun hne ↦ ?_
          have hult : u.size < v.size := Vertex.size_lt_of_mem_causalHistory_ne hu hne
          have hu_eq : witnessFrameFuel f n u = witnessFrameFuel f k' u :=
            witnessFrameFuel_eq_of_le f n k' u (by omega) hnk'
          rw [hu_eq]
          refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
          refine forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_
          have hzle : z.size ≤ u.size := Vertex.size_le_of_mem_causalHistory hz
          have hz_eq : witnessFrameFuel f n z = witnessFrameFuel f k' z :=
            witnessFrameFuel_eq_of_le f n k' z (by omega) hnk'
          rw [hz_eq]
        dsimp only
        rw [hqc, hm]

/-- Unfolding equation for `witnessFrame` on a vertex with non-empty references. -/
theorem witnessFrame_eq_of_references_ne_nil
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) {v : Vertex P B} (hne : v.references ≠ []) :
    let m := (v.references.map (witnessFrame f)).foldr max 0
    let qc := Finset.univ.filter fun w : P ↦
      ∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧ witnessFrame f u = m ∧
        IsWitness f u ∧ StronglySees f v u
    witnessFrame f v = if Fintype.card P - f ≤ qc.card then m + 1 else m := by
  have hpos : 1 ≤ v.size := v.one_le_size
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v.size ≠ 0)
  dsimp only
  unfold witnessFrame
  rw [hn]
  simp only [witnessFrameFuel]
  cases hrefs : v.references with
  | nil => exact absurd hrefs hne
  | cons hd tl =>
    have hmap : v.references.map (witnessFrameFuel f n) =
        v.references.map (fun u ↦ witnessFrameFuel f u.size u) := by
      refine List.map_congr_left fun u hu ↦ ?_
      have hlt : u.size < v.size := Vertex.size_lt_of_mem_references hu
      exact (witnessFrameFuel_eq_of_le f u.size n u le_rfl (by omega)).symm
    have hmap' : (hd :: tl).map (witnessFrameFuel f n) =
        (hd :: tl).map (fun u ↦ witnessFrameFuel f u.size u) := by
      simpa [hrefs] using hmap
    have hqc :
        (Finset.univ.filter fun w : P ↦
          ∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧
            witnessFrameFuel f n u = ((hd :: tl).map (witnessFrameFuel f n)).foldr max 0 ∧
            (∀ z ∈ u.causalHistory, z ≠ u → z.creator = w →
              witnessFrameFuel f n z < ((hd :: tl).map (witnessFrameFuel f n)).foldr max 0) ∧
            StronglySees f v u) =
        (Finset.univ.filter fun w : P ↦
          ∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧
            witnessFrameFuel f u.size u =
              ((hd :: tl).map (fun u ↦ witnessFrameFuel f u.size u)).foldr max 0 ∧
            IsWitness f u ∧ StronglySees f v u) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmap']
      refine exists_congr fun u ↦ and_congr_right fun hu ↦ and_congr_right fun hne_uv ↦
        and_congr_right fun huc ↦ ?_
      have hult : u.size < v.size := Vertex.size_lt_of_mem_causalHistory_ne hu hne_uv
      have hu_eq : witnessFrameFuel f n u = witnessFrameFuel f u.size u :=
        (witnessFrameFuel_eq_of_le f u.size n u le_rfl (by omega)).symm
      rw [hu_eq]
      refine and_congr_right fun huf ↦ and_congr_left fun _ ↦ ?_
      simp only [IsWitness, witnessFrame, huf, huc]
      refine forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_
      have hzle : z.size ≤ u.size := Vertex.size_le_of_mem_causalHistory hz
      have hz_eq : witnessFrameFuel f n z = witnessFrameFuel f z.size z :=
        (witnessFrameFuel_eq_of_le f z.size n z le_rfl (by omega)).symm
      rw [hz_eq]
    dsimp only
    rw [hqc, hmap']

/-- A vertex with no references has `witnessFrame = 0`. -/
theorem witnessFrame_eq_zero_of_references_nil
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) {v : Vertex P B} (hnil : v.references = []) :
    witnessFrame f v = 0 := by
  have hpos : 1 ≤ v.size := v.one_le_size
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v.size ≠ 0)
  simp [witnessFrame, hn, witnessFrameFuel, hnil]

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem exists_eq_foldr_max {l : List ℕ} (hl : l ≠ []) : ∃ x ∈ l, x = l.foldr max 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self, by simp⟩
    | cons b bs =>
      obtain ⟨x, hx, hxeq⟩ := ih (List.cons_ne_nil _ _)
      have hfold : List.foldr max 0 (a :: b :: bs) = max a (List.foldr max 0 (b :: bs)) := rfl
      rw [hfold]
      rcases le_total a (List.foldr max 0 (b :: bs)) with hle | hle
      · rw [max_eq_right hle]
        exact ⟨x, List.mem_cons_of_mem _ hx, hxeq⟩
      · rw [max_eq_left hle]
        exact ⟨a, List.mem_cons_self, rfl⟩

/-- `witnessFrame` is weakly increasing along direct references. -/
theorem witnessFrame_le_of_mem_references {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) {v u : Vertex P B} (hu : u ∈ v.references) :
    witnessFrame f u ≤ witnessFrame f v := by
  have hne : v.references ≠ [] := by intro h; rw [h] at hu; cases hu
  rw [witnessFrame_eq_of_references_ne_nil f hne]
  have hle : witnessFrame f u ≤ (v.references.map (witnessFrame f)).foldr max 0 :=
    le_foldr_max (List.mem_map.2 ⟨u, hu, rfl⟩)
  split_ifs
  · omega
  · exact hle

/-- `witnessFrame` is weakly monotone along causal histories (`u ∈ v.causalHistory`). -/
theorem witnessFrame_le_of_mem_causalHistory
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) {v u : Vertex P B} (hu : u ∈ v.causalHistory) :
    witnessFrame f u ≤ witnessFrame f v := by
  induction hsz : v.size using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    rcases Vertex.mem_causalHistory_cases hu with rfl | ⟨w, hw, huw⟩
    · exact le_rfl
    · exact le_trans (ih w.size (hsz ▸ Vertex.size_lt_of_mem_references hw) huw rfl)
        (witnessFrame_le_of_mem_references f hw)

/-- Every vertex `v` of positive `witnessFrame f v = k + 1` strongly sees frame-`k` witnesses from
at least `n - f` distinct creators. -/
theorem stronglySees_prev_frame_quorum_of_witnessFrame_pos
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (v : Vertex P B) (k : ℕ) (hvf : witnessFrame f v = k + 1) :
    Fintype.card P - f ≤
      (Finset.univ.filter fun w : P ↦
        ∃ u ∈ v.causalHistory, u.creator = w ∧ witnessFrame f u = k ∧
          IsWitness f u ∧ StronglySees f v u).card := by
  induction hsz : v.size using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hnil : v.references = []
    · rw [witnessFrame_eq_zero_of_references_nil f hnil] at hvf
      cases hvf
    · have hvf' := hvf
      rw [witnessFrame_eq_of_references_ne_nil f hnil] at hvf'
      set m := (v.references.map (witnessFrame f)).foldr max 0
      set qc := Finset.univ.filter fun w : P ↦
        ∃ u ∈ v.causalHistory, u ≠ v ∧ u.creator = w ∧ witnessFrame f u = m ∧
          IsWitness f u ∧ StronglySees f v u
      by_cases hq : Fintype.card P - f ≤ qc.card
      · simp only [hq, ↓reduceIte] at hvf'
        have hmk : m = k := Nat.succ.inj hvf'
        refine le_trans hq (Finset.card_le_card fun w hw ↦ ?_)
        simp only [qc, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rcases hw with ⟨u, hu, _, huc, huf, huw, huss⟩
        exact ⟨u, hu, huc, hmk ▸ huf, huw, huss⟩
      · simp only [hq, ↓reduceIte] at hvf'
        have hne_list : v.references.map (witnessFrame f) ≠ [] := by
          intro h; exact hnil (List.map_eq_nil_iff.1 h)
        obtain ⟨x, hx_mem, hxeq⟩ := exists_eq_foldr_max hne_list
        rcases List.mem_map.1 hx_mem with ⟨u, hu, rfl⟩
        have huf : witnessFrame f u = k + 1 := hxeq.trans hvf'
        have hlt : u.size < n := hsz ▸ Vertex.size_lt_of_mem_references hu
        have ih_u := ih u.size hlt u huf rfl
        have huv : u ∈ v.causalHistory := Vertex.mem_causalHistory_of_mem_references hu
        refine le_trans ih_u (Finset.card_le_card fun w hw ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rcases hw with ⟨x', hx', hxc, hxf, hxw, hxss⟩
        exact ⟨x', Vertex.mem_causalHistory_trans huv hx', hxc, hxf, hxw, hxss.mono huv⟩

/-- **Listing 5 `Witness`** (`main.tex:419`):
a witness node in the structured witness DAG carrying its `source` process, `frame` number, and
underlying unstructured `vertex`. Its `stronglysees` set is exposed by `Witness.stronglysees`. -/
@[ext]
structure Witness (P B : Type*) where
  /-- Creator process of the witness vertex (`source`). -/
  source : P
  /-- Structural frame number of the witness (`frame`). -/
  frame : ℕ
  /-- Underlying vertex in the unstructured DAG (`vertex`). -/
  vertex : Vertex P B
  deriving DecidableEq

/-- Construct the canonical `Witness` corresponding to a vertex `v`. -/
def Witness.ofVertex {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (v : Vertex P B) : Witness P B where
  source := v.creator
  frame := witnessFrame f v
  vertex := v

@[simp] theorem Witness.ofVertex_source {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (v : Vertex P B) : (Witness.ofVertex f v).source = v.creator := by rfl

@[simp] theorem Witness.ofVertex_frame {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (v : Vertex P B) : (Witness.ofVertex f v).frame = witnessFrame f v := by rfl

@[simp] theorem Witness.ofVertex_vertex {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (v : Vertex P B) : (Witness.ofVertex f v).vertex = v := by rfl

/-- The finite set of witnesses strongly seen by witness `w` (Listing 5 `stronglysees`,
`main.tex:419`, Listing 6 `s.stronglysee`, `main.tex:451`). -/
def Witness.stronglysees {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (f : ℕ) (w : Witness P B) : Finset (Witness P B) :=
  (w.vertex.causalHistory.filter fun u ↦ IsWitness f u ∧ StronglySees f w.vertex u).image
    (Witness.ofVertex f)

/-- Membership characterization for `Witness.stronglysees`. -/
theorem Witness.mem_stronglysees_iff {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {f : ℕ} {w a : Witness P B} :
    a ∈ w.stronglysees f ↔
      a.vertex ∈ w.vertex.causalHistory ∧
      IsWitness f a.vertex ∧
      StronglySees f w.vertex a.vertex ∧
      a = Witness.ofVertex f a.vertex := by
  simp only [Witness.stronglysees, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨u, ⟨hu_ch, hu_wit, hu_ss⟩, rfl⟩
    exact ⟨hu_ch, hu_wit, hu_ss, rfl⟩
  · rintro ⟨hch, hwit, hss, ha⟩
    exact ⟨a.vertex, ⟨hch, hwit, hss⟩, ha.symm⟩

/-- **Listing 5 `witnessDAG`** (`main.tex:421`):
structured witness DAG derived from an unstructured local DAG, indexed by `(p, frame, source)`. -/
def witnessDAG {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (dag : P → Set (Vertex P B)) (f : ℕ) (p : P) (r : ℕ) (o : P) : Set (Witness P B) :=
  {w | w.vertex ∈ dag p ∧ IsWitness f w.vertex ∧ w = Witness.ofVertex f w.vertex ∧
    w.frame = r ∧ w.source = o}

/-- Membership characterization for `witnessDAG`. -/
theorem mem_witnessDAG_iff {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {dag : P → Set (Vertex P B)} {f : ℕ} {p : P} {r : ℕ} {o : P} {w : Witness P B} :
    w ∈ witnessDAG dag f p r o ↔
      w.vertex ∈ dag p ∧ IsWitness f w.vertex ∧ w = Witness.ofVertex f w.vertex ∧
        w.frame = r ∧ w.source = o := Iff.rfl

/-- **Listing 6 `StronglyseenConsistency`** (`main.tex:446-452`):
for any two correct processes `p, q ∉ F`, any witnesses `s ∈ witnessDAG q` and `l ∈ witnessDAG p`,
and any `a ∈ s.stronglysees` and `e ∈ l.stronglysees`, if `a.frame = e.frame` and
`a.source = e.source`, then `a = e`. -/
def StronglyseenConsistency {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    (F : Finset P) (f : ℕ) (dag : P → Set (Vertex P B)) : Prop :=
  ∀ p q, p ∉ F → q ∉ F → ∀ s l,
    s ∈ witnessDAG dag f q s.frame s.source →
    l ∈ witnessDAG dag f p l.frame l.source →
    ∀ a ∈ s.stronglysees f, ∀ e ∈ l.stronglysees f,
      a.frame = e.frame → a.source = e.source → a = e

/-- Elimination lemma for `StronglyseenConsistency`. -/
theorem StronglyseenConsistency.eq_of_mem {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ} {dag : P → Set (Vertex P B)}
    (hSC : StronglyseenConsistency F f dag)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {s l a e : Witness P B}
    (hs : s ∈ witnessDAG dag f q s.frame s.source)
    (hl : l ∈ witnessDAG dag f p l.frame l.source)
    (ha : a ∈ s.stronglysees f) (he : e ∈ l.stronglysees f)
    (hf : a.frame = e.frame) (hsrc : a.source = e.source) : a = e :=
  hSC p q hp hq s l hs hl a ha e he hf hsrc

/-- Inductive invariant for unreliable unstructured DAG construction: every local DAG is
downward-closed, and all vertices created by any honest process `w ∉ F` lie on a single linearly
ordered chain bounded above by `lastCreated w`. -/
structure UnrelUnstructInv {P B : Type*} [DecidableEq P] [DecidableEq B]
    (F : Finset P) (s : UnrelUnstructState P B) : Prop where
  /-- Every local DAG is downward-closed under references. -/
  closed : ∀ p, Vertex.DownwardClosed (s.dag p)
  /-- Every vertex in any local DAG with honest creator `w ∉ F` lies in the causal history of
  `lastCreated w`. -/
  honest_below_last : ∀ p, ∀ v ∈ s.dag p, v.creator ∉ F →
    ∃ last, s.lastCreated v.creator = some last ∧ v ∈ last.causalHistory
  /-- `lastCreated w` belongs to `s.dag w` whenever present. -/
  last_mem : ∀ w last, s.lastCreated w = some last → last ∈ s.dag w
  /-- Every two vertices in `s.dag p` and `s.dag q` created by the same honest process `w ∉ F`
  are causally comparable (honest processes never fork). -/
  honest_no_fork : ∀ p q, ∀ z₁ ∈ s.dag p, ∀ z₂ ∈ s.dag q,
    z₁.creator ∉ F → z₁.creator = z₂.creator →
    z₁ ∈ z₂.causalHistory ∨ z₂ ∈ z₁.causalHistory

/-- The initial unreliable unstructured DAG state satisfies `UnrelUnstructInv`. -/
theorem unrelUnstructInv_init {P B : Type*} [DecidableEq P] [DecidableEq B] (F : Finset P) :
    UnrelUnstructInv F (unrelUnstructInit (P := P) (B := B)) where
  closed _ := Vertex.DownwardClosed.mk fun _ hv _ _ ↦ False.elim hv
  honest_below_last _ _ hv := False.elim hv
  last_mem _ _ h := by simp [unrelUnstructInit] at h
  honest_no_fork _ _ _ hz₁ := False.elim hz₁

/-- `UnrelUnstructInv` is a single-step transition invariant of `unrelUnstructLTS`. -/
theorem unrelUnstructInv_trInv {P B : Type*} [DecidableEq P] [DecidableEq B] (F : Finset P) :
    (unrelUnstructLTS (B := B) F).TrInv (UnrelUnstructInv F) := by
  intro s a s' htr hinv
  cases a with
  | honestCreateGenesis p b =>
    rcases htr with ⟨hpF, hnone, rfl⟩
    let v : Vertex P B := Vertex.mk 0 p b []
    have hno_old : ∀ q, ∀ z ∈ s.dag q, z.creator ≠ p := by
      intro q z hz hzc
      obtain ⟨last, hlast, _⟩ := hinv.honest_below_last q z hz (hzc.symm ▸ hpF)
      rw [hzc, hnone] at hlast
      cases hlast
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q
      refine Vertex.DownwardClosed.mk fun w hw u hu ↦ ?_
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte, Set.mem_insert_iff] at hw ⊢
        rcases hw with rfl | hw_old
        · cases hu
        · exact Or.inr ((hinv.closed q).mem_of_mem_references hw_old hu)
      · simp only [hqp, ↓reduceIte] at hw ⊢
        exact (hinv.closed q).mem_of_mem_references hw hu
    · intro q w hw hwc
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · exact ⟨v, by simp [v], Vertex.self_mem_causalHistory v⟩
        · have hne : w.creator ≠ q := hno_old q w hw_old
          obtain ⟨last, hlast, hch⟩ := hinv.honest_below_last q w hw_old hwc
          exact ⟨last, by simp [hne, hlast], hch⟩
      · simp only [hqp, ↓reduceIte] at hw
        have hne : w.creator ≠ p := hno_old q w hw
        obtain ⟨last, hlast, hch⟩ := hinv.honest_below_last q w hw hwc
        exact ⟨last, by simp [hne, hlast], hch⟩
    · intro w last hlast
      by_cases hwp : w = p
      · subst hwp
        simp only [↓reduceIte, Option.some.injEq] at hlast
        subst hlast
        simp
      · simp only [hwp, ↓reduceIte] at hlast ⊢
        exact hinv.last_mem w last hlast
    · intro p₁ p₂ z₁ hz₁ z₂ hz₂ hz₁F hceq
      have hmem : ∀ q z, z ∈ (if q = p then insert v (s.dag q) else s.dag q) →
          z = v ∨ z ∈ s.dag q := by
        intro q z hz
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte, Set.mem_insert_iff] at hz; exact hz
        · simp only [hqp, ↓reduceIte] at hz; exact Or.inr hz
      rcases hmem p₁ z₁ hz₁ with rfl | hz₁_old <;>
        rcases hmem p₂ z₂ hz₂ with rfl | hz₂_old
      · exact Or.inl (Vertex.self_mem_causalHistory _)
      · exact absurd hceq.symm (hno_old p₂ z₂ hz₂_old)
      · exact absurd hceq (hno_old p₁ z₁ hz₁_old)
      · exact hinv.honest_no_fork p₁ p₂ z₁ hz₁_old z₂ hz₂_old hz₁F hceq
  | honestCreateEvent p b other =>
    rcases htr with ⟨hpF, hother, selfParent, hlast_p, hsp_mem, rfl⟩
    let v : Vertex P B := Vertex.mk 0 p b [selfParent, other]
    have hsp_in_v : selfParent ∈ v.causalHistory :=
      Vertex.mem_causalHistory_of_mem_references (by simp [v])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q
      refine Vertex.DownwardClosed.mk fun w hw u hu ↦ ?_
      by_cases hqp : q = p
      · subst hqp
        simp only [↓reduceIte, Set.mem_insert_iff] at hw ⊢
        rcases hw with rfl | hw_old
        · simp only [Vertex.references_mk, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact Or.inr hsp_mem
          · exact Or.inr hother
        · exact Or.inr ((hinv.closed q).mem_of_mem_references hw_old hu)
      · simp only [hqp, ↓reduceIte] at hw ⊢
        exact (hinv.closed q).mem_of_mem_references hw hu
    · intro q w hw hwc
      have hmem : w = v ∨ w ∈ s.dag q := by
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte, Set.mem_insert_iff] at hw; exact hw
        · simp only [hqp, ↓reduceIte] at hw; exact Or.inr hw
      rcases hmem with rfl | hw_old
      · exact ⟨v, by simp [v], Vertex.self_mem_causalHistory v⟩
      · obtain ⟨last, hlast, hch⟩ := hinv.honest_below_last q w hw_old hwc
        by_cases hwp : w.creator = p
        · rw [hwp, hlast_p, Option.some.injEq] at hlast
          subst hlast
          exact ⟨v, by simp [hwp, v], Vertex.mem_causalHistory_trans hsp_in_v hch⟩
        · exact ⟨last, by simp [hwp, hlast], hch⟩
    · intro w last hlast
      by_cases hwp : w = p
      · subst hwp
        simp only [↓reduceIte, Option.some.injEq] at hlast
        subst hlast
        simp
      · simp only [hwp, ↓reduceIte] at hlast ⊢
        exact hinv.last_mem w last hlast
    · intro p₁ p₂ z₁ hz₁ z₂ hz₂ hz₁F hceq
      have hmem : ∀ q z, z ∈ (if q = p then insert v (s.dag q) else s.dag q) →
          z = v ∨ z ∈ s.dag q := by
        intro q z hz
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte, Set.mem_insert_iff] at hz; exact hz
        · simp only [hqp, ↓reduceIte] at hz; exact Or.inr hz
      rcases hmem p₁ z₁ hz₁ with rfl | hz₁_old <;>
        rcases hmem p₂ z₂ hz₂ with rfl | hz₂_old
      · exact Or.inl (Vertex.self_mem_causalHistory _)
      · obtain ⟨last, hlast, hch⟩ := hinv.honest_below_last p₂ z₂ hz₂_old (hceq ▸ hz₁F)
        have hzc : z₂.creator = p := hceq.symm
        rw [hzc, hlast_p, Option.some.injEq] at hlast
        subst hlast
        exact Or.inr (Vertex.mem_causalHistory_trans hsp_in_v hch)
      · obtain ⟨last, hlast, hch⟩ := hinv.honest_below_last p₁ z₁ hz₁_old hz₁F
        have hzc : z₁.creator = p := hceq
        rw [hzc, hlast_p, Option.some.injEq] at hlast
        subst hlast
        exact Or.inl (Vertex.mem_causalHistory_trans hsp_in_v hch)
      · exact hinv.honest_no_fork p₁ p₂ z₁ hz₁_old z₂ hz₂_old hz₁F hceq
  | receive p v q =>
    rcases htr with ⟨_, hvq, hrefs, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p'
      refine Vertex.DownwardClosed.mk fun w hw u hu ↦ ?_
      by_cases hpp : p' = p
      · subst hpp
        simp only [↓reduceIte, Set.mem_insert_iff] at hw ⊢
        rcases hw with rfl | hw_old
        · exact Or.inr (hrefs u hu)
        · exact Or.inr ((hinv.closed p').mem_of_mem_references hw_old hu)
      · simp only [hpp, ↓reduceIte] at hw ⊢
        exact (hinv.closed p').mem_of_mem_references hw hu
    · intro p' w hw hwc
      by_cases hpp : p' = p
      · subst hpp
        simp only [↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · exact hinv.honest_below_last q w hvq hwc
        · exact hinv.honest_below_last p' w hw_old hwc
      · simp only [hpp, ↓reduceIte] at hw
        exact hinv.honest_below_last p' w hw hwc
    · intro w last hlast
      by_cases hwp : w = p
      · subst hwp; simp [hinv.last_mem w last hlast]
      · simp [hwp, hinv.last_mem w last hlast]
    · intro p₁ p₂ z₁ hz₁ z₂ hz₂ hz₁F hceq
      have hmem : ∀ r z, z ∈ (if r = p then insert v (s.dag r) else s.dag r) →
          ∃ r', z ∈ s.dag r' := by
        intro r z hz
        by_cases hrp : r = p
        · subst hrp
          simp only [↓reduceIte, Set.mem_insert_iff] at hz
          rcases hz with rfl | hz_old
          · exact ⟨q, hvq⟩
          · exact ⟨r, hz_old⟩
        · simp only [hrp, ↓reduceIte] at hz
          exact ⟨r, hz⟩
      obtain ⟨r₁, hr₁⟩ := hmem p₁ z₁ hz₁
      obtain ⟨r₂, hr₂⟩ := hmem p₂ z₂ hz₂
      exact hinv.honest_no_fork r₁ r₂ z₁ hr₁ z₂ hr₂ hz₁F hceq
  | faultyAdd p v =>
    rcases htr with ⟨_, hvcF, hrefs, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p'
      refine Vertex.DownwardClosed.mk fun w hw u hu ↦ ?_
      by_cases hpp : p' = p
      · subst hpp
        simp only [↓reduceIte, Set.mem_insert_iff] at hw ⊢
        rcases hw with rfl | hw_old
        · exact Or.inr (hrefs u hu)
        · exact Or.inr ((hinv.closed p').mem_of_mem_references hw_old hu)
      · simp only [hpp, ↓reduceIte] at hw ⊢
        exact (hinv.closed p').mem_of_mem_references hw hu
    · intro p' w hw hwc
      by_cases hpp : p' = p
      · subst hpp
        simp only [↓reduceIte, Set.mem_insert_iff] at hw
        rcases hw with rfl | hw_old
        · exact absurd hvcF hwc
        · exact hinv.honest_below_last p' w hw_old hwc
      · simp only [hpp, ↓reduceIte] at hw
        exact hinv.honest_below_last p' w hw hwc
    · intro w last hlast
      by_cases hwp : w = p
      · subst hwp; simp [hinv.last_mem w last hlast]
      · simp [hwp, hinv.last_mem w last hlast]
    · intro p₁ p₂ z₁ hz₁ z₂ hz₂ hz₁F hceq
      have hmem : ∀ r z, z ∈ (if r = p then insert v (s.dag r) else s.dag r) →
          z.creator ∉ F → z ∈ s.dag r := by
        intro r z hz hzF
        by_cases hrp : r = p
        · subst hrp
          simp only [↓reduceIte, Set.mem_insert_iff] at hz
          rcases hz with rfl | hz_old
          · exact absurd hvcF hzF
          · exact hz_old
        · simp only [hrp, ↓reduceIte] at hz
          exact hz
      exact hinv.honest_no_fork p₁ p₂ z₁ (hmem p₁ z₁ hz₁ hz₁F)
        z₂ (hmem p₂ z₂ hz₂ (hceq ▸ hz₁F)) hz₁F hceq

/-- Every reachable state of `unrelUnstructLTS` satisfies `UnrelUnstructInv`. -/
theorem unrelUnstruct_reachable_inv {P B : Type*} [DecidableEq P] [DecidableEq B]
    (F : Finset P) {s : UnrelUnstructState P B}
    (hr : ReachableFrom (unrelUnstructLTS (B := B) F) (· = unrelUnstructInit) s) :
    UnrelUnstructInv F s :=
  hr.invariant (fun _ h ↦ h ▸ unrelUnstructInv_init F) (unrelUnstructInv_trInv F)

/-- `UnrelUnstructInv` directly implies `StronglyseenConsistency` under `3 * f < n` and
`F.card ≤ f`. -/
theorem UnrelUnstructInv.stronglyseenConsistency
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s : UnrelUnstructState P B} (hinv : UnrelUnstructInv F s) :
    StronglyseenConsistency F f s.dag := by
  intro p q _ _ ws wl hws hwl a ha e he hfeq hseq
  rcases hws with ⟨hws_dag, _, _, _, _⟩
  rcases hwl with ⟨hwl_dag, _, _, _, _⟩
  rcases (Witness.mem_stronglysees_iff.1 ha) with ⟨_, ha_wit, ha_ss, ha_of⟩
  rcases (Witness.mem_stronglysees_iff.1 he) with ⟨_, he_wit, he_ss, he_of⟩
  obtain ⟨w, hw_inter, hwF⟩ := quorum_inter_honest hthresh hF ha_ss he_ss
  rw [Finset.mem_inter] at hw_inter
  have hw₁ : ∃ z ∈ ws.vertex.causalHistory, z.creator = w ∧ Sees z a.vertex :=
    (Finset.mem_filter.1 hw_inter.1).2
  have hw₂ : ∃ z ∈ wl.vertex.causalHistory, z.creator = w ∧ Sees z e.vertex :=
    (Finset.mem_filter.1 hw_inter.2).2
  rcases hw₁ with ⟨z₁, hz₁_ch, hz₁c, hz₁_sees⟩
  rcases hw₂ with ⟨z₂, hz₂_ch, hz₂c, hz₂_sees⟩
  have hz₁_dag : z₁ ∈ s.dag q :=
    (hinv.closed q).mem_of_reaches hws_dag (Vertex.mem_causalHistory_iff_reaches.1 hz₁_ch)
  have hz₂_dag : z₂ ∈ s.dag p :=
    (hinv.closed p).mem_of_reaches hwl_dag (Vertex.mem_causalHistory_iff_reaches.1 hz₂_ch)
  have hcomp_z : z₁ ∈ z₂.causalHistory ∨ z₂ ∈ z₁.causalHistory :=
    hinv.honest_no_fork q p z₁ hz₁_dag z₂ hz₂_dag (hz₁c.symm ▸ hwF) (hz₁c.trans hz₂c.symm)
  have ha_src : a.vertex.creator = a.source := by rw [ha_of]; rfl
  have he_src : e.vertex.creator = e.source := by rw [he_of]; rfl
  have ha_frm : witnessFrame f a.vertex = a.frame := by rw [ha_of]; rfl
  have he_frm : witnessFrame f e.vertex = e.frame := by rw [he_of]; rfl
  have hcre_eq : a.vertex.creator = e.vertex.creator := ha_src.trans (hseq.trans he_src.symm)
  have hfrm_eq : witnessFrame f a.vertex = witnessFrame f e.vertex :=
    ha_frm.trans (hfeq.trans he_frm.symm)
  have hcomp_ae : a.vertex ∈ e.vertex.causalHistory ∨ e.vertex ∈ a.vertex.causalHistory := by
    rcases hcomp_z with h12 | h21
    · have ha_in_z₂ : a.vertex ∈ z₂.causalHistory :=
        Vertex.mem_causalHistory_trans h12 hz₁_sees.1
      exact hz₂_sees.2 a.vertex ha_in_z₂ e.vertex hz₂_sees.1 hcre_eq rfl
    · have he_in_z₁ : e.vertex ∈ z₁.causalHistory :=
        Vertex.mem_causalHistory_trans h21 hz₂_sees.1
      exact hz₁_sees.2 a.vertex hz₁_sees.1 e.vertex he_in_z₁ rfl hcre_eq.symm
  have hv_eq : a.vertex = e.vertex := by
    by_contra hne
    rcases hcomp_ae with hae | hea
    · have hlt := he_wit a.vertex hae hne hcre_eq
      omega
    · have hlt := ha_wit e.vertex hea (Ne.symm hne) hcre_eq.symm
      omega
  rw [ha_of, he_of, hv_eq]

/-- **Hashgraph Strongly Seeing Theorem & Safety of Unreliable Unstructured DAG Construction:
`StronglyseenConsistency`** (Listing 6, `main.tex:446-452`):
under `3 * f < Fintype.card P` and `F.card ≤ f`, any two witnesses `a ∈ s.stronglysees` and
`e ∈ l.stronglysees` (from witnesses `s, l` in correct processes' witness DAGs) with the same
`(frame, source)` are identical. -/
theorem unrelUnstruct_stronglyseenConsistency
    {P B : Type*} [Fintype P] [DecidableEq P] [DecidableEq B]
    {F : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {s : UnrelUnstructState P B}
    (hr : ReachableFrom (unrelUnstructLTS (B := B) F) (· = unrelUnstructInit) s) :
    StronglyseenConsistency F f s.dag :=
  (unrelUnstruct_reachable_inv F hr).stronglyseenConsistency hthresh hF

/-- Every reachable state of `unrelUnstructLTS` has downward-closed local DAGs, hence satisfies
Property 1 (`ConsistentCausalHistory`). -/
theorem unrelUnstruct_consistentCausalHistory {P B : Type*} [DecidableEq P]
    (F : Finset P) {s : UnrelUnstructState P B}
    (hr : ReachableFrom (unrelUnstructLTS (B := B) F) (· = unrelUnstructInit) s) :
    ConsistentCausalHistory F (fun p ↦ Vertex.toLocalDAG (s.dag p)) := by
  classical
  exact Vertex.consistentCausalHistory_of_downwardClosed fun p _ ↦
    (unrelUnstruct_reachable_inv F hr).closed p

end Papers.arxiv_2407_02167
