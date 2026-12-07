module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Wald, "GPU-friendly, Parallel, and
   (Almost-)In-Place Construction of Left-Balanced k-d Trees", arXiv:2211.00120,
   https://arxiv.org/abs/2211.00120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Defs
public import Papers.arxiv_2211_00120.Algorithm
import Mathlib.Tactic.Linarith

/-!
# Extension to Split-Widest-Dimension (Section 6)

This module formalizes Section 6 of Ingo Wald, *"GPU-friendly, Parallel, and (Almost-)In-Place
Construction of Left-Balanced k-d Trees"* (`arXiv:2211.00120`, Revision 3 / v4,
`main.tex:718-790`):

- Axis-aligned bounding boxes `Box`, scene bounding box `sceneBox`, widest dimension `widestDim`,
  and half-space clipping `Box.clipLeft` / `Box.clipRight` with full commutativity.
- Top-down recursive domain box `topDownBox` vs bottom-up ancestor-walk reconstruction
  `bottomUpBox`, together with the exact equivalence `bottomUpBox_eq_topDownBox`
  (`main.tex:737-746`) and agreement with direct top-down coordinate overwrite.
- Bit-packed tag encoding `packTag` / `unpackNode` / `unpackDim` reserving the lowest
  `⌈log₂ k⌉` bits for the split dimension (`main.tex:748-765`), with order preservation.
- The widest-dimension tag update kernel `updateTagsWidest` and full algorithm
  `parallelKDTreeBuildWidest` (`main.tex:766-780`), together with the main correctness theorem
  `parallelKDTreeBuildWidest_correct` establishing permutation validity, left-balanced complete
  topology, and the widest-dimension k-d tree spatial partitioning property.
-/

public section

namespace Papers.arxiv_2211_00120

/-! ### Axis-Aligned Bounding Boxes and Widest Dimension -/

/-- Axis-aligned bounding box in `k` dimensions over coordinate type `α` (Section 6). -/
@[ext]
structure Box (α : Type*) (k : ℕ) where
  /-- Lower corner coordinates along each axis `d : Fin k`. -/
  lo : Fin k → α
  /-- Upper corner coordinates along each axis `d : Fin k`. -/
  hi : Fin k → α

/-- Point membership in an axis-aligned bounding box. -/
def Box.Mem {α : Type*} [LE α] {k : ℕ} (B : Box α k) (p : Fin k → α) : Prop :=
  ∀ d : Fin k, B.lo d ≤ p d ∧ p d ≤ B.hi d

/-- Semantic characterization of `Box.Mem`. -/
theorem Box.mem_iff {α : Type*} [LE α] {k : ℕ} (B : Box α k) (p : Fin k → α) :
    B.Mem p ↔ ∀ d : Fin k, B.lo d ≤ p d ∧ p d ≤ B.hi d := by
  rfl

/-- Box extent `B.hi d - B.lo d` along dimension `d`. -/
@[expose]
def Box.extent {α : Type*} [Sub α] {k : ℕ} (B : Box α k) (d : Fin k) : α :=
  B.hi d - B.lo d

/-- Clipping box `B` to the left half-space `{x | x d ≤ val}` along dimension `d`. -/
@[expose]
def Box.clipLeft {α : Type*} [LinearOrder α] {k : ℕ}
    (B : Box α k) (d : Fin k) (val : α) : Box α k :=
  ⟨B.lo, Function.update B.hi d (min (B.hi d) val)⟩

/-- Clipping box `B` to the right half-space `{x | val ≤ x d}` along dimension `d`. -/
@[expose]
def Box.clipRight {α : Type*} [LinearOrder α] {k : ℕ}
    (B : Box α k) (d : Fin k) (val : α) : Box α k :=
  ⟨Function.update B.lo d (max (B.lo d) val), B.hi⟩

/-- Two left half-space clips commute. -/
theorem Box.clipLeft_comm {α : Type*} [LinearOrder α] {k : ℕ}
    (B : Box α k) (d₁ d₂ : Fin k) (v₁ v₂ : α) :
    (B.clipLeft d₁ v₁).clipLeft d₂ v₂ = (B.clipLeft d₂ v₂).clipLeft d₁ v₁ := by
  ext d
  · rfl
  · simp only [Box.clipLeft]
    by_cases h1 : d = d₁ <;> by_cases h2 : d = d₂
    · subst h1; subst h2
      simp only [Function.update_self, min_assoc, min_comm v₁ v₂]
    · subst h1
      simp only [Function.update_of_ne h2, Function.update_self]
    · subst h2
      simp only [Function.update_self, Function.update_of_ne h1]
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2]

/-- Two right half-space clips commute. -/
theorem Box.clipRight_comm {α : Type*} [LinearOrder α] {k : ℕ}
    (B : Box α k) (d₁ d₂ : Fin k) (v₁ v₂ : α) :
    (B.clipRight d₁ v₁).clipRight d₂ v₂ = (B.clipRight d₂ v₂).clipRight d₁ v₁ := by
  ext d
  · simp only [Box.clipRight]
    by_cases h1 : d = d₁ <;> by_cases h2 : d = d₂
    · subst h1; subst h2
      simp only [Function.update_self, max_assoc, max_comm v₁ v₂]
    · subst h1
      simp only [Function.update_of_ne h2, Function.update_self]
    · subst h2
      simp only [Function.update_self, Function.update_of_ne h1]
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
  · rfl

/-- Left and right half-space clips always commute. -/
theorem Box.clipLeft_clipRight_comm {α : Type*} [LinearOrder α] {k : ℕ}
    (B : Box α k) (d₁ d₂ : Fin k) (v₁ v₂ : α) :
    (B.clipLeft d₁ v₁).clipRight d₂ v₂ = (B.clipRight d₂ v₂).clipLeft d₁ v₁ := by
  ext d <;> rfl

/-- When `val ≤ B.hi d`, `clipLeft` agrees with direct upper-bound replacement. -/
theorem Box.clipLeft_eq_update {α : Type*} [LinearOrder α] {k : ℕ}
    {B : Box α k} {d : Fin k} {val : α} (h : val ≤ B.hi d) :
    B.clipLeft d val = ⟨B.lo, Function.update B.hi d val⟩ := by
  ext i
  · rfl
  · simp only [Box.clipLeft, min_eq_right h]

/-- When `B.lo d ≤ val`, `clipRight` agrees with direct lower-bound replacement. -/
theorem Box.clipRight_eq_update {α : Type*} [LinearOrder α] {k : ℕ}
    {B : Box α k} {d : Fin k} {val : α} (h : B.lo d ≤ val) :
    B.clipRight d val = ⟨Function.update B.lo d val, B.hi⟩ := by
  ext i
  · simp only [Box.clipRight, max_eq_right h]
  · rfl

/-- Auxiliary accumulator for computing the scene bounding box of a point list. -/
@[expose]
def sceneBoxAux {α : Type*} [LinearOrder α] {k : ℕ} :
    Box α k → List (Fin k → α) → Box α k
  | B, [] => B
  | B, p :: ps =>
    sceneBoxAux ⟨fun d ↦ min (B.lo d) (p d), fun d ↦ max (B.hi d) (p d)⟩ ps

/-- Scene bounding box enclosing a nonempty list of `k`-dimensional points `p₀ :: ps`
(Section 6, `main.tex:728-730`). -/
@[expose]
def sceneBox {α : Type*} [LinearOrder α] {k : ℕ}
    (p₀ : Fin k → α) (ps : List (Fin k → α)) : Box α k :=
  sceneBoxAux ⟨p₀, p₀⟩ ps

private theorem sceneBoxAux_le {α : Type*} [LinearOrder α] {k : ℕ}
    (B : Box α k) (ps : List (Fin k → α)) :
    (∀ d, (sceneBoxAux B ps).lo d ≤ B.lo d ∧ B.hi d ≤ (sceneBoxAux B ps).hi d) ∧
    (∀ p ∈ ps, (sceneBoxAux B ps).Mem p) := by
  induction ps generalizing B with
  | nil =>
    exact ⟨fun d ↦ ⟨le_refl _, le_refl _⟩, fun _ hp ↦ absurd hp (List.not_mem_nil)⟩
  | cons q qs ih =>
    let B' : Box α k := ⟨fun d ↦ min (B.lo d) (q d), fun d ↦ max (B.hi d) (q d)⟩
    have hih := ih B'
    refine ⟨fun d ↦ ⟨le_trans (hih.1 d).1 (min_le_left _ _),
        le_trans (le_max_left _ _) (hih.1 d).2⟩, ?_⟩
    intro p hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · rw [Box.mem_iff]
      intro d
      exact ⟨le_trans (hih.1 d).1 (min_le_right _ _),
        le_trans (le_max_right _ _) (hih.1 d).2⟩
    · exact hih.2 p hmem

private theorem sceneBoxAux_comm {α : Type*} [LinearOrder α] {k : ℕ}
    (B : Box α k) (p q : Fin k → α) (ps : List (Fin k → α)) :
    sceneBoxAux B (p :: q :: ps) = sceneBoxAux B (q :: p :: ps) := by
  simp only [sceneBoxAux]
  congr 1
  ext d
  · simp only [min_assoc, min_comm (p d) (q d)]
  · simp only [max_assoc, max_comm (p d) (q d)]

private theorem sceneBoxAux_perm {α : Type*} [LinearOrder α] {k : ℕ}
    {ps qs : List (Fin k → α)} (h : List.Perm ps qs) :
    ∀ B : Box α k, sceneBoxAux B ps = sceneBoxAux B qs := by
  induction h with
  | nil => intro _; rfl
  | cons x _ ih => intro B; exact ih _
  | swap x y l => intro B; exact sceneBoxAux_comm B y x l
  | trans _ _ ih1 ih2 => intro B; exact (ih1 B).trans (ih2 B)

/-- Every point in `p₀ :: ps` lies inside `sceneBox p₀ ps`. -/
theorem mem_sceneBox {α : Type*} [LinearOrder α] {k : ℕ}
    {p₀ : Fin k → α} {ps : List (Fin k → α)} {p : Fin k → α}
    (hp : p ∈ p₀ :: ps) :
    (sceneBox p₀ ps).Mem p := by
  rw [List.mem_cons] at hp
  rcases hp with rfl | hmem
  · rw [Box.mem_iff]
    intro d
    exact (sceneBoxAux_le ⟨p, p⟩ ps).1 d
  · exact (sceneBoxAux_le ⟨p₀, p₀⟩ ps).2 p hmem

/-- `sceneBox` is invariant under permutations of the input point list. -/
theorem sceneBox_perm {α : Type*} [LinearOrder α] {k : ℕ}
    {p₀ q₀ : Fin k → α} {ps qs : List (Fin k → α)}
    (h : List.Perm (p₀ :: ps) (q₀ :: qs)) :
    sceneBox p₀ ps = sceneBox q₀ qs := by
  have hmem_p : p₀ ∈ q₀ :: qs := h.mem_iff.mp (by simp)
  have hmem_q : q₀ ∈ p₀ :: ps := h.symm.mem_iff.mp (by simp)
  have haux : ∀ (B : Box α k) (x : Fin k → α) (xs : List (Fin k → α)),
      x ∈ xs → sceneBoxAux B (x :: xs) = sceneBoxAux B xs := by
    intro B x xs hx
    rw [List.mem_iff_append] at hx
    rcases hx with ⟨l₁, l₂, rfl⟩
    have hp1 : List.Perm (x :: (l₁ ++ x :: l₂)) (x :: x :: (l₁ ++ l₂)) :=
      List.Perm.cons x (List.perm_middle)
    have hp2 : List.Perm (l₁ ++ x :: l₂) (x :: (l₁ ++ l₂)) := List.perm_middle
    rw [sceneBoxAux_perm hp1 B, sceneBoxAux_perm hp2 B]
    simp only [sceneBoxAux]
    congr 1
    ext d
    · simp only [min_assoc, min_self]
    · simp only [max_assoc, max_self]
  have h1 : sceneBox p₀ ps = sceneBoxAux ⟨p₀, p₀⟩ (p₀ :: ps) := by
    simp [sceneBox, sceneBoxAux]
  have h2 : sceneBox q₀ qs = sceneBoxAux ⟨q₀, q₀⟩ (q₀ :: qs) := by
    simp [sceneBox, sceneBoxAux]
  rw [h1, h2]
  have h3 : sceneBoxAux ⟨p₀, p₀⟩ (p₀ :: ps) = sceneBoxAux ⟨p₀, p₀⟩ (q₀ :: qs) :=
    sceneBoxAux_perm h _
  have h4 : sceneBoxAux ⟨p₀, p₀⟩ (q₀ :: qs) =
      sceneBoxAux ⟨fun d ↦ min (p₀ d) (q₀ d), fun d ↦ max (p₀ d) (q₀ d)⟩ qs := rfl
  have h5 : sceneBoxAux ⟨q₀, q₀⟩ (q₀ :: qs) = sceneBoxAux ⟨q₀, q₀⟩ (p₀ :: ps) :=
    sceneBoxAux_perm h.symm _
  have h6 : sceneBoxAux ⟨q₀, q₀⟩ (p₀ :: ps) =
      sceneBoxAux ⟨fun d ↦ min (q₀ d) (p₀ d), fun d ↦ max (q₀ d) (p₀ d)⟩ ps := rfl
  -- Direct antisymmetry via `mem_sceneBox` and `sceneBoxAux_le`
  ext d
  · apply le_antisymm
    · rw [← h1]
      have hlo : ∀ B (xs : List (Fin k → α)) (v : α),
          v ≤ B.lo d → (∀ p ∈ xs, v ≤ p d) → v ≤ (sceneBoxAux B xs).lo d := by
        intro B xs v
        induction xs generalizing B with
        | nil => intro hB _; exact hB
        | cons x xs ih =>
          intro hB hxs
          exact ih _ (le_min hB (hxs x (by simp))) (fun p hp ↦ hxs p (by simp [hp]))
      rw [← h2]
      apply hlo ⟨q₀, q₀⟩ qs ((sceneBox p₀ ps).lo d)
      · exact ((Box.mem_iff _ _).mp (mem_sceneBox hmem_q) d).1
      · intro p hp
        have hp' : p ∈ p₀ :: ps := h.symm.mem_iff.mp (by simp [hp])
        exact ((Box.mem_iff _ _).mp (mem_sceneBox hp') d).1
    · rw [← h1, ← h2]
      have hlo : ∀ B (xs : List (Fin k → α)) (v : α),
          v ≤ B.lo d → (∀ p ∈ xs, v ≤ p d) → v ≤ (sceneBoxAux B xs).lo d := by
        intro B xs v
        induction xs generalizing B with
        | nil => intro hB _; exact hB
        | cons x xs ih =>
          intro hB hxs
          exact ih _ (le_min hB (hxs x (by simp))) (fun p hp ↦ hxs p (by simp [hp]))
      apply hlo ⟨p₀, p₀⟩ ps ((sceneBox q₀ qs).lo d)
      · exact ((Box.mem_iff _ _).mp (mem_sceneBox hmem_p) d).1
      · intro p hp
        have hp' : p ∈ q₀ :: qs := h.mem_iff.mp (by simp [hp])
        exact ((Box.mem_iff _ _).mp (mem_sceneBox hp') d).1
  · apply le_antisymm
    · rw [← h1, ← h2]
      have hhi : ∀ B (xs : List (Fin k → α)) (v : α),
          B.hi d ≤ v → (∀ p ∈ xs, p d ≤ v) → (sceneBoxAux B xs).hi d ≤ v := by
        intro B xs v
        induction xs generalizing B with
        | nil => intro hB _; exact hB
        | cons x xs ih =>
          intro hB hxs
          exact ih _ (max_le hB (hxs x (by simp))) (fun p hp ↦ hxs p (by simp [hp]))
      apply hhi ⟨p₀, p₀⟩ ps ((sceneBox q₀ qs).hi d)
      · exact ((Box.mem_iff _ _).mp (mem_sceneBox hmem_p) d).2
      · intro p hp
        have hp' : p ∈ q₀ :: qs := h.mem_iff.mp (by simp [hp])
        exact ((Box.mem_iff _ _).mp (mem_sceneBox hp') d).2
    · rw [← h1, ← h2]
      have hhi : ∀ B (xs : List (Fin k → α)) (v : α),
          B.hi d ≤ v → (∀ p ∈ xs, p d ≤ v) → (sceneBoxAux B xs).hi d ≤ v := by
        intro B xs v
        induction xs generalizing B with
        | nil => intro hB _; exact hB
        | cons x xs ih =>
          intro hB hxs
          exact ih _ (max_le hB (hxs x (by simp))) (fun p hp ↦ hxs p (by simp [hp]))
      apply hhi ⟨q₀, q₀⟩ qs ((sceneBox p₀ ps).hi d)
      · exact ((Box.mem_iff _ _).mp (mem_sceneBox hmem_q) d).2
      · intro p hp
        have hp' : p ∈ p₀ :: ps := h.symm.mem_iff.mp (by simp [hp])
        exact ((Box.mem_iff _ _).mp (mem_sceneBox hp') d).2

/-- Auxiliary argmax selecting the widest dimension among axes `< m`. -/
@[expose]
def widestDimAux {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (B : Box α k) (best : Fin k) : ℕ → Fin k
  | 0 => best
  | m + 1 =>
    let best' := widestDimAux B best m
    if h : m < k then
      let cur : Fin k := ⟨m, h⟩
      if B.extent best' < B.extent cur then cur else best'
    else
      best'

/-- Widest dimension of bounding box `B` (smallest axis achieving maximal `B.hi d - B.lo d`,
Section 6, `main.tex:732-733`). -/
@[expose]
def widestDim {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B : Box α k) : Fin k :=
  widestDimAux B ⟨0, hk⟩ k

private theorem extent_le_widestDimAux {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (B : Box α k) (best : Fin k) :
    ∀ m, B.extent best ≤ B.extent (widestDimAux B best m) ∧
      ∀ (d : Fin k), d.val < m → B.extent d ≤ B.extent (widestDimAux B best m)
  | 0 => ⟨le_refl _, fun d hd ↦ by omega⟩
  | m + 1 => by
    have ih := extent_le_widestDimAux B best m
    simp only [widestDimAux]
    split_ifs with hmk hlt
    · refine ⟨le_trans ih.1 (le_of_lt hlt), fun d hd ↦ ?_⟩
      by_cases hdm : d.val = m
      · have hdeq : d = ⟨m, hmk⟩ := Fin.ext hdm
        rw [hdeq]
      · exact le_trans (ih.2 d (by omega)) (le_of_lt hlt)
    · refine ⟨ih.1, fun d hd ↦ ?_⟩
      by_cases hdm : d.val = m
      · have hdeq : d = ⟨m, hmk⟩ := Fin.ext hdm
        rw [hdeq]
        exact le_of_not_gt hlt
      · exact ih.2 d (by omega)
    · exact ⟨ih.1, fun d hd ↦ ih.2 d (by omega)⟩

/-- `widestDim hk B` achieves the maximum extent `B.hi d - B.lo d` over all axes `d : Fin k`. -/
theorem extent_le_widestDim {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B : Box α k) (d : Fin k) :
    B.extent d ≤ B.extent (widestDim hk B) :=
  (extent_le_widestDimAux B ⟨0, hk⟩ k).2 d d.isLt

/-! ### Top-Down vs Bottom-Up Bounding Box Reconstruction (Section 6, `main.tex:728-746`) -/

/-- Top-down recursive spatial domain box of node `s`, starting from root domain `B₀` and
clipping by each ancestor's splitting plane `(pt a, dim a)` (`main.tex:728-735`). -/
@[expose]
def topDownBox {α : Type*} [LinearOrder α] {k : ℕ}
    (B₀ : Box α k) (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) : ℕ → Box α k
  | 0 => B₀
  | s + 1 =>
    let a := parent (s + 1)
    let Ba := topDownBox B₀ pt dim a
    if s + 1 = lChild a then Ba.clipLeft (dim a) (pt a (dim a))
    else Ba.clipRight (dim a) (pt a (dim a))
termination_by s => s
decreasing_by
  exact parent_lt (by omega)

/-- Bottom-up ancestor-walk accumulator starting from box `B` at node `c` and walking up to
root `0`, clipping by every ancestor's splitting plane (`main.tex:739-746`). -/
@[expose]
def bottomUpBoxAux {α : Type*} [LinearOrder α] {k : ℕ}
    (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) : Box α k → ℕ → Box α k
  | B, 0 => B
  | B, c + 1 =>
    let a := parent (c + 1)
    let B' :=
      if c + 1 = lChild a then B.clipLeft (dim a) (pt a (dim a))
      else B.clipRight (dim a) (pt a (dim a))
    bottomUpBoxAux pt dim B' a
termination_by _ c => c
decreasing_by
  exact parent_lt (by omega)

/-- Bottom-up reconstructed bounding box for node `s` starting from scene box `B₀`
(`main.tex:739-746`). -/
@[expose]
def bottomUpBox {α : Type*} [LinearOrder α] {k : ℕ}
    (B₀ : Box α k) (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) (s : ℕ) : Box α k :=
  bottomUpBoxAux pt dim B₀ s

private theorem bottomUpBoxAux_clipLeft {α : Type*} [LinearOrder α] {k : ℕ}
    (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) (d : Fin k) (v : α) :
    ∀ c (B : Box α k),
      bottomUpBoxAux pt dim (B.clipLeft d v) c = (bottomUpBoxAux pt dim B c).clipLeft d v := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    cases c with
    | zero => intro B; simp [bottomUpBoxAux]
    | succ c =>
      intro B
      simp only [bottomUpBoxAux]
      have hlt : parent (c + 1) < c + 1 := parent_lt (by omega)
      split_ifs
      · rw [Box.clipLeft_comm, ih (parent (c + 1)) hlt]
      · rw [Box.clipLeft_clipRight_comm, ih (parent (c + 1)) hlt]

private theorem bottomUpBoxAux_clipRight {α : Type*} [LinearOrder α] {k : ℕ}
    (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) (d : Fin k) (v : α) :
    ∀ c (B : Box α k),
      bottomUpBoxAux pt dim (B.clipRight d v) c = (bottomUpBoxAux pt dim B c).clipRight d v := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    cases c with
    | zero => intro B; simp [bottomUpBoxAux]
    | succ c =>
      intro B
      simp only [bottomUpBoxAux]
      have hlt : parent (c + 1) < c + 1 := parent_lt (by omega)
      split_ifs
      · rw [← Box.clipLeft_clipRight_comm, ih (parent (c + 1)) hlt]
      · rw [Box.clipRight_comm, ih (parent (c + 1)) hlt]

/-- **Section 6 Bounding-Box Equivalence Theorem** (`main.tex:739-746`):
walking backwards from any node `s` up to root `0` while clipping the scene box `B₀` produces
the exact same bounding box as top-down recursive domain partitioning. -/
theorem bottomUpBox_eq_topDownBox {α : Type*} [LinearOrder α] {k : ℕ}
    (B₀ : Box α k) (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) (s : ℕ) :
    bottomUpBox B₀ pt dim s = topDownBox B₀ pt dim s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    cases s with
    | zero => simp [bottomUpBox, bottomUpBoxAux, topDownBox]
    | succ s =>
      have hlt : parent (s + 1) < s + 1 := parent_lt (by omega)
      simp only [bottomUpBox, bottomUpBoxAux, topDownBox]
      split_ifs
      · rw [bottomUpBoxAux_clipLeft, ← bottomUpBox, ih (parent (s + 1)) hlt]
      · rw [bottomUpBoxAux_clipRight, ← bottomUpBox, ih (parent (s + 1)) hlt]

/-- `topDownBox` at node `s` depends only on `pt a` and `dim a` for strict ancestors `a` of `s`
(which all satisfy `a < s` and `level a < level s`). -/
theorem topDownBox_congr {α : Type*} [LinearOrder α] {k : ℕ}
    (B₀ : Box α k) {pt₁ pt₂ : ℕ → Fin k → α} {dim₁ dim₂ : ℕ → Fin k} (s : ℕ)
    (hpt : ∀ a, a < s → level a < level s → pt₁ a = pt₂ a)
    (hdim : ∀ a, a < s → level a < level s → dim₁ a = dim₂ a) :
    topDownBox B₀ pt₁ dim₁ s = topDownBox B₀ pt₂ dim₂ s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    cases s with
    | zero => simp [topDownBox]
    | succ s =>
      have hlt : parent (s + 1) < s + 1 := parent_lt (by omega)
      have hlev : level (parent (s + 1)) < level (s + 1) := by
        rw [level_parent (by omega)]
        have hpos : 0 < level (s + 1) := by
          have : fullTreeSize 1 ≤ s + 1 := by rw [fullTreeSize_one]; omega
          exact fullTreeSize_le_iff.mp this
        omega
      have hpa := hpt (parent (s + 1)) hlt hlev
      have hda := hdim (parent (s + 1)) hlt hlev
      have hrec : topDownBox B₀ pt₁ dim₁ (parent (s + 1)) =
          topDownBox B₀ pt₂ dim₂ (parent (s + 1)) :=
        ih (parent (s + 1)) hlt
          (fun a ha hla ↦ hpt a (lt_trans ha hlt) (lt_trans hla hlev))
          (fun a ha hla ↦ hdim a (lt_trans ha hlt) (lt_trans hla hlev))
      simp only [topDownBox, hrec, hpa, hda]

/-- `topDownBox` at `lChild s` clips `topDownBox s` on the left by `(dim s, pt s (dim s))`. -/
theorem topDownBox_lChild {α : Type*} [LinearOrder α] {k : ℕ}
    (B₀ : Box α k) (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) (s : ℕ) :
    topDownBox B₀ pt dim (lChild s) =
      (topDownBox B₀ pt dim s).clipLeft (dim s) (pt s (dim s)) := by
  have h : lChild s = (2 * s) + 1 := rfl
  rw [h, topDownBox]
  simp only [← h, parent_lChild, ↓reduceIte]

/-- `topDownBox` at `rChild s` clips `topDownBox s` on the right by `(dim s, pt s (dim s))`. -/
theorem topDownBox_rChild {α : Type*} [LinearOrder α] {k : ℕ}
    (B₀ : Box α k) (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) (s : ℕ) :
    topDownBox B₀ pt dim (rChild s) =
      (topDownBox B₀ pt dim s).clipRight (dim s) (pt s (dim s)) := by
  have h : rChild s = (2 * s + 1) + 1 := rfl
  rw [h, topDownBox]
  have hp : parent (2 * s + 1 + 1) = s := parent_rChild s
  have hne : 2 * s + 1 + 1 ≠ lChild s := by rw [← h]; exact (lChild_ne_rChild s s).symm
  simp only [hp, hne, ↓reduceIte]

/-! ### Bit-Packed Tag Encoding (`main.tex:748-765`) -/

/-- Number of lower tag bits `⌈log₂ k⌉` reserved to store a split dimension in `Fin k`
(`main.tex:749-750`). -/
@[expose]
def dimBits (k : ℕ) : ℕ := Nat.clog 2 k

/-- Bit-packed tag combining node index `nodeIdx` in the upper bits and split dimension `d`
in the lowest `dimBits k` bits (`main.tex:748-750`). -/
@[expose]
def packTag (k nodeIdx : ℕ) (d : Fin k) : ℕ :=
  (nodeIdx <<< dimBits k) ||| d.val

/-- Extract the tree node index from a bit-packed tag. -/
@[expose]
def unpackNode (k tag : ℕ) : ℕ :=
  tag >>> dimBits k

/-- Extract the split dimension from a bit-packed tag. -/
@[expose]
def unpackDim {k : ℕ} (hk : 0 < k) (tag : ℕ) : Fin k :=
  ⟨(tag % 2 ^ dimBits k) % k, Nat.mod_lt _ hk⟩

theorem lt_two_pow_dimBits {k : ℕ} (d : Fin k) : d.val < 2 ^ dimBits k :=
  lt_of_lt_of_le d.isLt (Nat.le_pow_clog (by norm_num) k)

/-- Arithmetic form of bit-packed tag: `packTag k s d = s * 2 ^ dimBits k + d.val`. -/
theorem packTag_eq_mul_add {k : ℕ} (s : ℕ) (d : Fin k) :
    packTag k s d = s * 2 ^ dimBits k + d.val := by
  have hd : d.val < 2 ^ dimBits k := lt_two_pow_dimBits d
  simp only [packTag]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < dimBits k
  · have hlt : ¬ dimBits k ≤ i := by omega
    have hadd : (s * 2 ^ dimBits k + d.val).testBit i = d.val.testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (s * 2 ^ dimBits k + d.val) / 2 ^ i =
          s * 2 ^ (dimBits k - i) + d.val / 2 ^ i := by
        have hpow : 2 ^ dimBits k = 2 ^ i * 2 ^ (dimBits k - i) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
        rw [hpow, ← mul_assoc, mul_comm s (2 ^ i), mul_assoc,
          Nat.mul_add_div (Nat.two_pow_pos i)]
      rw [hdiv]
      have heven : 2 ∣ 2 ^ (dimBits k - i) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨q, hq⟩
      have h2q : s * 2 ^ (dimBits k - i) = 2 * (s * q) := by
        rw [hq]; exact (mul_left_comm 2 s q).symm
      rw [h2q, Nat.mul_add_mod]
    simp [hlt, hadd]
  · have hge : dimBits k ≤ i := Nat.le_of_not_lt hi
    have hd_bit : d.val.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by norm_num) hge))
    have hadd : (s * 2 ^ dimBits k + d.val).testBit i = s.testBit (i - dimBits k) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ i = 2 ^ dimBits k * 2 ^ (i - dimBits k) := by
        rw [← pow_add, Nat.add_sub_cancel' hge]
      rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm s (2 ^ dimBits k),
        Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hd, add_zero]
    simp [hge, hd_bit, hadd]

/-- Unpacking the node index recovers `s`. -/
@[simp]
theorem unpackNode_packTag {k : ℕ} (s : ℕ) (d : Fin k) :
    unpackNode k (packTag k s d) = s := by
  rw [unpackNode, packTag_eq_mul_add, Nat.shiftRight_eq_div_pow, mul_comm s (2 ^ dimBits k),
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (lt_two_pow_dimBits d), add_zero]

/-- Unpacking the split dimension recovers `d`. -/
@[simp]
theorem unpackDim_packTag {k : ℕ} (hk : 0 < k) (s : ℕ) (d : Fin k) :
    unpackDim hk (packTag k s d) = d := by
  ext
  simp only [unpackDim, packTag_eq_mul_add, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (lt_two_pow_dimBits d), Nat.mod_eq_of_lt d.isLt]

/-- Packed tags preserve strict node ordering regardless of stored split dimensions
(`main.tex:758-764`). -/
theorem packTag_lt_of_lt {k : ℕ} {s₁ s₂ : ℕ} (h : s₁ < s₂) (d₁ d₂ : Fin k) :
    packTag k s₁ d₁ < packTag k s₂ d₂ := by
  rw [packTag_eq_mul_add, packTag_eq_mul_add]
  have hd₁ : d₁.val < 2 ^ dimBits k := lt_two_pow_dimBits d₁
  have hstep : (s₁ + 1) * 2 ^ dimBits k ≤ s₂ * 2 ^ dimBits k :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, one_mul] at hstep
  omega

/-- On consistently tagged nodes (`s₁ = s₂ → d₁ = d₂`), packed tag `<` is equivalent to node `<`. -/
theorem packTag_lt_iff_of_consistent {k : ℕ} {s₁ s₂ : ℕ} {d₁ d₂ : Fin k}
    (hcons : s₁ = s₂ → d₁ = d₂) :
    packTag k s₁ d₁ < packTag k s₂ d₂ ↔ s₁ < s₂ := by
  constructor
  · intro hlt
    by_contra hge
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hgt | rfl
    · exact absurd hlt (not_lt.mpr (le_of_lt (packTag_lt_of_lt hgt d₂ d₁)))
    · rw [hcons rfl] at hlt
      exact lt_irrefl _ hlt
  · intro hlt
    exact packTag_lt_of_lt hlt d₁ d₂

/-! ### Split-Widest-Dimension Parallel Algorithm (Section 6, `main.tex:748-780`) -/

/-- Reconstruct the bounding box of child `lChild s` (when `isLeft = true`) or `rChild s`
(when `isLeft = false`) by clipping `B₀` at `s`'s just-determined pivot `pairs[pivotPos]` and
walking `s` backwards up to root `0` through the settled ancestors `pairs[a]` (`a < F(l)`). -/
@[expose]
def reconstructChildBox {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    (B₀ : Box α k) (p₀ : Fin k → α) (pairs : List (ℕ × (Fin k → α)))
    (s pivotPos : ℕ) (isLeft : Bool) : Box α k :=
  let pivotEntry := pairs.getD pivotPos (0, p₀)
  let ds := unpackDim hk pivotEntry.1
  let B₁ := if isLeft then B₀.clipLeft ds (pivotEntry.2 ds)
            else B₀.clipRight ds (pivotEntry.2 ds)
  let ancPt : ℕ → Fin k → α := fun a ↦ (pairs.getD a (0, p₀)).2
  let ancDim : ℕ → Fin k := fun a ↦ unpackDim hk (pairs.getD a (0, p₀)).1
  bottomUpBoxAux ancPt ancDim B₁ s

/-- Per-element parallel tag update rule for split-widest-dimension (`main.tex:766-779`). -/
@[expose]
def updateTagWidestAt {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (l : ℕ)
    (pairs : List (ℕ × (Fin k → α))) (i : ℕ) (p : ℕ × (Fin k → α)) :
    ℕ × (Fin k → α) :=
  if i < fullTreeSize l then
    p
  else
    let N := pairs.length
    let s := unpackNode k p.1
    let pivotPos := sbFormula N s l + ssFormula N (lChild s)
    if i < pivotPos then
      let B' := reconstructChildBox hk B₀ p₀ pairs s pivotPos true
      (packTag k (lChild s) (widestDim hk B'), p.2)
    else if pivotPos < i then
      let B' := reconstructChildBox hk B₀ p₀ pairs s pivotPos false
      (packTag k (rChild s) (widestDim hk B'), p.2)
    else
      p

/-- Parallel tag update kernel for split-widest-dimension (`main.tex:766-779`):
leaves indices `< F(l)` and pivots fixed; for children `lChild s` / `rChild s`, reconstructs
the child's bounding box bottom-up and packs its widest dimension into the new tag. -/
@[expose]
def updateTagsWidest {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (l : ℕ)
    (pairs : List (ℕ × (Fin k → α))) : List (ℕ × (Fin k → α)) :=
  pairs.mapIdx (updateTagWidestAt hk B₀ p₀ l pairs)

/-- `updateTagsWidest` preserves array length. -/
@[simp]
theorem length_updateTagsWidest {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (l : ℕ)
    (pairs : List (ℕ × (Fin k → α))) :
    (updateTagsWidest hk B₀ p₀ l pairs).length = pairs.length :=
  List.length_mapIdx

/-- Elementwise specification of `updateTagsWidest`. -/
theorem getElem_updateTagsWidest {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (l : ℕ)
    (pairs : List (ℕ × (Fin k → α))) (i : ℕ)
    (hi : i < (updateTagsWidest hk B₀ p₀ l pairs).length) :
    (updateTagsWidest hk B₀ p₀ l pairs)[i]'hi =
      updateTagWidestAt hk B₀ p₀ l pairs i
        (pairs[i]'(by simpa only [length_updateTagsWidest] using hi)) := by
  simp only [updateTagsWidest, List.getElem_mapIdx]

/-- One iteration of the split-widest-dimension parallel builder:
sort by `(packedTag, coord[unpackDim packedTag])`, then run `updateTagsWidest`. -/
@[expose]
def parallelKDTreeStepWidest {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (l : ℕ)
    (pairs : List (ℕ × (Fin k → α))) : List (ℕ × (Fin k → α)) :=
  updateTagsWidest hk B₀ p₀ l (sortTagged (unpackDim hk) pairs)

/-- Run `steps` iterations of the split-widest-dimension parallel builder. -/
@[expose]
def runParallelStepsWidest {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α)
    (pairs : List (ℕ × (Fin k → α))) : ℕ → List (ℕ × (Fin k → α))
  | 0 => pairs
  | l + 1 => parallelKDTreeStepWidest hk B₀ p₀ l (runParallelStepsWidest hk B₀ p₀ pairs l)

/-- Full split-widest-dimension parallel k-d tree builder (Section 6, `main.tex:748-780`). -/
@[expose]
def parallelKDTreeBuildWidest {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) : List (Fin k → α) → List (Fin k → α)
  | [] => []
  | p₀ :: ps =>
    let B₀ := sceneBox p₀ ps
    let initTag := packTag k 0 (widestDim hk B₀)
    let init := (p₀ :: ps).map (initTag, ·)
    (runParallelStepsWidest hk B₀ p₀ init (numLevels (p₀ :: ps).length)).map Prod.snd

/-! ### Canonical Top-Down Widest-Dimension Specification and Correctness Proof -/

/-- Simultaneous top-down recursive definition of `(domainBox s, widestDim (domainBox s))`
for a level-order point array `pt` inside scene box `B₀` (`main.tex:728-735`). -/
@[expose]
def canonicalBoxAndDim {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (pt : ℕ → Fin k → α) : ℕ → Box α k × Fin k
  | 0 => (B₀, widestDim hk B₀)
  | s + 1 =>
    let a := parent (s + 1)
    let (Ba, da) := canonicalBoxAndDim hk B₀ pt a
    let Bs := if s + 1 = lChild a then Ba.clipLeft da (pt a da)
              else Ba.clipRight da (pt a da)
    (Bs, widestDim hk Bs)
termination_by s => s
decreasing_by
  exact parent_lt (by omega)

/-- Canonical top-down widest splitting dimension at node `s`. -/
@[expose]
def canonicalWidestDim {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (pt : ℕ → Fin k → α) (s : ℕ) : Fin k :=
  (canonicalBoxAndDim hk B₀ pt s).2

/-- Validity predicate for a split-widest-dimension left-balanced k-d tree (Section 6):
every node `s` partitions its left and right sub-trees along the widest dimension of its
top-down spatial domain box computed from the scene bounding box. -/
def IsWidestDimKDTree {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) : List (Fin k → α) → Prop
  | [] => True
  | p₀ :: ps =>
    let B₀ := sceneBox p₀ ps
    IsKDTree (canonicalWidestDim hk B₀ (fun i ↦ (p₀ :: ps).getD i p₀)) (p₀ :: ps)

/-- Semantic characterization of `IsWidestDimKDTree` on nonempty arrays. -/
theorem isWidestDimKDTree_cons_iff {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (p₀ : Fin k → α) (ps : List (Fin k → α)) :
    IsWidestDimKDTree hk (p₀ :: ps) ↔
      IsKDTree (canonicalWidestDim hk (sceneBox p₀ ps) (fun i ↦ (p₀ :: ps).getD i p₀))
        (p₀ :: ps) := by
  rfl

private theorem canonicalBoxAndDim_eq_topDownBox {α : Type*} [AddCommGroup α] [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (B₀ : Box α k) (pt : ℕ → Fin k → α) (dim : ℕ → Fin k) (N : ℕ)
    (hdim : ∀ s < N, dim s = widestDim hk (topDownBox B₀ pt dim s)) :
    ∀ s < N, (canonicalBoxAndDim hk B₀ pt s).1 = topDownBox B₀ pt dim s ∧
      canonicalWidestDim hk B₀ pt s = dim s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs
    cases s with
    | zero =>
      have h0 := hdim 0 hs
      simp only [topDownBox] at h0
      simp only [canonicalBoxAndDim, canonicalWidestDim, topDownBox]
      exact ⟨trivial, h0.symm⟩
    | succ s =>
      have hlt : parent (s + 1) < s + 1 := parent_lt (by omega)
      have haN : parent (s + 1) < N := lt_trans hlt hs
      have ⟨hBa, hda⟩ := ih (parent (s + 1)) hlt haN
      have hbox : (canonicalBoxAndDim hk B₀ pt (s + 1)).1 = topDownBox B₀ pt dim (s + 1) := by
        simp only [canonicalBoxAndDim, topDownBox]
        change (if s + 1 = lChild (parent (s + 1)) then
          (canonicalBoxAndDim hk B₀ pt (parent (s + 1))).1.clipLeft
            (canonicalWidestDim hk B₀ pt (parent (s + 1)))
            (pt (parent (s + 1)) (canonicalWidestDim hk B₀ pt (parent (s + 1))))
          else (canonicalBoxAndDim hk B₀ pt (parent (s + 1))).1.clipRight
            (canonicalWidestDim hk B₀ pt (parent (s + 1)))
            (pt (parent (s + 1)) (canonicalWidestDim hk B₀ pt (parent (s + 1))))) = _
        rw [hBa, hda]
      refine ⟨hbox, ?_⟩
      have h2 : canonicalWidestDim hk B₀ pt (s + 1) =
          widestDim hk (canonicalBoxAndDim hk B₀ pt (s + 1)).1 := by
        simp [canonicalWidestDim, canonicalBoxAndDim]
      rw [h2, hbox, ← hdim (s + 1) hs]

private def unpackPairs (k : ℕ) {β : Type*} (pairs : List (ℕ × β)) : List (ℕ × β) :=
  pairs.map (fun p ↦ (unpackNode k p.1, p.2))

private theorem unpackPairs_length (k : ℕ) {β : Type*} (pairs : List (ℕ × β)) :
    (unpackPairs k pairs).length = pairs.length := by
  simp [unpackPairs]

private theorem unpackPairs_pairwise {α : Type*} [LinearOrder α] {k : ℕ} (hk : 0 < k)
    {dim : ℕ → Fin k} {pairs : List (ℕ × (Fin k → α))}
    (hpack : ∀ p ∈ pairs, p.1 = packTag k (unpackNode k p.1) (dim (unpackNode k p.1)))
    (hsort : pairs.Pairwise (kdLE (unpackDim hk))) :
    (unpackPairs k pairs).Pairwise (kdLE dim) := by
  rw [unpackPairs, List.pairwise_map]
  rw [List.pairwise_iff_getElem] at hsort ⊢
  intro i j hi hj hij
  have hle := (kdLE_iff _ _ _).mp (hsort i j hi hj hij)
  have hpi := hpack _ (List.getElem_mem hi)
  have hpj := hpack _ (List.getElem_mem hj)
  rw [kdLE_iff]
  dsimp only
  rcases hle with hlt | ⟨heq, hcoord⟩
  · rw [hpi, hpj] at hlt
    exact Or.inl ((packTag_lt_iff_of_consistent (fun h ↦ by rw [h])).mp hlt)
  · have hnode_eq : unpackNode k (pairs[i]'hi).1 = unpackNode k (pairs[j]'hj).1 := by rw [heq]
    refine Or.inr ⟨hnode_eq, ?_⟩
    have hdi : unpackDim hk (pairs[i]'hi).1 = dim (unpackNode k (pairs[i]'hi).1) := by
      conv_lhs => rw [hpi]
      exact unpackDim_packTag hk _ _
    have hdj : unpackDim hk (pairs[j]'hj).1 = dim (unpackNode k (pairs[j]'hj).1) := by
      conv_lhs => rw [hpj]
      exact unpackDim_packTag hk _ _
    rw [hdi, hdj] at hcoord
    exact hcoord

private def WidestStepInv {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (input : List (Fin k → α))
    (l : ℕ) (pairs : List (ℕ × (Fin k → α))) : Prop :=
  ∃ dim : ℕ → Fin k,
    StepInv dim input l (unpackPairs k pairs) ∧
    (∀ p ∈ pairs, p.1 = packTag k (unpackNode k p.1) (dim (unpackNode k p.1))) ∧
    ∀ (s : ℕ), s < input.length → level s ≤ l →
      ∀ (pt : ℕ → Fin k → α),
        (∀ a, level a < l → ∀ (i : ℕ) (hi : i < pairs.length),
          unpackNode k (pairs[i]'hi).1 = a → pt a = (pairs[i]'hi).2) →
        dim s = widestDim hk (topDownBox B₀ pt dim s)

private theorem widestStepInv_init {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (input : List (Fin k → α)) :
    WidestStepInv hk B₀ input 0 (input.map (packTag k 0 (widestDim hk B₀), ·)) := by
  refine ⟨fun _ ↦ widestDim hk B₀, ?_, ?_, ?_⟩
  · have hunpack : unpackPairs k (input.map (packTag k 0 (widestDim hk B₀), ·)) =
        input.map (0, ·) := by
      simp [unpackPairs, Function.comp_def]
    rw [hunpack]
    exact stepInv_init _ input
  · intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, _, rfl⟩
    simp
  · intro s _ hslev pt _
    have hs0 : s = 0 := by
      have hlt : s < fullTreeSize 1 := lt_fullTreeSize_iff.mpr (by omega)
      rw [fullTreeSize_one] at hlt
      omega
    subst hs0
    simp [topDownBox]

private theorem widestStepInv_of_perm {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    {hk : 0 < k} {B₀ : Box α k} {input : List (Fin k → α)} {l : ℕ}
    {p₁ p₂ : List (ℕ × (Fin k → α))}
    (hinv : WidestStepInv hk B₀ input l p₁) (hperm : List.Perm p₂ p₁) :
    WidestStepInv hk B₀ input l p₂ := by
  rcases hinv with ⟨dim, hstep, hpack, hdim⟩
  refine ⟨dim, stepInv_of_perm hstep (hperm.map _), ?_, ?_⟩
  · intro p hp
    exact hpack p (hperm.mem_iff.mp hp)
  · intro s hsN hslev pt hpt
    apply hdim s hsN hslev pt
    intro a ha i hi hia
    have hmem : p₁[i]'hi ∈ p₂ := hperm.symm.mem_iff.mp (List.getElem_mem hi)
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hjp⟩
    rw [← hjp]
    exact hpt a ha j hj (by rw [hjp]; exact hia)

private theorem getElem_updateTagsWidest_pivot {α : Type*} [AddCommGroup α] [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (l : ℕ)
    (pairs : List (ℕ × (Fin k → α))) {i : ℕ} (hi : i < pairs.length)
    (hEq : i = sbFormula pairs.length (unpackNode k (pairs[i]'hi).1) l +
        ssFormula pairs.length (lChild (unpackNode k (pairs[i]'hi).1))) :
    (updateTagsWidest hk B₀ p₀ l pairs)[i]'(by rw [length_updateTagsWidest]; exact hi) =
      pairs[i]'hi := by
  rw [getElem_updateTagsWidest, updateTagWidestAt]
  by_cases hF : i < fullTreeSize l
  · simp only [hF, ↓reduceIte]
  · have h1 : ¬ i < sbFormula pairs.length (unpackNode k (pairs[i]'hi).1) l +
        ssFormula pairs.length (lChild (unpackNode k (pairs[i]'hi).1)) := by omega
    have h2 : ¬ sbFormula pairs.length (unpackNode k (pairs[i]'hi).1) l +
        ssFormula pairs.length (lChild (unpackNode k (pairs[i]'hi).1)) < i := by omega
    simp only [hF, h1, h2, ↓reduceIte]

private theorem unpackPairs_updateTagsWidest {α : Type*} [AddCommGroup α] [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (l : ℕ)
    (sorted : List (ℕ × (Fin k → α))) :
    unpackPairs k (updateTagsWidest hk B₀ p₀ l sorted) =
      updateTags l (unpackPairs k sorted) := by
  apply List.ext_getElem
  · simp only [unpackPairs, List.length_map, length_updateTagsWidest, length_updateTags]
  · intro i h1 h2
    have hiS : i < sorted.length := by
      simpa only [unpackPairs, List.length_map, length_updateTagsWidest] using h1
    rw [getElem_updateTags]
    simp only [unpackPairs, List.getElem_map, getElem_updateTagsWidest, updateTagWidestAt,
      List.length_map]
    by_cases hiF : i < fullTreeSize l
    · rw [updateTagAt_of_lt hiF]
      simp only [hiF, ↓reduceIte]
    · simp only [hiF, ↓reduceIte]
      have hiGe : fullTreeSize l ≤ i := Nat.le_of_not_lt hiF
      split_ifs with hlt hgt
      · rw [updateTagAt_of_lt_pivot hiGe hlt]; simp
      · rw [updateTagAt_of_gt_pivot hiGe hgt]; simp
      · rw [updateTagAt_of_eq_pivot hiGe (by omega)]

private def settledPtOf {α : Type*} {k : ℕ} (p₀ : Fin k → α) (l : ℕ)
    (sorted : List (ℕ × (Fin k → α))) (a : ℕ) : Fin k → α :=
  if a < fullTreeSize l then (sorted.getD a (0, p₀)).2
  else (sorted.getD (sbFormula sorted.length a l + ssFormula sorted.length (lChild a)) (0, p₀)).2

private theorem reconstructChildBox_eq_topDownBox {α : Type*} [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α)
    {dim : ℕ → Fin k} {input : List (Fin k → α)} {l : ℕ} (hl : l < numLevels input.length)
    {sorted : List (ℕ × (Fin k → α))}
    (hstep : StepInv dim input l (unpackPairs k sorted))
    (hpack : ∀ p ∈ sorted, p.1 = packTag k (unpackNode k p.1) (dim (unpackNode k p.1)))
    (husort : (unpackPairs k sorted).Pairwise (kdLE dim))
    {s : ℕ} (hsl : level s = l) (hsN : s < input.length) (isLeft : Bool) :
    reconstructChildBox hk B₀ p₀ sorted s
        (sbFormula sorted.length s l + ssFormula sorted.length (lChild s)) isLeft =
      topDownBox B₀ (settledPtOf p₀ l sorted) dim (if isLeft then lChild s else rChild s) := by
  have hobs := observation_order dim hl (stepInv_perm_tags hstep) husort
  rcases hobs with ⟨hlen_u, hpref, hseg_iff, _, _⟩
  have hlen : sorted.length = input.length := by simpa [unpackPairs] using hlen_u
  have hFl_lt : fullTreeSize l < input.length := fullTreeSize_lt_of_lt_numLevels hl
  set piv := sbFormula sorted.length s l + ssFormula sorted.length (lChild s)
  have hbd := sbFormula_bounds hl hsl
  have hdec := subtreeSize_eq_one_add_children hsN
  have hpiv_lt : piv < sorted.length := by
    simp only [piv, hlen, ssFormula_eq_subtreeSize]; omega
  have hpivU : piv < (unpackPairs k sorted).length := by simpa [unpackPairs] using hpiv_lt
  have hpiv_node : unpackNode k (sorted[piv]'hpiv_lt).1 = s := by
    have htag := (hseg_iff s hsl piv hpivU).mpr (by
      simp only [piv, hlen, ssFormula_eq_subtreeSize]; omega)
    simpa [unpackPairs] using htag
  have hpiv_dim : unpackDim hk (sorted[piv]'hpiv_lt).1 = dim s := by
    have hp := hpack _ (List.getElem_mem hpiv_lt)
    conv_lhs => rw [hp]
    rw [unpackDim_packTag, hpiv_node]
  have hpiv_pt : settledPtOf p₀ l sorted s = (sorted[piv]'hpiv_lt).2 := by
    have hnotF : ¬ s < fullTreeSize l := by rw [lt_fullTreeSize_iff]; omega
    simp [settledPtOf, hnotF, piv, List.getD_eq_getElem?_getD, hpiv_lt]
  let ancPt : ℕ → Fin k → α := fun a ↦ (sorted.getD a (0, p₀)).2
  let ancDim : ℕ → Fin k := fun a ↦ unpackDim hk (sorted.getD a (0, p₀)).1
  have hbu_s :
      bottomUpBoxAux ancPt ancDim B₀ s = topDownBox B₀ (settledPtOf p₀ l sorted) dim s := by
    rw [← bottomUpBox, bottomUpBox_eq_topDownBox]
    apply topDownBox_congr
    · intro a ha hla
      have haF : a < fullTreeSize l := lt_fullTreeSize_iff.mpr (by omega)
      simp [ancPt, settledPtOf, haF]
    · intro a ha hla
      have haF : a < fullTreeSize l := lt_fullTreeSize_iff.mpr (by omega)
      have haS : a < sorted.length := by omega
      have hnode : unpackNode k (sorted[a]'haS).1 = a := by
        rcases hpref a haF with ⟨_, htag⟩
        simpa [unpackPairs] using htag
      have hp := hpack _ (List.getElem_mem haS)
      simp only [ancDim, List.getD_eq_getElem?_getD, haS, getElem?_pos, Option.getD_some]
      conv_lhs => rw [hp]
      rw [unpackDim_packTag, hnode]
  have hgetPiv : sorted.getD piv (0, p₀) = sorted[piv]'hpiv_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpiv_lt, Option.getD_some]
  cases isLeft with
  | true =>
    simp only [reconstructChildBox, hgetPiv, hpiv_dim, ↓reduceIte, topDownBox_lChild]
    rw [bottomUpBoxAux_clipLeft, hbu_s, hpiv_pt]
  | false =>
    simp only [reconstructChildBox, hgetPiv, hpiv_dim, Bool.false_eq_true, ↓reduceIte,
      topDownBox_rChild]
    rw [bottomUpBoxAux_clipRight, hbu_s, hpiv_pt]

private theorem settledPtOf_agree {α : Type*} [AddCommGroup α] [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α)
    {dim : ℕ → Fin k} {input : List (Fin k → α)} {l : ℕ} (hl : l < numLevels input.length)
    {sorted : List (ℕ × (Fin k → α))}
    (hstep : StepInv dim input l (unpackPairs k sorted))
    (husort : (unpackPairs k sorted).Pairwise (kdLE dim))
    {pt : ℕ → Fin k → α}
    (hpt : ∀ a, level a < l + 1 →
      ∀ (i : ℕ) (hi : i < (updateTagsWidest hk B₀ p₀ l sorted).length),
        unpackNode k ((updateTagsWidest hk B₀ p₀ l sorted)[i]'hi).1 = a →
        pt a = ((updateTagsWidest hk B₀ p₀ l sorted)[i]'hi).2)
    {a : ℕ} (haN : a < input.length) (hal : level a ≤ l) :
    settledPtOf p₀ l sorted a = pt a := by
  have hobs := observation_order dim hl (stepInv_perm_tags hstep) husort
  rcases hobs with ⟨hlen_u, hpref, hseg_iff, _, _⟩
  have hlen : sorted.length = input.length := by simpa [unpackPairs] using hlen_u
  have hFl_lt : fullTreeSize l < input.length := fullTreeSize_lt_of_lt_numLevels hl
  by_cases haF : a < fullTreeSize l
  · have haS : a < sorted.length := by omega
    have haU : a < (updateTagsWidest hk B₀ p₀ l sorted).length := by
      rw [length_updateTagsWidest]; exact haS
    have hnode : unpackNode k (sorted[a]'haS).1 = a := by
      rcases hpref a haF with ⟨_, htag⟩
      simpa [unpackPairs] using htag
    have hget : (updateTagsWidest hk B₀ p₀ l sorted)[a]'haU = sorted[a]'haS := by
      rw [getElem_updateTagsWidest, updateTagWidestAt]; simp only [haF, ↓reduceIte]
    have hpt_a : pt a = (sorted[a]'haS).2 := by
      have h := hpt a (by omega) a haU (by rw [hget]; exact hnode)
      rwa [hget] at h
    have hset : settledPtOf p₀ l sorted a = (sorted[a]'haS).2 := by
      simp only [settledPtOf, haF, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haS, Option.getD_some]
    exact hset.trans hpt_a.symm
  · have ha_eq : level a = l := by
      have : l ≤ level a := fullTreeSize_le_iff.mp (Nat.le_of_not_lt haF)
      omega
    set piv := sbFormula sorted.length a l + ssFormula sorted.length (lChild a)
    have hbd := sbFormula_bounds hl ha_eq
    have hdec := subtreeSize_eq_one_add_children haN
    have hpiv_lt : piv < sorted.length := by
      simp only [piv, hlen, ssFormula_eq_subtreeSize]; omega
    have hpivU : piv < (unpackPairs k sorted).length := by simpa [unpackPairs] using hpiv_lt
    have hpiv_node : unpackNode k (sorted[piv]'hpiv_lt).1 = a := by
      have htag := (hseg_iff a ha_eq piv hpivU).mpr (by
        simp only [piv, hlen, ssFormula_eq_subtreeSize]; omega)
      simpa [unpackPairs] using htag
    have hpiv_upd : piv < (updateTagsWidest hk B₀ p₀ l sorted).length := by
      rw [length_updateTagsWidest]; exact hpiv_lt
    have hget_piv : (updateTagsWidest hk B₀ p₀ l sorted)[piv]'hpiv_upd = sorted[piv]'hpiv_lt :=
      getElem_updateTagsWidest_pivot hk B₀ p₀ l sorted hpiv_lt (by rw [hpiv_node])
    have hpt_a : pt a = (sorted[piv]'hpiv_lt).2 := by
      have h := hpt a (by omega) piv hpiv_upd (by rw [hget_piv]; exact hpiv_node)
      rwa [hget_piv] at h
    have hset : settledPtOf p₀ l sorted a = (sorted[piv]'hpiv_lt).2 := by
      simp only [settledPtOf, haF, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpiv_lt, Option.getD_some]
    exact hset.trans hpt_a.symm

private theorem widestStepInv_updateTagsWidest {α : Type*} [AddCommGroup α] [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α)
    {input : List (Fin k → α)} {l : ℕ} (hl : l < numLevels input.length)
    {sorted : List (ℕ × (Fin k → α))}
    (hinv : WidestStepInv hk B₀ input l sorted)
    (hsort : sorted.Pairwise (kdLE (unpackDim hk))) :
    WidestStepInv hk B₀ input (l + 1) (updateTagsWidest hk B₀ p₀ l sorted) := by
  rcases hinv with ⟨dim, hstep, hpack, hdim⟩
  have husort : (unpackPairs k sorted).Pairwise (kdLE dim) :=
    unpackPairs_pairwise hk hpack hsort
  have hobs := observation_order dim hl (stepInv_perm_tags hstep) husort
  rcases hobs with ⟨_, hpref, _, hge_Fl, _⟩
  let dim' : ℕ → Fin k := fun s ↦
    if level s ≤ l then dim s else widestDim hk (topDownBox B₀ (settledPtOf p₀ l sorted) dim s)
  have hstep_dim' :
      StepInv dim' input (l + 1) (unpackPairs k (updateTagsWidest hk B₀ p₀ l sorted)) := by
    rw [unpackPairs_updateTagsWidest]
    exact stepInv_congr_dim (stepInv_updateTags hl hstep husort)
      (fun a ha ↦ by simp [dim', show level a ≤ l by omega])
  refine ⟨dim', hstep_dim', ?_, ?_⟩
  · -- Bit-packing consistency on `updateTagsWidest`
    intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    have hiS : i < sorted.length := by simpa only [length_updateTagsWidest] using hi
    rw [getElem_updateTagsWidest, updateTagWidestAt]
    by_cases hiF : i < fullTreeSize l
    · simp only [hiF, ↓reduceIte]
      have hnode : unpackNode k (sorted[i]'hiS).1 = i := by
        rcases hpref i hiF with ⟨_, htag⟩
        simpa [unpackPairs] using htag
      have hli : level i < l := lt_fullTreeSize_iff.mp hiF
      have hdeq : dim' (unpackNode k (sorted[i]'hiS).1) = dim (unpackNode k (sorted[i]'hiS).1) := by
        simp [dim', hnode, le_of_lt hli]
      rw [hdeq]
      exact hpack _ (List.getElem_mem hiS)
    · have hiU : i < (unpackPairs k sorted).length := by simpa [unpackPairs] using hiS
      have hgi := hge_Fl i hiU (by omega)
      simp only [unpackPairs, List.getElem_map] at hgi
      set s := unpackNode k (sorted[i]'hiS).1
      simp only [hiF, ↓reduceIte]
      split_ifs with h1 h2
      · simp only [unpackNode_packTag]
        have hlev_lc : ¬ level (lChild s) ≤ l := by rw [level_lChild, hgi.1]; omega
        have hbox := reconstructChildBox_eq_topDownBox hk B₀ p₀ hl hstep hpack husort
          hgi.1 hgi.2.1 true
        simp only [↓reduceIte] at hbox
        rw [hbox]
        dsimp only [dim']
        simp only [hlev_lc, ↓reduceIte]
      · simp only [unpackNode_packTag]
        have hlev_rc : ¬ level (rChild s) ≤ l := by rw [level_rChild, hgi.1]; omega
        have hbox := reconstructChildBox_eq_topDownBox hk B₀ p₀ hl hstep hpack husort
          hgi.1 hgi.2.1 false
        simp only [Bool.false_eq_true, ↓reduceIte] at hbox
        rw [hbox]
        dsimp only [dim']
        simp only [hlev_rc, ↓reduceIte]
      · have hdeq : dim' s = dim s := by simp [dim', hgi.1]
        rw [hdeq]
        exact hpack _ (List.getElem_mem hiS)
  · -- Top-down widest-dimension property for all `s < N` with `level s ≤ l + 1`
    intro s hsN hslev pt hpt
    have hpt_agree_lt : ∀ a, level a < l → ∀ (i : ℕ) (hi : i < sorted.length),
        unpackNode k (sorted[i]'hi).1 = a → pt a = (sorted[i]'hi).2 := by
      intro a ha i hi hia
      have haF : a < fullTreeSize l := lt_fullTreeSize_iff.mpr ha
      have hi_eq : i = a := by
        by_cases hiF : i < fullTreeSize l
        · rcases hpref i hiF with ⟨_, htag⟩
          simp only [unpackPairs, List.getElem_map] at htag
          omega
        · have hiU : i < (unpackPairs k sorted).length := by simpa [unpackPairs] using hi
          have hgi := hge_Fl i hiU (by omega)
          simp only [unpackPairs, List.getElem_map] at hgi
          rw [hia] at hgi
          omega
      subst hi_eq
      have hiU : i < (updateTagsWidest hk B₀ p₀ l sorted).length := by
        rw [length_updateTagsWidest]; exact hi
      have hget : (updateTagsWidest hk B₀ p₀ l sorted)[i]'hiU = sorted[i]'hi := by
        rw [getElem_updateTagsWidest, updateTagWidestAt]; simp only [haF, ↓reduceIte]
      have hres := hpt i (by omega) i hiU (by rw [hget]; exact hia)
      rwa [hget] at hres
    have hbox_dim_congr : topDownBox B₀ pt dim' s = topDownBox B₀ pt dim s := by
      apply topDownBox_congr
      · intro _ _ _; rfl
      · intro a _ hla
        simp [dim', show level a ≤ l by omega]
    by_cases hsl : level s ≤ l
    · simp only [dim', hsl, ↓reduceIte]
      rw [hbox_dim_congr]
      exact hdim s hsN hsl pt hpt_agree_lt
    · simp only [dim', hsl, ↓reduceIte]
      rw [hbox_dim_congr]
      congr 1
      apply topDownBox_congr
      · intro a ha hla
        exact settledPtOf_agree hk B₀ p₀ hl hstep husort hpt (lt_trans ha hsN) (by omega)
      · intro _ _ _; rfl

private theorem widestStepInv_run {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (B₀ : Box α k) (p₀ : Fin k → α) (pts : List (Fin k → α)) :
    ∀ m ≤ numLevels pts.length,
      WidestStepInv hk B₀ pts m
        (runParallelStepsWidest hk B₀ p₀ (pts.map (packTag k 0 (widestDim hk B₀), ·)) m)
  | 0, _ => widestStepInv_init hk B₀ pts
  | m + 1, hm => by
    have hprev := widestStepInv_run hk B₀ p₀ pts m (by omega)
    have hsorted_inv := widestStepInv_of_perm hprev (sortTagged_perm (unpackDim hk) _)
    exact widestStepInv_updateTagsWidest hk B₀ p₀ (by omega) hsorted_inv
      (sortTagged_pairwise (unpackDim hk) _)

/-- **Main Correctness Theorem (Section 6 — Split-Widest-Dimension, `main.tex:748-780`)**:
for any ordered additive group `α` (such as `ℤ`, `ℚ`, or `ℝ`), any dimension `k > 0`, and any
list of points `pts`, `parallelKDTreeBuildWidest hk pts` outputs a permutation of `pts` that:
1. satisfies `IsWidestDimKDTree hk` (every node splits along the exact widest dimension of its
   top-down spatial domain box computed from the scene bounding box, and satisfies the k-d tree
   partitioning inequalities along that dimension), and
2. induces a left-balanced complete `BinaryTree` of size `pts.length`. -/
theorem parallelKDTreeBuildWidest_correct {α : Type*} [AddCommGroup α] [LinearOrder α] {k : ℕ}
    (hk : 0 < k) (pts : List (Fin k → α)) :
    List.Perm (parallelKDTreeBuildWidest hk pts) pts ∧
    IsWidestDimKDTree hk (parallelKDTreeBuildWidest hk pts) ∧
    IsLeftBalancedAt pts.length 0 (toBinaryTree (parallelKDTreeBuildWidest hk pts)) := by
  cases pts with
  | nil =>
    refine ⟨List.Perm.refl [], trivial, ?_⟩
    exact isLeftBalanced_toBinaryTree ([] : List (Fin k → α))
  | cons p₀ ps =>
    let input := p₀ :: ps
    let B₀ := sceneBox p₀ ps
    let init := input.map (packTag k 0 (widestDim hk B₀), ·)
    have hN : 0 < input.length := by simp [input]
    have hL : numLevels input.length = (numLevels input.length - 1) + 1 := by
      have := numLevels_pos hN; omega
    have hprev := widestStepInv_run hk B₀ p₀ input (numLevels input.length - 1) (by omega)
    set final := sortTagged (unpackDim hk)
      (runParallelStepsWidest hk B₀ p₀ init (numLevels input.length - 1))
    have hfinal_inv := widestStepInv_of_perm hprev (sortTagged_perm (unpackDim hk) _)
    have hfinal_sort : final.Pairwise (kdLE (unpackDim hk)) := sortTagged_pairwise _ _
    rcases hfinal_inv with ⟨dim, hstep, hpack, hdim⟩
    have husort : (unpackPairs k final).Pairwise (kdLE dim) :=
      unpackPairs_pairwise hk hpack hfinal_sort
    have hres := final_sort_valid hN hstep husort
    have hlen_final : final.length = input.length := by
      have := hres.2.2.1.length_eq
      simpa [unpackPairs] using this
    -- On the last level, `updateTagsWidest` is also a no-op
    have hnoop_w : updateTagsWidest hk B₀ p₀ (numLevels input.length - 1) final = final := by
      apply List.ext_getElem
      · exact length_updateTagsWidest hk B₀ p₀ _ final
      · intro i h1 h2
        rw [getElem_updateTagsWidest, updateTagWidestAt]
        by_cases hF : i < fullTreeSize (numLevels input.length - 1)
        · simp [hF]
        · have hiU : i < (unpackPairs k final).length := by simpa [unpackPairs] using h2
          have hti : unpackNode k (final[i]'h2).1 = i := by
            have := hres.1 i hiU
            simpa [unpackPairs] using this
          have hiN : i < input.length := by omega
          have hlev : level i = numLevels input.length - 1 := by
            have h1' : numLevels input.length - 1 ≤ level i :=
              fullTreeSize_le_iff.mp (Nat.le_of_not_lt hF)
            have h2' : level i < numLevels input.length := level_lt_numLevels hiN
            omega
          have hsb := sbFormula_last_level hiN hlev
          have hlc_ge : input.length ≤ lChild i := by
            have hlev_lc : level (lChild i) = numLevels input.length := by
              rw [level_lChild, hlev]; have := numLevels_pos hN; omega
            have h1' := fullTreeSize_le_iff.mpr (le_of_eq hlev_lc.symm)
            have h2' := le_fullTreeSize_numLevels input.length
            omega
          have hss0 : ssFormula input.length (lChild i) = 0 := by
            rw [ssFormula_eq_subtreeSize, subtreeSize_eq_zero_of_le hlc_ge]
          simp only [hF, ↓reduceIte, hti, hlen_final, hsb, hss0, add_zero, lt_irrefl i]
    have hout_eq : parallelKDTreeBuildWidest hk (p₀ :: ps) = final.map Prod.snd := by
      change (runParallelStepsWidest hk B₀ p₀ init (numLevels input.length)).map Prod.snd = _
      conv_lhs => rw [hL]
      change (updateTagsWidest hk B₀ p₀ (numLevels input.length - 1) final).map Prod.snd = _
      rw [hnoop_w]
    have hperm : List.Perm (final.map Prod.snd) input := by
      simpa [unpackPairs, List.map_map, Function.comp_def] using hres.2.2.1
    have hkd_dim : IsKDTree dim (final.map Prod.snd) := by
      simpa [unpackPairs, List.map_map, Function.comp_def] using hres.2.2.2
    rw [hout_eq]
    refine ⟨hperm, ?_, ?_⟩
    · rcases hcons_out : final.map Prod.snd with _ | ⟨q₀, qs⟩
      · have := hperm.length_eq; rw [hcons_out] at this; simp [input] at this
      · rw [isWidestDimKDTree_cons_iff]
        have hbox_eq : sceneBox q₀ qs = B₀ := sceneBox_perm (hcons_out ▸ hperm)
        rw [hbox_eq]
        -- Show `dim` agrees with `canonicalWidestDim` for all `s < N`
        let outPt : ℕ → Fin k → α := fun i ↦ (q₀ :: qs).getD i q₀
        have houtPt_eq : ∀ i (hi : i < final.length), outPt i = (final[i]'hi).2 := by
          intro i hi
          have hi' : i < (q₀ :: qs).length := by rw [← hcons_out]; simpa using hi
          simp only [outPt, List.getD_eq_getElem?_getD, hi', getElem?_pos, Option.getD_some]
          have : (final.map Prod.snd)[i]'(by simpa using hi) = (final[i]'hi).2 :=
            List.getElem_map Prod.snd
          simpa [hcons_out] using this
        have hdim_eq : ∀ s < input.length, dim s = widestDim hk (topDownBox B₀ outPt dim s) := by
          intro s hsN
          have hslev : level s ≤ numLevels input.length - 1 := by
            have := level_lt_numLevels hsN; omega
          apply hdim s hsN hslev outPt
          intro a _ i hi hia
          have hiU : i < (unpackPairs k final).length := by simpa [unpackPairs] using hi
          have hti : unpackNode k (final[i]'hi).1 = i := by
            have := hres.1 i hiU
            simpa [unpackPairs] using this
          have hia' : a = i := hia.symm.trans hti
          subst hia'
          exact houtPt_eq a hi
        have hcan := canonicalBoxAndDim_eq_topDownBox hk B₀ outPt dim input.length hdim_eq
        rw [isKDTree_iff] at hkd_dim ⊢
        rw [hcons_out] at hkd_dim
        intro s u hs hu
        have hsN : s < input.length := by
          have := hperm.length_eq; rw [hcons_out] at this; omega
        rw [(hcan s hsN).2]
        exact hkd_dim s u hs hu
    · have hbal := isLeftBalanced_toBinaryTree (final.map Prod.snd)
      have hlen_out : (final.map Prod.snd).length = (p₀ :: ps).length := hperm.length_eq
      rw [hlen_out] at hbal
      exact hbal

end Papers.arxiv_2211_00120
