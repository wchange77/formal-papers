module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Soares, Mário Pereira, "A Framework
   for the Automated Verification of Algebraic Effects and Handlers (extended version)",
   arXiv:2302.01265, https://arxiv.org/abs/2302.01265. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01265.Soundness

/-!
# Verification of the Koda-Ruskey Algorithm with Algebraic Effects (Section 5, Fig. 2)

This module formalizes and verifies the Koda-Ruskey forest-coloring enumeration algorithm
implemented with algebraic effects and deep handlers in Section 5, Fig. 2
(`fig:koda-ruskey`, `main.tex:1038–1105`) of Tiago Soares and Mário Pereira (`arXiv:2302.01265`).
The accompanying exact Gray-code enumeration theorem and concrete 3-node witness live in
`Papers.arxiv_2302_01265.KodaRuskeyGray`.

## Main definitions

- `Color`, `Forest`, `Bits`, `bitAt`, `setBit`: node colors (`White | Black`), left-child
  right-sibling forest encoding (`E | N (i, l, r)`), and global `bits` array.
- `memForest`, `memStack`, `disjointForest`, `disjointStack`, `validNumsForest`:
  forest membership, index bounds, and pairwise disjointness predicates.
- `coloringCount`, `evenForest`, `whiteForest`, `finalForest`, `anyForest`, `validColoring`,
  `unchanged`, `inverse`: valid colorings, extreme colorings, and the involutive stack-inversion
  predicate of Koda-Ruskey (Filliâtre & Pottier 2016).
- `YieldEff`, `yieldHandler`, `enumEff`, `kodaRuskey`: the effectful Koda-Ruskey implementation
  of Fig. 2 (`main.tex:1040–1079`).
- `yieldProtocol`, `enumPost`: local `protocol Yield` specification (with the repaired frame
  guard `¬ memForest i f ∧ ¬ memStack i baton`) and `enum_eff` postcondition.

## Main results

- `enumEff_verifies`: complete verification of `enum_eff` by structural induction on `f`
  (`variant f`), discharging both deep-handler branches via `deepHandler_soundness`.
- `kodaRuskey_verifies`: top-level specification of `koda_ruskey` starting from `whiteForest`.
- `kodaRuskey_l1068_literal_requires_refuted`: standard-Lean-axioms counterexample proving
  that the literal `protocol Yield` `requires` clause on `main.tex:1067–1068` (which omits
  `not mem_forest i f`) fails on the single-node forest `N 0 E E`.
-/

public section

namespace Papers.arxiv_2302_01265

/-! ### Forest, Coloring, and Stack-Inversion Predicates -/

/-- Node coloring values (`White | Black`, Section 5, `main.tex:1089`). -/
inductive Color : Type where
  /-- Unselected (`White`) node: all children must also be `White`. -/
  | white : Color
  /-- Selected (`Black`) node: children may take any valid coloring. -/
  | black : Color
  deriving DecidableEq, Repr

/-- Left-child right-sibling representation of a forest of `n`-ary trees (`E | N (i, l, r)`,
Fig. 2, `main.tex:1044–1046`): in `node i l r`, `i` is the root index, `l` is its child forest,
and `r` is the remaining sibling forest. -/
inductive Forest : Type where
  /-- Empty forest `E`. -/
  | empty : Forest
  /-- Tree node with index `i`, child forest `l`, and sibling forest `r`. -/
  | node : ℕ → Forest → Forest → Forest
  deriving DecidableEq, Repr

/-- Mutable global array `bits` representing the current node coloring. -/
abbrev Bits : Type := Array Color

/-- Read `bits[i]` (defaulting to `.white` when out of bounds; guarded by `validNumsForest`). -/
def bitAt (bits : Bits) (i : ℕ) : Color :=
  bits[i]?.getD .white

theorem bitAt_eq_getD (bits : Bits) (i : ℕ) :
    bitAt bits i = bits[i]?.getD .white := by rfl

/-- In-place array update `bits.(i) <- c` preserving array length. -/
def setBit (bits : Bits) (i : ℕ) (c : Color) : Bits :=
  bits.setIfInBounds i c

theorem setBit_eq_setIfInBounds (bits : Bits) (i : ℕ) (c : Color) :
    setBit bits i c = bits.setIfInBounds i c := by rfl

@[simp]
theorem size_setBit (bits : Bits) (i : ℕ) (c : Color) :
    (setBit bits i c).size = bits.size := by
  unfold setBit
  exact Array.size_setIfInBounds

theorem bitAt_setBit_self {bits : Bits} {i : ℕ} (hi : i < bits.size) (c : Color) :
    bitAt (setBit bits i c) i = c := by
  unfold bitAt setBit
  rw [Array.getElem?_setIfInBounds_self]
  simp [hi]

theorem bitAt_setBit_ne (bits : Bits) {i j : ℕ} (hne : j ≠ i) (c : Color) :
    bitAt (setBit bits i c) j = bitAt bits j := by
  unfold bitAt setBit
  rw [Array.getElem?_setIfInBounds_ne (Ne.symm hne)]

/-- Node membership `mem_forest i f` in a forest `f`. -/
def memForest (i : ℕ) : Forest → Prop
  | .empty => False
  | .node j l r => i = j ∨ memForest i l ∨ memForest i r

@[simp]
theorem memForest_empty (i : ℕ) : memForest i .empty ↔ False := by rfl

theorem memForest_node_iff (i j : ℕ) (l r : Forest) :
    memForest i (.node j l r) ↔ i = j ∨ memForest i l ∨ memForest i r := by rfl

/-- Stack membership `mem_stack i st` in a ghost baton stack `st : List Forest`. -/
def memStack (i : ℕ) (st : List Forest) : Prop :=
  ∃ f ∈ st, memForest i f

@[simp]
theorem memStack_nil (i : ℕ) : memStack i [] ↔ False := by
  unfold memStack
  simp

theorem memStack_cons_iff (i : ℕ) (f : Forest) (st : List Forest) :
    memStack i (f :: st) ↔ memForest i f ∨ memStack i st := by
  unfold memStack
  simp

/-- Pairwise node-label disjointness between two forests. -/
def disjointForest (f₁ f₂ : Forest) : Prop :=
  ∀ i, memForest i f₁ → ¬ memForest i f₂

theorem disjointForest_iff (f₁ f₂ : Forest) :
    disjointForest f₁ f₂ ↔ ∀ i, memForest i f₁ → ¬ memForest i f₂ := by rfl

@[simp]
theorem disjointForest_empty_left (f : Forest) : disjointForest .empty f :=
  fun _ h => False.elim ((memForest_empty _).mp h)

@[simp]
theorem disjointForest_empty_right (f : Forest) : disjointForest f .empty :=
  fun _ _ h => False.elim ((memForest_empty _).mp h)

/-- Disjointness of a forest `f` from every forest in the ghost stack `baton`
(`disjoint_stack f baton`, Fig. 2, `main.tex:1058`). -/
def disjointStack (f : Forest) (baton : List Forest) : Prop :=
  ∀ g ∈ baton, disjointForest f g

theorem disjointStack_iff (f : Forest) (baton : List Forest) :
    disjointStack f baton ↔ ∀ g ∈ baton, disjointForest f g := by rfl

@[simp]
theorem disjointStack_nil (f : Forest) : disjointStack f [] :=
  fun _ h => nomatch h

theorem disjointStack_cons_iff (f g : Forest) (baton : List Forest) :
    disjointStack f (g :: baton) ↔ disjointForest f g ∧ disjointStack f baton := by
  unfold disjointStack
  simp

theorem disjointStack_symm_mem {f : Forest} {baton : List Forest}
    (hd : disjointStack f baton) {i : ℕ} (hf : memForest i f) : ¬ memStack i baton := by
  rintro ⟨g, hg, hgi⟩
  exact hd g hg i hf hgi

/-- Index validity and distinctness `valid_nums_forest f n` (Fig. 2, `main.tex:1057`):
every node index in `f` is `< n`, and all node indices in `f` are pairwise distinct. -/
def validNumsForest : Forest → ℕ → Prop
  | .empty, _ => True
  | .node i l r, n =>
      i < n ∧ ¬ memForest i l ∧ ¬ memForest i r ∧ disjointForest l r ∧
        validNumsForest l n ∧ validNumsForest r n

@[simp]
theorem validNumsForest_empty (n : ℕ) : validNumsForest .empty n ↔ True := by rfl

theorem validNumsForest_node_iff (i : ℕ) (l r : Forest) (n : ℕ) :
    validNumsForest (.node i l r) n ↔
      i < n ∧ ¬ memForest i l ∧ ¬ memForest i r ∧ disjointForest l r ∧
        validNumsForest l n ∧ validNumsForest r n := by rfl

theorem validNumsForest_lt {f : Forest} {n i : ℕ} (hv : validNumsForest f n)
    (hm : memForest i f) : i < n := by
  induction f with
  | empty => exact False.elim hm
  | node j l r ihl ihr =>
    rw [validNumsForest_node_iff] at hv
    rw [memForest_node_iff] at hm
    rcases hm with rfl | hl | hr
    · exact hv.1
    · exact ihl hv.2.2.2.2.1 hl
    · exact ihr hv.2.2.2.2.2 hr

/-- Exact number of valid colorings of a forest `f`:
- `coloringCount E = 1`,
- `coloringCount (N i l r) = (1 + coloringCount l) * coloringCount r`. -/
def coloringCount : Forest → ℕ
  | .empty => 1
  | .node _ l r => (1 + coloringCount l) * coloringCount r

@[simp]
theorem coloringCount_empty : coloringCount .empty = 1 := by rfl

@[simp]
theorem coloringCount_node (i : ℕ) (l r : Forest) :
    coloringCount (.node i l r) = (1 + coloringCount l) * coloringCount r := by rfl

theorem coloringCount_pos (f : Forest) : 0 < coloringCount f := by
  induction f with
  | empty => simp
  | node i l r _ ihr =>
    rw [coloringCount_node]
    exact Nat.mul_pos (by omega) ihr

/-- Parity of `coloringCount f`: `true` iff `f` admits an even number of valid colorings. -/
def evenForest : Forest → Bool
  | .empty => false
  | .node _ l r => (!evenForest l) || evenForest r

@[simp]
theorem evenForest_empty : evenForest .empty = false := by rfl

@[simp]
theorem evenForest_node (i : ℕ) (l r : Forest) :
    evenForest (.node i l r) = ((!evenForest l) || evenForest r) := by rfl

/-- `evenForest f` computes the exact parity of `coloringCount f`. -/
theorem evenForest_eq_decide_mod_two (f : Forest) :
    evenForest f = decide (coloringCount f % 2 = 0) := by
  induction f with
  | empty => rfl
  | node i l r ihl ihr =>
    rw [evenForest_node, coloringCount_node, ihl, ihr]
    have hmul : ((1 + coloringCount l) * coloringCount r) % 2 =
        ((1 + coloringCount l) % 2 * (coloringCount r % 2)) % 2 := Nat.mul_mod _ _ 2
    rw [hmul]
    have h1 : coloringCount l % 2 = 0 ∨ coloringCount l % 2 = 1 := by omega
    have h2 : coloringCount r % 2 = 0 ∨ coloringCount r % 2 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h1, h2, Nat.add_mod]

/-- All-white coloring `white_forest f bits` (Fig. 2, `main.tex:1077`): every node in `f`
is colored `White`. -/
def whiteForest : Forest → Bits → Prop
  | .empty, _ => True
  | .node i l r, bits => bitAt bits i = .white ∧ whiteForest l bits ∧ whiteForest r bits

@[simp]
theorem whiteForest_empty (bits : Bits) : whiteForest .empty bits ↔ True := by rfl

theorem whiteForest_node_iff (i : ℕ) (l r : Forest) (bits : Bits) :
    whiteForest (.node i l r) bits ↔
      bitAt bits i = .white ∧ whiteForest l bits ∧ whiteForest r bits := by rfl

theorem whiteForest_iff_forall (f : Forest) (bits : Bits) :
    whiteForest f bits ↔ ∀ i, memForest i f → bitAt bits i = .white := by
  induction f with
  | empty => simp
  | node j l r ihl ihr =>
    rw [whiteForest_node_iff, ihl, ihr]
    constructor
    · rintro ⟨hj, hl, hr⟩ i hm
      rw [memForest_node_iff] at hm
      rcases hm with rfl | hml | hmr
      · exact hj
      · exact hl i hml
      · exact hr i hmr
    · intro h
      refine ⟨h j (Or.inl rfl), fun i hi => h i (Or.inr (Or.inl hi)),
        fun i hi => h i (Or.inr (Or.inr hi))⟩

/-- Opposite extreme ("final" / `black_forest`) coloring reached at the end of `enum_eff f`:
the root `i` is `Black`, its children `l` are in `finalForest l`, and its siblings `r` are in
`finalForest r` when `evenForest l = true` and in `whiteForest r` otherwise. -/
def finalForest : Forest → Bits → Prop
  | .empty, _ => True
  | .node i l r, bits =>
      bitAt bits i = .black ∧ finalForest l bits ∧
        (if evenForest l then finalForest r bits else whiteForest r bits)

@[simp]
theorem finalForest_empty (bits : Bits) : finalForest .empty bits ↔ True := by rfl

theorem finalForest_node_iff (i : ℕ) (l r : Forest) (bits : Bits) :
    finalForest (.node i l r) bits ↔
      bitAt bits i = .black ∧ finalForest l bits ∧
        (if evenForest l then finalForest r bits else whiteForest r bits) := by rfl

/-- Either extreme coloring (`any_forest f bits`, Fig. 2, `main.tex:1059`). -/
def anyForest (f : Forest) (bits : Bits) : Prop :=
  whiteForest f bits ∨ finalForest f bits

theorem anyForest_iff (f : Forest) (bits : Bits) :
    anyForest f bits ↔ whiteForest f bits ∨ finalForest f bits := by rfl

@[simp]
theorem anyForest_empty (bits : Bits) : anyForest .empty bits ↔ True := by
  unfold anyForest
  simp

/-- Valid Koda-Ruskey forest coloring (`valid_coloring f bits`, Fig. 2, `main.tex:1066`):
if a node `i` is `White`, all its children in `l` must be `White`; if `Black`, children in `l`
need only form a valid coloring; in both cases sibling forest `r` forms a valid coloring. -/
def validColoring : Forest → Bits → Prop
  | .empty, _ => True
  | .node i l r, bits =>
      (if bitAt bits i = .white then whiteForest l bits else validColoring l bits) ∧
        validColoring r bits

@[simp]
theorem validColoring_empty (bits : Bits) : validColoring .empty bits ↔ True := by rfl

theorem validColoring_node_iff (i : ℕ) (l r : Forest) (bits : Bits) :
    validColoring (.node i l r) bits ↔
      (if bitAt bits i = .white then whiteForest l bits else validColoring l bits) ∧
        validColoring r bits := by rfl

/-- Unchanged stack predicate `unchanged st b₁ b₂` (Fig. 2, `main.tex:1069`). -/
def unchanged (st : List Forest) (b₁ b₂ : Bits) : Prop :=
  ∀ i, memStack i st → bitAt b₂ i = bitAt b₁ i

theorem unchanged_iff (st : List Forest) (b₁ b₂ : Bits) :
    unchanged st b₁ b₂ ↔ ∀ i, memStack i st → bitAt b₂ i = bitAt b₁ i := by rfl

/-- Stack-inversion predicate `inverse st b₁ b₂` (Fig. 2, `main.tex:1063, 1070, 1073`):
each head forest `f` flips between `whiteForest f` and `finalForest f`, while the tail stack
`st` is preserved when `evenForest f` is `true` and inverted when `evenForest f` is `false`. -/
def inverse : List Forest → Bits → Bits → Prop
  | [], _, _ => True
  | f :: st, b₁, b₂ =>
      ((whiteForest f b₁ ∧ finalForest f b₂) ∨ (finalForest f b₁ ∧ whiteForest f b₂)) ∧
        (if evenForest f then unchanged st b₁ b₂ else inverse st b₁ b₂)

@[simp]
theorem inverse_nil (b₁ b₂ : Bits) : inverse [] b₁ b₂ ↔ True := by rfl

theorem inverse_cons_iff (f : Forest) (st : List Forest) (b₁ b₂ : Bits) :
    inverse (f :: st) b₁ b₂ ↔
      ((whiteForest f b₁ ∧ finalForest f b₂) ∨ (finalForest f b₁ ∧ whiteForest f b₂)) ∧
        (if evenForest f then unchanged st b₁ b₂ else inverse st b₁ b₂) := by rfl

/-! ### Algebraic & Congruence Laws for Colorings and `inverse` -/

theorem whiteForest_congr {f : Forest} {b₁ b₂ : Bits}
    (heq : ∀ i, memForest i f → bitAt b₂ i = bitAt b₁ i) :
    whiteForest f b₁ ↔ whiteForest f b₂ := by
  rw [whiteForest_iff_forall, whiteForest_iff_forall]
  constructor
  · intro h i hi; rw [heq i hi]; exact h i hi
  · intro h i hi; rw [← heq i hi]; exact h i hi

theorem finalForest_congr {f : Forest} {b₁ b₂ : Bits}
    (heq : ∀ i, memForest i f → bitAt b₂ i = bitAt b₁ i) :
    finalForest f b₁ ↔ finalForest f b₂ := by
  induction f with
  | empty => simp
  | node j l r ihl ihr =>
    have hj : bitAt b₂ j = bitAt b₁ j := heq j (Or.inl rfl)
    have hl : finalForest l b₁ ↔ finalForest l b₂ :=
      ihl fun i hi => heq i (Or.inr (Or.inl hi))
    have hrf : finalForest r b₁ ↔ finalForest r b₂ :=
      ihr fun i hi => heq i (Or.inr (Or.inr hi))
    have hrw : whiteForest r b₁ ↔ whiteForest r b₂ :=
      whiteForest_congr fun i hi => heq i (Or.inr (Or.inr hi))
    rw [finalForest_node_iff, finalForest_node_iff, hj, hl]
    cases evenForest l <;> simp [hrf, hrw]

theorem validColoring_congr {f : Forest} {b₁ b₂ : Bits}
    (heq : ∀ i, memForest i f → bitAt b₂ i = bitAt b₁ i) :
    validColoring f b₁ ↔ validColoring f b₂ := by
  induction f with
  | empty => simp
  | node j l r ihl ihr =>
    have hj : bitAt b₂ j = bitAt b₁ j := heq j (Or.inl rfl)
    have hlw : whiteForest l b₁ ↔ whiteForest l b₂ :=
      whiteForest_congr fun i hi => heq i (Or.inr (Or.inl hi))
    have hlv : validColoring l b₁ ↔ validColoring l b₂ :=
      ihl fun i hi => heq i (Or.inr (Or.inl hi))
    have hrv : validColoring r b₁ ↔ validColoring r b₂ :=
      ihr fun i hi => heq i (Or.inr (Or.inr hi))
    rw [validColoring_node_iff, validColoring_node_iff, hj, hrv]
    by_cases h : bitAt b₁ j = .white <;> simp [h, hlw, hlv]

theorem whiteForest_validColoring {f : Forest} {bits : Bits} (hw : whiteForest f bits) :
    validColoring f bits := by
  induction f with
  | empty => trivial
  | node i l r _ ihr =>
    rw [whiteForest_node_iff] at hw
    rw [validColoring_node_iff]
    simp only [hw.1, ↓reduceIte]
    exact ⟨hw.2.1, ihr hw.2.2⟩

theorem finalForest_validColoring {f : Forest} {bits : Bits} (hf : finalForest f bits) :
    validColoring f bits := by
  induction f with
  | empty => trivial
  | node i l r ihl ihr =>
    rw [finalForest_node_iff] at hf
    rw [validColoring_node_iff]
    have hne : bitAt bits i ≠ .white := by rw [hf.1]; decide
    simp only [hne, ↓reduceIte]
    refine ⟨ihl hf.2.1, ?_⟩
    cases he : evenForest l
    · rw [he] at hf; exact whiteForest_validColoring hf.2.2
    · rw [he] at hf; exact ihr hf.2.2

theorem finalForest_unique_on_mem {f : Forest} {b₁ b₂ : Bits}
    (h₁ : finalForest f b₁) (h₂ : finalForest f b₂) :
    ∀ i, memForest i f → bitAt b₂ i = bitAt b₁ i := by
  induction f with
  | empty => intro _ hm; exact False.elim hm
  | node j l r ihl ihr =>
    rw [finalForest_node_iff] at h₁ h₂
    intro i hm
    rw [memForest_node_iff] at hm
    rcases hm with rfl | hml | hmr
    · rw [h₁.1, h₂.1]
    · exact ihl h₁.2.1 h₂.2.1 i hml
    · cases he : evenForest l
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
        rw [(whiteForest_iff_forall r b₁).mp h₁.2.2 i hmr,
          (whiteForest_iff_forall r b₂).mp h₂.2.2 i hmr]
      · simp only [he, ↓reduceIte] at h₁ h₂
        exact ihr h₁.2.2 h₂.2.2 i hmr

theorem whiteForest_unique_on_mem {f : Forest} {b₁ b₂ : Bits}
    (h₁ : whiteForest f b₁) (h₂ : whiteForest f b₂) :
    ∀ i, memForest i f → bitAt b₂ i = bitAt b₁ i := by
  intro i hm
  rw [(whiteForest_iff_forall f b₁).mp h₁ i hm, (whiteForest_iff_forall f b₂).mp h₂ i hm]

theorem unchanged_refl (st : List Forest) (b : Bits) : unchanged st b b :=
  fun _ _ => rfl

theorem unchanged_trans {st : List Forest} {b₀ b₁ b₂ : Bits}
    (h₁ : unchanged st b₀ b₁) (h₂ : unchanged st b₁ b₂) : unchanged st b₀ b₂ :=
  fun i hi => (h₂ i hi).trans (h₁ i hi)

theorem unchanged_cons_iff (f : Forest) (st : List Forest) (b₁ b₂ : Bits) :
    unchanged (f :: st) b₁ b₂ ↔
      (∀ i, memForest i f → bitAt b₂ i = bitAt b₁ i) ∧ unchanged st b₁ b₂ := by
  unfold unchanged
  constructor
  · intro h
    exact ⟨fun i hi => h i ((memStack_cons_iff i f st).mpr (Or.inl hi)),
      fun i hi => h i ((memStack_cons_iff i f st).mpr (Or.inr hi))⟩
  · rintro ⟨hf, hst⟩ i hi
    rw [memStack_cons_iff] at hi
    rcases hi with h | h
    · exact hf i h
    · exact hst i h

theorem unchanged_inverse_trans {st : List Forest} {b₀ b₁ b₂ : Bits}
    (hu : unchanged st b₀ b₁) (hi : inverse st b₁ b₂) : inverse st b₀ b₂ := by
  induction st with
  | nil => trivial
  | cons f rest ih =>
    rw [unchanged_cons_iff] at hu
    rw [inverse_cons_iff] at hi ⊢
    constructor
    · rcases hi.1 with ⟨hw, hf⟩ | ⟨hf, hw⟩
      · exact Or.inl ⟨(whiteForest_congr hu.1).mpr hw, hf⟩
      · exact Or.inr ⟨(finalForest_congr hu.1).mpr hf, hw⟩
    · cases he : evenForest f
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        exact ih hu.2 hi.2
      · simp only [he, ↓reduceIte] at hi ⊢
        exact unchanged_trans hu.2 hi.2

theorem inverse_unchanged_trans {st : List Forest} {b₀ b₁ b₂ : Bits}
    (hi : inverse st b₀ b₁) (hu : unchanged st b₁ b₂) : inverse st b₀ b₂ := by
  induction st with
  | nil => trivial
  | cons f rest ih =>
    rw [unchanged_cons_iff] at hu
    rw [inverse_cons_iff] at hi ⊢
    constructor
    · rcases hi.1 with ⟨hw, hf⟩ | ⟨hf, hw⟩
      · exact Or.inl ⟨hw, (finalForest_congr hu.1).mp hf⟩
      · exact Or.inr ⟨hf, (whiteForest_congr hu.1).mp hw⟩
    · cases he : evenForest f
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        exact ih hi.2 hu.2
      · simp only [he, ↓reduceIte] at hi ⊢
        exact unchanged_trans hi.2 hu.2

/-- **Involution Law**: applying `inverse st` twice restores every node in `st`
(`unchanged st b₀ b₂`). -/
theorem inverse_trans_unchanged {st : List Forest} {b₀ b₁ b₂ : Bits}
    (h₁ : inverse st b₀ b₁) (h₂ : inverse st b₁ b₂) : unchanged st b₀ b₂ := by
  induction st with
  | nil => intro i hi; exact False.elim ((memStack_nil i).mp hi)
  | cons f rest ih =>
    rw [inverse_cons_iff] at h₁ h₂
    rw [unchanged_cons_iff]
    constructor
    · intro i hmem
      cases f with
      | empty => exact False.elim hmem
      | node j l r =>
        rcases h₁.1 with ⟨hw₀, hf₁⟩ | ⟨hf₀, hw₁⟩
        · rcases h₂.1 with ⟨hw₁, _⟩ | ⟨_, hw₂⟩
          · rw [whiteForest_node_iff] at hw₁
            rw [finalForest_node_iff] at hf₁
            have : Color.white = Color.black := hw₁.1.symm.trans hf₁.1
            cases this
          · exact whiteForest_unique_on_mem hw₀ hw₂ i hmem
        · rcases h₂.1 with ⟨_, hf₂⟩ | ⟨hf₁, _⟩
          · exact finalForest_unique_on_mem hf₀ hf₂ i hmem
          · rw [whiteForest_node_iff] at hw₁
            rw [finalForest_node_iff] at hf₁
            have : Color.white = Color.black := hw₁.1.symm.trans hf₁.1
            cases this
    · cases he : evenForest f
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
        exact ih h₁.2 h₂.2
      · simp only [he, ↓reduceIte] at h₁ h₂
        exact unchanged_trans h₁.2 h₂.2

/-- Combining two `unchanged ∨ inverse` transitions over a stack stays in `unchanged ∨ inverse`. -/
theorem unchanged_or_inverse_trans {st : List Forest} {b₀ b₁ b₂ : Bits}
    (h₁ : unchanged st b₀ b₁ ∨ inverse st b₀ b₁)
    (h₂ : unchanged st b₁ b₂ ∨ inverse st b₁ b₂) :
    unchanged st b₀ b₂ ∨ inverse st b₀ b₂ := by
  rcases h₁ with hu₁ | hi₁ <;> rcases h₂ with hu₂ | hi₂
  · exact Or.inl (unchanged_trans hu₁ hu₂)
  · exact Or.inr (unchanged_inverse_trans hu₁ hi₂)
  · exact Or.inr (inverse_unchanged_trans hi₁ hu₂)
  · exact Or.inl (inverse_trans_unchanged hi₁ hi₂)

/-! ### Effectful Koda-Ruskey Implementation (Fig. 2, `main.tex:1040–1079`) -/

/-- Effect signature `effect Yield : unit` (Fig. 2, `main.tex:1040`). -/
inductive YieldEff : Type → Type where
  /-- Yield the current valid forest coloring in `bits`. -/
  | yield : YieldEff PUnit

/-- Inner deep handler `| effect Yield k -> enum_eff r baton; continue k ()` for `enum_eff`
(Fig. 2, `main.tex:1050–1054`). -/
def yieldHandler (enumR : EffComp Bits YieldEff (Except HandlerError PUnit)) :
    DeepHandler Bits YieldEff YieldEff
      (Except HandlerError PUnit) (Except HandlerError PUnit) where
  onValue res := pure res
  onEffect
    | .yield =>
        embedInBranch enumR >>= fun
          | .error err => pure (.error err)
          | .ok _ => continueK .unit

@[simp]
theorem yieldHandler_onValue (enumR : EffComp Bits YieldEff (Except HandlerError PUnit))
    (res : Except HandlerError PUnit) :
    (yieldHandler enumR).onValue res = pure res := by rfl

@[simp]
theorem yieldHandler_onEffect (enumR : EffComp Bits YieldEff (Except HandlerError PUnit)) :
    (yieldHandler enumR).onEffect .yield =
      (embedInBranch enumR >>= fun
        | .error err => pure (.error err)
        | .ok _ => continueK .unit) := by rfl

/-- Effectful Koda-Ruskey enumeration `enum_eff` (Fig. 2, `main.tex:1043–1056`), defined by
structural recursion on `f : Forest` (`variant f`, `main.tex:1064`). Note that `baton` is
purely `@ghost` in Fig. 2 and appears only in the verification specification below. -/
def enumEff : Forest → EffComp Bits YieldEff (Except HandlerError PUnit)
  | .empty => perform YieldEff.yield >>= fun _ => pure (.ok .unit)
  | .node i l r =>
      getState >>= fun bits =>
      if bitAt bits i = .white then
        enumEff r >>= fun
          | .error err => pure (.error err)
          | .ok _ =>
              modifyState (fun b => setBit b i .black) >>= fun _ =>
              handleDeep (yieldHandler (enumEff r)) (enumEff l) >>= fun
                | .error err => pure (.error err)
                | .ok res => pure res
      else
        (handleDeep (yieldHandler (enumEff r)) (enumEff l) >>= fun
          | .error err => pure (.error err)
          | .ok res => pure res) >>= fun
            | .error err => pure (.error err)
            | .ok _ =>
                modifyState (fun b => setBit b i .white) >>= fun _ =>
                enumEff r

theorem enumEff_empty :
    enumEff .empty = (perform YieldEff.yield >>= fun _ => pure (.ok .unit)) := by rfl

theorem enumEff_node (i : ℕ) (l r : Forest) :
    enumEff (.node i l r) =
      (getState >>= fun bits =>
        if bitAt bits i = .white then
          enumEff r >>= fun
            | .error err => pure (.error err)
            | .ok _ =>
                modifyState (fun b => setBit b i .black) >>= fun _ =>
                handleDeep (yieldHandler (enumEff r)) (enumEff l) >>= fun
                  | .error err => pure (.error err)
                  | .ok res => pure res
        else
          (handleDeep (yieldHandler (enumEff r)) (enumEff l) >>= fun
            | .error err => pure (.error err)
            | .ok res => pure res) >>= fun
              | .error err => pure (.error err)
              | .ok _ =>
                  modifyState (fun b => setBit b i .white) >>= fun _ =>
                  enumEff r) := by rfl

/-- Top-level Koda-Ruskey entry point `koda_ruskey (f : forest)`
(Fig. 2, `main.tex:1042, 1075`). -/
def kodaRuskey (f : Forest) : EffComp Bits YieldEff (Except HandlerError PUnit) :=
  enumEff f

theorem kodaRuskey_eq (f : Forest) : kodaRuskey f = enumEff f := by rfl

/-! ### Complete Verification of `enum_eff` and `koda_ruskey` Against Fig. 2 -/

/-- Local protocol `protocol Yield` for `enum_eff f baton` with array length `n` and entry
state `oldBits` (Fig. 2, `main.tex:1065–1074`, with the repaired frame guard
`¬ memForest i f ∧ ¬ memStack i baton` in `pre`; see
`kodaRuskey_l1068_literal_requires_refuted`). -/
def yieldProtocol (f : Forest) (baton : List Forest) (n : ℕ) (oldBits : Bits) :
    Protocol Bits YieldEff where
  pre
    | .yield, bits =>
        bits.size = n ∧
        validColoring f bits ∧
        (∀ i, ¬ memForest i f → ¬ memStack i baton → bitAt bits i = bitAt oldBits i) ∧
        (unchanged baton oldBits bits ∨ inverse baton oldBits bits)
  post
    | .yield, effBits, newBits, _ =>
        newBits.size = n ∧
        (∀ i, ¬ memStack i baton → bitAt newBits i = bitAt effBits i) ∧
        inverse baton effBits newBits

theorem yieldProtocol_pre_iff (f : Forest) (baton : List Forest) (n : ℕ) (oldBits bits : Bits) :
    (yieldProtocol f baton n oldBits).pre .yield bits ↔
      bits.size = n ∧
      validColoring f bits ∧
      (∀ i, ¬ memForest i f → ¬ memStack i baton → bitAt bits i = bitAt oldBits i) ∧
      (unchanged baton oldBits bits ∨ inverse baton oldBits bits) := by rfl

theorem yieldProtocol_post_iff (f : Forest) (baton : List Forest) (n : ℕ)
    (oldBits effBits newBits : Bits) :
    (yieldProtocol f baton n oldBits).post .yield effBits newBits .unit ↔
      newBits.size = n ∧
      (∀ i, ¬ memStack i baton → bitAt newBits i = bitAt effBits i) ∧
      inverse baton effBits newBits := by rfl

/-- Postcondition of `enum_eff f baton` (Fig. 2, `main.tex:1060–1063`):
one-shot safety (`res = .ok .unit`), preserved array length `n`, frame outside `f` and `baton`,
and `inverse (f :: baton) oldBits finalBits`. -/
def enumPost (f : Forest) (baton : List Forest) (n : ℕ) (oldBits finalBits : Bits)
    (res : Except HandlerError PUnit) : Prop :=
  res = .ok .unit ∧
  finalBits.size = n ∧
  (∀ i, ¬ memForest i f → ¬ memStack i baton → bitAt finalBits i = bitAt oldBits i) ∧
  inverse (f :: baton) oldBits finalBits

theorem enumPost_iff (f : Forest) (baton : List Forest) (n : ℕ) (oldBits finalBits : Bits)
    (res : Except HandlerError PUnit) :
    enumPost f baton n oldBits finalBits res ↔
      res = .ok .unit ∧
      finalBits.size = n ∧
      (∀ i, ¬ memForest i f → ¬ memStack i baton → bitAt finalBits i = bitAt oldBits i) ∧
      inverse (f :: baton) oldBits finalBits := by rfl

/-- Helper: verify the inner `try enum_eff l (r :: baton) with | Yield k -> enum_eff r baton;
continue k ()` handler block inside `enum_eff (node i l r) baton` using `deepHandler_soundness`. -/
private theorem enumEff_inner_try_verifies
    {i n : ℕ} {l r : Forest} {baton : List Forest} {bits₀ bitsStart : Bits}
    (hvalid : validNumsForest (.node i l r) n)
    (hdisj : disjointStack (.node i l r) baton)
    (hsizeStart : bitsStart.size = n)
    (hbitI : bitAt bitsStart i = .black)
    (hframeStart : ∀ j, ¬ memForest j (.node i l r) → ¬ memStack j baton →
      bitAt bitsStart j = bitAt bits₀ j)
    (hbatonStart : unchanged baton bits₀ bitsStart ∨ inverse baton bits₀ bitsStart)
    (hanyL : anyForest l bitsStart)
    (hanyR : anyForest r bitsStart)
    (ihl : ∀ (baton' : List Forest) (b : Bits),
      disjointStack l baton' → anyForest l b → b.size = n →
      ClientWP (yieldProtocol l baton' n b) (enumPost l baton' n b) (enumEff l) b)
    (ihr : ∀ (baton' : List Forest) (b : Bits),
      disjointStack r baton' → anyForest r b → b.size = n →
      ClientWP (yieldProtocol r baton' n b) (enumPost r baton' n b) (enumEff r) b) :
    ClientWP (yieldProtocol (.node i l r) baton n bits₀)
      (fun bitsFin res => enumPost l (r :: baton) n bitsStart bitsFin res)
      (handleDeep (yieldHandler (enumEff r)) (enumEff l) >>= fun
        | .error err => pure (.error err)
        | .ok res => pure res)
      bitsStart := by
  rw [validNumsForest_node_iff] at hvalid
  rcases hvalid with ⟨_, hiL, hiR, hdisjLR, _, _⟩
  have hdisjR : disjointStack r baton := fun g hg j hj =>
    hdisj g hg j (Or.inr (Or.inr hj))
  have hdisjL : disjointStack l (r :: baton) := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact hdisjLR
    · exact fun j hj => hdisj g hg' j (Or.inr (Or.inl hj))
  have hiNotBaton : ¬ memStack i baton :=
    disjointStack_symm_mem hdisj (Or.inl rfl)
  have hcL : ClientVerifies (fun b => yieldProtocol l (r :: baton) n b) (· = bitsStart)
      (enumEff l) (fun b => enumPost l (r :: baton) n b) := by
    rw [clientVerifies_iff]
    intro b hb
    rw [hb]
    exact ihl (r :: baton) bitsStart hdisjL hanyL hsizeStart
  have hhR : DeepHandlerVerifies
      (fun b => yieldProtocol l (r :: baton) n b)
      (fun _ => yieldProtocol (.node i l r) baton n bits₀)
      (· = bitsStart)
      (fun b => enumPost l (r :: baton) n b)
      (fun b => enumPost l (r :: baton) n b)
      (yieldHandler (enumEff r)) :=
    { valueVC := fun _ s a hinit hpost => by
        subst hinit
        simp only [yieldHandler, clientWP_pure]
        exact hpost
      effectVC := fun initS effBits _ op hinit hop => by
        cases hinit
        cases op with
        | yield =>
          rcases hop with ⟨heffSize, hvalL, heffFrame, heffBaton⟩
          have heffI : bitAt effBits i = .black := by
            have hnotSt : ¬ memStack i (r :: baton) := by
              rw [memStack_cons_iff]
              exact fun h => h.elim hiR hiNotBaton
            rw [heffFrame i hiL hnotSt, hbitI]
          have hanyReff : anyForest r effBits := by
            rcases heffBaton with hu | hinv
            · rw [unchanged_cons_iff] at hu
              rcases hanyR with hw | hf
              · exact Or.inl ((whiteForest_congr hu.1).mp hw)
              · exact Or.inr ((finalForest_congr hu.1).mp hf)
            · rw [inverse_cons_iff] at hinv
              rcases hinv.1 with ⟨_, hf⟩ | ⟨_, hw⟩
              · exact Or.inr hf
              · exact Or.inl hw
          have hbatonEff : unchanged baton bits₀ effBits ∨ inverse baton bits₀ effBits := by
            apply unchanged_or_inverse_trans hbatonStart
            rcases heffBaton with hu | hinv
            · rw [unchanged_cons_iff] at hu
              exact Or.inl hu.2
            · rw [inverse_cons_iff] at hinv
              cases he : evenForest r
              · simp only [he, Bool.false_eq_true, ↓reduceIte] at hinv
                exact Or.inr hinv.2
              · simp only [he, ↓reduceIte] at hinv
                exact Or.inl hinv.2
          have hmR : ClientWP (yieldProtocol (.node i l r) baton n bits₀)
              (enumPost r baton n effBits) (enumEff r) effBits := by
            refine (ihr baton effBits hdisjR hanyReff heffSize).weakenProtocol ?_ ?_
            · intro _ op' b hpre
              cases op' with
              | yield =>
                rcases hpre with ⟨hbSize, hvalR, hbFrame, hbBaton⟩
                have hbI : bitAt b i = .black := by
                  rw [hbFrame i hiR hiNotBaton, heffI]
                have hvalLb : validColoring l b := by
                  refine (validColoring_congr ?_).mp hvalL
                  intro j hjL
                  exact hbFrame j (fun hjR => hdisjLR j hjL hjR)
                    (fun hst => hdisjL _ (List.mem_cons_of_mem _ hst.choose_spec.1) j hjL
                      hst.choose_spec.2)
                refine ⟨hbSize, ?_, ?_, unchanged_or_inverse_trans hbatonEff hbBaton⟩
                · rw [validColoring_node_iff]
                  have hne : bitAt b i ≠ .white := by rw [hbI]; decide
                  simp only [hne, ↓reduceIte]
                  exact ⟨hvalLb, hvalR⟩
                · intro j hjF hjB
                  have hjR : ¬ memForest j r := fun h => hjF (Or.inr (Or.inr h))
                  have hjL : ¬ memForest j l := fun h => hjF (Or.inr (Or.inl h))
                  have hjRB : ¬ memStack j (r :: baton) := by
                    rw [memStack_cons_iff]
                    exact fun h => h.elim hjR hjB
                  rw [hbFrame j hjR hjB, heffFrame j hjL hjRB, hframeStart j hjF hjB]
            · intro _ op' s₁ s₂ _ _ hpost
              cases op' with
              | yield => exact hpost
          simp only [yieldHandler]
          refine branchVerifies_embedInBranch_bind hmR ?_
          rintro midBits res ⟨rfl, hmidSize, hmidFrame, hmidInv⟩
          dsimp only
          rw [branchVerifies_continueK_iff]
          refine ⟨rfl, ?_, fun s' finalRes hpost => ?_⟩
          · rw [handlerContSpec_pre]
            refine ⟨hmidSize, ?_, hmidInv⟩
            intro j hj
            rw [memStack_cons_iff] at hj
            exact hmidFrame j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))
          · rw [handlerContSpec_post] at hpost
            exact hpost }
  have hsound := (clientVerifies_iff ..).mp (deepHandler_soundness hcL hhR) bitsStart rfl
  refine ClientWP.bind hsound fun bitsFin r hr => ?_
  rcases hr with ⟨res, rfl, hpost⟩
  simp only [clientWP_pure]
  exact hpost

/-- **Complete Verification of `enum_eff` (Fig. 2, `main.tex:1043–1074`)**:
proved by structural induction on `f : Forest` (`variant f`), discharging both deep-handler
blocks via `deepHandler_soundness`. -/
theorem enumEff_verifies (f : Forest) (baton : List Forest) (n : ℕ) (bits₀ : Bits)
    (hvalid : validNumsForest f n) (hdisj : disjointStack f baton)
    (hany : anyForest f bits₀) (hsize : bits₀.size = n) :
    ClientWP (yieldProtocol f baton n bits₀) (enumPost f baton n bits₀) (enumEff f) bits₀ := by
  induction f generalizing baton bits₀ with
  | empty =>
    rw [enumEff_empty, clientWP_bind_perform_iff]
    refine ⟨⟨hsize, trivial, fun _ _ _ => rfl, Or.inl (unchanged_refl baton bits₀)⟩, ?_⟩
    intro bits₁ _ ⟨hsize₁, hframe₁, hinv₁⟩
    rw [clientWP_pure]
    refine ⟨rfl, hsize₁, fun i _ hnotB => hframe₁ i hnotB, ?_⟩
    rw [inverse_cons_iff]
    exact ⟨Or.inl ⟨trivial, trivial⟩, hinv₁⟩
  | node i l r ihl ihr =>
    have hvalidNode := hvalid
    rw [validNumsForest_node_iff] at hvalid
    rcases hvalid with ⟨hiLt, hiL, hiR, hdisjLR, hvL, hvR⟩
    have hdisjR : disjointStack r baton := fun g hg j hj =>
      hdisj g hg j (Or.inr (Or.inr hj))
    have hiNotBaton : ¬ memStack i baton :=
      disjointStack_symm_mem hdisj (Or.inl rfl)
    rw [enumEff_node, clientWP_bind_getState]
    by_cases hwhite : bitAt bits₀ i = .white
    · simp only [hwhite, ↓reduceIte]
      have hw₀ : whiteForest (.node i l r) bits₀ := by
        rcases hany with hw | hf
        · exact hw
        · rw [finalForest_node_iff] at hf
          have : Color.white = Color.black := hwhite.symm.trans hf.1
          cases this
      rw [whiteForest_node_iff] at hw₀
      rcases hw₀ with ⟨_, hwL₀, hwR₀⟩
      have hStep1 : ClientWP (yieldProtocol (.node i l r) baton n bits₀)
          (enumPost r baton n bits₀) (enumEff r) bits₀ := by
        refine (ihr baton bits₀ hvR hdisjR (Or.inl hwR₀) hsize).weakenProtocol ?_ ?_
        · intro _ op' b hpre
          cases op' with
          | yield =>
            rcases hpre with ⟨hbSize, hvalR, hbFrame, hbBaton⟩
            have hbI : bitAt b i = .white := by
              rw [hbFrame i hiR hiNotBaton, hwhite]
            have hwLb : whiteForest l b := by
              refine (whiteForest_congr ?_).mp hwL₀
              intro j hjL
              exact hbFrame j (fun hjR => hdisjLR j hjL hjR)
                (disjointStack_symm_mem hdisj (Or.inr (Or.inl hjL)))
            refine ⟨hbSize, ?_, ?_, hbBaton⟩
            · rw [validColoring_node_iff]
              simp only [hbI, ↓reduceIte]
              exact ⟨hwLb, hvalR⟩
            · intro j hjF hjB
              exact hbFrame j (fun h => hjF (Or.inr (Or.inr h))) hjB
        · intro _ op' _ _ _ _ hp
          cases op' with
          | yield => exact hp
      refine ClientWP.bind hStep1 ?_
      rintro bits₁ res₁ ⟨rfl, hsize₁, hframe₁, hinv₁⟩
      dsimp only
      refine ClientWP.bind (Mid := fun b _ => b = setBit bits₁ i .black) (by simp) ?_
      rintro bits₂ _ rfl
      have hiLt₁ : i < bits₁.size := hsize₁ ▸ hiLt
      have hsize₂ : (setBit bits₁ i .black).size = n := by rw [size_setBit, hsize₁]
      have hbitI₂ : bitAt (setBit bits₁ i .black) i = .black := bitAt_setBit_self hiLt₁ .black
      have hagree₂₁ : ∀ j, j ≠ i → bitAt (setBit bits₁ i .black) j = bitAt bits₁ j :=
        fun j hj => bitAt_setBit_ne bits₁ hj .black
      have hframe₂ : ∀ j, ¬ memForest j (.node i l r) → ¬ memStack j baton →
          bitAt (setBit bits₁ i .black) j = bitAt bits₀ j := by
        intro j hjF hjB
        have hne : j ≠ i := fun h => hjF (Or.inl h)
        rw [hagree₂₁ j hne, hframe₁ j (fun h => hjF (Or.inr (Or.inr h))) hjB]
      have hinv₁₂ : inverse (r :: baton) bits₀ (setBit bits₁ i .black) := by
        refine inverse_unchanged_trans hinv₁ ?_
        rw [unchanged_cons_iff]
        exact ⟨fun j hj => hagree₂₁ j (fun h => hiR (h ▸ hj)),
          fun j hj => hagree₂₁ j (fun h => hiNotBaton (h ▸ hj))⟩
      have hbaton₂ : unchanged baton bits₀ (setBit bits₁ i .black) ∨
          inverse baton bits₀ (setBit bits₁ i .black) := by
        rw [inverse_cons_iff] at hinv₁₂
        cases he : evenForest r
        · simp only [he, Bool.false_eq_true, ↓reduceIte] at hinv₁₂
          exact Or.inr hinv₁₂.2
        · simp only [he, ↓reduceIte] at hinv₁₂
          exact Or.inl hinv₁₂.2
      have hwL₂ : whiteForest l (setBit bits₁ i .black) := by
        refine (whiteForest_congr ?_).mp hwL₀
        intro j hjL
        have hne : j ≠ i := fun h => hiL (h ▸ hjL)
        rw [hagree₂₁ j hne, hframe₁ j (fun hjR => hdisjLR j hjL hjR)
          (disjointStack_symm_mem hdisj (Or.inr (Or.inl hjL)))]
      have hfR₂ : finalForest r (setBit bits₁ i .black) := by
        rw [inverse_cons_iff] at hinv₁₂
        rcases hinv₁₂.1 with ⟨_, hf⟩ | ⟨hf₀, _⟩
        · exact hf
        · cases r with
          | empty => trivial
          | node jr lr rr =>
            rw [whiteForest_node_iff] at hwR₀
            rw [finalForest_node_iff] at hf₀
            have : Color.white = Color.black := hwR₀.1.symm.trans hf₀.1
            cases this
      have hStep3 := enumEff_inner_try_verifies hvalidNode hdisj hsize₂ hbitI₂ hframe₂ hbaton₂
        (Or.inl hwL₂) (Or.inr hfR₂)
        (fun st b hd ha hs => ihl st b hvL hd ha hs)
        (fun st b hd ha hs => ihr st b hvR hd ha hs)
      refine hStep3.mono ?_
      rintro bits₃ res₃ ⟨rfl, hsize₃, hframe₃, hinv₃⟩
      refine ⟨rfl, hsize₃, ?_, ?_⟩
      · intro j hjF hjB
        have hjL : ¬ memForest j l := fun h => hjF (Or.inr (Or.inl h))
        have hjRB : ¬ memStack j (r :: baton) := by
          rw [memStack_cons_iff]
          exact fun h => h.elim (fun hr => hjF (Or.inr (Or.inr hr))) hjB
        rw [hframe₃ j hjL hjRB, hframe₂ j hjF hjB]
      · rw [inverse_cons_iff] at hinv₃ ⊢
        have hbitI₃ : bitAt bits₃ i = .black := by
          have hjRB : ¬ memStack i (r :: baton) := by
            rw [memStack_cons_iff]
            exact fun h => h.elim hiR hiNotBaton
          rw [hframe₃ i hiL hjRB, hbitI₂]
        have hfL₃ : finalForest l bits₃ := by
          rcases hinv₃.1 with ⟨_, hf⟩ | ⟨hf₂, _⟩
          · exact hf
          · cases l with
            | empty => trivial
            | node jl ll rl =>
              rw [whiteForest_node_iff] at hwL₂
              rw [finalForest_node_iff] at hf₂
              have : Color.white = Color.black := hwL₂.1.symm.trans hf₂.1
              cases this
        cases heL : evenForest l
        · simp only [heL, Bool.false_eq_true, ↓reduceIte] at hinv₃
          have huRB : unchanged (r :: baton) bits₀ bits₃ :=
            inverse_trans_unchanged hinv₁₂ hinv₃.2
          rw [unchanged_cons_iff] at huRB
          have hwR₃ : whiteForest r bits₃ := (whiteForest_congr huRB.1).mp hwR₀
          refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
          · rw [whiteForest_node_iff]; exact ⟨hwhite, hwL₀, hwR₀⟩
          · rw [finalForest_node_iff]
            simp only [heL, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hbitI₃, hfL₃, hwR₃⟩
          · rw [evenForest_node, heL]
            simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
            exact huRB.2
        · simp only [heL, ↓reduceIte] at hinv₃
          have hinvRB : inverse (r :: baton) bits₀ bits₃ :=
            inverse_unchanged_trans hinv₁₂ hinv₃.2
          rw [unchanged_cons_iff] at hinv₃
          have hfR₃ : finalForest r bits₃ := (finalForest_congr hinv₃.2.1).mp hfR₂
          rw [inverse_cons_iff] at hinvRB
          refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
          · rw [whiteForest_node_iff]; exact ⟨hwhite, hwL₀, hwR₀⟩
          · rw [finalForest_node_iff]
            simp only [heL, ↓reduceIte]
            exact ⟨hbitI₃, hfL₃, hfR₃⟩
          · rw [evenForest_node, heL]
            simp only [Bool.not_true, Bool.false_or]
            exact hinvRB.2
    · simp only [hwhite, ↓reduceIte]
      have hf₀ : finalForest (.node i l r) bits₀ := by
        rcases hany with hw | hf
        · rw [whiteForest_node_iff] at hw
          exact False.elim (hwhite hw.1)
        · exact hf
      rw [finalForest_node_iff] at hf₀
      rcases hf₀ with ⟨hbitI₀, hfL₀, hR₀⟩
      have hanyR₀ : anyForest r bits₀ := by
        cases heL : evenForest l
        · simp only [heL, Bool.false_eq_true, ↓reduceIte] at hR₀
          exact Or.inl hR₀
        · simp only [heL, ↓reduceIte] at hR₀
          exact Or.inr hR₀
      have hStep1 := enumEff_inner_try_verifies hvalidNode hdisj hsize hbitI₀
        (fun _ _ _ => rfl) (Or.inl (unchanged_refl baton bits₀))
        (Or.inr hfL₀) hanyR₀
        (fun st b hd ha hs => ihl st b hvL hd ha hs)
        (fun st b hd ha hs => ihr st b hvR hd ha hs)
      refine ClientWP.bind hStep1 ?_
      rintro bits₁ res₁ ⟨rfl, hsize₁, hframe₁, hinv₁⟩
      dsimp only
      refine ClientWP.bind (Mid := fun b _ => b = setBit bits₁ i .white) (by simp) ?_
      rintro bits₂ _ rfl
      have hiLt₁ : i < bits₁.size := hsize₁ ▸ hiLt
      have hsize₂ : (setBit bits₁ i .white).size = n := by rw [size_setBit, hsize₁]
      have hbitI₂ : bitAt (setBit bits₁ i .white) i = .white := bitAt_setBit_self hiLt₁ .white
      have hagree₂₁ : ∀ j, j ≠ i → bitAt (setBit bits₁ i .white) j = bitAt bits₁ j :=
        fun j hj => bitAt_setBit_ne bits₁ hj .white
      rw [inverse_cons_iff] at hinv₁
      have hwL₁ : whiteForest l bits₁ := by
        rcases hinv₁.1 with ⟨hw₀, _⟩ | ⟨_, hw₁⟩
        · cases l with
          | empty => trivial
          | node jl ll rl =>
            rw [whiteForest_node_iff] at hw₀
            rw [finalForest_node_iff] at hfL₀
            have : Color.white = Color.black := hw₀.1.symm.trans hfL₀.1
            cases this
        · exact hw₁
      have hwL₂ : whiteForest l (setBit bits₁ i .white) :=
        (whiteForest_congr fun j hjL => hagree₂₁ j (fun h => hiL (h ▸ hjL))).mp hwL₁
      have hfR₂ : finalForest r (setBit bits₁ i .white) := by
        cases heL : evenForest l
        · simp only [heL, Bool.false_eq_true, ↓reduceIte] at hR₀ hinv₁
          have hinvRB₂ : inverse (r :: baton) bits₀ (setBit bits₁ i .white) := by
            refine inverse_unchanged_trans hinv₁.2 ?_
            rw [unchanged_cons_iff]
            exact ⟨fun j hj => hagree₂₁ j (fun h => hiR (h ▸ hj)),
              fun j hj => hagree₂₁ j (fun h => hiNotBaton (h ▸ hj))⟩
          rw [inverse_cons_iff] at hinvRB₂
          rcases hinvRB₂.1 with ⟨_, hf⟩ | ⟨hf₀', _⟩
          · exact hf
          · cases r with
            | empty => trivial
            | node jr lr rr =>
              rw [whiteForest_node_iff] at hR₀
              rw [finalForest_node_iff] at hf₀'
              have : Color.white = Color.black := hR₀.1.symm.trans hf₀'.1
              cases this
        · simp only [heL, ↓reduceIte] at hR₀ hinv₁
          rw [unchanged_cons_iff] at hinv₁
          have hfR₁ : finalForest r bits₁ := (finalForest_congr hinv₁.2.1).mp hR₀
          exact (finalForest_congr fun j hjR => hagree₂₁ j (fun h => hiR (h ▸ hjR))).mp hfR₁
      have hframe₂ : ∀ j, ¬ memForest j (.node i l r) → ¬ memStack j baton →
          bitAt (setBit bits₁ i .white) j = bitAt bits₀ j := by
        intro j hjF hjB
        have hne : j ≠ i := fun h => hjF (Or.inl h)
        have hjL : ¬ memForest j l := fun h => hjF (Or.inr (Or.inl h))
        have hjRB : ¬ memStack j (r :: baton) := by
          rw [memStack_cons_iff]
          exact fun h => h.elim (fun hr => hjF (Or.inr (Or.inr hr))) hjB
        rw [hagree₂₁ j hne, hframe₁ j hjL hjRB]
      have hbaton₂ : unchanged baton bits₀ (setBit bits₁ i .white) ∨
          inverse baton bits₀ (setBit bits₁ i .white) := by
        cases heL : evenForest l
        · simp only [heL, Bool.false_eq_true, ↓reduceIte] at hinv₁
          have hinvRB₂ : inverse (r :: baton) bits₀ (setBit bits₁ i .white) := by
            refine inverse_unchanged_trans hinv₁.2 ?_
            rw [unchanged_cons_iff]
            exact ⟨fun j hj => hagree₂₁ j (fun h => hiR (h ▸ hj)),
              fun j hj => hagree₂₁ j (fun h => hiNotBaton (h ▸ hj))⟩
          rw [inverse_cons_iff] at hinvRB₂
          cases heR : evenForest r
          · simp only [heR, Bool.false_eq_true, ↓reduceIte] at hinvRB₂
            exact Or.inr hinvRB₂.2
          · simp only [heR, ↓reduceIte] at hinvRB₂
            exact Or.inl hinvRB₂.2
        · simp only [heL, ↓reduceIte] at hinv₁
          rw [unchanged_cons_iff] at hinv₁
          refine Or.inl (unchanged_trans hinv₁.2.2 ?_)
          exact fun j hj => hagree₂₁ j (fun h => hiNotBaton (h ▸ hj))
      have hStep3 : ClientWP (yieldProtocol (.node i l r) baton n bits₀)
          (enumPost r baton n (setBit bits₁ i .white)) (enumEff r) (setBit bits₁ i .white) := by
        refine (ihr baton (setBit bits₁ i .white) hvR hdisjR (Or.inr hfR₂) hsize₂).weakenProtocol
          ?_ ?_
        · intro _ op' b hpre
          cases op' with
          | yield =>
            rcases hpre with ⟨hbSize, hvalR, hbFrame, hbBaton⟩
            have hbI : bitAt b i = .white := by
              rw [hbFrame i hiR hiNotBaton, hbitI₂]
            have hwLb : whiteForest l b := by
              refine (whiteForest_congr ?_).mp hwL₂
              intro j hjL
              exact hbFrame j (fun hjR => hdisjLR j hjL hjR)
                (disjointStack_symm_mem hdisj (Or.inr (Or.inl hjL)))
            refine ⟨hbSize, ?_, ?_, unchanged_or_inverse_trans hbaton₂ hbBaton⟩
            · rw [validColoring_node_iff]
              simp only [hbI, ↓reduceIte]
              exact ⟨hwLb, hvalR⟩
            · intro j hjF hjB
              rw [hbFrame j (fun h => hjF (Or.inr (Or.inr h))) hjB, hframe₂ j hjF hjB]
        · intro _ op' _ _ _ _ hp
          cases op' with
          | yield => exact hp
      refine hStep3.mono ?_
      rintro bits₃ res₃ ⟨rfl, hsize₃, hframe₃, hinv₃⟩
      refine ⟨rfl, hsize₃, ?_, ?_⟩
      · intro j hjF hjB
        rw [hframe₃ j (fun h => hjF (Or.inr (Or.inr h))) hjB, hframe₂ j hjF hjB]
      · rw [inverse_cons_iff]
        have hbitI₃ : bitAt bits₃ i = .white := by
          rw [hframe₃ i hiR hiNotBaton, hbitI₂]
        have hwL₃ : whiteForest l bits₃ := by
          refine (whiteForest_congr ?_).mp hwL₂
          intro j hjL
          exact hframe₃ j (fun hjR => hdisjLR j hjL hjR)
            (disjointStack_symm_mem hdisj (Or.inr (Or.inl hjL)))
        have hwR₃ : whiteForest r bits₃ := by
          rw [inverse_cons_iff] at hinv₃
          rcases hinv₃.1 with ⟨hw₂, _⟩ | ⟨_, hw₃⟩
          · cases r with
            | empty => trivial
            | node jr lr rr =>
              rw [whiteForest_node_iff] at hw₂
              rw [finalForest_node_iff] at hfR₂
              have : Color.white = Color.black := hw₂.1.symm.trans hfR₂.1
              cases this
          · exact hw₃
        refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩
        · rw [finalForest_node_iff]; exact ⟨hbitI₀, hfL₀, hR₀⟩
        · rw [whiteForest_node_iff]; exact ⟨hbitI₃, hwL₃, hwR₃⟩
        · cases heL : evenForest l
          · simp only [heL, Bool.false_eq_true, ↓reduceIte] at hinv₁
            have hinvRB₂ : inverse (r :: baton) bits₀ (setBit bits₁ i .white) := by
              refine inverse_unchanged_trans hinv₁.2 ?_
              rw [unchanged_cons_iff]
              exact ⟨fun j hj => hagree₂₁ j (fun h => hiR (h ▸ hj)),
                fun j hj => hagree₂₁ j (fun h => hiNotBaton (h ▸ hj))⟩
            have huRB := inverse_trans_unchanged hinvRB₂ hinv₃
            rw [unchanged_cons_iff] at huRB
            rw [evenForest_node, heL]
            simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
            exact huRB.2
          · simp only [heL, ↓reduceIte] at hinv₁
            rw [unchanged_cons_iff] at hinv₁
            have huB₂ : unchanged baton bits₀ (setBit bits₁ i .white) :=
              unchanged_trans hinv₁.2.2 fun j hj => hagree₂₁ j (fun h => hiNotBaton (h ▸ hj))
            rw [evenForest_node, heL]
            simp only [Bool.not_true, Bool.false_or]
            rw [inverse_cons_iff] at hinv₃
            cases heR : evenForest r
            · simp only [heR, Bool.false_eq_true, ↓reduceIte] at hinv₃ ⊢
              exact unchanged_inverse_trans huB₂ hinv₃.2
            · simp only [heR, ↓reduceIte] at hinv₃ ⊢
              exact unchanged_trans huB₂ hinv₃.2

/-- **Top-Level Verification of `koda_ruskey` (Fig. 2, `main.tex:1075–1078`)**:
given `validNumsForest f bits₀.size` and `whiteForest f bits₀`, every `Yield` emitted by
`kodaRuskey f` occurs in a `validColoring f` state, and upon completion `bits` is in
`finalForest f` with all indices outside `f` preserved. -/
theorem kodaRuskey_verifies (f : Forest) (bits₀ : Bits)
    (hvalid : validNumsForest f bits₀.size) (hwhite : whiteForest f bits₀) :
    ClientWP (yieldProtocol f [] bits₀.size bits₀)
      (enumPost f [] bits₀.size bits₀) (kodaRuskey f) bits₀ :=
  enumEff_verifies f [] bits₀.size bits₀ hvalid (fun _ h => nomatch h) (Or.inl hwhite) rfl

/-! ### Formalization Note: Figure 2 `main.tex:1068` Literal `protocol Yield` Discrepancy -/

/-- The literal `protocol Yield` precondition printed in Fig. 2 (`main.tex:1066–1070`), which
omits `not mem_forest i f &&` from the `requires` frame clause (`main.tex:1067–1068`). -/
def yieldProtocolLiteralL1068 (f : Forest) (baton : List Forest) (n : ℕ) (oldBits : Bits) :
    Protocol Bits YieldEff where
  pre
    | .yield, bits =>
        bits.size = n ∧
        validColoring f bits ∧
        (∀ i, ¬ memStack i baton → bitAt bits i = bitAt oldBits i) ∧
        (unchanged baton oldBits bits ∨ inverse baton oldBits bits)
  post
    | .yield, effBits, newBits, _ =>
        newBits.size = n ∧
        (∀ i, ¬ memStack i baton → bitAt newBits i = bitAt effBits i) ∧
        inverse baton effBits newBits

/-- **Counterexample to literal Fig. 2 `main.tex:1067–1068`**:
on the 1-node forest `f = node 0 empty empty`, `baton = []`, initial array `#[.white]` (which
satisfies all three `enum_eff` preconditions: `validNumsForest`, `disjointStack`, `anyForest`),
`enumEff f` fails `ClientWP` under the literal `main.tex:1068` `protocol Yield` precondition
because at the second `Yield`, node `0` has flipped to `.black ≠ .white` while `¬ memStack 0 []`. -/
theorem kodaRuskey_l1068_literal_requires_refuted :
    let f : Forest := .node 0 .empty .empty
    let bits₀ : Bits := #[.white]
    validNumsForest f bits₀.size ∧
      disjointStack f [] ∧
      whiteForest f bits₀ ∧
      ¬ ClientWP (yieldProtocolLiteralL1068 f [] bits₀.size bits₀)
          (enumPost f [] bits₀.size bits₀) (enumEff f) bits₀ := by
  intro f bits₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [validNumsForest_node_iff]
    exact ⟨by decide, fun h => h, fun h => h, fun _ h => False.elim h, trivial, trivial⟩
  · exact fun _ h => nomatch h
  · rw [whiteForest_node_iff]
    exact ⟨rfl, trivial, trivial⟩
  · intro hwp
    rw [enumEff_node, clientWP_bind_getState] at hwp
    have h0 : bitAt bits₀ 0 = .white := rfl
    simp only [h0, ↓reduceIte] at hwp
    rw [enumEff_empty, bind_assoc, clientWP_bind_perform_iff] at hwp
    have hpost1 :
        (yieldProtocolLiteralL1068 f [] bits₀.size bits₀).post .yield bits₀ bits₀ .unit :=
      ⟨rfl, fun _ _ => rfl, trivial⟩
    have hwp2 := hwp.2 bits₀ .unit hpost1
    rw [pure_bind] at hwp2
    dsimp only at hwp2
    rw [clientWP_bind_modifyState] at hwp2
    rw [handleDeep_bind_perform] at hwp2
    simp only [yieldHandler] at hwp2
    rw [runBranch_embedInBranch_bind] at hwp2
    rw [bind_assoc, bind_assoc, clientWP_bind_perform_iff] at hwp2
    have hbad := hwp2.1.2.2.1 0 (by simp)
    have hblack : bitAt (setBit bits₀ 0 .black) 0 = .black :=
      bitAt_setBit_self (by decide) .black
    rw [hblack, h0] at hbad
    cases hbad

end Papers.arxiv_2302_01265
