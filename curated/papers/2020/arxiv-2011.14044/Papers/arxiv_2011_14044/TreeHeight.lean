module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Tree.Basic

/-!
# Case Study 1: Defunctionalized CPS Binary Tree Height

Formalizes Section 5.1 (`main.tex:378-419`) of `arXiv:2011.14044` on Mathlib's canonical
`BinaryTree α` and `BinaryTree.height` (strictly generalizing `int tree` in `main.tex:383-416`,
with the integer specialization also stated explicitly):

* Higher-order CPS `heightTreeCps` and `heightTreeCpsMain` with nested continuations for left and
  right subtrees.
* Defunctionalized continuation ADT `HeightKont`, GOSPEL `postHeight` predicate, and mutually
  recursive `heightTreeDefun` / `applyHeight` — proved totally terminating via a natural-number
  weight measure.
* All Why3 verification conditions (`postHeight_applyHeight`, `postHeight_heightTreeDefun`,
  `heightTreeDefunMain_eq_height`) and exact equivalence with the higher-order CPS version.

## Main definitions

* `Papers.arxiv_2011_14044.HeightKont`: Defunctionalized continuation ADT for tree height.
* `Papers.arxiv_2011_14044.postHeight`: Defunctionalized GOSPEL `post` predicate.
* `Papers.arxiv_2011_14044.heightTreeDefun`, `applyHeight`, `heightTreeDefunMain`:
  Terminating mutually recursive defunctionalized tree-height computation.

## Main results

* `Papers.arxiv_2011_14044.postHeight_heightTreeDefun`: Specification
  `postHeight k (t.height : ℤ) (heightTreeDefun t k)`.
* `Papers.arxiv_2011_14044.heightTreeDefunMain_eq_height`: End-to-end correctness
  `heightTreeDefunMain t = (t.height : ℤ)`.
* `Papers.arxiv_2011_14044.heightTreeDefunMain_eq_cps`: Exact equivalence with higher-order CPS.
-/

public section

namespace Papers.arxiv_2011_14044

universe u v

/-! ### Higher-Order CPS Tree Height (`main.tex:393-416`) -/

/-- Higher-order CPS tree-height computation (`main.tex:393-406`) on Mathlib's canonical
`BinaryTree α`. -/
def heightTreeCps {α : Type u} {β : Type v} : BinaryTree α → (ℤ → β) → β
  | .nil, k => k 0
  | .node _ lt rt, k =>
      heightTreeCps lt (fun hl ↦
        heightTreeCps rt (fun hr ↦ k (1 + max hl hr)))

/-- Top-level higher-order CPS tree height (`main.tex:411-416`). -/
def heightTreeCpsMain {α : Type u} (t : BinaryTree α) : ℤ :=
  heightTreeCps t (fun x ↦ x)

/-- Equation lemma for `heightTreeCps` on `BinaryTree.nil`. -/
@[simp]
theorem heightTreeCps_nil {α : Type u} {β : Type v} (k : ℤ → β) :
    heightTreeCps (.nil : BinaryTree α) k = k 0 := by
  simp [heightTreeCps]

/-- Equation lemma for `heightTreeCps` on `BinaryTree.node`. -/
@[simp]
theorem heightTreeCps_node {α : Type u} {β : Type v} (x : α) (lt rt : BinaryTree α)
    (k : ℤ → β) :
    heightTreeCps (.node x lt rt) k =
      heightTreeCps lt (fun hl ↦ heightTreeCps rt (fun hr ↦ k (1 + max hl hr))) := by
  simp [heightTreeCps]

/-! ### Defunctionalized Tree Height (`main.tex:397-416`) -/

/-- Defunctionalized continuation ADT for the three `int → int` lambdas in `height_tree` and
`height_tree_cps` (`main.tex:397-413`). -/
inductive HeightKont (α : Type u) : Type u where
  /-- Identity continuation `fun x ↦ x` (`main.tex:413`). -/
  | kid : HeightKont α
  /-- Left-subtree continuation waiting for `hl` before traversing `rt` (`main.tex:397-403`). -/
  | kleft (rt : BinaryTree α) (k : HeightKont α) : HeightKont α
  /-- Right-subtree continuation waiting for `hr` to combine `1 + max hl hr`
  (`main.tex:401-403`). -/
  | kright (hl : ℤ) (k : HeightKont α) : HeightKont α

instance instInhabitedHeightKont {α : Type u} : Inhabited (HeightKont α) := ⟨.kid⟩

/-- Defunctionalized GOSPEL `post` predicate for `HeightKont` (`main.tex:398-405, 413`). -/
def postHeight {α : Type u} : HeightKont α → ℤ → ℤ → Prop
  | .kid, x, res => res = x
  | .kleft rt k, hl, res => postHeight k (1 + max hl (rt.height : ℤ)) res
  | .kright hl k, hr, res => postHeight k (1 + max hl hr) res

/-- Equation lemma for `postHeight` on `HeightKont.kid`. -/
@[simp]
theorem postHeight_kid {α : Type u} (x res : ℤ) :
    postHeight (.kid : HeightKont α) x res ↔ res = x := by
  simp [postHeight]

/-- Equation lemma for `postHeight` on `HeightKont.kleft`. -/
@[simp]
theorem postHeight_kleft {α : Type u} (rt : BinaryTree α) (k : HeightKont α) (hl res : ℤ) :
    postHeight (.kleft rt k) hl res ↔ postHeight k (1 + max hl (rt.height : ℤ)) res := by
  simp [postHeight]

/-- Equation lemma for `postHeight` on `HeightKont.kright`. -/
@[simp]
theorem postHeight_kright {α : Type u} (hl : ℤ) (k : HeightKont α) (hr res : ℤ) :
    postHeight (.kright hl k) hr res ↔ postHeight k (1 + max hl hr) res := by
  simp [postHeight]

/-- Termination weight for binary trees used to prove total termination of mutually recursive
`heightTreeDefun` and `applyHeight`. -/
private def treeWeight {α : Type u} : BinaryTree α → ℕ
  | .nil => 1
  | .node _ lt rt => treeWeight lt + treeWeight rt + 3

/-- Termination weight for `HeightKont` continuations. -/
private def kontWeight {α : Type u} : HeightKont α → ℕ
  | .kid => 0
  | .kleft rt k => treeWeight rt + kontWeight k + 2
  | .kright _ k => kontWeight k + 1

mutual
  /-- Defunctionalized mutually recursive tree-height auxiliary function (`main.tex:393-406`). -/
  def heightTreeDefun {α : Type u} (t : BinaryTree α) (k : HeightKont α) : ℤ :=
    match t with
    | .nil => applyHeight k 0
    | .node _ lt rt => heightTreeDefun lt (.kleft rt k)
  termination_by treeWeight t + kontWeight k
  decreasing_by
    · simp [treeWeight]
    · simp only [treeWeight, kontWeight]; omega

  /-- Defunctionalized application function for `HeightKont` (`main.tex:397-413`). -/
  def applyHeight {α : Type u} (k : HeightKont α) (arg : ℤ) : ℤ :=
    match k with
    | .kid => arg
    | .kleft rt k' => heightTreeDefun rt (.kright arg k')
    | .kright hl k' => applyHeight k' (1 + max hl arg)
  termination_by kontWeight k
  decreasing_by
    · simp only [kontWeight]; omega
    · simp only [kontWeight]; omega
end

/-- Equation lemma for `heightTreeDefun` on `BinaryTree.nil`. -/
@[simp]
theorem heightTreeDefun_nil {α : Type u} (k : HeightKont α) :
    heightTreeDefun (.nil : BinaryTree α) k = applyHeight k 0 := by
  rw [heightTreeDefun]

/-- Equation lemma for `heightTreeDefun` on `BinaryTree.node`. -/
@[simp]
theorem heightTreeDefun_node {α : Type u} (x : α) (lt rt : BinaryTree α) (k : HeightKont α) :
    heightTreeDefun (.node x lt rt) k = heightTreeDefun lt (.kleft rt k) := by
  rw [heightTreeDefun]

/-- Equation lemma for `applyHeight` on `HeightKont.kid`. -/
@[simp]
theorem applyHeight_kid {α : Type u} (arg : ℤ) :
    applyHeight (.kid : HeightKont α) arg = arg := by
  rw [applyHeight]

/-- Equation lemma for `applyHeight` on `HeightKont.kleft`. -/
@[simp]
theorem applyHeight_kleft {α : Type u} (rt : BinaryTree α) (k : HeightKont α) (hl : ℤ) :
    applyHeight (.kleft rt k) hl = heightTreeDefun rt (.kright hl k) := by
  rw [applyHeight]

/-- Equation lemma for `applyHeight` on `HeightKont.kright`. -/
@[simp]
theorem applyHeight_kright {α : Type u} (hl : ℤ) (k : HeightKont α) (hr : ℤ) :
    applyHeight (.kright hl k) hr = applyHeight k (1 + max hl hr) := by
  rw [applyHeight]

/-- Defunctionalized top-level tree-height function (`main.tex:411-416`). -/
def heightTreeDefunMain {α : Type u} (t : BinaryTree α) : ℤ :=
  heightTreeDefun t .kid

private theorem height_node_cast {α : Type u} (x : α) (lt rt : BinaryTree α) :
    ((BinaryTree.node x lt rt).height : ℤ) =
      1 + max (lt.height : ℤ) (rt.height : ℤ) := by
  simp only [BinaryTree.height]
  omega

/-- Auxiliary simultaneous verification of `heightTreeDefun` and `applyHeight` against
`postHeight` by strong induction on the termination weight. -/
private theorem heightTreeDefun_and_applyHeight_spec {α : Type u} :
    ∀ n : ℕ,
      (∀ (t : BinaryTree α) (k : HeightKont α),
        treeWeight t + kontWeight k ≤ n →
        postHeight k (t.height : ℤ) (heightTreeDefun t k)) ∧
      (∀ (k : HeightKont α) (arg : ℤ),
        kontWeight k ≤ n →
        postHeight k arg (applyHeight k arg))
  | 0 => by
      constructor
      · intro t k hle
        cases t <;> simp [treeWeight] at hle
      · intro k arg hle
        cases k with
        | kid => simp
        | kleft rt k' => simp [kontWeight] at hle
        | kright hl k' => simp [kontWeight] at hle
  | n + 1 => by
      have ih := @heightTreeDefun_and_applyHeight_spec α n
      constructor
      · intro t k hle
        cases t with
        | nil =>
          have hk : kontWeight k ≤ n := by
            simp only [treeWeight] at hle
            omega
          simpa using ih.2 k 0 hk
        | node x lt rt =>
          have hsub : treeWeight lt + kontWeight (.kleft rt k) ≤ n := by
            simp only [treeWeight, kontWeight] at hle ⊢
            omega
          have hrec := ih.1 lt (.kleft rt k) hsub
          rw [postHeight_kleft] at hrec
          rw [height_node_cast, heightTreeDefun_node]
          exact hrec
      · intro k arg hle
        cases k with
        | kid => simp
        | kleft rt k' =>
          have hsub : treeWeight rt + kontWeight (.kright arg k') ≤ n := by
            simp only [kontWeight] at hle ⊢
            omega
          simpa using ih.1 rt (.kright arg k') hsub
        | kright hl k' =>
          have hsub : kontWeight k' ≤ n := by
            simp only [kontWeight] at hle ⊢
            omega
          simpa using ih.2 k' (1 + max hl arg) hsub

/-- Why3 verification condition for `applyHeight`: `ensures { post k arg result }`. -/
theorem postHeight_applyHeight {α : Type u} (k : HeightKont α) (arg : ℤ) :
    postHeight k arg (applyHeight k arg) :=
  (heightTreeDefun_and_applyHeight_spec (kontWeight k)).2 k arg (Nat.le_refl _)

/-- Why3 verification condition for `heightTreeDefun` (`main.tex:405`):
`ensures { post k (height t) result }`. -/
theorem postHeight_heightTreeDefun {α : Type u} (t : BinaryTree α) (k : HeightKont α) :
    postHeight k (t.height : ℤ) (heightTreeDefun t k) :=
  (heightTreeDefun_and_applyHeight_spec (treeWeight t + kontWeight k)).1 t k (Nat.le_refl _)

/-- Exact characterization of `postHeight`: `postHeight k arg res ↔ res = applyHeight k arg`. -/
theorem postHeight_iff {α : Type u} (k : HeightKont α) (arg res : ℤ) :
    postHeight k arg res ↔ res = applyHeight k arg := by
  induction k generalizing arg res with
  | kid => simp
  | kleft rt k ih =>
    have hspec := postHeight_heightTreeDefun rt (.kright arg k)
    rw [postHeight_kright, ih] at hspec
    rw [postHeight_kleft, applyHeight_kleft, ih, hspec]
  | kright hl k ih =>
    rw [postHeight_kright, applyHeight_kright, ih]

/-- Why3 verification condition for `heightTreeDefunMain` (`main.tex:385, 415`):
`ensures { height t = result }`. -/
theorem heightTreeDefunMain_eq_height {α : Type u} (t : BinaryTree α) :
    heightTreeDefunMain t = (t.height : ℤ) := by
  simpa [heightTreeDefunMain] using postHeight_heightTreeDefun t .kid

/-- Exact `BinaryTree ℤ` specialization matching the monomorphic `int tree` signature in
`main.tex:383-416`. -/
theorem heightTreeDefunMain_int_eq_height (t : BinaryTree ℤ) :
    heightTreeDefunMain t = (t.height : ℤ) :=
  heightTreeDefunMain_eq_height t

/-- Higher-order specification soundness for `heightTreeCps` (`main.tex:398-405`). -/
theorem heightTreeCps_spec {α : Type u} {β : Type v} (t : BinaryTree α) (k : ℤ → β)
    (post : ℤ → β → Prop) (hk : ∀ h, post h (k h)) :
    post (t.height : ℤ) (heightTreeCps t k) := by
  induction t generalizing k post with
  | nil =>
    simpa using hk 0
  | node x lt rt ihl ihr =>
    have h := ihl
      (fun hl ↦ heightTreeCps rt (fun hr ↦ k (1 + max hl hr)))
      (fun hl res ↦ post (1 + max hl (rt.height : ℤ)) res)
      (fun hl ↦ ihr (fun hr ↦ k (1 + max hl hr)) (fun hr res ↦ post (1 + max hl hr) res)
        (fun hr ↦ hk (1 + max hl hr)))
    rw [height_node_cast, heightTreeCps_node]
    exact h

/-- Exact simulation between defunctionalized `heightTreeDefun` and higher-order
`heightTreeCps`. -/
theorem heightTreeDefun_eq_cps {α : Type u} (t : BinaryTree α) (k : HeightKont α) :
    heightTreeDefun t k = heightTreeCps t (applyHeight k) := by
  have h1 := postHeight_heightTreeDefun t k
  rw [postHeight_iff] at h1
  have h2 := heightTreeCps_spec t (applyHeight k) (fun h r ↦ r = applyHeight k h)
    (fun _ ↦ rfl)
  exact h1.trans h2.symm

/-- Top-level equivalence between defunctionalized and higher-order CPS tree height. -/
theorem heightTreeDefunMain_eq_cps {α : Type u} (t : BinaryTree α) :
    heightTreeDefunMain t = heightTreeCpsMain t := by
  have hk : applyHeight (.kid : HeightKont α) = (fun x ↦ x) := by
    funext x
    simp
  rw [heightTreeDefunMain, heightTreeCpsMain, heightTreeDefun_eq_cps, hk]

/-- Non-degenerate ground witness on an asymmetric depth-3 `BinaryTree ℤ`. -/
theorem heightTree_nonvacuity :
    let t : BinaryTree ℤ :=
      .node 1 (.node 2 (.node 4 .nil .nil) .nil) (.node 3 .nil .nil)
    heightTreeDefunMain t = 3 ∧
    heightTreeCpsMain t = 3 ∧
    (t.height : ℤ) = 3 := by
  intro t
  refine ⟨?_, ?_, rfl⟩
  · rw [heightTreeDefunMain_eq_height]; rfl
  · rw [← heightTreeDefunMain_eq_cps, heightTreeDefunMain_eq_height]; rfl

end Papers.arxiv_2011_14044
