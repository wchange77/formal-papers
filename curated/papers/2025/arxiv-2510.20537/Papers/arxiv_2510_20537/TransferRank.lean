module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full
   Measurements", arXiv:2510.20537, https://arxiv.org/abs/2510.20537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import Papers.arxiv_2510_20537.Foundations

import Mathlib.Tactic.Linarith

/-!
# Linear Path Witnesses and Transfer Rank (Proposition 2, `arXiv:2510.20537`)

Section 4.1 linear path witnesses and Proposition 2
under standard Lean axioms:

- **Linear path witnesses**: `isEdgeOfWalk`, `linearPathWitness`,
  `linearPathWitness_higher_eq_zero`, `exists_trimmed_vertexDisjointPaths`,
  `start_injective_of_pairwise_disjoint`, and `nodeOutput_linearPathWitness_endpoint`.
- **Proposition 2**:
  `exists_full_rank_transfer_submatrix_of_vertexDisjointPaths`: for any subset `A` of copies of
  the in-neighbors of node `i` in `unfoldedDigraph G d`, when
  `HasVertexDisjointPathsToInNeighbors G Ne i` holds, there exists an excited subset `B` with
  `eAB : A ≃ B` such that having full rank for Lebesgue-almost all `u` holds `$K$-generically`
  for every `K ≥ 1`.

## Source correspondence

- `arxiv.tex`:
  - Proposition 2:
    `exists_full_rank_transfer_submatrix_of_vertexDisjointPaths`,
    `exists_full_rank_transfer_submatrix_in_unfoldedAt`
-/

public section

open Finset Function MeasureTheory TauCeti

namespace Papers.arxiv_2510_20537

/-! ### Linear Witness Along Vertex-Disjoint Paths -/

section LinearPathWitness

variable {V : Type*}

/-- Check whether an edge `(z, w)` (`G.Adj z w`) appears as an arrow in a given walk `p`. -/
def isEdgeOfWalk {G : Digraph V} {s t : V} (p : ArrowWalk G.AdjHom s t)
    (z w : V) : Prop :=
  ∃ h : G.Adj z w, ⟨z, w, PLift.up h⟩ ∈ p.arrows

/-- Definitional unfolding of `isEdgeOfWalk`. -/
theorem isEdgeOfWalk_def {G : Digraph V} {s t : V} (p : ArrowWalk G.AdjHom s t)
    (z w : V) :
    isEdgeOfWalk p z w = ∃ h : G.Adj z w, ⟨z, w, PLift.up h⟩ ∈ p.arrows := by
  unfold isEdgeOfWalk; rfl

instance instDecidableIsEdgeOfWalk [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    {s t : V} (p : ArrowWalk G.AdjHom s t) (z w : V) : Decidable (isEdgeOfWalk p z w) :=
  decidable_of_iff (∃ h : G.Adj z w, ⟨z, w, PLift.up h⟩ ∈ p.arrows) (by rw [isEdgeOfWalk_def])

/-- Given a family of pairwise vertex-disjoint directed paths `P b : a b → b.1` for
`b ∈ inNeighborFinset G i`, define the linear parameter vector `α₀ : ParamIdx G d K → ℝ`:
set the degree-1 coefficient `α₀ (⟨w, ⟨⟨z, h⟩, 0⟩⟩, 0) = 1` if `(z, w)` is an arrow on one of the
paths `P b` and delay is `0`, and `0` for all other edges, delays, and degrees. -/
def linearPathWitness [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (d : DelayConfig G) (K : ℕ) {i : V}
    {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1) :
    ParamIdx G d K → ℝ :=
  fun ⟨⟨w, ⟨⟨z, _⟩, ℓ⟩⟩, s⟩ ↦
    if ℓ.1 = 0 ∧ s.1 = 0 ∧ ∃ b : inNeighborFinset G i, isEdgeOfWalk (P b) z w then 1 else 0

/-- Definitional unfolding of `linearPathWitness`. -/
theorem linearPathWitness_def [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (d : DelayConfig G) (K : ℕ) {i : V} {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1) :
    linearPathWitness d K P = fun ⟨⟨w, ⟨⟨z, _⟩, ℓ⟩⟩, s⟩ ↦
      if ℓ.1 = 0 ∧ s.1 = 0 ∧
        ∃ b : inNeighborFinset G i, isEdgeOfWalk (P b) z w then 1 else 0 := by
  unfold linearPathWitness; rfl

/-- Evaluation formula for `linearPathWitness` at an edge-delay-degree index `(e, s)`. -/
@[simp]
theorem linearPathWitness_apply [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (d : DelayConfig G) (K : ℕ) {i : V} {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1)
    (e : EdgeDelayIdx G d) (s : Fin K) :
    linearPathWitness d K P (e, s) =
      if e.2.2.1 = 0 ∧ s.1 = 0 ∧
        ∃ b : inNeighborFinset G i, isEdgeOfWalk (P b) e.2.1.1 e.1 then 1 else 0 := by
  unfold linearPathWitness; rfl

/-- In `linearPathWitness`, all higher-degree coefficients (`s.1 ≠ 0`) vanish. -/
theorem linearPathWitness_higher_eq_zero [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (d : DelayConfig G) (K : ℕ) {i : V}
    {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1)
    (e : EdgeDelayIdx G d) (s : Fin K) (hs : s.1 ≠ 0) :
    linearPathWitness d K P (e, s) = 0 := by
  rw [linearPathWitness_apply]
  exact ite_eq_right_iff.mpr fun ⟨_, h0, _⟩ ↦ absurd h0 hs

/-- The target of every arrow in an `ArrowWalk` belongs to its `vertices`. -/
theorem target_mem_vertices_of_mem_arrows {Q : V → V → Type*} {s t x y : V}
    (p : ArrowWalk Q s t) {e : Q x y} (he : ⟨x, y, e⟩ ∈ p.arrows) : y ∈ p.vertices := by
  rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem s (List.mem_map_of_mem (f := fun a ↦ a.2.1) he)

/-- Every vertex on a path in a pairwise vertex-disjoint family uniquely determines the path. -/
theorem mem_vertices_unique_path [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {i : V}
    {a : inNeighborFinset G i → V}
    {P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1}
    (hdisj : Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices)
    {b₁ b₂ : inNeighborFinset G i} {v : V}
    (h1 : v ∈ (P b₁).vertices) (h2 : v ∈ (P b₂).vertices) : b₁ = b₂ := by
  by_contra hne
  exact hdisj hne h1 h2

/-- In a simple directed path `p`, at most one arrow enters any given vertex `w`. -/
theorem source_eq_of_mem_arrows_same_target {G : Digraph V} {s t : V}
    {p : ArrowWalk G.AdjHom s t} (hp : p.IsPath)
    {z₁ z₂ w : V} {e₁ : G.AdjHom z₁ w} {e₂ : G.AdjHom z₂ w}
    (h1 : ⟨z₁, w, e₁⟩ ∈ p.arrows) (h2 : ⟨z₂, w, e₂⟩ ∈ p.arrows) : z₁ = z₂ := by
  induction p with
  | nil => simp at h1
  | @cons u x p' e ih =>
    let p_prev : ArrowWalk G.AdjHom s u := p'
    have hp' : p_prev.IsPath := ArrowWalk.IsPath.of_cons (Q := G.AdjHom) hp
    have hnotmem : x ∉ p_prev.vertices :=
      ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := G.AdjHom) hp
    change ⟨z₁, w, e₁⟩ ∈ (p_prev.cons e).arrows at h1
    change ⟨z₂, w, e₂⟩ ∈ (p_prev.cons e).arrows at h2
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at h1 h2
    rcases h1 with h1' | h1eq <;> rcases h2 with h2' | h2eq
    · exact ih hp' h1' h2'
    · exfalso
      have hwx : w = x := congrArg (fun a : Σ a b : V, G.AdjHom a b ↦ a.2.1) h2eq
      subst hwx; exact hnotmem (target_mem_vertices_of_mem_arrows p_prev h1')
    · exfalso
      have hwx : w = x := congrArg (fun a : Σ a b : V, G.AdjHom a b ↦ a.2.1) h1eq
      subst hwx; exact hnotmem (target_mem_vertices_of_mem_arrows p_prev h2')
    · exact (congrArg Sigma.fst h1eq).trans (congrArg Sigma.fst h2eq).symm

/-- In a simple directed path `p`, no arrow enters its start vertex `s`. -/
theorem not_mem_arrows_target_start {G : Digraph V} {s t : V}
    {p : ArrowWalk G.AdjHom s t} (hp : p.IsPath)
    {z : V} {e : G.AdjHom z s} : ⟨z, s, e⟩ ∉ p.arrows := by
  induction p with
  | nil => simp
  | @cons u x p' e' ih =>
    let p_prev : ArrowWalk G.AdjHom s u := p'
    change ⟨z, s, e⟩ ∉ (p_prev.cons e').arrows
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    rintro (h | heq)
    · exact ih (ArrowWalk.IsPath.of_cons (Q := G.AdjHom) hp) h
    · have hsx : s = x := congrArg (fun a : Σ a b : V, G.AdjHom a b ↦ a.2.1) heq
      subst hsx
      exact ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := G.AdjHom) hp
        (@Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ p_prev)

/-- Trim a directed path `p : ArrowWalk Q s t` with `s ∈ Ne` to a suffix `q : ArrowWalk Q a' t`
whose only vertex in `Ne` is `a'`. -/
private theorem exists_suffix_path_only_start_mem {Q : V → V → Type*}
    (Ne : Finset V) {s t : V} (p : ArrowWalk Q s t) (hp : p.IsPath) (hs : s ∈ Ne) :
    ∃ (a' : V) (q : ArrowWalk Q a' t),
      a' ∈ Ne ∧ q.IsPath ∧ q.vertices ⊆ p.vertices ∧
      ∀ v ∈ q.vertices, v ≠ a' → v ∉ Ne := by
  classical
  induction p with
  | nil =>
    refine ⟨s, ArrowWalk.nil s, hs, ArrowWalk.isPath_nil s, fun _ hx ↦ hx, fun v hv hne ↦ ?_⟩
    simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hv; exact absurd hv hne
  | @cons u x p' e ih =>
    let p_prev : ArrowWalk Q s u := p'
    let p_full : ArrowWalk Q s x := p_prev.cons e
    by_cases hx : x ∈ Ne
    · refine ⟨x, ArrowWalk.nil x, hx, ArrowWalk.isPath_nil x, fun v hv ↦ ?_, fun v hv hne ↦ ?_⟩
      · simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hv
        subst hv; exact @Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ p_full
      · simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hv; exact absurd hv hne
    · obtain ⟨a', q', ha', hq', hsub, hint⟩ := ih (ArrowWalk.IsPath.of_cons (Q := Q) hp)
      refine ⟨a', q'.cons e, ha', ?_, fun v hv ↦ ?_, fun v hv hne ↦ ?_⟩
      · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
        refine ⟨(ArrowWalk.isPath_def q').mp hq', List.nodup_singleton x, fun z hz y hy hzx ↦ ?_⟩
        simp only [List.mem_singleton] at hy; subst hy hzx
        exact ArrowWalk.IsPath.target_notMem_vertices_of_cons (Q := Q) hp (hsub hz)
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append] at hv
        change v ∈ p_full.vertices
        rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact List.mem_append_left _ (hsub hv1)
        · exact List.mem_append_right _ hv2
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append] at hv
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact hint v hv1 hne
        · simp only [List.mem_singleton] at hv2; subst hv2; exact hx

/-- Upgrade `HasVertexDisjointPathsToInNeighbors` to trimmed paths whose only vertex in `Ne` is
the starting vertex `a b`. -/
theorem exists_trimmed_vertexDisjointPaths [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {Ne : Finset V} {i : V}
    (hpaths : HasVertexDisjointPathsToInNeighbors G Ne i) :
    ∃ (a : inNeighborFinset G i → V)
      (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1),
      (∀ b, a b ∈ Ne) ∧
      (∀ b, (P b).IsPath) ∧
      (Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices) ∧
      (∀ b, ∀ v ∈ (P b).vertices, v ≠ a b → v ∉ Ne) := by
  rw [hasVertexDisjointPathsToInNeighbors_def] at hpaths
  obtain ⟨a₀, P₀, ha₀, hP₀, hdisj₀⟩ := hpaths
  have htrim : ∀ b : inNeighborFinset G i,
      ∃ (a' : V) (q : ArrowWalk G.AdjHom a' b.1),
        a' ∈ Ne ∧ q.IsPath ∧ q.vertices ⊆ (P₀ b).vertices ∧
        ∀ v ∈ q.vertices, v ≠ a' → v ∉ Ne :=
    fun b ↦ exists_suffix_path_only_start_mem Ne (P₀ b) (hP₀ b) (ha₀ b)
  choose a P ha hP hsub hint using htrim
  exact ⟨a, P, ha, hP, fun _ _ hne _ hv1 hv2 ↦ hdisj₀ hne (hsub _ hv1) (hsub _ hv2), hint⟩

/-- Injectivity of `a` for a pairwise vertex-disjoint path family. -/
theorem start_injective_of_pairwise_disjoint [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {i : V} {a : inNeighborFinset G i → V}
    {P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1}
    (hdisj : Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices) :
    Function.Injective a := by
  intro b₁ b₂ hab
  by_contra hne
  have h1 : a b₁ ∈ (P b₁).vertices := @Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ (P b₁)
  have h2 : a b₁ ∈ (P b₂).vertices := by
    rw [hab]; exact @Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ (P b₂)
  exact hdisj hne h1 h2

/-- Under the linear path witness `(linearPathWitness d K P, 0)` (with `0 < K`) for trimmed
vertex-disjoint paths `P`, the node output along any prefix of `P b` equals `u (a b) (k - 1)`. -/
private theorem nodeOutput_linearPathWitness_along_path [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G)
    {K : ℕ} (hK : 0 < K) {Ne : Finset V} {i : V}
    {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1)
    (ha : ∀ b, a b ∈ Ne) (hP : ∀ b, (P b).IsPath)
    (hdisj : Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices)
    (hint : ∀ b, ∀ v ∈ (P b).vertices, v ≠ a b → v ∉ Ne)
    (u : ExcitationSignal V) (b : inNeighborFinset G i) (k : ℤ) :
    ∀ {v : V} (q : ArrowWalk G.AdjHom (a b) v),
      q.vertices ⊆ (P b).vertices → q.arrows ⊆ (P b).arrows →
      nodeOutput hG
        (fullyAdditiveDynamics (linearPathWitness d K P) (fun _ ↦ AnalyticTail.zero K))
        (restrictExcitation (Ne : Set V) u) v k = u (a b) (k - 1) := by
  let α₀ := linearPathWitness d K P
  let β₀ : EdgeDelayIdx G d → AnalyticTail K := fun _ ↦ AnalyticTail.zero K
  have hlin : ∀ e (s : Fin K), s.1 ≠ 0 → α₀ (e, s) = 0 := linearPathWitness_higher_eq_zero d K P
  intro v q hsubV hsubA
  induction q with
  | nil =>
    rw [nodeOutput_eq, restrictExcitation_of_mem u (ha b) (k - 1), fullyAdditiveDynamics_apply]
    suffices hsum : ∑ idx : NodeInputIdx G d (a b), edgeDelayFn α₀ β₀ ⟨a b, idx⟩
        (nodeOutput hG (fullyAdditiveDynamics α₀ β₀)
          (restrictExcitation (Ne : Set V) u) idx.1.1 (k - idx.2.1)) = 0 by
      rw [hsum, add_zero]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [edgeDelayFn_linear hK α₀ hlin]
    suffices hzero : α₀ (⟨a b, idx⟩, ⟨0, hK⟩) = 0 by rw [hzero, zero_mul]
    rcases idx with ⟨⟨z, hz⟩, ℓ⟩
    dsimp only [α₀]
    rw [linearPathWitness_apply, ite_eq_right_iff]
    rintro ⟨_, _, b', h⟩
    rw [isEdgeOfWalk_def] at h
    rcases h with ⟨_, hm'⟩
    have hbb' : b = b' := mem_vertices_unique_path hdisj
      (@Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ (P b))
      (target_mem_vertices_of_mem_arrows (P b') hm')
    subst hbb'
    exact False.elim (not_mem_arrows_target_start (hP b) hm')
  | cons q' e ih =>
    rename_i z w
    let q_prev : ArrowWalk G.AdjHom (a b) z := q'
    let q_full : ArrowWalk G.AdjHom (a b) w := q_prev.cons e
    have hsubV' : q_prev.vertices ⊆ (P b).vertices := fun x hx ↦ hsubV (by
      change x ∈ q_full.vertices; rw [ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ hx)
    have hsubA' : q_prev.arrows ⊆ (P b).arrows := fun x hx ↦ hsubA (by
      change x ∈ q_full.arrows; rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ hx)
    have he_mem : ⟨z, w, e⟩ ∈ (P b).arrows := hsubA (by
      change ⟨z, w, e⟩ ∈ q_full.arrows; rw [ArrowWalk.arrows_cons]
      exact List.mem_append_right _ (List.mem_singleton_self _))
    have hw_mem : w ∈ (P b).vertices :=
      hsubV (@Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ _ _ q_full)
    have hw_ne : w ≠ a b := by
      intro hwa; subst hwa; exact not_mem_arrows_target_start (hP b) he_mem
    have hw_notNe : w ∉ (Ne : Set V) := Finset.mem_coe.not.mpr (hint b w hw_mem hw_ne)
    rw [nodeOutput_eq, restrictExcitation_of_notMem u hw_notNe (k - 1), zero_add,
      fullyAdditiveDynamics_apply]
    let idx0 : NodeInputIdx G d w := ⟨⟨z, e.down⟩, ⟨0, Nat.succ_pos _⟩⟩
    rw [Finset.sum_eq_single idx0]
    · rw [edgeDelayFn_linear hK α₀ hlin]
      have hα1 : α₀ (⟨w, idx0⟩, ⟨0, hK⟩) = 1 := by
        dsimp only [α₀]
        rw [linearPathWitness_apply]
        refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨rfl, rfl, b, ?_⟩)
        rw [isEdgeOfWalk_def]; exact ⟨e.down, he_mem⟩
      rw [hα1, one_mul]
      simpa [idx0] using ih hsubV' hsubA'
    · intro idx _ hne_idx
      rw [edgeDelayFn_linear hK α₀ hlin]
      suffices hzero : α₀ (⟨w, idx⟩, ⟨0, hK⟩) = 0 by rw [hzero, zero_mul]
      rcases idx with ⟨⟨z', hz'⟩, ℓ⟩
      dsimp only [α₀]
      rw [linearPathWitness_apply, ite_eq_right_iff]
      rintro ⟨hℓ0, _, b', h⟩
      rw [isEdgeOfWalk_def] at h
      rcases h with ⟨_, hm'⟩
      have hbb' : b = b' :=
        mem_vertices_unique_path hdisj hw_mem (target_mem_vertices_of_mem_arrows (P b') hm')
      subst hbb'
      have hzz' : z' = z := source_eq_of_mem_arrows_same_target (hP b) hm' he_mem
      exfalso; apply hne_idx
      refine Sigma.ext (Subtype.ext hzz') ?_
      subst hzz'; exact heq_of_eq (Fin.ext hℓ0)
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Endpoint specialization: under `(linearPathWitness d K P, 0)`,
`nodeOutput ... b.1 k = u (a b) (k - 1)`. -/
theorem nodeOutput_linearPathWitness_endpoint [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G)
    {K : ℕ} (hK : 0 < K) {Ne : Finset V} {i : V}
    {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1)
    (ha : ∀ b, a b ∈ Ne) (hP : ∀ b, (P b).IsPath)
    (hdisj : Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices)
    (hint : ∀ b, ∀ v ∈ (P b).vertices, v ≠ a b → v ∉ Ne)
    (u : ExcitationSignal V) (b : inNeighborFinset G i) (k : ℤ) :
    nodeOutput hG
        (fullyAdditiveDynamics (linearPathWitness d K P) (fun _ ↦ AnalyticTail.zero K))
        (restrictExcitation (Ne : Set V) u) b.1 k = u (a b) (k - 1) :=
  nodeOutput_linearPathWitness_along_path hG d hK P ha hP hdisj hint u b k (P b)
    (fun _ hx ↦ hx) (fun _ hx ↦ hx)

end LinearPathWitness

/-! ### Proposition 2: Generic Full Rank of Transfer Matrix Submatrices -/

section Proposition2

variable {V : Type*}

private theorem unfoldedJacobianMatrix_linearPathWitness [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G)
    {K : ℕ} (hK : 0 < K) (Ne : Finset V) {i : V}
    {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1)
    (uVec : UnfoldedVertex G d → ℝ) (w z : UnfoldedVertex G d) :
    unfoldedJacobianMatrix hG (Ne : Set V) (linearPathWitness d K P)
        (fun _ ↦ AnalyticTail.zero K) uVec w z =
      if w.2 = z.2 ∧ ∃ b : inNeighborFinset G i, isEdgeOfWalk (P b) z.1 w.1 then 1 else 0 := by
  let α₀ := linearPathWitness d K P
  have hlin : ∀ e (s : Fin K), s.1 ≠ 0 → α₀ (e, s) = 0 := linearPathWitness_higher_eq_zero d K P
  rw [unfoldedJacobianMatrix_apply]
  split_ifs with hadj hcond hcond
  · rw [edgeDelayDeriv_linear hK α₀ hlin]
    dsimp only [α₀]
    rw [linearPathWitness_apply]
    dsimp only
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨?_, rfl, hcond.2⟩)
    rw [hcond.1, Nat.sub_self]
  · rw [edgeDelayDeriv_linear hK α₀ hlin]
    dsimp only [α₀]
    rw [linearPathWitness_apply]
    dsimp only
    refine ite_eq_right_iff.mpr fun ⟨hsub, _, hex⟩ ↦ ?_
    have hle : w.2.1 ≤ z.2.1 := ((unfoldedDigraph_adj G d z w).mp hadj).2.1
    exact False.elim (hcond ⟨Fin.ext (by omega), hex⟩)
  · exfalso
    rcases hcond with ⟨hlag, b, h⟩
    rw [isEdgeOfWalk_def] at h
    exact hadj ((unfoldedDigraph_adj G d z w).mpr
      ⟨h.1, by rw [hlag], by rw [hlag, Nat.sub_self]; exact Nat.zero_le _⟩)
  · rfl

private theorem transferMatrix_linearPathWitness_entry [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (d : DelayConfig G)
    {K : ℕ} (hK : 0 < K) (Ne : Finset V) {i : V}
    {a : inNeighborFinset G i → V}
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1)
    (hP : ∀ b, (P b).IsPath)
    (hdisj : Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices)
    (uVec : UnfoldedVertex G d → ℝ)
    (b₁ b₂ : inNeighborFinset G i) (m₁ m₂ : Fin (maxLagBound d + 1)) :
    transferMatrix hG (Ne : Set V) (linearPathWitness d K P) (fun _ ↦ AnalyticTail.zero K) uVec
        (b₁.1, m₁) (a b₂, m₂) =
      if b₁ = b₂ ∧ m₁ = m₂ then 1 else 0 := by
  let J := unfoldedJacobianMatrix hG (Ne : Set V) (linearPathWitness d K P)
    (fun _ ↦ AnalyticTail.zero K) uVec
  let T := transferMatrix hG (Ne : Set V) (linearPathWitness d K P)
    (fun _ ↦ AnalyticTail.zero K) uVec
  have hJT : ∀ w z : UnfoldedVertex G d,
      T w z = (if w = z then 1 else 0) + ∑ y : UnfoldedVertex G d, J w y * T y z := by
    have hmul : (1 - J) * T = 1 := by
      have hN := unfoldedJacobianMatrix_pow_card_eq_zero hG (Ne : Set V)
        (linearPathWitness d K P) (fun _ ↦ AnalyticTail.zero K) uVec
      rw [show T = ∑ k ∈ Finset.range (Fintype.card (UnfoldedVertex G d)), J ^ k from
        transferMatrix_eq_neumannSum hG (Ne : Set V) _ _ uVec, sub_mul, one_mul, Finset.mul_sum]
      have hshift : ∑ x ∈ Finset.range (Fintype.card (UnfoldedVertex G d)), J * J ^ x =
          ∑ x ∈ Finset.range (Fintype.card (UnfoldedVertex G d)), J ^ (x + 1) :=
        Finset.sum_congr rfl fun x _ ↦ (pow_succ' J x).symm
      rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun k ↦ J ^ k),
        hN, pow_zero, sub_zero]
    rw [sub_mul, one_mul] at hmul
    intro w z
    have h1 := congrFun (congrFun hmul w) z
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h1
    linarith
  have hJ_entry : ∀ w z : UnfoldedVertex G d,
      J w z = if w.2 = z.2 ∧ ∃ b : inNeighborFinset G i, isEdgeOfWalk (P b) z.1 w.1 then 1 else 0 :=
    unfoldedJacobianMatrix_linearPathWitness hG d hK Ne P uVec
  have halong : ∀ {v : V} (q : ArrowWalk G.AdjHom (a b₁) v),
      q.vertices ⊆ (P b₁).vertices → q.arrows ⊆ (P b₁).arrows →
      T (v, m₁) (a b₂, m₂) = if b₁ = b₂ ∧ m₁ = m₂ then 1 else 0 := by
    intro v q hsubV hsubA
    induction q with
    | nil =>
      rw [hJT]
      have hsum0 : ∑ y : UnfoldedVertex G d, J (a b₁, m₁) y * T y (a b₂, m₂) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hJy : J (a b₁, m₁) y = 0 := by
          rw [hJ_entry, ite_eq_right_iff]
          rintro ⟨_, b', h⟩
          rw [isEdgeOfWalk_def] at h
          rcases h with ⟨_, hm'⟩
          have hbb' : b₁ = b' := mem_vertices_unique_path hdisj
            (@Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ (P b₁))
            (target_mem_vertices_of_mem_arrows (P b') hm')
          subst hbb'
          exact False.elim (not_mem_arrows_target_start (hP b₁) hm')
        rw [hJy, zero_mul]
      rw [hsum0, add_zero]
      have hiff : ((a b₁, m₁) : UnfoldedVertex G d) = (a b₂, m₂) ↔ b₁ = b₂ ∧ m₁ = m₂ :=
        ⟨fun h ↦ ⟨start_injective_of_pairwise_disjoint hdisj (congrArg Prod.fst h),
          congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
      by_cases hc : b₁ = b₂ ∧ m₁ = m₂
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mpr hc)),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hc (hiff.mp h)),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hc h)]
    | @cons u w q' e ih =>
      let q_prev : ArrowWalk G.AdjHom (a b₁) u := q'
      let q_full : ArrowWalk G.AdjHom (a b₁) w := q_prev.cons e
      have hsubV' : q_prev.vertices ⊆ (P b₁).vertices := fun x hx ↦ hsubV (by
        change x ∈ q_full.vertices; rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_left _ hx)
      have hsubA' : q_prev.arrows ⊆ (P b₁).arrows := fun x hx ↦ hsubA (by
        change x ∈ q_full.arrows; rw [ArrowWalk.arrows_cons]; exact List.mem_append_left _ hx)
      have he_mem : ⟨u, w, PLift.up e.down⟩ ∈ (P b₁).arrows := hsubA (by
        change ⟨u, w, e⟩ ∈ q_full.arrows; rw [ArrowWalk.arrows_cons]
        exact List.mem_append_right _ (List.mem_singleton_self _))
      have hw_mem : w ∈ (P b₁).vertices :=
        hsubV (@Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ _ _ q_full)
      have hne_pair : ((w, m₁) : UnfoldedVertex G d) ≠ (a b₂, m₂) := by
        intro heq
        have hw_eq : w = a b₂ := (Prod.mk.inj heq).1
        have hbb : b₁ = b₂ := mem_vertices_unique_path hdisj hw_mem
          (hw_eq ▸ @Quiver.Path.start_mem_vertices V ⟨G.AdjHom⟩ _ _ (P b₂))
        subst hbb hw_eq
        exact not_mem_arrows_target_start (hP b₁) he_mem
      rw [hJT, ite_eq_right_iff.mpr fun h ↦ False.elim (hne_pair h), zero_add,
        Finset.sum_eq_single (u, m₁)]
      · have hJu : J (w, m₁) (u, m₁) = 1 := by
          rw [hJ_entry]
          refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨rfl, b₁, ?_⟩)
          rw [isEdgeOfWalk_def]; exact ⟨e.down, he_mem⟩
        rw [hJu, one_mul]; exact ih hsubV' hsubA'
      · intro y _ hyne
        have hJy : J (w, m₁) y = 0 := by
          rw [hJ_entry, ite_eq_right_iff]
          rintro ⟨hlag, b', h⟩
          rw [isEdgeOfWalk_def] at h
          rcases h with ⟨_, hm'⟩
          have hbb' : b₁ = b' :=
            mem_vertices_unique_path hdisj hw_mem (target_mem_vertices_of_mem_arrows (P b') hm')
          subst hbb'
          have hyu : y.1 = u := source_eq_of_mem_arrows_same_target (hP b₁) hm' he_mem
          have hy_eq : y = (u, m₁) := Prod.ext hyu hlag.symm
          exact absurd hy_eq hyne
        rw [hJy, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  exact halong (P b₁) (fun _ hx ↦ hx) (fun _ hx ↦ hx)

/-- **Proposition 2:**
Given a DAG `G`, excited node set `Ne`, delay configuration `d`, node `i` with vertex-disjoint
paths from `Ne` to its in-neighbors, and any subset `A` of copies of the in-neighbors of `i` in
`unfoldedDigraph G d`, there exists a subset `B` of copies of excited nodes with `eAB : A ≃ B`
(hence `B.card = A.card`) such that for every `K ≥ 1`, the property
"the submatrix `T_{H(G)}^{A, B}(u)` has full rank (nonzero determinant) for almost all `u`"
holds **$K$-generically** (for every analytic tail `β` and Lebesgue-almost all `α`). -/
theorem exists_full_rank_transfer_submatrix_of_vertexDisjointPaths
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V) (i : V)
    (hpaths : HasVertexDisjointPathsToInNeighbors G Ne i)
    (A : Finset (UnfoldedVertex G d)) (hA : ∀ w ∈ A, G.Adj w.1 i) :
    ∃ (B : Finset (UnfoldedVertex G d)) (eAB : A ≃ B),
      (∀ z ∈ B, z.1 ∈ Ne) ∧
      ∀ (K : ℕ), 0 < K →
        IsKGeneric d K fun α β ↦
          (volume : Measure (UnfoldedVertex G d → ℝ))
            {u | ((transferMatrix hG (Ne : Set V) α β u).submatrix Subtype.val
              (Subtype.val ∘ eAB)).det = 0} = 0 := by
  obtain ⟨a, P, ha, hP, hdisj, _⟩ := exists_trimmed_vertexDisjointPaths hpaths
  let mapA : A → UnfoldedVertex G d := fun w ↦
    (a ⟨w.1.1, mem_inNeighborFinset.mpr (hA w.1 w.2)⟩, w.1.2)
  have hmapA_inj : Function.Injective mapA := by
    intro w₁ w₂ heq
    have hinj_prod := Prod.mk.inj heq
    have hb : (⟨w₁.1.1, mem_inNeighborFinset.mpr (hA w₁.1 w₁.2)⟩ : inNeighborFinset G i) =
        ⟨w₂.1.1, mem_inNeighborFinset.mpr (hA w₂.1 w₂.2)⟩ :=
      start_injective_of_pairwise_disjoint hdisj hinj_prod.1
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hb) hinj_prod.2)
  let B : Finset (UnfoldedVertex G d) := Finset.univ.image mapA
  have hB_Ne : ∀ z ∈ B, z.1 ∈ Ne := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩; exact ha _
  let fAB : A → B := fun w ↦ ⟨mapA w, Finset.mem_image_of_mem mapA (Finset.mem_univ w)⟩
  have hfAB_bij : Function.Bijective fAB :=
    ⟨fun _ _ h ↦ hmapA_inj (congrArg Subtype.val h),
     fun ⟨_, hz⟩ ↦ by rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩; exact ⟨w, rfl⟩⟩
  let eAB : A ≃ B := Equiv.ofBijective fAB hfAB_bij
  refine ⟨B, eAB, hB_Ne, fun K hK β ↦ ?_⟩
  apply generic_rank_transfer_submatrix hG d K (Ne : Set V) A B eAB β
  refine ⟨linearPathWitness d K P, 0, ?_⟩
  rw [transferMatrix_zero_eq_zero_tail hG d hK (Ne : Set V) (linearPathWitness d K P) β]
  have hmat_one :
      ((transferMatrix hG (Ne : Set V) (linearPathWitness d K P)
        (fun _ ↦ AnalyticTail.zero K) 0).submatrix (fun x : A ↦ x.1)
          (Subtype.val ∘ eAB) : Matrix A A ℝ) = 1 := by
    ext w₁ w₂
    simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.one_apply]
    have he : (eAB w₂).1 = (a ⟨w₂.1.1, mem_inNeighborFinset.mpr (hA w₂.1 w₂.2)⟩, w₂.1.2) := rfl
    rw [he]
    have hentry := transferMatrix_linearPathWitness_entry hG d hK Ne P hP hdisj 0
      ⟨w₁.1.1, mem_inNeighborFinset.mpr (hA w₁.1 w₁.2)⟩
      ⟨w₂.1.1, mem_inNeighborFinset.mpr (hA w₂.1 w₂.2)⟩ w₁.1.2 w₂.1.2
    rw [hentry]
    have hiff : (⟨w₁.1.1, mem_inNeighborFinset.mpr (hA w₁.1 w₁.2)⟩ : inNeighborFinset G i) =
        ⟨w₂.1.1, mem_inNeighborFinset.mpr (hA w₂.1 w₂.2)⟩ ∧ w₁.1.2 = w₂.1.2 ↔ w₁ = w₂ :=
      ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext (congrArg Subtype.val h1) h2),
       fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    by_cases hw : w₁ = w₂
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mpr hw)),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hw)]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw (hiff.mp h)),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hw h)]
  rw [hmat_one, Matrix.det_one]
  exact one_ne_zero

private theorem reflTransGen_unfoldedDigraph_of_arrowWalk [Fintype V] {G : Digraph V}
    (d : DelayConfig G) {u v : V} (p : ArrowWalk G.AdjHom u v) (m : Fin (maxLagBound d + 1)) :
    Relation.ReflTransGen (unfoldedDigraph G d).Adj (u, m) (v, m) := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons x y p' e ih =>
    refine ih.tail ?_
    rw [unfoldedDigraph_adj]
    exact ⟨e.down, le_rfl, by simp⟩

/-- **Proposition 2 (`\label{prop:generic_rank_vertex_disjoint}`, $H_i(G)$ ancestry form):**
Refinement of `exists_full_rank_transfer_submatrix_of_vertexDisjointPaths` in the unfolded
component $H_i(G)$ rooted at `(i, 0)`: whenever every copy `w ∈ A` of an in-neighbor of `i`
reaches `(i, 0)` in `unfoldedDigraph G d`, the witnessing excited subset `B` satisfies both
`z.1 ∈ Ne` and reachability to `(i, 0)` in `unfoldedDigraph G d` (so `B` lies in $H_i(G)$),
together with $K$-generic full rank of `T^{A, B}` for every `K ≥ 1`. -/
theorem exists_full_rank_transfer_submatrix_in_unfoldedAt
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V) (i : V)
    (hpaths : HasVertexDisjointPathsToInNeighbors G Ne i)
    (A : Finset (UnfoldedVertex G d)) (hA : ∀ w ∈ A, G.Adj w.1 i)
    (hA_reach : ∀ w ∈ A, Relation.ReflTransGen (unfoldedDigraph G d).Adj w (i, ⟨0,
      Nat.succ_pos _⟩)) :
    ∃ (B : Finset (UnfoldedVertex G d)) (eAB : A ≃ B),
      (∀ z ∈ B, z.1 ∈ Ne) ∧
      (∀ z ∈ B, Relation.ReflTransGen (unfoldedDigraph G d).Adj z (i, ⟨0, Nat.succ_pos _⟩)) ∧
      ∀ (K : ℕ), 0 < K →
        IsKGeneric d K fun α β ↦
          (volume : Measure (UnfoldedVertex G d → ℝ))
            {u | ((transferMatrix hG (Ne : Set V) α β u).submatrix Subtype.val
              (Subtype.val ∘ eAB)).det = 0} = 0 := by
  obtain ⟨a, P, ha, hP, hdisj, _⟩ := exists_trimmed_vertexDisjointPaths hpaths
  let mapA : A → UnfoldedVertex G d := fun w ↦
    (a ⟨w.1.1, mem_inNeighborFinset.mpr (hA w.1 w.2)⟩, w.1.2)
  have hmapA_inj : Function.Injective mapA := by
    intro w₁ w₂ heq
    have hinj_prod := Prod.mk.inj heq
    have hb : (⟨w₁.1.1, mem_inNeighborFinset.mpr (hA w₁.1 w₁.2)⟩ : inNeighborFinset G i) =
        ⟨w₂.1.1, mem_inNeighborFinset.mpr (hA w₂.1 w₂.2)⟩ :=
      start_injective_of_pairwise_disjoint hdisj hinj_prod.1
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hb) hinj_prod.2)
  let B : Finset (UnfoldedVertex G d) := Finset.univ.image mapA
  have hB_Ne : ∀ z ∈ B, z.1 ∈ Ne := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩; exact ha _
  have hB_reach : ∀ z ∈ B,
      Relation.ReflTransGen (unfoldedDigraph G d).Adj z (i, ⟨0, Nat.succ_pos _⟩) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
    let b : inNeighborFinset G i := ⟨w.1.1, mem_inNeighborFinset.mpr (hA w.1 w.2)⟩
    have hlift : Relation.ReflTransGen (unfoldedDigraph G d).Adj (mapA w) w.1 :=
      reflTransGen_unfoldedDigraph_of_arrowWalk d (P b) w.1.2
    exact hlift.trans (hA_reach w.1 w.2)
  let fAB : A → B := fun w ↦ ⟨mapA w, Finset.mem_image_of_mem mapA (Finset.mem_univ w)⟩
  have hfAB_bij : Function.Bijective fAB :=
    ⟨fun _ _ h ↦ hmapA_inj (congrArg Subtype.val h),
     fun ⟨_, hz⟩ ↦ by rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩; exact ⟨w, rfl⟩⟩
  let eAB : A ≃ B := Equiv.ofBijective fAB hfAB_bij
  refine ⟨B, eAB, hB_Ne, hB_reach, fun K hK β ↦ ?_⟩
  apply generic_rank_transfer_submatrix hG d K (Ne : Set V) A B eAB β
  refine ⟨linearPathWitness d K P, 0, ?_⟩
  rw [transferMatrix_zero_eq_zero_tail hG d hK (Ne : Set V) (linearPathWitness d K P) β]
  have hmat_one :
      ((transferMatrix hG (Ne : Set V) (linearPathWitness d K P)
        (fun _ ↦ AnalyticTail.zero K) 0).submatrix (fun x : A ↦ x.1)
          (Subtype.val ∘ eAB) : Matrix A A ℝ) = 1 := by
    ext w₁ w₂
    simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.one_apply]
    have he : (eAB w₂).1 = (a ⟨w₂.1.1, mem_inNeighborFinset.mpr (hA w₂.1 w₂.2)⟩, w₂.1.2) := rfl
    rw [he]
    have hentry := transferMatrix_linearPathWitness_entry hG d hK Ne P hP hdisj 0
      ⟨w₁.1.1, mem_inNeighborFinset.mpr (hA w₁.1 w₁.2)⟩
      ⟨w₂.1.1, mem_inNeighborFinset.mpr (hA w₂.1 w₂.2)⟩ w₁.1.2 w₂.1.2
    rw [hentry]
    have hiff : (⟨w₁.1.1, mem_inNeighborFinset.mpr (hA w₁.1 w₁.2)⟩ : inNeighborFinset G i) =
        ⟨w₂.1.1, mem_inNeighborFinset.mpr (hA w₂.1 w₂.2)⟩ ∧ w₁.1.2 = w₂.1.2 ↔ w₁ = w₂ :=
      ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext (congrArg Subtype.val h1) h2),
       fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    by_cases hw : w₁ = w₂
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mpr hw)),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hw)]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hw (hiff.mp h)),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hw h)]
  rw [hmat_one, Matrix.det_one]
  exact one_ne_zero

end Proposition2

end Papers.arxiv_2510_20537
