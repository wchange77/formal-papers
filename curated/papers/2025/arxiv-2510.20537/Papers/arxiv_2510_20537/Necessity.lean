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

public import Papers.arxiv_2510_20537.Model

import PaperLib.AlgebraicGeometry.Variety.PolynomialImplicitization
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Unidentifiability and Necessity of Vertex-Disjoint Paths (Section 4.2)

This module formalizes Section 4.2 of `arXiv:2510.20537` under standard Lean axioms, building on
`Papers.arxiv_2510_20537.Defs`, `Papers.arxiv_2510_20537.Model`, and
`PaperLib.AlgebraicGeometry.Variety.PolynomialImplicitization`:

1. **Lemma 3 (`\label{lemma:algebraic_variety}`, Polynomial Implicitization)**:
   `exists_nonzero_mvPolynomial_aeval_eq_zero` and
   `parametric_image_subset_affineAlgebraicVariety`, recalled directly from
   `MvPolynomial.exists_nonzero_aeval_eq_zero_of_card_lt` and
   `MvPolynomial.range_polyMapEval_subset_zeroLocus`.
2. **Menger duality (`TauCeti.exists_paths_setSeparator_card_eq`)**:
   `exists_disconnectingSet_card_lt_of_not_paths`.
3. **Theorem 2**:
   `not_identifiable_polynomial_of_not_vertexDisjointPaths` and
   `not_identifiable_polynomial_validEdge_of_not_vertexDisjointPaths`:
   if a node `i` fails to admit vertex-disjoint directed paths from `Ne` to its in-neighbors
   `inNeighborFinset G i`, extending the delay horizon at `i` by `δ` yields a distinct polynomial
   perturbation `Φ̃_i = Φ_i + c • H_i` (`H_i ≠ 0`) with identical measurements `F(N^e)`, while
   preserving Assumption 1 (`IsValidEdgeDependence`) whenever `Φ` satisfies it.
-/

public section

open Finset Function MvPolynomial Relation Set TauCeti

namespace Papers.arxiv_2510_20537

/-! ### Lemma 3 (Polynomial Implicitization) -/

section AlgebraicVariety

private theorem eval_aeval_mvPolynomial {σ τ : Type*} (f : σ → MvPolynomial τ ℝ) (t : τ → ℝ)
    (P : MvPolynomial σ ℝ) :
    MvPolynomial.eval t (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval t (f i)) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval t).comp (algebraMap ℝ (MvPolynomial τ ℝ)) = RingHom.id ℝ := by
    ext r; simp
  rw [hcomp]; rfl

/-- Algebraic core of **Lemma 3**:
given `f : σ → MvPolynomial τ ℝ` with `Fintype.card τ < Fintype.card σ`, there exists a nonzero
polynomial `F : MvPolynomial σ ℝ` such that `MvPolynomial.aeval f F = 0`. -/
theorem exists_nonzero_mvPolynomial_aeval_eq_zero {σ τ : Type*} [Fintype σ] [Fintype τ]
    (hcard : Fintype.card τ < Fintype.card σ) (f : σ → MvPolynomial τ ℝ) :
    ∃ F : MvPolynomial σ ℝ, F ≠ 0 ∧ MvPolynomial.aeval f F = 0 :=
  MvPolynomial.exists_nonzero_aeval_eq_zero_of_card_lt hcard f

/-- **Lemma 3 (`\label{lemma:algebraic_variety}`, Polynomial Implicitization):**
For $f_1, \dots, f_n \in \mathbb{R}[t_1, \dots, t_m]$ with $m < n$, there exists a nonzero
polynomial $F \in \mathbb{R}[x_1, \dots, x_n]$ (not identically zero on $\mathbb{R}^n$) such that
the parametric image $V = \{ (f_1(t), \dots, f_n(t)) \mid t \in \mathbb{R}^m \}$ lies in the
affine algebraic variety $\mathcal{V}(\{F\})$. -/
theorem parametric_image_subset_affineAlgebraicVariety {σ τ : Type*} [Fintype σ] [Fintype τ]
    (hcard : Fintype.card τ < Fintype.card σ) (f : σ → MvPolynomial τ ℝ) :
    ∃ F : MvPolynomial σ ℝ, F ≠ 0 ∧ (∃ x : σ → ℝ, MvPolynomial.eval x F ≠ 0) ∧
      Set.range (fun t : τ → ℝ ↦ fun i : σ ↦ MvPolynomial.eval t (f i)) ⊆
        affineAlgebraicVariety {F} := by
  obtain ⟨F, hFne, hFfun, hsub⟩ := MvPolynomial.range_polyMapEval_subset_zeroLocus hcard f
  refine ⟨F, hFne, hFfun, ?_⟩
  rintro _ ⟨t, rfl⟩ g hg
  rw [Set.mem_singleton_iff.mp hg]
  have hmem : MvPolynomial.polyMapEval f t ∈ MvPolynomial.zeroLocus ℝ (Ideal.span {F}) :=
    hsub ⟨t, rfl⟩
  have hpeq : (fun i : σ ↦ MvPolynomial.eval t (f i)) = MvPolynomial.polyMapEval f t := by
    ext i; rw [MvPolynomial.polyMapEval_apply, MvPolynomial.aeval_def]; rfl
  dsimp only
  rw [hpeq]
  have hzero := MvPolynomial.mem_zeroLocus_iff.mp hmem F (Ideal.subset_span (Set.mem_singleton F))
  simpa [MvPolynomial.aeval_def] using hzero

end AlgebraicVariety

/-! ### Menger Duality for In-Neighbor Paths -/

section VertexDisjointPaths

variable {V : Type*}

private def arrowWalkCastEnd {Q : V → V → Type*} {a b b' : V} (h : b = b')
    (p : ArrowWalk Q a b) : ArrowWalk Q a b' := h ▸ p

private theorem arrowWalkCastEnd_vertices {Q : V → V → Type*} {a b b' : V} (h : b = b')
    (p : ArrowWalk Q a b) : (arrowWalkCastEnd h p).vertices = p.vertices := by subst h; rfl

private theorem arrowWalkCastEnd_isPath {Q : V → V → Type*} {a b b' : V} (h : b = b')
    {p : ArrowWalk Q a b} (hp : p.IsPath) : (arrowWalkCastEnd h p).IsPath := by subst h; exact hp

/-- **Menger duality for in-neighbor paths:**
If node `i` does not admit vertex-disjoint directed paths from `Ne` covering all of its
in-neighbors `inNeighborFinset G i`, then there exists a disconnecting set `D : Finset V` between
`Ne` and `inNeighborFinset G i` with `D.card < (inNeighborFinset G i).card`. -/
theorem exists_disconnectingSet_card_lt_of_not_paths [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (Ne : Finset V) (i : V)
    (hno : ¬ HasVertexDisjointPathsToInNeighbors G Ne i) :
    ∃ D : Finset V, IsDisconnectingSet G Ne (inNeighborFinset G i) D ∧
      D.card < (inNeighborFinset G i).card := by
  classical
  obtain ⟨k, a, b, P, X, ha, hb, hP, _, hdisj, hX, hXk⟩ :=
    TauCeti.exists_paths_setSeparator_card_eq (Q := G.AdjHom) Ne (inNeighborFinset G i)
  refine ⟨X, hX, ?_⟩
  rw [hXk]
  by_contra hge
  push Not at hge
  have hbinj : Function.Injective b := by
    intro r s hrs
    by_contra hne
    have hmr : b r ∈ (P r).vertices := @Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ _ _ (P r)
    have hms : b r ∈ (P s).vertices := by
      rw [hrs]; exact @Quiver.Path.end_mem_vertices V ⟨G.AdjHom⟩ _ _ (P s)
    exact hdisj hne hmr hms
  let bSub : Fin k → inNeighborFinset G i := fun r ↦ ⟨b r, hb r⟩
  have hbSub_inj : Function.Injective bSub := fun _ _ h ↦ hbinj (congrArg Subtype.val h)
  have hle : k ≤ (inNeighborFinset G i).card := by
    have h1 := Fintype.card_le_of_injective bSub hbSub_inj
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    exact h1
  have hbSub_bij : Function.Bijective bSub :=
    (Fintype.bijective_iff_injective_and_card bSub).mpr
      ⟨hbSub_inj, by rw [Fintype.card_fin, Fintype.card_coe, le_antisymm hle hge]⟩
  let e : inNeighborFinset G i ≃ Fin k := (Equiv.ofBijective bSub hbSub_bij).symm
  have he_spec : ∀ x : inNeighborFinset G i, b (e x) = x.1 := fun x ↦
    congrArg Subtype.val ((Equiv.ofBijective bSub hbSub_bij).apply_symm_apply x)
  refine hno ⟨fun x ↦ a (e x), fun x ↦ arrowWalkCastEnd (he_spec x) (P (e x)),
    fun x ↦ ha (e x), fun x ↦ arrowWalkCastEnd_isPath (he_spec x) (hP (e x)), ?_⟩
  intro x₁ x₂ hne
  rw [arrowWalkCastEnd_vertices, arrowWalkCastEnd_vertices]
  exact hdisj (fun h ↦ hne (e.injective h))

end VertexDisjointPaths

/-! ### Theorem 2: Necessity of Vertex-Disjoint Paths for Polynomial Dynamics -/

section Necessity

variable {V : Type*}

/-- Delay monotonicity for `extendNodeDelay`:
`d.maxDelay v j ≤ (extendNodeDelay d i δ).maxDelay v j`. -/
theorem maxDelay_le_extendNodeDelay [DecidableEq V] {G : Digraph V} (d : DelayConfig G)
    (i : V) (δ : ℕ) (v j : V) :
    d.maxDelay v j ≤ (extendNodeDelay d i δ).maxDelay v j := by
  simp only [extendNodeDelay_apply]; split_ifs <;> omega

/-- Canonical inclusion of input indices from `d` into `extendNodeDelay d i δ`. -/
@[expose]
def extendNodeInputIdx [DecidableEq V] {G : Digraph V} (d : DelayConfig G) (i : V) (δ : ℕ)
    (v : V) (idx : NodeInputIdx G d v) : NodeInputIdx G (extendNodeDelay d i δ) v :=
  ⟨idx.1, ⟨idx.2.1, Nat.lt_of_lt_of_le idx.2.2
    (Nat.add_le_add_right (maxDelay_le_extendNodeDelay d i δ v idx.1.1) 1)⟩⟩

/-- First projection of `extendNodeInputIdx`. -/
@[simp]
theorem extendNodeInputIdx_fst [DecidableEq V] {G : Digraph V} (d : DelayConfig G) (i : V)
    (δ : ℕ) (v : V) (idx : NodeInputIdx G d v) : (extendNodeInputIdx d i δ v idx).1 = idx.1 := rfl

/-- Delay component of `extendNodeInputIdx`. -/
@[simp]
theorem extendNodeInputIdx_snd_val [DecidableEq V] {G : Digraph V} (d : DelayConfig G) (i : V)
    (δ : ℕ) (v : V) (idx : NodeInputIdx G d v) :
    (extendNodeInputIdx d i δ v idx).2.1 = idx.2.1 := rfl

/-- Canonical lift of a dynamics `Φ` on delay config `d` to `extendNodeDelay d i δ`:
evaluates `Φ v` on the prefix of delays `0 ≤ ℓ ≤ d.maxDelay v j`. -/
@[expose]
def liftDynamics [DecidableEq V] {G : Digraph V} {d : DelayConfig G} (i : V) (δ : ℕ)
    (Φ : NodeDynamics G d) : NodeDynamics G (extendNodeDelay d i δ) :=
  fun v x ↦ Φ v (fun idx ↦ x (extendNodeInputIdx d i δ v idx))

/-- Pointwise evaluation of `liftDynamics`. -/
@[simp]
theorem liftDynamics_apply [DecidableEq V] {G : Digraph V} {d : DelayConfig G} (i : V) (δ : ℕ)
    (Φ : NodeDynamics G d) (v : V) (x : NodeInputSpace G (extendNodeDelay d i δ) v) :
    liftDynamics i δ Φ v x = Φ v (fun idx ↦ x (extendNodeInputIdx d i δ v idx)) := rfl

/-- Lifting `Φ` to `extendNodeDelay d i δ` preserves `nodeOutput` at every node and every time. -/
theorem nodeOutput_liftDynamics [Finite V] [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (i : V) (δ : ℕ) (Φ : NodeDynamics G d) (u : ExcitationSignal V)
    (v : V) (k : ℤ) :
    nodeOutput hG (liftDynamics i δ Φ) u v k = nodeOutput hG Φ u v k := by
  induction v using (wf_adj_of_isAcyclic hG).induction generalizing k with
  | h v ih =>
    rw [nodeOutput_eq, nodeOutput_eq, liftDynamics_apply]
    exact congrArg (u v (k - 1) + Φ v ·) (funext fun idx ↦ ih idx.1.1 idx.1.2 (k - idx.2.1))

/-- Lifting a polynomial dynamics `Φ` to `extendNodeDelay d i δ` remains polynomial. -/
theorem isPolynomialNodeDynamics_liftDynamics [DecidableEq V] {G : Digraph V} {d : DelayConfig G}
    (i : V) (δ : ℕ) {Φ : NodeDynamics G d} (hΦ : IsPolynomialNodeDynamics Φ) :
    IsPolynomialNodeDynamics (liftDynamics i δ Φ) := fun v ↦ by
  obtain ⟨P, hP⟩ := hΦ v
  exact ⟨MvPolynomial.rename (extendNodeInputIdx d i δ v) P, fun x ↦ by
    rw [liftDynamics_apply, hP, MvPolynomial.eval_rename]; rfl⟩

/-- Lifting dynamics `Φ` that satisfy Assumption 1 (`IsValidEdgeDependence`) to
`extendNodeDelay d i δ` preserves `IsValidEdgeDependence`. -/
theorem isValidEdgeDependence_liftDynamics [Finite V] [DecidableEq V] {G : Digraph V}
    {d : DelayConfig G} (i : V) (δ : ℕ) {Φ : NodeDynamics G d} (hΦ : IsValidEdgeDependence Φ) :
    IsValidEdgeDependence (liftDynamics i δ Φ) := by
  classical
  have _ := Fintype.ofFinite V
  intro v w hwv
  obtain ⟨p, x, hpx⟩ := hΦ v w hwv
  have hdiff : DifferentiableAt ℝ (Φ v) x := by
    by_contra hnot; exact hpx (by simp [fderiv_zero_of_not_differentiableAt hnot])
  let p' : Fin ((extendNodeDelay d i δ).maxDelay v w + 1) :=
    ⟨p.1, Nat.lt_of_lt_of_le p.2
      (Nat.add_le_add_right (maxDelay_le_extendNodeDelay d i δ v w) 1)⟩
  let x' : NodeInputSpace G (extendNodeDelay d i δ) v := fun idx ↦
    if h : idx.2.1 < d.maxDelay v idx.1.1 + 1 then x ⟨idx.1, ⟨idx.2.1, h⟩⟩ else 0
  let L : NodeInputSpace G (extendNodeDelay d i δ) v →L[ℝ] NodeInputSpace G d v :=
    ContinuousLinearMap.pi fun idx ↦
      ContinuousLinearMap.proj (R := ℝ) (extendNodeInputIdx d i δ v idx)
  have hLx : L x' = x := funext fun idx ↦ by
    change x' (extendNodeInputIdx d i δ v idx) = x idx
    dsimp [x', extendNodeInputIdx]
    exact dite_eq_left_iff.mpr fun h ↦ absurd idx.2.2 h
  have hLsingle : L (Pi.single ⟨⟨w, hwv⟩, p'⟩ (1 : ℝ)) = Pi.single ⟨⟨w, hwv⟩, p⟩ (1 : ℝ) := by
    funext idx
    simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
    by_cases hidx : idx = ⟨⟨w, hwv⟩, p⟩
    · subst hidx
      rw [show extendNodeInputIdx d i δ v ⟨⟨w, hwv⟩, p⟩ = ⟨⟨w, hwv⟩, p'⟩ from rfl,
        Pi.single_eq_same, Pi.single_eq_same]
    · have hne : extendNodeInputIdx d i δ v idx ≠ ⟨⟨w, hwv⟩, p'⟩ := fun h ↦ hidx <| by
        rcases idx with ⟨⟨w', hw'⟩, ⟨q, hq⟩⟩
        have h1 : w' = w := congrArg (fun z : NodeInputIdx G (extendNodeDelay d i δ) v ↦ z.1.1) h
        have h2 : q = p.1 := congrArg (fun z : NodeInputIdx G (extendNodeDelay d i δ) v ↦ z.2.1) h
        subst h1; exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hidx]
  have hcomp : HasFDerivAt (liftDynamics i δ Φ v) ((fderiv ℝ (Φ v) x).comp L) x' := by
    have hfd := (hLx ▸ hdiff : DifferentiableAt ℝ (Φ v) (L x')).hasFDerivAt.comp x' L.hasFDerivAt
    rwa [hLx] at hfd
  refine ⟨p', x', ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hLsingle]
  exact hpx

private theorem nodeOutput_eq_eval_poly_of_not_reachableAvoiding
    [Fintype V] [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    {Ne D : Finset V} {Φ : NodeDynamics G d} (hΦ : IsPolynomialNodeDynamics Φ) (T : ℕ) :
    ∀ (v : V) (t : ℕ),
      (∀ a ∈ Ne, ¬ ReachableAvoiding G.AdjHom (D : Set V) a v) →
      (∀ (w : V) (p : ArrowWalk G.AdjHom w v), t + p.length * maxDelayBound d ≤ T) →
      ∃ Q : MvPolynomial (D × Fin (T + 1)) ℝ, ∀ u : ExcitationSignal V,
        nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) v (-(t : ℤ)) =
          MvPolynomial.eval (fun p : D × Fin (T + 1) ↦
            nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) p.1.1 (-(p.2.1 : ℤ))) Q := by
  intro v
  induction v using (wf_adj_of_isAcyclic hG).induction with
  | h v ih =>
    intro t hsep hbound
    by_cases hvD : v ∈ D
    · have ht : t < T + 1 := by
        have h0 := hbound v (ArrowWalk.nil v); simp at h0; omega
      exact ⟨MvPolynomial.X (⟨v, hvD⟩, ⟨t, ht⟩), fun u ↦ by simp⟩
    · have hvNe : v ∉ Ne := fun hmem ↦ hsep v hmem <| reachableAvoiding_def.mpr
        ⟨ArrowWalk.nil v, fun z hz ↦ by
          simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz; exact hvD⟩
      have hchild : ∀ idx : NodeInputIdx G d v,
          ∃ Q_idx : MvPolynomial (D × Fin (T + 1)) ℝ, ∀ u : ExcitationSignal V,
            nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) idx.1.1
              (-(t : ℤ) - (idx.2.1 : ℤ)) =
              MvPolynomial.eval (fun p : D × Fin (T + 1) ↦
                nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) p.1.1 (-(p.2.1 : ℤ)))
                Q_idx := by
        intro idx
        have hsep_j : ∀ a ∈ Ne, ¬ ReachableAvoiding G.AdjHom (D : Set V) a idx.1.1 := by
          intro a ha hreach
          obtain ⟨p, hp⟩ := reachableAvoiding_def.mp hreach
          refine hsep a ha (reachableAvoiding_def.mpr ⟨p.cons (PLift.up idx.1.2), fun z hz ↦ ?_⟩)
          rw [ArrowWalk.vertices_cons, List.concat_eq_append] at hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact hp z hz1
          · simp only [List.mem_singleton] at hz2; subst hz2; exact hvD
        have hbound_j : ∀ (w : V) (p : ArrowWalk G.AdjHom w idx.1.1),
            (t + idx.2.1) + p.length * maxDelayBound d ≤ T := fun w p ↦ by
          have hstep : t + (p.length + 1) * maxDelayBound d ≤ T :=
            hbound w (p.cons (PLift.up idx.1.2))
          have hdel : idx.2.1 ≤ maxDelayBound d := le_trans (Nat.lt_succ_iff.mp idx.2.2)
            (Finset.le_sup (f := fun p : V × V ↦ d.maxDelay p.1 p.2) (Finset.mem_univ (v, idx.1.1)))
          have hmul : (p.length + 1) * maxDelayBound d =
              p.length * maxDelayBound d + maxDelayBound d := by ring
          omega
        obtain ⟨Q_idx, hQ_idx⟩ := ih idx.1.1 idx.1.2 (t + idx.2.1) hsep_j hbound_j
        exact ⟨Q_idx, fun u ↦ by
          rw [show -(t : ℤ) - (idx.2.1 : ℤ) = -(((t + idx.2.1 : ℕ) : ℤ)) by push_cast; ring]
          exact hQ_idx u⟩
      choose Q_child hQ_child using hchild
      obtain ⟨Pv, hPv⟩ := hΦ v
      refine ⟨MvPolynomial.aeval Q_child Pv, fun u ↦ ?_⟩
      rw [nodeOutput_eq, restrictExcitation_of_notMem u (by simpa using hvNe), zero_add, hPv,
        show (fun idx : NodeInputIdx G d v ↦
            nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) idx.1.1 (-(t : ℤ) - idx.2.1)) =
            fun idx ↦ MvPolynomial.eval
              (fun p : D × Fin (T + 1) ↦
                nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) p.1.1 (-(p.2.1 : ℤ)))
              (Q_child idx) from funext fun idx ↦ hQ_child idx u,
        ← eval_aeval_mvPolynomial]

private theorem arrowWalk_length_lt_card [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {u v : V} (p : ArrowWalk G.AdjHom u v) : p.length < Fintype.card V := by
  have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp (hG.isPath_arrowWalk p)
  have hlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨G.AdjHom⟩ u v p
  have hle : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  omega

private theorem differentiable_eval_mvPolynomial {σ : Type*} [Finite σ] (H : MvPolynomial σ ℝ) :
    Differentiable ℝ (fun y : σ → ℝ ↦ MvPolynomial.eval y H) := by
  have _ := Fintype.ofFinite σ
  induction H using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using differentiable_const a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p s hp =>
    have hx : Differentiable ℝ (fun y : σ → ℝ ↦ y s) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) s).differentiable
    simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul hx

private theorem nodeOutput_shift [Finite V] [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Ne : Finset V) (Φ : NodeDynamics G d) (u : ExcitationSignal V)
    (k : ℤ) (v : V) (t : ℤ) :
    nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) v (k + t) =
      nodeOutput hG Φ (restrictExcitation (Ne : Set V) (fun w s ↦ u w (s + k))) v t := by
  induction v using (wf_adj_of_isAcyclic hG).induction generalizing t with
  | h v ih =>
    rw [nodeOutput_eq, nodeOutput_eq]
    have hu : restrictExcitation (Ne : Set V) u v (k + t - 1) =
        restrictExcitation (Ne : Set V) (fun w s ↦ u w (s + k)) v (t - 1) := by
      rw [restrictExcitation_apply,
        restrictExcitation_apply]; split_ifs <;> [ (congr 1; ring); rfl ]
    rw [hu]
    refine congrArg (_ + Φ v ·) (funext fun idx ↦ ?_)
    rw [show k + t - (idx.2.1 : ℤ) = k + (t - (idx.2.1 : ℤ)) by ring]
    exact ih idx.1.1 idx.1.2 (t - (idx.2.1 : ℤ))

private theorem exists_annihilating_poly_at_node
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V) (i : V)
    (hno : ¬ HasVertexDisjointPathsToInNeighbors G Ne i)
    (Φ : NodeDynamics G d) (hΦ : IsPolynomialNodeDynamics Φ) :
    ∃ (δ : ℕ) (H : MvPolynomial (NodeInputIdx G (extendNodeDelay d i δ) i) ℝ),
      (∃ x₀, MvPolynomial.eval x₀ H ≠ 0) ∧
      ∀ (u : ExcitationSignal V) (k : ℤ),
        MvPolynomial.eval (fun idx : NodeInputIdx G (extendNodeDelay d i δ) i ↦
          nodeOutput hG (liftDynamics i δ Φ) (restrictExcitation (Ne : Set V) u)
            idx.1.1 (k - idx.2.1)) H = 0 := by
  obtain ⟨D, hD_sep, hD_lt⟩ := exists_disconnectingSet_card_lt_of_not_paths G Ne i hno
  let Mi := (inNeighborFinset G i).card
  let Di := D.card
  let B := maxDelayBound d + maxLagBound d + 1
  let δ := Di * B + 1
  let d' := extendNodeDelay d i δ
  let T := maxDelayBound d + δ + maxLagBound d
  have hpoly_in : ∀ idx : NodeInputIdx G d' i,
      ∃ Q : MvPolynomial (D × Fin (T + 1)) ℝ, ∀ u : ExcitationSignal V,
        nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) idx.1.1 (-(idx.2.1 : ℤ)) =
          MvPolynomial.eval (fun p : D × Fin (T + 1) ↦
            nodeOutput hG Φ (restrictExcitation (Ne : Set V) u) p.1.1 (-(p.2.1 : ℤ))) Q := by
    intro idx
    refine nodeOutput_eq_eval_poly_of_not_reachableAvoiding hG hΦ T idx.1.1 idx.2.1
      (fun a ha ↦ hD_sep a ha idx.1.1 (mem_inNeighborFinset.mpr idx.1.2)) fun _ p ↦ ?_
    have hlen : p.length ≤ Fintype.card V := (arrowWalk_length_lt_card hG p).le
    have h1 : idx.2.1 ≤ d.maxDelay i idx.1.1 + δ := by
      have hlt := idx.2.2; simp only [d', extendNodeDelay_apply, ↓reduceIte] at hlt; omega
    have h2 : d.maxDelay i idx.1.1 ≤ maxDelayBound d :=
      Finset.le_sup (f := fun p : V × V ↦ d.maxDelay p.1 p.2) (Finset.mem_univ (i, idx.1.1))
    have h3 : p.length * maxDelayBound d ≤ maxLagBound d := by
      rw [maxLagBound_def]; exact Nat.mul_le_mul_right _ hlen
    omega
  choose Q_in hQ_in using hpoly_in
  have hcard_lt : Fintype.card (D × Fin (T + 1)) < Fintype.card (NodeInputIdx G d' i) := by
    have hlhs : Fintype.card (D × Fin (T + 1)) = Di * (B + δ) := by
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      rw [show T + 1 = B + δ by omega]
    have hrhs : Mi * (δ + 1) ≤ Fintype.card (NodeInputIdx G d' i) := by
      rw [Fintype.card_sigma]
      have hsum : ∑ j : {j : V // G.Adj j i}, Fintype.card (Fin (d'.maxDelay i j.1 + 1)) ≥
          ∑ _j : {j : V // G.Adj j i}, (δ + 1) :=
        Finset.sum_le_sum fun j _ ↦ by
          simp only [Fintype.card_fin, d', extendNodeDelay_apply, ↓reduceIte]; omega
      have hcard_sub : Fintype.card {j : V // G.Adj j i} = Mi := by
        simp only [Mi, inNeighborFinset_def, Fintype.card_subtype]
      simpa [Finset.sum_const, smul_eq_mul, hcard_sub] using hsum
    have hstrict : Di * (B + δ) < Mi * (δ + 1) := by
      have h1 : Di * (B + δ) < (Di + 1) * (δ + 1) := by
        have hcalc : (Di + 1) * (δ + 1) = Di * δ + Di + δ + 1 := by ring
        have hcalc2 : Di * (B + δ) = Di * B + Di * δ := by ring
        omega
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right (δ + 1) hD_lt)
    omega
  obtain ⟨H, _hHne, ⟨x₀, hx₀⟩, hHrange⟩ :=
    parametric_image_subset_affineAlgebraicVariety hcard_lt Q_in
  refine ⟨δ, H, ⟨x₀, hx₀⟩, fun u k ↦ ?_⟩
  let u_shift : ExcitationSignal V := fun w s ↦ u w (s + k)
  rw [show (fun idx : NodeInputIdx G d' i ↦
        nodeOutput hG (liftDynamics i δ Φ) (restrictExcitation (Ne : Set V) u)
          idx.1.1 (k - idx.2.1)) =
      fun idx ↦ MvPolynomial.eval (fun p : D × Fin (T + 1) ↦
        nodeOutput hG Φ (restrictExcitation (Ne : Set V) u_shift) p.1.1 (-(p.2.1 : ℤ)))
        (Q_in idx) from funext fun idx ↦ by
      rw [nodeOutput_liftDynamics, show k - (idx.2.1 : ℤ) = k + (-(idx.2.1 : ℤ)) by ring,
        nodeOutput_shift hG Ne Φ u k idx.1.1 (-(idx.2.1 : ℤ)), hQ_in idx u_shift]]
  exact hHrange ⟨_, rfl⟩ H (Set.mem_singleton H)

private def scaledPolyPerturb {G : Digraph V} [DecidableEq V] {d : DelayConfig G}
    (i : V) (δ : ℕ) (Φ : NodeDynamics G d)
    (H : MvPolynomial (NodeInputIdx G (extendNodeDelay d i δ) i) ℝ) (c : ℝ) :
    NodeDynamics G (extendNodeDelay d i δ) :=
  fun v x ↦ if hv : v = i then liftDynamics i δ Φ v x + c * MvPolynomial.eval (hv ▸ x) H
    else liftDynamics i δ Φ v x

private theorem scaledPolyPerturb_spec [Finite V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} (Ne : Finset V) (i : V) (δ : ℕ)
    {Φ : NodeDynamics G d} (hΦ : IsPolynomialNodeDynamics Φ)
    (H : MvPolynomial (NodeInputIdx G (extendNodeDelay d i δ) i) ℝ)
    {x₀ : NodeInputSpace G (extendNodeDelay d i δ) i} (hx₀ : MvPolynomial.eval x₀ H ≠ 0)
    (hH_zero : ∀ (u : ExcitationSignal V) (k : ℤ),
      MvPolynomial.eval (fun idx : NodeInputIdx G (extendNodeDelay d i δ) i ↦
        nodeOutput hG (liftDynamics i δ Φ) (restrictExcitation (Ne : Set V) u)
          idx.1.1 (k - idx.2.1)) H = 0)
    (c : ℝ) (hc : c ≠ 0) :
    let Φ₀ := liftDynamics i δ Φ; let Φ' := scaledPolyPerturb i δ Φ H c
    IsPolynomialNodeDynamics Φ' ∧
      measuredFunctionSet hG Φ₀ (Ne : Set V) = measuredFunctionSet hG Φ' (Ne : Set V) ∧
      Φ₀ ≠ Φ' := by
  classical
  intro Φ₀ Φ'
  have hΦ'_poly : IsPolynomialNodeDynamics Φ' := fun v ↦ by
    obtain ⟨Pv, hPv⟩ := isPolynomialNodeDynamics_liftDynamics i δ hΦ v
    by_cases hv : v = i
    · subst hv
      exact ⟨Pv + MvPolynomial.C c * H, fun x ↦ by
        simp only [Φ', scaledPolyPerturb, dite_true, map_add, map_mul, MvPolynomial.eval_C, hPv x]⟩
    · exact ⟨Pv, fun x ↦ by simp only [Φ', scaledPolyPerturb, hv, dite_false, hPv x]⟩
  have hout_eq : ∀ (u : ExcitationSignal V) (v : V) (k : ℤ),
      nodeOutput hG Φ₀ (restrictExcitation (Ne : Set V) u) v k =
        nodeOutput hG Φ' (restrictExcitation (Ne : Set V) u) v k := by
    intro u v
    induction v using (wf_adj_of_isAcyclic hG).induction with
    | h v ih =>
      intro k
      rw [nodeOutput_eq, nodeOutput_eq]
      congr 1
      rw [← show (fun idx : NodeInputIdx G (extendNodeDelay d i δ) v ↦
            nodeOutput hG Φ₀ (restrictExcitation (Ne : Set V) u) idx.1.1 (k - idx.2.1)) =
            (fun idx : NodeInputIdx G (extendNodeDelay d i δ) v ↦
            nodeOutput hG Φ' (restrictExcitation (Ne : Set V) u) idx.1.1 (k - idx.2.1)) from
            funext fun idx ↦ ih idx.1.1 idx.1.2 (k - idx.2.1)]
      by_cases hv : v = i
      · subst hv
        simp only [Φ', scaledPolyPerturb, Φ₀, dite_true]
        rw [hH_zero u k, mul_zero, add_zero]
      · simp only [Φ', scaledPolyPerturb, Φ₀, hv, dite_false]
  have hF_eq :
      measuredFunctionSet hG Φ₀ (Ne : Set V) = measuredFunctionSet hG Φ' (Ne : Set V) :=
    (measuredFunctionSet_eq_iff_forall_supportedOn hG).mpr fun u hu v k ↦ by
      simpa [restrictExcitation_eq_of_supportedOn hu] using hout_eq u v k
  have hne : Φ₀ ≠ Φ' := fun heq ↦ by
    have hval := congrFun (congrFun heq i) x₀
    simp only [Φ', scaledPolyPerturb, Φ₀, dite_true] at hval
    rcases mul_eq_zero.mp (show c * MvPolynomial.eval x₀ H = 0 by linarith) with h | h
    · exact hc h
    · exact hx₀ h
  exact ⟨hΦ'_poly, hF_eq, hne⟩

/-- **Theorem 2 (`\label{thm:necessity}`, Necessity of Vertex-Disjoint Paths for Polynomial
Networks):**
For a finite DAG `G`, excited set `Ne`, delay configuration `d`, and polynomial node dynamics `Φ`,
if some node `i` fails to admit vertex-disjoint directed paths from `Ne` to all its in-neighbors
`inNeighborFinset G i`, then for some finite delay extension `δ : ℕ` at node `i` the lifted
polynomial dynamics `liftDynamics i δ Φ` is not identifiable in the extended polynomial class
$\mathcal{F}^{\mathrm{Pol}}$. -/
theorem not_identifiable_polynomial_of_not_vertexDisjointPaths
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V)
    (i : V) (hno : ¬ HasVertexDisjointPathsToInNeighbors G Ne i)
    (Φ : NodeDynamics G d) (hΦ : IsPolynomialNodeDynamics Φ) :
    ∃ δ : ℕ,
      ¬ IsIdentifiableNetworkAt hG
          {Ψ : NodeDynamics G (extendNodeDelay d i δ) | IsPolynomialNodeDynamics Ψ}
          (Ne : Set V)
          (liftDynamics i δ Φ) := by
  obtain ⟨δ, H, ⟨x₀, hx₀⟩, hH_zero⟩ := exists_annihilating_poly_at_node hG d Ne i hno Φ hΦ
  obtain ⟨hΦ'_poly, hF_eq, hne⟩ :=
    scaledPolyPerturb_spec hG Ne i δ hΦ H hx₀ hH_zero 1 one_ne_zero
  exact ⟨δ, fun hident ↦ hne (hident _ hΦ'_poly hF_eq)⟩

/-- **Theorem 2 (`\label{thm:necessity}`, preserving Assumption 1):**
When the polynomial dynamics `Φ` also satisfies Assumption 1 (`IsValidEdgeDependence Φ`), scaling
the annihilating polynomial perturbation `H` by a nonzero scalar `c : ℝ` avoiding finitely many
root values produces a distinct polynomial competitor `Φ̃` satisfying both
`IsPolynomialNodeDynamics Φ̃` and `IsValidEdgeDependence Φ̃` with identical measurements
`F(N^e)`. -/
theorem not_identifiable_polynomial_validEdge_of_not_vertexDisjointPaths
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (d : DelayConfig G) (Ne : Finset V)
    (i : V) (hno : ¬ HasVertexDisjointPathsToInNeighbors G Ne i)
    (Φ : NodeDynamics G d) (hΦ : IsPolynomialNodeDynamics Φ)
    (hΦ_dep : IsValidEdgeDependence Φ) :
    ∃ δ : ℕ,
      ¬ IsIdentifiableNetworkAt hG
          {Ψ : NodeDynamics G (extendNodeDelay d i δ) |
            IsPolynomialNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}
          (Ne : Set V)
          (liftDynamics i δ Φ) := by
  obtain ⟨δ, H, ⟨x₀, hx₀⟩, hH_zero⟩ := exists_annihilating_poly_at_node hG d Ne i hno Φ hΦ
  let Φ₀ : NodeDynamics G (extendNodeDelay d i δ) := liftDynamics i δ Φ
  have hΦ₀_dep : IsValidEdgeDependence Φ₀ := isValidEdgeDependence_liftDynamics i δ hΦ_dep
  choose pw xw hpw using fun w : inNeighborFinset G i ↦
    hΦ₀_dep i w.1 (mem_inNeighborFinset.mp w.2)
  let a : inNeighborFinset G i → ℝ := fun w ↦
    fderiv ℝ (Φ₀ i) (xw w) (Pi.single ⟨⟨w.1, mem_inNeighborFinset.mp w.2⟩, pw w⟩ 1)
  let b : inNeighborFinset G i → ℝ := fun w ↦
    fderiv ℝ (fun y ↦ MvPolynomial.eval y H) (xw w)
      (Pi.single ⟨⟨w.1, mem_inNeighborFinset.mp w.2⟩, pw w⟩ 1)
  let bad : Finset ℝ := insert 0 (Finset.univ.image fun w : inNeighborFinset G i ↦ -a w / b w)
  obtain ⟨c, hc_notMem⟩ := Infinite.exists_notMem_finset bad
  have hc_ne : c ≠ 0 := fun h ↦ hc_notMem (h ▸ Finset.mem_insert_self 0 _)
  let Φ' := scaledPolyPerturb i δ Φ H c
  obtain ⟨hΦ'_poly, hF_eq, hne⟩ := scaledPolyPerturb_spec hG Ne i δ hΦ H hx₀ hH_zero c hc_ne
  have hΦ'_dep : IsValidEdgeDependence Φ' := by
    intro v w hwv
    by_cases hv : v = i
    · subst v
      let w' : inNeighborFinset G i := ⟨w, mem_inNeighborFinset.mpr hwv⟩
      refine ⟨pw w', xw w', ?_⟩
      have hfun : Φ' i = fun y ↦ Φ₀ i y + c * MvPolynomial.eval y H :=
        funext fun y ↦ by simp only [Φ', Φ₀, scaledPolyPerturb, dite_true]
      have hdiff₀ : DifferentiableAt ℝ (Φ₀ i) (xw w') := by
        obtain ⟨Pv, hPv⟩ := isPolynomialNodeDynamics_liftDynamics i δ hΦ i
        rw [show Φ₀ i = fun y ↦ MvPolynomial.eval y Pv from funext hPv]
        exact (differentiable_eval_mvPolynomial Pv).differentiableAt
      have htot := hdiff₀.hasFDerivAt.fun_add
        ((differentiable_eval_mvPolynomial H).differentiableAt.hasFDerivAt.const_mul c)
      rw [hfun, htot.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      change a w' + c * b w' ≠ 0
      intro hzero
      by_cases hb : b w' = 0
      · rw [hb, mul_zero, add_zero] at hzero; exact hpw w' hzero
      · apply hc_notMem
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w', Finset.mem_univ _, ?_⟩)
        field_simp [hb]; linarith
    · obtain ⟨p, x, hpx⟩ := hΦ₀_dep v w hwv
      refine ⟨p, x, ?_⟩
      rw [show Φ' v = Φ₀ v from funext fun y ↦ by
        simp only [Φ', Φ₀, scaledPolyPerturb, hv, dite_false]]
      exact hpx
  exact ⟨δ, fun hident ↦ hne (hident Φ' ⟨hΦ'_poly, hΦ'_dep⟩ hF_eq)⟩

end Necessity

end Papers.arxiv_2510_20537
