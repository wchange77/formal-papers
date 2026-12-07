module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús J. Domenech, Samir Genaim,
   "Termination Analysis of Programs with Multiphase Control-Flow", arXiv:2109.04630,
   https://arxiv.org/abs/2109.04630, DOI: https://doi.org/10.4204/EPTCS.344.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Papers.arxiv_2109_04630.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Polyhedral Transition Systems, Linear CHCs, SCC Decomposition, and Control-Flow Refinement

This module formalizes the transition-system framework of Domenech and Genaim
(`arXiv:2109.04630`, Sections 1 and 3):

1. **Polyhedral Transition Systems (`TransitionSystem`)** (`main.tex:195-217`): finite directed
   control-flow graphs whose edges carry SLC polyhedral transition relations, equipped with
   canonical `Cslib.LTS` semantics on both the ambient ordered ring `K` and integers `ℤ`.
2. **Ranking functions for transition systems** (`main.tex:358-428, 697-699`): per-location linear
   ranking functions (`TSIsLRF`), cutset linear ranking functions (`TSIsCutsetLRF`), and
   lexicographic-linear ranking functions (`TSIsLLRF`), together with unconditional termination
   theorems over any Archimedean linearly ordered ring.
3. **Strongly Connected Component (SCC) decomposition** (`main.tex:697-699`): a transition system
   over a finite set of locations terminates whenever every strongly connected component terminates
   (in particular, whenever every SCC admits a cutset LRF).
4. **Linear Constrained Horn Clauses (`LinearCHC`)** (`main.tex:639-699`): exact bidirectional
   translation `tsToCHC` / `chcToTS` between transition systems and linear CHC programs, with
   `Cslib.LTS.IsBisimulation` and termination equivalence.
5. **Control-Flow Refinement (`IsCFRefinement`)** (`main.tex:623-656`): refinement certificates
   yield genuine `Cslib.LTS.IsBisimulation` equivalences (over both `K` and `ℤ`), exact initial
   strong-normalization equivalence `Relation.SN`, and exact reachable terminal-state preservation.

## Main definitions

* `Papers.arxiv_2109_04630.PolyEdge` and `Papers.arxiv_2109_04630.TransitionSystem`:
  polyhedral transition systems and their `Cslib.LTS` semantics.
* `Papers.arxiv_2109_04630.TSIsLRF`, `Papers.arxiv_2109_04630.TSIsCutsetLRF`,
  `Papers.arxiv_2109_04630.TSIsLLRF`: ranking function notions for transition systems.
* `Papers.arxiv_2109_04630.TransitionSystem.sameSCC`,
  `Papers.arxiv_2109_04630.TransitionSystem.sccStep`: control-flow SCCs.
* `Papers.arxiv_2109_04630.LinearCHCClause`, `Papers.arxiv_2109_04630.LinearCHC`,
  `Papers.arxiv_2109_04630.tsToCHC`, `Papers.arxiv_2109_04630.chcToTS`: linear CHC programs
  and roundtrip translations.
* `Papers.arxiv_2109_04630.IsCFRefinement`: control-flow refinement certificate.

## Main results

* `Papers.arxiv_2109_04630.ts_terminating_of_cutsetLRF`,
  `Papers.arxiv_2109_04630.ts_terminating_of_isLRF`,
  `Papers.arxiv_2109_04630.ts_terminating_of_isLLRF`: termination of transition systems.
* `Papers.arxiv_2109_04630.ts_terminating_of_scc_terminating` and
  `Papers.arxiv_2109_04630.ts_terminating_of_scc_cutsetLRF`: SCC-based termination decomposition.
* `Papers.arxiv_2109_04630.tsToCHC_isBisimulation` and
  `Papers.arxiv_2109_04630.ts_terminating_iff_chc`: TS ↔ CHC semantic equivalence.
* `Papers.arxiv_2109_04630.IsCFRefinement.isBisimulation`,
  `Papers.arxiv_2109_04630.IsCFRefinement.sn_iff`,
  `Papers.arxiv_2109_04630.IsCFRefinement.int_sn_iff`,
  `Papers.arxiv_2109_04630.IsCFRefinement.reachable_normal_iff`: soundness and semantic
  equivalence of control-flow refinement.
-/

namespace Papers.arxiv_2109_04630

public section

/-! ### Polyhedral Transition Systems (`main.tex:195-217`) -/

section TransitionSystemDefs

/-- A single polyhedral transition edge from location `src` to location `dst` whose guard and
update are given by an SLC loop `loop` (`main.tex:195-207`). -/
structure PolyEdge (Loc K : Type*) (n : ℕ) where
  /-- Source control-flow location. -/
  src : Loc
  /-- Destination control-flow location. -/
  dst : Loc
  /-- Number of linear inequality constraints on this edge. -/
  numConstraints : ℕ
  /-- Polyhedral transition relation `Q_i`. -/
  loop : SLCLoop K numConstraints n

/-- A polyhedral transition system over locations `Loc`, scalar domain `K`, and `n` program
variables (`main.tex:195-207`). -/
@[ext]
structure TransitionSystem (Loc K : Type*) (n : ℕ) where
  /-- Finite list of polyhedral transition edges. -/
  edges : List (PolyEdge Loc K n)

variable {Loc K : Type*} {n : ℕ}

/-- One-step transition relation of a polyhedral transition system on `Loc × (Fin n → K)`. -/
def TransitionSystem.step [Semiring K] [LE K] (T : TransitionSystem Loc K n)
    (s s' : Loc × (Fin n → K)) : Prop :=
  ∃ e ∈ T.edges, e.src = s.1 ∧ e.dst = s'.1 ∧ e.loop.step s.2 s'.2

/-- Characterization of `TransitionSystem.step`. -/
theorem TransitionSystem.step_iff [Semiring K] [LE K] (T : TransitionSystem Loc K n)
    (s s' : Loc × (Fin n → K)) :
    T.step s s' ↔ ∃ e ∈ T.edges, e.src = s.1 ∧ e.dst = s'.1 ∧ e.loop.step s.2 s'.2 := by
  rfl

/-- Canonical `Cslib.LTS` semantics of a polyhedral transition system. -/
def TransitionSystem.toLTS [Semiring K] [LE K] (T : TransitionSystem Loc K n) :
    Cslib.LTS (Loc × (Fin n → K)) Unit :=
  ⟨fun s _ s' ↦ T.step s s'⟩

/-- The unlabelled transition relation of `T.toLTS` coincides with `T.step`. -/
theorem TransitionSystem.toLTS_unlabelledTr [Semiring K] [LE K] (T : TransitionSystem Loc K n) :
    T.toLTS.UnlabelledTr = T.step := by
  funext s s'
  exact propext ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩

/-- Termination of `T.step` is equivalent to `Cslib.LTS.Terminating` for `T.toLTS`. -/
theorem TransitionSystem.terminating_iff_toLTS [Semiring K] [LE K]
    (T : TransitionSystem Loc K n) :
    Relation.Terminating T.step ↔ T.toLTS.Terminating := by
  constructor
  · intro h
    exact ⟨by rwa [T.toLTS_unlabelledTr]⟩
  · intro ⟨h⟩
    rwa [T.toLTS_unlabelledTr] at h

/-- Integer-domain one-step transition relation of a rational transition system
(`main.tex:207-209`). -/
def TransitionSystem.intStep (T : TransitionSystem Loc ℚ n)
    (s s' : Loc × (Fin n → ℤ)) : Prop :=
  ∃ e ∈ T.edges, e.src = s.1 ∧ e.dst = s'.1 ∧ e.loop.intStep s.2 s'.2

/-- Characterization of `TransitionSystem.intStep`. -/
theorem TransitionSystem.intStep_iff (T : TransitionSystem Loc ℚ n)
    (s s' : Loc × (Fin n → ℤ)) :
    T.intStep s s' ↔ ∃ e ∈ T.edges, e.src = s.1 ∧ e.dst = s'.1 ∧ e.loop.intStep s.2 s'.2 := by
  rfl

/-- Canonical `Cslib.LTS` semantics of a rational transition system on integer states. -/
def TransitionSystem.toIntLTS (T : TransitionSystem Loc ℚ n) :
    Cslib.LTS (Loc × (Fin n → ℤ)) Unit :=
  ⟨fun s _ s' ↦ T.intStep s s'⟩

/-- Lift an integer transition-system state `(l, x)` into `Loc × (Fin n → ℚ)`. -/
def liftIntState (s : Loc × (Fin n → ℤ)) : Loc × (Fin n → ℚ) :=
  (s.1, fun i ↦ (s.2 i : ℚ))

/-- Integer transitions coincide with rational transitions on `liftIntState`. -/
theorem TransitionSystem.intStep_iff_step_lift (T : TransitionSystem Loc ℚ n)
    (s s' : Loc × (Fin n → ℤ)) :
    T.intStep s s' ↔ T.step (liftIntState s) (liftIntState s') := by
  simp only [TransitionSystem.intStep_iff, TransitionSystem.step_iff, liftIntState,
    SLCLoop.intStep_iff]

/-- Rational strong normalization implies integer strong normalization. -/
theorem TransitionSystem.int_sn_of_sn {T : TransitionSystem Loc ℚ n}
    {s : Loc × (Fin n → ℤ)} (h : Relation.SN T.step (liftIntState s)) :
    Relation.SN T.intStep s := by
  have hsub : T.intStep = Function.onFun T.step liftIntState := by
    funext a b
    exact propext (T.intStep_iff_step_lift a b)
  rw [hsub]
  exact h.onFun_of_image

/-- Rational termination of a transition system implies integer termination. -/
theorem TransitionSystem.int_terminating_of_terminating {T : TransitionSystem Loc ℚ n}
    (h : Relation.Terminating T.step) : Relation.Terminating T.intStep :=
  Relation.Terminating.iff_forall_sn.mpr fun s ↦
    T.int_sn_of_sn (h.apply (liftIntState s))

/-- Underlying control-flow graph edge relation `l → l'` of a transition system. -/
def TransitionSystem.cfgEdge (T : TransitionSystem Loc K n) (l l' : Loc) : Prop :=
  ∃ e ∈ T.edges, e.src = l ∧ e.dst = l'

/-- Characterization of `TransitionSystem.cfgEdge`. -/
theorem TransitionSystem.cfgEdge_iff (T : TransitionSystem Loc K n) (l l' : Loc) :
    T.cfgEdge l l' ↔ ∃ e ∈ T.edges, e.src = l ∧ e.dst = l' := by
  rfl

/-- Two locations belong to the same strongly connected component (SCC) of `T` if each is
control-flow reachable from the other. -/
def TransitionSystem.sameSCC (T : TransitionSystem Loc K n) (l l' : Loc) : Prop :=
  Relation.ReflTransGen T.cfgEdge l l' ∧ Relation.ReflTransGen T.cfgEdge l' l

/-- Characterization of `TransitionSystem.sameSCC`. -/
theorem TransitionSystem.sameSCC_iff (T : TransitionSystem Loc K n) (l l' : Loc) :
    T.sameSCC l l' ↔
      Relation.ReflTransGen T.cfgEdge l l' ∧ Relation.ReflTransGen T.cfgEdge l' l := by
  rfl

/-- `sameSCC` is reflexive. -/
theorem TransitionSystem.sameSCC_refl (T : TransitionSystem Loc K n) (l : Loc) :
    T.sameSCC l l :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- `sameSCC` is symmetric. -/
theorem TransitionSystem.sameSCC_symm (T : TransitionSystem Loc K n) {l l' : Loc}
    (h : T.sameSCC l l') : T.sameSCC l' l :=
  ⟨h.2, h.1⟩

/-- `sameSCC` is transitive. -/
theorem TransitionSystem.sameSCC_trans (T : TransitionSystem Loc K n) {l₁ l₂ l₃ : Loc}
    (h₁ : T.sameSCC l₁ l₂) (h₂ : T.sameSCC l₂ l₃) : T.sameSCC l₁ l₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- One-step transition relation of `T` restricted to the strongly connected component of `l₀`. -/
def TransitionSystem.sccStep [Semiring K] [LE K] (T : TransitionSystem Loc K n) (l₀ : Loc)
    (s s' : Loc × (Fin n → K)) : Prop :=
  T.sameSCC l₀ s.1 ∧ T.sameSCC l₀ s'.1 ∧ T.step s s'

/-- Characterization of `TransitionSystem.sccStep`. -/
theorem TransitionSystem.sccStep_iff [Semiring K] [LE K] (T : TransitionSystem Loc K n)
    (l₀ : Loc) (s s' : Loc × (Fin n → K)) :
    T.sccStep l₀ s s' ↔ T.sameSCC l₀ s.1 ∧ T.sameSCC l₀ s'.1 ∧ T.step s s' := by
  rfl

/-- Restriction of a transition system to edges satisfying a predicate `P`. -/
def TransitionSystem.filterEdges (T : TransitionSystem Loc K n)
    (P : PolyEdge Loc K n → Bool) : TransitionSystem Loc K n :=
  ⟨T.edges.filter P⟩

/-- Characterization of `step` for `filterEdges`. -/
theorem TransitionSystem.filterEdges_step_iff [Semiring K] [LE K]
    (T : TransitionSystem Loc K n) (P : PolyEdge Loc K n → Bool)
    (s s' : Loc × (Fin n → K)) :
    (T.filterEdges P).step s s' ↔
      ∃ e ∈ T.edges, P e = true ∧ e.src = s.1 ∧ e.dst = s'.1 ∧ e.loop.step s.2 s'.2 := by
  simp only [TransitionSystem.step_iff, TransitionSystem.filterEdges, List.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hP⟩, h1, h2, h3⟩
    exact ⟨e, he, hP, h1, h2, h3⟩
  · rintro ⟨e, he, hP, h1, h2, h3⟩
    exact ⟨e, ⟨he, hP⟩, h1, h2, h3⟩

/-- Embed a single SLC loop as a 1-location, 1-edge transition system. -/
def SLCLoop.toTS {m : ℕ} (L : SLCLoop K m n) : TransitionSystem Unit K n :=
  ⟨[⟨(), (), m, L⟩]⟩

/-- Transitions of `L.toTS` correspond 1-to-1 with transitions of `L`. -/
theorem SLCLoop.toTS_step_iff [Semiring K] [LE K] {m : ℕ} (L : SLCLoop K m n)
    (s s' : Unit × (Fin n → K)) :
    L.toTS.step s s' ↔ L.step s.2 s'.2 := by
  simp only [TransitionSystem.step_iff, SLCLoop.toTS, List.mem_singleton, exists_eq_left,
    true_and]

end TransitionSystemDefs

/-! ### Ranking Functions and SCC Decomposition (`main.tex:358-428, 697-699`) -/

section TSRanking

variable {Loc K : Type*} {n d : ℕ}

/-- A per-location linear ranking function (LRF) for a transition system `T`: every edge transition
satisfies `ρ(src)(x) ≥ 0` and `ρ(src)(x) - ρ(dst)(x') ≥ 1` (`main.tex:358-367`). -/
def TSIsLRF [CommRing K] [LE K] (T : TransitionSystem Loc K n)
    (ρ : Loc → AffineFun K n) : Prop :=
  ∀ e ∈ T.edges, ∀ x x', e.loop.step x x' →
    0 ≤ (ρ e.src).eval x ∧ 1 ≤ (ρ e.src).eval x - (ρ e.dst).eval x'

/-- Characterization of `TSIsLRF`. -/
theorem tsIsLRF_iff [CommRing K] [LE K] (T : TransitionSystem Loc K n)
    (ρ : Loc → AffineFun K n) :
    TSIsLRF T ρ ↔
      ∀ e ∈ T.edges, ∀ x x', e.loop.step x x' →
        0 ≤ (ρ e.src).eval x ∧ 1 ≤ (ρ e.src).eval x - (ρ e.dst).eval x' := by
  rfl

/-- A cutset linear ranking function for a transition system `T` (`main.tex:697-699`): edges outside
`Cut` form an acyclic (terminating) control-flow subgraph, all edges are non-increasing with
respect to `ρ`, and every `Cut` edge is nonnegative and strictly decreases `ρ` by at least `1`. -/
def TSIsCutsetLRF [CommRing K] [LE K] (T : TransitionSystem Loc K n)
    (Cut : PolyEdge Loc K n → Prop) (ρ : Loc → AffineFun K n) : Prop :=
  Relation.Terminating (fun l l' ↦ ∃ e ∈ T.edges, ¬ Cut e ∧ e.src = l ∧ e.dst = l') ∧
  (∀ e ∈ T.edges, ∀ x x', e.loop.step x x' → (ρ e.dst).eval x' ≤ (ρ e.src).eval x) ∧
  (∀ e ∈ T.edges, Cut e → ∀ x x', e.loop.step x x' →
    0 ≤ (ρ e.src).eval x ∧ 1 ≤ (ρ e.src).eval x - (ρ e.dst).eval x')

/-- Characterization of `TSIsCutsetLRF`. -/
theorem tsIsCutsetLRF_iff [CommRing K] [LE K] (T : TransitionSystem Loc K n)
    (Cut : PolyEdge Loc K n → Prop) (ρ : Loc → AffineFun K n) :
    TSIsCutsetLRF T Cut ρ ↔
      Relation.Terminating (fun l l' ↦ ∃ e ∈ T.edges, ¬ Cut e ∧ e.src = l ∧ e.dst = l') ∧
      (∀ e ∈ T.edges, ∀ x x', e.loop.step x x' → (ρ e.dst).eval x' ≤ (ρ e.src).eval x) ∧
      (∀ e ∈ T.edges, Cut e → ∀ x x', e.loop.step x x' →
        0 ≤ (ρ e.src).eval x ∧ 1 ≤ (ρ e.src).eval x - (ρ e.dst).eval x') := by
  rfl

/-- A per-location lexicographic-linear ranking function (LLRF) for a transition system `T`
(`main.tex:368-374`). -/
def TSIsLLRF [CommRing K] [LE K] (T : TransitionSystem Loc K n)
    (ρ : Loc → Fin d → AffineFun K n) : Prop :=
  ∀ e ∈ T.edges, ∀ x x', e.loop.step x x' →
    ∃ i : Fin d,
      0 ≤ (ρ e.src i).eval x ∧
      1 ≤ (ρ e.src i).eval x - (ρ e.dst i).eval x' ∧
      ∀ j : Fin d, j < i → (ρ e.dst j).eval x' ≤ (ρ e.src j).eval x

/-- Characterization of `TSIsLLRF`. -/
theorem tsIsLLRF_iff [CommRing K] [LE K] (T : TransitionSystem Loc K n)
    (ρ : Loc → Fin d → AffineFun K n) :
    TSIsLLRF T ρ ↔
      ∀ e ∈ T.edges, ∀ x x', e.loop.step x x' →
        ∃ i : Fin d,
          0 ≤ (ρ e.src i).eval x ∧
          1 ≤ (ρ e.src i).eval x - (ρ e.dst i).eval x' ∧
          ∀ j : Fin d, j < i → (ρ e.dst j).eval x' ≤ (ρ e.src j).eval x := by
  rfl

private theorem no_infinite_descent_archimedean [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K]
    (v : ℕ → K) (hmono : ∀ t, v (t + 1) ≤ v t)
    (hinf : ∀ N, ∃ t ≥ N, 0 ≤ v t ∧ 1 ≤ v t - v (t + 1)) : False := by
  have hle : ∀ a b, a ≤ b → v b ≤ v a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (hmono m).trans ih
  classical
  let nextCut : ℕ → ℕ := fun N ↦ Nat.find (hinf N)
  let idx : ℕ → ℕ := Nat.rec (nextCut 0) (fun _ prev ↦ nextCut (prev + 1))
  have hidx_spec : ∀ k, 0 ≤ v (idx k) ∧ 1 ≤ v (idx k) - v (idx k + 1) := by
    intro k
    cases k with
    | zero => exact (Nat.find_spec (hinf 0)).2
    | succ k => exact (Nat.find_spec (hinf (idx k + 1))).2
  have hidx_step : ∀ k, idx k + 1 ≤ idx (k + 1) := fun k ↦
    (Nat.find_spec (hinf (idx k + 1))).1
  have hdrop : ∀ k : ℕ, v (idx k) ≤ v (idx 0) - (k : K) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := (hidx_spec k).2
      have h2 := hle (idx k + 1) (idx (k + 1)) (hidx_step k)
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (v (idx 0))
  have h0 := (hidx_spec k).1
  have hd := hdrop k
  linarith

/-- A transition system with a cutset LRF terminates over any Archimedean linearly ordered ring
(`main.tex:697-699`). -/
theorem ts_terminating_of_cutsetLRF [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {T : TransitionSystem Loc K n} {Cut : PolyEdge Loc K n → Prop}
    {ρ : Loc → AffineFun K n} (h : TSIsCutsetLRF T Cut ρ) :
    Relation.Terminating T.step := by
  obtain ⟨hacyc, hnoninc, hcut⟩ := tsIsCutsetLRF_iff T Cut ρ |>.mp h
  rw [Relation.Terminating.iff_isEmpty_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  let v : ℕ → K := fun t ↦ (ρ (f t).1).eval (f t).2
  have hmono : ∀ t, v (t + 1) ≤ v t := by
    intro t
    obtain ⟨e, he, hsrc, hdst, hstep⟩ := (T.step_iff _ _).mp (hf t)
    have hle := hnoninc e he _ _ hstep
    simpa [v, hsrc, hdst] using hle
  have hinf : ∀ N, ∃ t ≥ N, 0 ≤ v t ∧ 1 ≤ v t - v (t + 1) := by
    intro N
    by_contra hno
    push Not at hno
    have hnoncut : ∀ k : ℕ,
        ∃ e ∈ T.edges, ¬ Cut e ∧ e.src = (f (N + k)).1 ∧ e.dst = (f (N + (k + 1))).1 := by
      intro k
      obtain ⟨e, he, hsrc, hdst, hstep⟩ := (T.step_iff _ _).mp (hf (N + k))
      refine ⟨e, he, fun hce ↦ ?_, hsrc, by simpa [Nat.add_assoc] using hdst⟩
      have ⟨hnn, hdec⟩ := hcut e he hce _ _ hstep
      have hbad := hno (N + k) (Nat.le_add_right N k)
      have hnn' : 0 ≤ v (N + k) := by simpa [v, hsrc] using hnn
      have hdec' : 1 ≤ v (N + k) - v (N + k + 1) := by simpa [v, hsrc, hdst] using hdec
      exact not_le_of_gt (hbad hnn') hdec'
    have hne : Nonempty { g : ℕ → Loc |
        ∀ k, ∃ e ∈ T.edges, ¬ Cut e ∧ e.src = g k ∧ e.dst = g (k + 1) } :=
      ⟨⟨fun k ↦ (f (N + k)).1, hnoncut⟩⟩
    exact ((Relation.Terminating.iff_isEmpty_chain.mp hacyc).false hne.some)
  exact no_infinite_descent_archimedean v hmono hinf

/-- A transition system with a per-location LRF terminates over any Archimedean linearly ordered
ring (`main.tex:358-367`). -/
theorem ts_terminating_of_isLRF [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {T : TransitionSystem Loc K n} {ρ : Loc → AffineFun K n}
    (h : TSIsLRF T ρ) : Relation.Terminating T.step := by
  refine ts_terminating_of_cutsetLRF (Cut := fun _ ↦ True) (ρ := ρ) ?_
  rw [tsIsCutsetLRF_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Relation.Terminating.iff_isEmpty_chain]
    refine ⟨fun ⟨g, hg⟩ ↦ ?_⟩
    obtain ⟨_, _, hfalse, _, _⟩ := hg 0
    exact hfalse trivial
  · intro e he x x' hstep
    have ⟨_, hdec⟩ := (tsIsLRF_iff T ρ).mp h e he x x' hstep
    linarith
  · intro e he _ x x' hstep
    exact (tsIsLRF_iff T ρ).mp h e he x x' hstep

/-- A transition system with a per-location LLRF terminates over any Archimedean linearly ordered
ring (`main.tex:368-374`). -/
theorem ts_terminating_of_isLLRF [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {T : TransitionSystem Loc K n} {ρ : Loc → Fin d → AffineFun K n}
    (h : TSIsLLRF T ρ) : Relation.Terminating T.step := by
  rw [Relation.Terminating.iff_isEmpty_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have hchain_false : ∀ (k : ℕ) (φ : Loc → Fin k → AffineFun K n)
      (seq : ℕ → Loc × (Fin n → K)),
      (∀ t, ∃ i : Fin k,
        0 ≤ (φ (seq t).1 i).eval (seq t).2 ∧
        1 ≤ (φ (seq t).1 i).eval (seq t).2 - (φ (seq (t + 1)).1 i).eval (seq (t + 1)).2 ∧
        ∀ r : Fin k, r < i →
          (φ (seq (t + 1)).1 r).eval (seq (t + 1)).2 ≤ (φ (seq t).1 r).eval (seq t).2) →
      False := by
    intro k
    induction k with
    | zero =>
      intro φ seq hseq
      obtain ⟨i, _⟩ := hseq 0
      exact Fin.elim0 i
    | succ k ihk =>
      intro φ seq hseq
      let w : ℕ → K := fun t ↦ (φ (seq t).1 0).eval (seq t).2
      have hw_mono : ∀ t, w (t + 1) ≤ w t := by
        intro t
        obtain ⟨i, _, hdec, hprev⟩ := hseq t
        by_cases hi : i = 0
        · subst hi; linarith
        · exact hprev 0 (Fin.pos_of_ne_zero hi)
      have hw_not_inf : ¬ ∀ M, ∃ t ≥ M, 0 ≤ w t ∧ 1 ≤ w t - w (t + 1) := fun hinf ↦
        no_infinite_descent_archimedean w hw_mono hinf
      push Not at hw_not_inf
      obtain ⟨M, hM⟩ := hw_not_inf
      refine ihk (fun l j ↦ φ l j.succ) (fun t ↦ seq (M + t)) fun t ↦ ?_
      obtain ⟨i, hnn, hdec, hprev⟩ := hseq (M + t)
      have hi_ne : i ≠ 0 := by
        intro h0
        subst h0
        have hbad := hM (M + t) (Nat.le_add_right M t) hnn
        exact not_le_of_gt hbad hdec
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi_ne
      refine ⟨j, hnn, ?_, fun r hr ↦ ?_⟩
      · simpa [Nat.add_assoc] using hdec
      · simpa [Nat.add_assoc] using hprev r.succ (Fin.succ_lt_succ_iff.mpr hr)
  refine hchain_false d ρ f fun t ↦ ?_
  obtain ⟨e, he, hsrc, hdst, hstep⟩ := (T.step_iff _ _).mp (hf t)
  obtain ⟨i, hnn, hdec, hprev⟩ := (tsIsLLRF_iff T ρ).mp h e he _ _ hstep
  refine ⟨i, by simpa [hsrc] using hnn, by simpa [hsrc, hdst] using hdec, fun r hr ↦ ?_⟩
  simpa [hsrc, hdst] using hprev r hr

/-- SCC decomposition for transition systems on finitely many locations (`main.tex:697-699`):
if every strongly connected component terminates, then the entire transition system terminates. -/
theorem ts_terminating_of_scc_terminating [Finite Loc] [Semiring K] [LE K]
    {T : TransitionSystem Loc K n}
    (hscc : ∀ l₀ : Loc, Relation.Terminating (T.sccStep l₀)) :
    Relation.Terminating T.step := by
  classical
  let _ : Fintype Loc := Fintype.ofFinite Loc
  rw [Relation.Terminating.iff_isEmpty_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have hcfg : ∀ t, T.cfgEdge (f t).1 (f (t + 1)).1 := by
    intro t
    obtain ⟨e, he, hsrc, hdst, _⟩ := (T.step_iff _ _).mp (hf t)
    exact ⟨e, he, hsrc, hdst⟩
  have hreach : ∀ a b, a ≤ b → Relation.ReflTransGen T.cfgEdge (f a).1 (f b).1 := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @step m _ ih => exact ih.tail (hcfg m)
  let finLocs : Finset Loc := Finset.univ.filter fun l ↦ ∃ N, ∀ t ≥ N, (f t).1 ≠ l
  let cutoff : Loc → ℕ := fun l ↦
    if h : ∃ N, ∀ t ≥ N, (f t).1 ≠ l then Nat.find h else 0
  let N₀ : ℕ := finLocs.sup cutoff
  have hinf_after : ∀ t ≥ N₀, ∀ M, ∃ t' ≥ M, (f t').1 = (f t).1 := by
    intro t ht
    by_contra hfin
    push Not at hfin
    obtain ⟨M, hM⟩ := hfin
    have hmem : (f t).1 ∈ finLocs := by
      simp only [finLocs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨M, hM⟩
    have hcut_le : cutoff (f t).1 ≤ N₀ := Finset.le_sup (f := cutoff) hmem
    have hex : ∃ N, ∀ u ≥ N, (f u).1 ≠ (f t).1 := ⟨M, hM⟩
    have hspec := Nat.find_spec hex
    have hcut_eq : cutoff (f t).1 = Nat.find hex := dite_eq_left_of_eq_true (eq_true hex)
    have hge : Nat.find hex ≤ t := by omega
    exact hspec t hge rfl
  let l₀ : Loc := (f N₀).1
  have hsame : ∀ k : ℕ, T.sameSCC l₀ (f (N₀ + k)).1 := by
    intro k
    refine ⟨hreach N₀ (N₀ + k) (Nat.le_add_right N₀ k), ?_⟩
    obtain ⟨t', ht'_ge, ht'_eq⟩ := hinf_after N₀ le_rfl (N₀ + k)
    change Relation.ReflTransGen T.cfgEdge (f (N₀ + k)).1 (f N₀).1
    rw [← ht'_eq]
    exact hreach (N₀ + k) t' ht'_ge
  have hchain : ∀ k : ℕ, T.sccStep l₀ (f (N₀ + k)) (f (N₀ + (k + 1))) := by
    intro k
    refine ⟨hsame k, hsame (k + 1), ?_⟩
    simpa [Nat.add_assoc] using hf (N₀ + k)
  exact ((Relation.Terminating.iff_isEmpty_chain.mp (hscc l₀)).false
    ⟨fun k ↦ f (N₀ + k), hchain⟩)

/-- SCC decomposition with per-SCC cutset LRFs (`main.tex:697-699`): if every SCC `l₀` admits a
cutset LRF on the edges staying inside that SCC, then the transition system terminates. -/
theorem ts_terminating_of_scc_cutsetLRF [Finite Loc] [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {T : TransitionSystem Loc K n}
    (hscc : ∀ l₀ : Loc, ∃ (Cut : PolyEdge Loc K n → Prop) (ρ : Loc → AffineFun K n),
      Relation.Terminating (fun l l' ↦
        T.sameSCC l₀ l ∧ T.sameSCC l₀ l' ∧ ∃ e ∈ T.edges, ¬ Cut e ∧ e.src = l ∧ e.dst = l') ∧
      (∀ e ∈ T.edges, T.sameSCC l₀ e.src → T.sameSCC l₀ e.dst →
        ∀ x x', e.loop.step x x' → (ρ e.dst).eval x' ≤ (ρ e.src).eval x) ∧
      (∀ e ∈ T.edges, T.sameSCC l₀ e.src → T.sameSCC l₀ e.dst → Cut e →
        ∀ x x', e.loop.step x x' →
          0 ≤ (ρ e.src).eval x ∧ 1 ≤ (ρ e.src).eval x - (ρ e.dst).eval x')) :
    Relation.Terminating T.step := by
  refine ts_terminating_of_scc_terminating fun l₀ ↦ ?_
  obtain ⟨Cut, ρ, hacyc, hnoninc, hcut⟩ := hscc l₀
  rw [Relation.Terminating.iff_isEmpty_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  let v : ℕ → K := fun t ↦ (ρ (f t).1).eval (f t).2
  have hmono : ∀ t, v (t + 1) ≤ v t := by
    intro t
    obtain ⟨hs1, hs2, hstep⟩ := (T.sccStep_iff l₀ _ _).mp (hf t)
    obtain ⟨e, he, hsrc, hdst, hestep⟩ := (T.step_iff _ _).mp hstep
    have hle := hnoninc e he (hsrc ▸ hs1) (hdst ▸ hs2) _ _ hestep
    simpa [v, hsrc, hdst] using hle
  have hinf : ∀ N, ∃ t ≥ N, 0 ≤ v t ∧ 1 ≤ v t - v (t + 1) := by
    intro N
    by_contra hno
    push Not at hno
    have hnoncut : ∀ k : ℕ,
        T.sameSCC l₀ (f (N + k)).1 ∧ T.sameSCC l₀ (f (N + (k + 1))).1 ∧
        ∃ e ∈ T.edges, ¬ Cut e ∧ e.src = (f (N + k)).1 ∧ e.dst = (f (N + (k + 1))).1 := by
      intro k
      obtain ⟨hs1, hs2, hstep⟩ := (T.sccStep_iff l₀ _ _).mp (hf (N + k))
      obtain ⟨e, he, hsrc, hdst, hestep⟩ := (T.step_iff _ _).mp hstep
      refine ⟨hs1, by simpa [Nat.add_assoc] using hs2, e, he, fun hce ↦ ?_,
        hsrc, by simpa [Nat.add_assoc] using hdst⟩
      have ⟨hnn, hdec⟩ := hcut e he (hsrc ▸ hs1) (hdst ▸ hs2) hce _ _ hestep
      have hnn' : 0 ≤ v (N + k) := by simpa [v, hsrc] using hnn
      have hdec' : 1 ≤ v (N + k) - v (N + k + 1) := by simpa [v, hsrc, hdst] using hdec
      exact not_le_of_gt (hno (N + k) (Nat.le_add_right N k) hnn') hdec'
    exact ((Relation.Terminating.iff_isEmpty_chain.mp hacyc).false
      ⟨fun k ↦ (f (N + k)).1, hnoncut⟩)
  exact no_infinite_descent_archimedean v hmono hinf

end TSRanking

/-! ### Linear Constrained Horn Clauses (CHCs) (`main.tex:639-699`) -/

section LinearCHCs

/-- A linear Constrained Horn Clause `head(x) ← { constraint(x, x') }, body(x')`
(`main.tex:661-697`). -/
structure LinearCHCClause (Pred K : Type*) (n : ℕ) where
  /-- Head predicate symbol `q_{head}`. -/
  head : Pred
  /-- Body predicate symbol `q_{body}`. -/
  body : Pred
  /-- Number of linear inequality constraints in the clause body. -/
  numConstraints : ℕ
  /-- Linear constraint system relating head arguments `x` and body arguments `x'`. -/
  constraint : SLCLoop K numConstraints n

/-- A linear Constrained Horn Clause (CHC) program over predicate symbols `Pred`, scalar domain
`K`, and `n` variables (`main.tex:661-697`). -/
@[ext]
structure LinearCHC (Pred K : Type*) (n : ℕ) where
  /-- Finite list of linear Horn clauses. -/
  clauses : List (LinearCHCClause Pred K n)

variable {Loc K : Type*} {n : ℕ}

/-- One-step resolution transition of a linear CHC program. -/
def LinearCHC.step [Semiring K] [LE K] (P : LinearCHC Loc K n)
    (s s' : Loc × (Fin n → K)) : Prop :=
  ∃ c ∈ P.clauses, c.head = s.1 ∧ c.body = s'.1 ∧ c.constraint.step s.2 s'.2

/-- Characterization of `LinearCHC.step`. -/
theorem LinearCHC.step_iff [Semiring K] [LE K] (P : LinearCHC Loc K n)
    (s s' : Loc × (Fin n → K)) :
    P.step s s' ↔
      ∃ c ∈ P.clauses, c.head = s.1 ∧ c.body = s'.1 ∧ c.constraint.step s.2 s'.2 := by
  rfl

/-- Canonical `Cslib.LTS` semantics of a linear CHC program. -/
def LinearCHC.toLTS [Semiring K] [LE K] (P : LinearCHC Loc K n) :
    Cslib.LTS (Loc × (Fin n → K)) Unit :=
  ⟨fun s _ s' ↦ P.step s s'⟩

/-- Translate a polyhedral transition system into a semantically equivalent linear CHC program
(`main.tex:661-662`). -/
def tsToCHC (T : TransitionSystem Loc K n) : LinearCHC Loc K n :=
  ⟨T.edges.map fun e ↦ ⟨e.src, e.dst, e.numConstraints, e.loop⟩⟩

/-- Translate a linear CHC program back into a polyhedral transition system
(`main.tex:696-697`). -/
def chcToTS (P : LinearCHC Loc K n) : TransitionSystem Loc K n :=
  ⟨P.clauses.map fun c ↦ ⟨c.head, c.body, c.numConstraints, c.constraint⟩⟩

/-- `tsToCHC` preserves the number of transitions/clauses. -/
@[simp]
theorem tsToCHC_clauses_length (T : TransitionSystem Loc K n) :
    (tsToCHC T).clauses.length = T.edges.length := by
  simp [tsToCHC]

/-- Roundtrip `tsToCHC` followed by `chcToTS` is the identity. -/
@[simp]
theorem chcToTS_tsToCHC (T : TransitionSystem Loc K n) :
    chcToTS (tsToCHC T) = T := by
  cases T with
  | mk edges =>
    simp only [chcToTS, tsToCHC, List.map_map]
    congr 1
    simp [Function.comp_def]

/-- Roundtrip `chcToTS` followed by `tsToCHC` is the identity. -/
@[simp]
theorem tsToCHC_chcToTS (P : LinearCHC Loc K n) :
    tsToCHC (chcToTS P) = P := by
  cases P with
  | mk clauses =>
    simp only [chcToTS, tsToCHC, List.map_map]
    congr 1
    simp [Function.comp_def]

/-- `tsToCHC` preserves the one-step transition relation identically. -/
theorem tsToCHC_step_iff [Semiring K] [LE K] (T : TransitionSystem Loc K n)
    (s s' : Loc × (Fin n → K)) :
    (tsToCHC T).step s s' ↔ T.step s s' := by
  simp only [LinearCHC.step_iff, TransitionSystem.step_iff, tsToCHC, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, h1, h2, h3⟩
    exact ⟨e, he, h1, h2, h3⟩
  · rintro ⟨e, he, h1, h2, h3⟩
    exact ⟨⟨e.src, e.dst, e.numConstraints, e.loop⟩, ⟨e, he, rfl⟩, h1, h2, h3⟩

/-- `T.toLTS` and `(tsToCHC T).toLTS` are strongly bisimilar via equality (`main.tex:661-662`). -/
theorem tsToCHC_isBisimulation [Semiring K] [LE K] (T : TransitionSystem Loc K n) :
    Cslib.LTS.IsBisimulation T.toLTS (tsToCHC T).toLTS Eq := by
  intro s₁ s₂ hEq _
  subst hEq
  constructor
  · intro s' hs'
    exact ⟨s', (tsToCHC_step_iff T s₁ s').mpr hs', rfl⟩
  · intro s' hs'
    exact ⟨s', (tsToCHC_step_iff T s₁ s').mp hs', rfl⟩

/-- Termination of a transition system is equivalent to termination of its CHC encoding
(`main.tex:661-699`). -/
theorem ts_terminating_iff_chc [Semiring K] [LE K] (T : TransitionSystem Loc K n) :
    Relation.Terminating T.step ↔ Relation.Terminating (tsToCHC T).step := by
  have heq : (tsToCHC T).step = T.step := by
    funext s s'
    exact propext (tsToCHC_step_iff T s s')
  rw [heq]

end LinearCHCs

/-! ### Control-Flow Refinement (CFR) Soundness & Bisimulation (`main.tex:623-656`) -/

section ControlFlowRefinement

variable {Loc Loc' K : Type*} {n : ℕ}

/-- A Control-Flow Refinement (CFR) certificate showing that `(T', init')` is a semantically
equivalent refinement of `(T, init)` via location projection `proj` and location invariants `inv`
(`main.tex:623-656`). -/
structure IsCFRefinement [Semiring K] [LE K]
    (T : TransitionSystem Loc K n) (init : Loc)
    (T' : TransitionSystem Loc' K n) (init' : Loc') where
  /-- Location projection mapping refined locations back to original locations. -/
  proj : Loc' → Loc
  /-- Location invariant holding at every reachable refined state. -/
  inv : Loc' → (Fin n → K) → Prop
  /-- The initial refined location projects to the initial original location. -/
  proj_init : proj init' = init
  /-- Every initial data state satisfies the initial invariant. -/
  inv_init : ∀ x, inv init' x
  /-- Forward soundness: every refined transition projects to an original transition and preserves
  the location invariant. -/
  sound : ∀ l' x l'' x', inv l' x → T'.step (l', x) (l'', x') →
    T.step (proj l', x) (proj l'', x') ∧ inv l'' x'
  /-- Backward completeness: every original transition from a projected invariant state is
  simulated by a refined transition preserving the invariant. -/
  complete : ∀ l' x l₂ x', inv l' x → T.step (proj l', x) (l₂, x') →
    ∃ l'', proj l'' = l₂ ∧ inv l'' x' ∧ T'.step (l', x) (l'', x')

/-- Bisimulation relation induced by a CFR certificate between `T'` and `T`. -/
def IsCFRefinement.rel [Semiring K] [LE K] {T : TransitionSystem Loc K n} {init : Loc}
    {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init')
    (s' : Loc' × (Fin n → K)) (s : Loc × (Fin n → K)) : Prop :=
  r.inv s'.1 s'.2 ∧ r.proj s'.1 = s.1 ∧ s'.2 = s.2

/-- A CFR certificate induces a genuine `Cslib.LTS.IsBisimulation` between `T'.toLTS` and `T.toLTS`
(`main.tex:630-633`). -/
theorem IsCFRefinement.isBisimulation [Semiring K] [LE K] {T : TransitionSystem Loc K n}
    {init : Loc} {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') :
    Cslib.LTS.IsBisimulation T'.toLTS T.toLTS r.rel := by
  intro ⟨l', x'⟩ ⟨l, x⟩ ⟨hinv, hproj, hx⟩ _
  subst hproj
  subst hx
  constructor
  · intro ⟨l'', y'⟩ hstep'
    obtain ⟨hstep, hinv''⟩ := r.sound l' x' l'' y' hinv hstep'
    exact ⟨(r.proj l'', y'), hstep, hinv'', rfl, rfl⟩
  · intro ⟨l₂, y⟩ hstep
    obtain ⟨l'', hproj'', hinv'', hstep'⟩ := r.complete l' x' l₂ y hinv hstep
    exact ⟨(l'', y), hstep', hinv'', hproj'', rfl⟩

/-- Initial states `(init', x)` and `(init, x)` are `Cslib.LTS.Bisimilarity`-equivalent. -/
theorem IsCFRefinement.bisimilar_init [Semiring K] [LE K] {T : TransitionSystem Loc K n}
    {init : Loc} {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') (x : Fin n → K) :
    Cslib.LTS.Bisimilarity T'.toLTS T.toLTS (init', x) (init, x) :=
  ⟨r.rel, ⟨r.inv_init x, r.proj_init, rfl⟩, r.isBisimulation⟩

/-- Strong normalization is preserved and reflected across any `r.rel`-related pair of states. -/
theorem IsCFRefinement.sn_iff_of_rel [Semiring K] [LE K] {T : TransitionSystem Loc K n}
    {init : Loc} {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') {s' : Loc' × (Fin n → K)} {s : Loc × (Fin n → K)}
    (hrel : r.rel s' s) :
    Relation.SN T'.step s' ↔ Relation.SN T.step s := by
  have hbisim := r.isBisimulation
  constructor
  · intro hsn
    induction hsn generalizing s with
    | intro s' _ ih =>
      refine Relation.SN.intro fun s₂ hstep ↦ ?_
      obtain ⟨s₂', hstep', hrel₂⟩ := (hbisim hrel ()).2 s₂ hstep
      exact ih s₂' hstep' hrel₂
  · intro hsn
    induction hsn generalizing s' with
    | intro s _ ih =>
      refine Relation.SN.intro fun s₂' hstep' ↦ ?_
      obtain ⟨s₂, hstep, hrel₂⟩ := (hbisim hrel ()).1 s₂' hstep'
      exact ih s₂ hstep hrel₂

/-- Control-flow refinement preserves and reflects termination from every initial state
(`main.tex:630-633`). -/
theorem IsCFRefinement.sn_iff [Semiring K] [LE K] {T : TransitionSystem Loc K n}
    {init : Loc} {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') (x : Fin n → K) :
    Relation.SN T'.step (init', x) ↔ Relation.SN T.step (init, x) :=
  r.sn_iff_of_rel ⟨r.inv_init x, r.proj_init, rfl⟩

/-- If the refined transition system terminates, then every execution of the original transition
system from `init` terminates (`main.tex:630-633, 696-699`). -/
theorem IsCFRefinement.sn_of_terminating [Semiring K] [LE K] {T : TransitionSystem Loc K n}
    {init : Loc} {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') (h : Relation.Terminating T'.step) (x : Fin n → K) :
    Relation.SN T.step (init, x) :=
  (r.sn_iff x).mp (h.apply (init', x))

/-- Forward simulation of multi-step executions from `T'` to `T`. -/
theorem IsCFRefinement.reflTransGen_forward [Semiring K] [LE K] {T : TransitionSystem Loc K n}
    {init : Loc} {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') {s' t' : Loc' × (Fin n → K)}
    (hreach : Relation.ReflTransGen T'.step s' t')
    {s : Loc × (Fin n → K)} (hrel : r.rel s' s) :
    ∃ t, Relation.ReflTransGen T.step s t ∧ r.rel t' t := by
  induction hreach with
  | refl => exact ⟨s, Relation.ReflTransGen.refl, hrel⟩
  | tail _ hstep' ih =>
    obtain ⟨u, hsu, hrelu⟩ := ih
    obtain ⟨t, hstep, hrelt⟩ := (r.isBisimulation hrelu ()).1 _ hstep'
    exact ⟨t, hsu.tail hstep, hrelt⟩

/-- Backward simulation of multi-step executions from `T` to `T'`. -/
theorem IsCFRefinement.reflTransGen_backward [Semiring K] [LE K] {T : TransitionSystem Loc K n}
    {init : Loc} {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') {s t : Loc × (Fin n → K)}
    (hreach : Relation.ReflTransGen T.step s t)
    {s' : Loc' × (Fin n → K)} (hrel : r.rel s' s) :
    ∃ t', Relation.ReflTransGen T'.step s' t' ∧ r.rel t' t := by
  induction hreach with
  | refl => exact ⟨s', Relation.ReflTransGen.refl, hrel⟩
  | tail _ hstep ih =>
    obtain ⟨u', hsu', hrelu⟩ := ih
    obtain ⟨t', hstep', hrelt⟩ := (r.isBisimulation hrelu ()).2 _ hstep
    exact ⟨t', hsu'.tail hstep', hrelt⟩

/-- Control-flow refinement preserves and reflects reachable normal (terminal) states from every
initial state (`main.tex:630-633`). -/
theorem IsCFRefinement.reachable_normal_iff [Semiring K] [LE K] {T : TransitionSystem Loc K n}
    {init : Loc} {T' : TransitionSystem Loc' K n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') (x : Fin n → K) (l : Loc) (y : Fin n → K) :
    (Relation.ReflTransGen T.step (init, x) (l, y) ∧ Relation.Normal T.step (l, y)) ↔
      ∃ l', r.proj l' = l ∧
        Relation.ReflTransGen T'.step (init', x) (l', y) ∧ Relation.Normal T'.step (l', y) := by
  have hinit : r.rel (init', x) (init, x) := ⟨r.inv_init x, r.proj_init, rfl⟩
  constructor
  · rintro ⟨hreach, hnorm⟩
    obtain ⟨⟨l', y'⟩, hreach', hinv', hproj', hy'⟩ := r.reflTransGen_backward hreach hinit
    simp only at hproj' hy'
    subst hy'
    refine ⟨l', hproj', hreach', ?_⟩
    rw [Relation.normal_iff] at hnorm ⊢
    intro t' ht'
    have hrel' : r.rel (l', y') (l, y') := ⟨hinv', hproj', rfl⟩
    obtain ⟨t, ht, _⟩ := (r.isBisimulation hrel' ()).1 t' ht'
    exact hnorm t ht
  · rintro ⟨l', hproj', hreach', hnorm'⟩
    obtain ⟨⟨l₂, y₂⟩, hreach, hinv', hproj₂, hy₂⟩ := r.reflTransGen_forward hreach' hinit
    simp only at hproj₂ hy₂
    have hl₂ : l₂ = l := hproj₂.symm.trans hproj'
    subst hl₂
    subst hy₂
    refine ⟨hreach, ?_⟩
    rw [Relation.normal_iff] at hnorm' ⊢
    intro t ht
    have hrel' : r.rel (l', y) (l₂, y) := ⟨hinv', hproj', rfl⟩
    obtain ⟨t', ht', _⟩ := (r.isBisimulation hrel' ()).2 t ht
    exact hnorm' t' ht'

/-- Integer-domain bisimulation relation induced by a rational CFR certificate. -/
def IsCFRefinement.intRel {T : TransitionSystem Loc ℚ n} {init : Loc}
    {T' : TransitionSystem Loc' ℚ n} {init' : Loc'}
    (r : IsCFRefinement T init T' init')
    (s' : Loc' × (Fin n → ℤ)) (s : Loc × (Fin n → ℤ)) : Prop :=
  r.inv s'.1 (fun i ↦ (s'.2 i : ℚ)) ∧ r.proj s'.1 = s.1 ∧ s'.2 = s.2

/-- A rational CFR certificate automatically induces an integer-domain
`Cslib.LTS.IsBisimulation`. -/
theorem IsCFRefinement.int_isBisimulation {T : TransitionSystem Loc ℚ n} {init : Loc}
    {T' : TransitionSystem Loc' ℚ n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') :
    Cslib.LTS.IsBisimulation T'.toIntLTS T.toIntLTS r.intRel := by
  intro ⟨l', x'⟩ ⟨l, x⟩ ⟨hinv, hproj, hx⟩ _
  subst hproj
  subst hx
  constructor
  · intro ⟨l'', y'⟩ hstep'
    have hq : T'.step (l', fun i ↦ (x' i : ℚ)) (l'', fun i ↦ (y' i : ℚ)) :=
      (T'.intStep_iff_step_lift (l', x') (l'', y')).mp hstep'
    obtain ⟨hstep, hinv''⟩ := r.sound l' _ l'' _ hinv hq
    exact ⟨(r.proj l'', y'), (T.intStep_iff_step_lift _ _).mpr hstep, hinv'', rfl, rfl⟩
  · intro ⟨l₂, y⟩ hstep
    have hq : T.step (r.proj l', fun i ↦ (x' i : ℚ)) (l₂, fun i ↦ (y i : ℚ)) :=
      (T.intStep_iff_step_lift _ _).mp hstep
    obtain ⟨l'', hproj'', hinv'', hstep'⟩ := r.complete l' _ l₂ _ hinv hq
    exact ⟨(l'', y), (T'.intStep_iff_step_lift _ _).mpr hstep', hinv'', hproj'', rfl⟩

/-- A rational CFR certificate preserves and reflects integer strong normalization from every
initial state (`main.tex:630-633`). -/
theorem IsCFRefinement.int_sn_iff {T : TransitionSystem Loc ℚ n} {init : Loc}
    {T' : TransitionSystem Loc' ℚ n} {init' : Loc'}
    (r : IsCFRefinement T init T' init') (x : Fin n → ℤ) :
    Relation.SN T'.intStep (init', x) ↔ Relation.SN T.intStep (init, x) := by
  have hbisim := r.int_isBisimulation
  have hgo : ∀ {s' s}, r.intRel s' s → (Relation.SN T'.intStep s' ↔ Relation.SN T.intStep s) := by
    intro s' s hrel
    constructor
    · intro hsn
      induction hsn generalizing s with
      | intro s' _ ih =>
        refine Relation.SN.intro fun s₂ hstep ↦ ?_
        obtain ⟨s₂', hstep', hrel₂⟩ := (hbisim hrel ()).2 s₂ hstep
        exact ih s₂' hstep' hrel₂
    · intro hsn
      induction hsn generalizing s' with
      | intro s _ ih =>
        refine Relation.SN.intro fun s₂' hstep' ↦ ?_
        obtain ⟨s₂, hstep, hrel₂⟩ := (hbisim hrel ()).1 s₂' hstep'
        exact ih s₂ hstep hrel₂
  exact hgo ⟨r.inv_init _, r.proj_init, rfl⟩

end ControlFlowRefinement

end

end Papers.arxiv_2109_04630
