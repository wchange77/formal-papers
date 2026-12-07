module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen, "Designing
   Capacitated Subnetworks for Shortest Path Routing", arXiv:2605.06319,
   https://arxiv.org/abs/2605.06319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06319.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Lex

/-!
# Section 1 Results: Braess's Paradox and the `F-SPND` vs. `SPND` Gap (`arXiv:2605.06319`)

Formalization of the two structural phenomena discussed in Section 1 of Chimani and Ilsen,
*Designing Capacitated Subnetworks for Shortest Path Routing* (`arXiv:2605.06319`):

1. **Non-monotonicity of SPR-routability (Braess's paradox, `main.tex:268-272`)**: a traffic matrix
   that is *not* SPR-routable in the full network can become SPR-routable after deactivating a
   single link.
2. **Linear `Θ(|V|)` gap between `F-SPND` and `SPND` (`main.tex:276-277`)**: on the complete
   irreflexive digraph on `n ≥ 2` vertices with unit arc lengths and uniform capacities, every
   `F-SPND` solution requires all `n (n - 1)` connections while `SPND` admits a spanning-cycle
   solution using only `n` connections (which is optimal), yielding a gap factor of `n - 1`.

## Main definitions

* `Papers.arxiv_2605_06319.lexPathOrder`: canonical length-first lexicographic `PathOrder` on
  any network whose vertex type carries a `LinearOrder`.
* `Papers.arxiv_2605_06319.BraessVertex`, `Papers.arxiv_2605_06319.braessNetwork`:
  three-vertex network exhibiting Braess's paradox for SPR-routability.
* `Papers.arxiv_2605_06319.completeUnitNetwork`, `Papers.arxiv_2605_06319.cycleSubnetwork`:
  complete irreflexive unit-length digraph on `Fin n` and its Hamiltonian-cycle subnetwork.

## Main results

* `Papers.arxiv_2605_06319.exists_braess_paradox`: deactivating a single link converts a
  non-SPR-routable network into an SPR-routable subnetwork.
* `Papers.arxiv_2605_06319.fspnd_spnd_linear_gap`: for every `n ≥ 2`, the optimal `F-SPND`
  objective is `n * (n - 1)` while the optimal `SPND` objective is `n`.
-/

public section

namespace Papers.arxiv_2605_06319

open TauCeti

/-! ### Canonical Length-First Lexicographic `PathOrder` -/

private theorem listLex_irrefl {α : Type*} [LinearOrder α] :
    ∀ l : List α, ¬ List.Lex (· < ·) l l
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | rel hlt => exact lt_irrefl _ hlt
    | cons h' => exact listLex_irrefl l h'

private theorem listLex_trans {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ l₃ : List α},
      List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ → List.Lex (· < ·) l₁ l₃
  | [], _ :: _, _ :: _, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .rel h1, .rel h2 => .rel (lt_trans h1 h2)
  | _ :: _, _ :: _, _ :: _, .rel h1, .cons _ => .rel h1
  | _ :: _, _ :: _, _ :: _, .cons _, .rel h2 => .rel h2
  | _ :: _, _ :: _, _ :: _, .cons h1, .cons h2 => .cons (listLex_trans h1 h2)

private theorem listLex_trichotomous {α : Type*} [LinearOrder α] :
    ∀ (l₁ l₂ : List α), List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl .nil
  | _ :: _, [] => Or.inr (Or.inr .nil)
  | a :: l₁, b :: l₂ => by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact Or.inl (.rel hlt)
    · rcases listLex_trichotomous l₁ l₂ with h1 | rfl | h2
      · exact Or.inl (.cons h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.cons h2))
    · exact Or.inr (Or.inr (.rel hgt))

/-- Canonical strict total order on simple paths for any network with linearly ordered vertices:
compare metric length `pathLen` first, breaking ties lexicographically on vertex lists. -/
def lexPathOrder {V : Type*} [LinearOrder V] (N : CapacitatedNetwork V) : PathOrder N where
  lt _ _ p q :=
    N.pathLen p < N.pathLen q ∨
      (N.pathLen p = N.pathLen q ∧ List.Lex (· < ·) p.walk.vertices q.walk.vertices)
  irrefl _ _ p h := by
    rcases h with hlt | ⟨_, hlex⟩
    · exact Nat.lt_irrefl _ hlt
    · exact listLex_irrefl p.walk.vertices hlex
  trans _ _ p q r hpq hqr := by
    rcases hpq with hpq | ⟨heq1, hlex1⟩
    · rcases hqr with hqr | ⟨heq2, _⟩
      · exact Or.inl (Nat.lt_trans hpq hqr)
      · exact Or.inl (heq2 ▸ hpq)
    · rcases hqr with hqr | ⟨heq2, hlex2⟩
      · exact Or.inl (heq1.symm ▸ hqr)
      · exact Or.inr ⟨heq1.trans heq2, listLex_trans hlex1 hlex2⟩
  trichotomous _ _ p q := by
    rcases lt_trichotomy (N.pathLen p) (N.pathLen q) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases listLex_trichotomous p.walk.vertices q.walk.vertices with hlex | hveq | hlex'
      · exact Or.inl (Or.inr ⟨heq, hlex⟩)
      · exact Or.inr (Or.inl (SimplePath.ext_vertices hveq))
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hlex'⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))
  of_pathLen_lt _ _ _ _ h := Or.inl h

/-! ### Braess's Paradox: Non-Monotonicity of SPR-Routability (`main.tex:268-272`) -/

/-- Three-vertex digraph carrier witnessing Braess's paradox for SPR-routability. -/
inductive BraessVertex : Type
  | src
  | mid
  | dst
  deriving DecidableEq

/-- `Fintype` instance for `BraessVertex`. -/
instance instFintypeBraessVertex : Fintype BraessVertex where
  elems := {.src, .mid, .dst}
  complete x := by cases x <;> simp

/-- Adjacency of the Braess digraph: direct arc `src → dst` and two-arc detour
`src → mid → dst`. -/
@[expose]
def braessGraph : Digraph BraessVertex where
  Adj x y := (x = .src ∧ y = .dst) ∨ (x = .src ∧ y = .mid) ∨ (x = .mid ∧ y = .dst)

/-- `DecidableRel` instance for `braessGraph.Adj`. -/
instance instDecidableRelBraessGraph : DecidableRel braessGraph.Adj := fun x y ↦ by
  change Decidable ((x = .src ∧ y = .dst) ∨ (x = .src ∧ y = .mid) ∨ (x = .mid ∧ y = .dst))
  infer_instance

/-- Capacitated network exhibiting Braess's paradox: `src → dst` has capacity `1` and length `1`,
while `src → mid` and `mid → dst` each have capacity `2` and length `1`, with `λ ≡ 1`. -/
@[expose]
def braessNetwork : CapacitatedNetwork BraessVertex where
  graph := braessGraph
  ccap x y _ := if x = .src ∧ y = .dst then 1 else 2
  ccap_pos x y _ := by split_ifs <;> omega
  len _ _ _ := 1
  len_pos _ _ _ := by omega
  mult _ _ _ := 1
  mult_pos _ _ _ := by omega

/-- Traffic matrix with demand `2` from `src` to `dst` and `0` elsewhere. -/
def braessTraffic : TrafficMatrix BraessVertex :=
  fun x y ↦ if x = .src ∧ y = .dst then 2 else 0

/-- Subnetwork obtained from `braessNetwork` by deactivating only the single link `src → dst`. -/
def braessDeactivated : Assignment braessNetwork.graph.AdjHom ℕ :=
  fun x y _ ↦ if x = .src ∧ y = .dst then 0 else 1

/-- The direct `src`–`dst` path `[src, dst]` in `braessNetwork.graph`. -/
private def braessDirectPath : SimplePath braessNetwork.graph .src .dst :=
  SimplePath.single (G := braessNetwork.graph) ⟨Or.inl ⟨rfl, rfl⟩⟩ (by decide)

/-- The two-arc detour `src → mid → dst` in `braessNetwork.graph`. -/
private def braessDetourPath : SimplePath braessNetwork.graph .src .dst where
  walk :=
    let e1 : braessNetwork.graph.AdjHom .src .mid := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    let e2 : braessNetwork.graph.AdjHom .mid .dst := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    ((ArrowWalk.nil (Q := braessNetwork.graph.AdjHom) .src).cons e1).cons e2
  isPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_nil]
    decide

private theorem braess_st_paths (p : SimplePath braessNetwork.graph .src .dst) :
    p = braessDirectPath ∨ p = braessDetourPath := by
  have hchain : p.walk.vertices.IsChain braessNetwork.graph.Adj := Digraph.isChain_vertices p.walk
  have hhead : p.walk.vertices.head? = some .src :=
    @Quiver.Path.vertices_head? _ ⟨braessNetwork.graph.AdjHom⟩ _ _ p.walk
  have hlast : p.walk.vertices.getLast? = some .dst := p.walk.vertices_getLast?
  rcases hv : p.walk.vertices with _ | ⟨x, l⟩
  · simp [hv] at hhead
  · rw [hv] at hhead hlast hchain
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases l with _ | ⟨y, l'⟩
    · simp at hlast
    · rw [List.isChain_cons_cons] at hchain
      rcases hchain.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hsm, _⟩
      · rcases l' with _ | ⟨z, l''⟩
        · left
          apply SimplePath.ext_vertices
          rw [hv, braessDirectPath, SimplePath.vertices_single]
        · rw [List.isChain_cons_cons] at hchain
          rcases hchain.2.1 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ <;> cases hd
      · rcases l' with _ | ⟨z, l''⟩
        · simp at hlast
        · rw [List.isChain_cons_cons] at hchain
          rcases hchain.2.1 with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨_, rfl⟩
          · cases hm
          · cases hm
          · rcases l'' with _ | ⟨w, l'''⟩
            · right
              apply SimplePath.ext_vertices
              rw [hv]
              simp [braessDetourPath]
            · rw [List.isChain_cons_cons] at hchain
              rcases hchain.2.2.1 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ <;> cases hd
      · cases hsm

/-- In `braessNetwork`, `braessTraffic` is *not* SPR-routable in the full network under any
length-compatible `PathOrder`. -/
theorem braessNetwork_not_isSPRRoutable_full (ord : PathOrder braessNetwork) :
    ¬ braessNetwork.IsSPRRoutable ord braessNetwork.mult braessTraffic := by
  rw [CapacitatedNetwork.isSPRRoutable_iff]
  rintro ⟨route, hshort, hcap⟩
  have hpos : 0 < braessTraffic .src .dst := by simp [braessTraffic]
  have hdir_act : braessNetwork.IsActivePath braessNetwork.mult braessDirectPath :=
    (CapacitatedNetwork.isActivePath_iff _).mpr fun a _ ↦ braessNetwork.mult_pos a.2.2
  have hdir_ec : braessDirectPath.edgeCount = 1 := SimplePath.edgeCount_single _ _
  have hdet_ec : braessDetourPath.edgeCount = 2 := by
    rw [SimplePath.edgeCount_eq]
    rfl
  have hroute_eq : route .src .dst hpos = braessDirectPath := by
    rcases braess_st_paths (route .src .dst hpos) with heq | heq
    · exact heq
    · exfalso
      have hlen_lt : braessNetwork.pathLen braessDirectPath <
          braessNetwork.pathLen braessDetourPath := by
        rw [braessNetwork.pathLen_eq_edgeCount_of_unit (fun _ _ _ ↦ rfl),
          braessNetwork.pathLen_eq_edgeCount_of_unit (fun _ _ _ ↦ rfl), hdir_ec, hdet_ec]
        omega
      have hord : ord.lt braessDirectPath braessDetourPath := ord.of_pathLen_lt hlen_lt
      have hmin := ((CapacitatedNetwork.isShortestActivePath_iff _).mp (hshort .src .dst hpos)).2
        braessDirectPath hdir_act
      rcases hmin with h1 | h2
      · rw [heq] at h1
        have hlen1 := congrArg SimplePath.edgeCount h1
        omega
      · rw [heq] at h2
        exact ord.asymm hord h2
  have he : braessNetwork.graph.AdjHom .src .dst := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have hcap_st := hcap he
  have hmem : (⟨.src, .dst, he⟩ : Arc braessNetwork.graph) ∈ (route .src .dst hpos).arrows := by
    rw [hroute_eq, braessDirectPath, SimplePath.arrows_single, List.mem_singleton]
  have hload : 2 ≤ ∑ x : BraessVertex, ∑ y : BraessVertex,
      if h : 0 < braessTraffic x y then
        if (⟨.src, .dst, he⟩ : Arc braessNetwork.graph) ∈ (route x y h).arrows then
          braessTraffic x y
        else 0
      else 0 := by
    have hterm : (if h : 0 < braessTraffic .src .dst then
        if (⟨.src, .dst, he⟩ : Arc braessNetwork.graph) ∈ (route .src .dst h).arrows then
          braessTraffic .src .dst
        else 0
      else 0) = 2 := by
      simp [hmem, braessTraffic]
    calc
      2 = if h : 0 < braessTraffic .src .dst then
            if (⟨.src, .dst, he⟩ : Arc braessNetwork.graph) ∈ (route .src .dst h).arrows then
              braessTraffic .src .dst
            else 0
          else 0 := hterm.symm
      _ ≤ ∑ y : BraessVertex, if h : 0 < braessTraffic .src y then
            if (⟨.src, .dst, he⟩ : Arc braessNetwork.graph) ∈ (route .src y h).arrows then
              braessTraffic .src y
            else 0
          else 0 :=
          Finset.single_le_sum
            (f := fun y ↦ if h : 0 < braessTraffic .src y then
              if (⟨.src, .dst, he⟩ : Arc braessNetwork.graph) ∈ (route .src y h).arrows then
                braessTraffic .src y
              else 0
            else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ BraessVertex.dst)
      _ ≤ _ :=
          Finset.single_le_sum
            (f := fun x ↦ ∑ y : BraessVertex, if h : 0 < braessTraffic x y then
              if (⟨.src, .dst, he⟩ : Arc braessNetwork.graph) ∈ (route x y h).arrows then
                braessTraffic x y
              else 0
            else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ BraessVertex.src)
  have hcap_val : braessNetwork.ccap he * braessNetwork.mult he = 1 := by
    simp [braessNetwork]
  omega

/-- Deactivating the single arc `src → dst` makes `braessTraffic` SPR-routable under any
`PathOrder`. -/
theorem braessNetwork_isSPRRoutable_deactivated (ord : PathOrder braessNetwork) :
    braessNetwork.IsSPNDFeasible ord braessDeactivated braessTraffic := by
  rw [CapacitatedNetwork.isSPNDFeasible_iff, CapacitatedNetwork.isSubnetwork_iff,
    CapacitatedNetwork.isSPRRoutable_iff]
  refine ⟨fun x y _ ↦ by simp only [braessDeactivated, braessNetwork]; split_ifs <;> omega, ?_⟩
  let route : ∀ x y, 0 < braessTraffic x y → SimplePath braessNetwork.graph x y := fun x y h ↦ by
    have hxy : x = .src ∧ y = .dst := by
      by_contra hne
      simp [braessTraffic, hne] at h
    rcases hxy with ⟨rfl, rfl⟩
    exact braessDetourPath
  refine ⟨route, ?_, ?_⟩
  · intro x y h
    have hxy : x = .src ∧ y = .dst := by
      by_contra hne
      simp [braessTraffic, hne] at h
    rcases hxy with ⟨rfl, rfl⟩
    rw [CapacitatedNetwork.isShortestActivePath_iff, CapacitatedNetwork.isActivePath_iff]
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [SimplePath.arrows_eq] at ha
      have ha' : a = ⟨.src, .mid, ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩ ∨
          a = ⟨.mid, .dst, ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩ := by
        simpa [route, braessDetourPath] using ha
      rcases ha' with rfl | rfl <;> simp [braessDeactivated]
    · intro q hq
      rcases braess_st_paths q with rfl | rfl
      · exfalso
        have hmem : (⟨.src, .dst, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩ : Arc braessNetwork.graph) ∈
            braessDirectPath.arrows := by simp [braessDirectPath]
        have := (CapacitatedNetwork.isActivePath_iff _).mp hq _ hmem
        simp [braessDeactivated] at this
      · exact Or.inl rfl
  · intro a b e
    have hsum_le : (∑ x : BraessVertex, ∑ y : BraessVertex,
        if h : 0 < braessTraffic x y then
          if (⟨a, b, e⟩ : Arc braessNetwork.graph) ∈ (route x y h).arrows then
            braessTraffic x y
          else 0
        else 0) =
        if (⟨a, b, e⟩ : Arc braessNetwork.graph) ∈ braessDetourPath.arrows then 2 else 0 := by
      have hsingle : ∀ x y : BraessVertex,
          (if h : 0 < braessTraffic x y then
            if (⟨a, b, e⟩ : Arc braessNetwork.graph) ∈ (route x y h).arrows then
              braessTraffic x y
            else 0
          else 0) =
          if x = .src ∧ y = .dst then
            if (⟨a, b, e⟩ : Arc braessNetwork.graph) ∈ braessDetourPath.arrows then 2 else 0
          else 0 := by
        intro x y
        cases x <;> cases y <;> simp [braessTraffic, route]
      simp_rw [hsingle]
      have : ∀ x : BraessVertex,
          (∑ y : BraessVertex,
            if x = .src ∧ y = .dst then
              if (⟨a, b, e⟩ : Arc braessNetwork.graph) ∈ braessDetourPath.arrows then 2 else 0
            else 0) =
          if x = .src then
            if (⟨a, b, e⟩ : Arc braessNetwork.graph) ∈ braessDetourPath.arrows then 2 else 0
          else 0 := by
        intro x
        cases x <;> simp [Finset.sum_ite_eq']
      simp_rw [this]
      simp [Finset.sum_ite_eq']
    rw [hsum_le]
    rcases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hnot : (⟨.src, .dst, e⟩ : Arc braessNetwork.graph) ∉ braessDetourPath.arrows := by
        rw [SimplePath.arrows_eq]
        simp [braessDetourPath]
      simp [hnot]
    · have hcap2 : braessNetwork.ccap e * braessDeactivated e = 2 := by
        simp [braessNetwork, braessDeactivated]
      rw [hcap2]
      by_cases h : (⟨.src, .mid, e⟩ : Arc braessNetwork.graph) ∈ braessDetourPath.arrows <;>
        simp [h]
    · have hcap2 : braessNetwork.ccap e * braessDeactivated e = 2 := by
        simp [braessNetwork, braessDeactivated]
      rw [hcap2]
      by_cases h : (⟨.mid, .dst, e⟩ : Arc braessNetwork.graph) ∈ braessDetourPath.arrows <;>
        simp [h]

/-- **Braess's paradox for shortest-path routing (`main.tex:268-272`).**
There exists a capacitated network `(N, ord)` and traffic matrix `T` such that `T` is not
SPR-routable in the full network `N.mult`, yet deactivating a single connection on a single arc
yields an SPR-routable subnetwork. -/
theorem exists_braess_paradox :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (N : CapacitatedNetwork V) (ord : PathOrder N) (T : TrafficMatrix V)
      (u₀ v₀ : V) (e₀ : N.graph.AdjHom u₀ v₀),
      ¬ N.IsSPRRoutable ord N.mult T ∧
      N.IsSPNDFeasible ord
        (fun x y e ↦ if (⟨x, y, e⟩ : Arc N.graph) = ⟨u₀, v₀, e₀⟩ then 0 else N.mult e) T := by
  let _ : LinearOrder BraessVertex :=
    LinearOrder.lift'
      (fun v : BraessVertex ↦ match v with | .src => (0 : ℕ) | .mid => 1 | .dst => 2)
      (fun a b h ↦ by cases a <;> cases b <;> simp_all)
  refine ⟨BraessVertex, inferInstance, inferInstance, braessNetwork,
    lexPathOrder braessNetwork, braessTraffic, .src, .dst, ⟨Or.inl ⟨rfl, rfl⟩⟩,
    braessNetwork_not_isSPRRoutable_full _, ?_⟩
  have heq : (fun x y (e : braessNetwork.graph.AdjHom x y) ↦
      if (⟨x, y, e⟩ : Arc braessNetwork.graph) = ⟨.src, .dst, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩ then
        0
      else braessNetwork.mult e) = braessDeactivated := by
    funext x y e
    by_cases hxy : x = .src ∧ y = .dst
    · rcases hxy with ⟨rfl, rfl⟩
      have he : e = ⟨Or.inl ⟨rfl, rfl⟩⟩ := Subsingleton.elim _ _
      simp [he, braessDeactivated]
    · have hne : (⟨x, y, e⟩ : Arc braessNetwork.graph) ≠ ⟨.src, .dst, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩ := by
        intro h
        exact hxy ⟨congrArg Sigma.fst h,
          by
            have h1 : x = .src := congrArg Sigma.fst h
            subst h1
            have h2 := (Sigma.mk.inj_iff.mp h).2
            exact congrArg Sigma.fst (eq_of_heq h2)⟩
      simp only [braessDeactivated, braessNetwork, hxy, ↓reduceIte]
      exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  rw [heq]
  exact braessNetwork_isSPRRoutable_deactivated _

/-! ### Linear `Θ(|V|)` Gap Between `F-SPND` and `SPND` (`main.tex:276-277`) -/

/-- Complete irreflexive digraph on `Fin n` (`u → v` iff `u ≠ v`). -/
@[expose]
def completeIrreflDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u ≠ v

/-- Decidability of adjacency in `completeIrreflDigraph n`. -/
instance instDecidableRelCompleteIrrefl (n : ℕ) :
    DecidableRel (completeIrreflDigraph n).Adj := fun u v ↦ by
  change Decidable (u ≠ v)
  infer_instance

/-- Fintype instance on `AdjHom` for `completeIrreflDigraph n`. -/
instance instFintypeAdjHomCompleteIrrefl (n : ℕ) (u v : Fin n) :
    Fintype ((completeIrreflDigraph n).AdjHom u v) :=
  CapacitatedNetwork.fintypeAdjHom (completeIrreflDigraph n) u v

/-- Complete unit-length network on `Fin n` (`n ≥ 2`) with `len ≡ 1`, `mult ≡ 1`, and per-link
capacity `n * n` (`main.tex:276-277`). -/
@[expose]
def completeUnitNetwork (n : ℕ) (hn : 2 ≤ n) : CapacitatedNetwork (Fin n) where
  graph := completeIrreflDigraph n
  ccap _ _ _ := n * n
  ccap_pos _ _ _ := Nat.mul_pos (by omega) (by omega)
  len _ _ _ := 1
  len_pos _ _ _ := by omega
  mult _ _ _ := 1
  mult_pos _ _ _ := by omega

/-- Fintype instance on `AdjHom` for `(completeUnitNetwork n hn).graph`. -/
instance instFintypeAdjHomCompleteUnit (n : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    Fintype ((completeUnitNetwork n hn).graph.AdjHom u v) :=
  CapacitatedNetwork.fintypeAdjHom (completeIrreflDigraph n) u v

/-- All-pairs unit traffic matrix `T(s, t) = 1` for `s ≠ t` and `0` on the diagonal. -/
def allPairsUnitTraffic (n : ℕ) : TrafficMatrix (Fin n) :=
  fun s t ↦ if s ≠ t then 1 else 0

/-- Next vertex along the directed Hamiltonian cycle `0 → 1 → ... → n - 1 → 0`. -/
def cycleNext (n : ℕ) (hn : 2 ≤ n) (u : Fin n) : Fin n :=
  ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private theorem cycleNext_ne (n : ℕ) (hn : 2 ≤ n) (u : Fin n) : u ≠ cycleNext n hn u := by
  intro h
  have hv : u.val = (u.val + 1) % n := congrArg Fin.val h
  by_cases hlast : u.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlast] at hv
    omega
  · have hEq : u.val + 1 = n := by omega
    rw [hEq, Nat.mod_self] at hv
    omega

/-- Directed Hamiltonian cycle subnetwork activating only the `n` cycle arcs `u → cycleNext u`. -/
def cycleSubnetwork (n : ℕ) (hn : 2 ≤ n) :
    Assignment (completeUnitNetwork n hn).graph.AdjHom ℕ :=
  fun u v _ ↦ if v = cycleNext n hn u then 1 else 0

/-- Helper: walk along `k` steps of the directed Hamiltonian cycle starting at `s`. -/
private def cycleWalk (n : ℕ) (hn : 2 ≤ n) (s : Fin n) :
    ∀ k : ℕ, ArrowWalk (completeIrreflDigraph n).AdjHom s
      ⟨(s.val + k) % n, Nat.mod_lt _ (by omega)⟩
  | 0 =>
    let t0 : Fin n := ⟨(s.val + 0) % n, Nat.mod_lt _ (by omega)⟩
    have hs : s = t0 := by
      ext; simp [t0, Nat.mod_eq_of_lt s.isLt]
    hs.ndrec (motive := fun x ↦ ArrowWalk (completeIrreflDigraph n).AdjHom s x)
      (ArrowWalk.nil (Q := (completeIrreflDigraph n).AdjHom) s)
  | k + 1 =>
    let u : Fin n := ⟨(s.val + k) % n, Nat.mod_lt _ (by omega)⟩
    let v : Fin n := ⟨(s.val + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩
    have hv : v = cycleNext n hn u := by
      ext
      change (s.val + (k + 1)) % n = ((s.val + k) % n + 1) % n
      rw [← Nat.add_assoc, Nat.mod_add_mod]
    let e : (completeIrreflDigraph n).AdjHom u v := ⟨hv ▸ cycleNext_ne n hn u⟩
    (cycleWalk n hn s k).cons e

private theorem cycleWalk_vertices (n : ℕ) (hn : 2 ≤ n) (s : Fin n) :
    ∀ k : ℕ, (cycleWalk n hn s k).vertices =
      (List.range (k + 1)).map fun i ↦ (⟨(s.val + i) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)
  | 0 => by
    simp only [cycleWalk, List.range_succ, List.range_zero, List.nil_append, List.map_singleton]
    have haux : ∀ (t0 : Fin n) (hs : s = t0),
        (hs.ndrec (motive := fun x ↦ ArrowWalk (completeIrreflDigraph n).AdjHom s x)
          (ArrowWalk.nil (Q := (completeIrreflDigraph n).AdjHom) s)).vertices = [t0] := by
      rintro _ rfl
      rfl
    exact haux _ _
  | k + 1 => by
    simp only [cycleWalk, ArrowWalk.vertices_cons, List.concat_eq_append,
      cycleWalk_vertices n hn s k, List.range_succ, List.map_append, List.map_singleton]

private theorem cycleWalk_isPath (n : ℕ) (hn : 2 ≤ n) (s : Fin n) {k : ℕ} (hk : k < n) :
    (cycleWalk n hn s k).IsPath := by
  rw [ArrowWalk.isPath_def, cycleWalk_vertices]
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  have hv : (s.val + i) % n = (s.val + j) % n := congrArg Fin.val hij
  have hmod : i % n = j % n := Nat.ModEq.add_left_cancel' s.val hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  exact hmod

private theorem cycleWalk_active (n : ℕ) (hn : 2 ≤ n) (s : Fin n) :
    ∀ k : ℕ, ∀ a ∈ (cycleWalk n hn s k).arrows, 0 < cycleSubnetwork n hn a.2.2
  | 0, a, ha => by
    exfalso
    have haux : ∀ (t0 : Fin n) (hs : s = t0),
        (hs.ndrec (motive := fun x ↦ ArrowWalk (completeIrreflDigraph n).AdjHom s x)
          (ArrowWalk.nil (Q := (completeIrreflDigraph n).AdjHom) s)).arrows = [] := by
      rintro _ rfl
      exact ArrowWalk.arrows_nil s
    rw [cycleWalk, haux] at ha
    simp at ha
  | k + 1, a, ha => by
    simp only [cycleWalk, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact cycleWalk_active n hn s k a ha
    · simp only [cycleSubnetwork]
      have hv : (⟨(s.val + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          cycleNext n hn ⟨(s.val + k) % n, Nat.mod_lt _ (by omega)⟩ := by
        ext
        change (s.val + (k + 1)) % n = ((s.val + k) % n + 1) % n
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      simp [hv]

/-- Total active connections of `completeUnitNetwork n hn` when all arcs are active is
`n * (n - 1)`. -/
theorem totalConnections_completeUnitNetwork_mult (n : ℕ) (hn : 2 ≤ n) :
    (completeUnitNetwork n hn).totalConnections (completeUnitNetwork n hn).mult = n * (n - 1) := by
  rw [CapacitatedNetwork.totalConnections_eq_arrowSum, arrowSum_def]
  have hinner : ∀ u : Fin n,
      (∑ v : Fin n, ∑ e : (completeUnitNetwork n hn).graph.AdjHom u v,
        (completeUnitNetwork n hn).mult e) = n - 1 := by
    intro u
    have hterm : ∀ v : Fin n,
        (∑ e : (completeUnitNetwork n hn).graph.AdjHom u v, (completeUnitNetwork n hn).mult e) =
        if u ≠ v then 1 else 0 := by
      intro v
      simp only [completeUnitNetwork, Finset.sum_const, smul_eq_mul, mul_one]
      exact CapacitatedNetwork.card_fintypeAdjHom (completeIrreflDigraph n) u v
    simp_rw [hterm]
    have hfilt : (Finset.univ.filter (fun v : Fin n ↦ u ≠ v)) = Finset.univ.erase u := by
      ext v; simp [ne_comm]
    rw [Finset.sum_boole, Nat.cast_id, hfilt, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hinner]
  simp

/-- Total active connections of `cycleSubnetwork n hn` is `n`. -/
theorem totalConnections_cycleSubnetwork (n : ℕ) (hn : 2 ≤ n) :
    (completeUnitNetwork n hn).totalConnections (cycleSubnetwork n hn) = n := by
  rw [CapacitatedNetwork.totalConnections_eq_arrowSum, arrowSum_def]
  have hinner : ∀ u : Fin n,
      (∑ v : Fin n, ∑ e : (completeUnitNetwork n hn).graph.AdjHom u v,
        cycleSubnetwork n hn e) = 1 := by
    intro u
    have hterm : ∀ v : Fin n,
        (∑ e : (completeUnitNetwork n hn).graph.AdjHom u v, cycleSubnetwork n hn e) =
        if v = cycleNext n hn u then 1 else 0 := by
      intro v
      by_cases hv : v = cycleNext n hn u
      · subst hv
        have hne : u ≠ cycleNext n hn u := cycleNext_ne n hn u
        simp only [cycleSubnetwork, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
        change @Fintype.card _
          (CapacitatedNetwork.fintypeAdjHom (completeIrreflDigraph n) u (cycleNext n hn u)) = 1
        rw [CapacitatedNetwork.card_fintypeAdjHom]
        simp [completeIrreflDigraph, hne]
      · simp [cycleSubnetwork, hv]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  simp

/-- **Linear `Θ(|V|)` gap between `F-SPND` and `SPND` (`main.tex:276-277`).**
For every `n ≥ 2`, on the complete irreflexive unit-length network on `Fin n` with all-pairs unit
traffic and every length-compatible `PathOrder`:
1. The full network is `F-SPND` feasible, and *every* `F-SPND` feasible subnetwork uses exactly
   `n * (n - 1)` active connections.
2. The directed Hamiltonian cycle `cycleSubnetwork n hn` is `SPND` feasible with `n` active
   connections, and *every* `SPND` feasible subnetwork uses at least `n` active connections. -/
theorem fspnd_spnd_linear_gap (n : ℕ) (hn : 2 ≤ n)
    (ord : PathOrder (completeUnitNetwork n hn)) :
    (completeUnitNetwork n hn).IsFSPNDFeasible ord (completeUnitNetwork n hn).mult
      (allPairsUnitTraffic n) ∧
    (∀ χ, (completeUnitNetwork n hn).IsFSPNDFeasible ord χ (allPairsUnitTraffic n) →
      (completeUnitNetwork n hn).totalConnections χ = n * (n - 1)) ∧
    (completeUnitNetwork n hn).IsSPNDFeasible ord (cycleSubnetwork n hn) (allPairsUnitTraffic n) ∧
    (completeUnitNetwork n hn).totalConnections (cycleSubnetwork n hn) = n ∧
    (∀ χ, (completeUnitNetwork n hn).IsSPNDFeasible ord χ (allPairsUnitTraffic n) →
      n ≤ (completeUnitNetwork n hn).totalConnections χ) := by
  let N := completeUnitNetwork n hn
  let T := allPairsUnitTraffic n
  have hunit : ∀ ⦃u v : Fin n⦄ (e : N.graph.AdjHom u v), N.len e = 1 := fun _ _ _ ↦ rfl
  have honeshort : ord.IsOneShortest := ord.isOneShortest_of_unit_len hunit
  have hne_of_T : ∀ {s t : Fin n}, 0 < T s t → s ≠ t := by
    intro s t h heq
    simp [T, allPairsUnitTraffic, heq] at h
  have hdirect_short : ∀ s t (hst : s ≠ t),
      N.IsShortestActivePath ord N.mult (SimplePath.single (G := N.graph) ⟨hst⟩ hst) := by
    intro s t hst
    rw [CapacitatedNetwork.isShortestActivePath_iff, CapacitatedNetwork.isActivePath_iff]
    refine ⟨fun a _ ↦ N.mult_pos a.2.2, fun q _ ↦ ?_⟩
    rcases ord.trichotomous (SimplePath.single (G := N.graph) ⟨hst⟩ hst) q with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl heq.symm
    · exact ((PathOrder.isOneShortest_iff).mp honeshort ⟨hst⟩ hst q hgt).elim
  have hload_le_nn : ∀ (route : ∀ s t, 0 < T s t → SimplePath N.graph s t)
      (u v : Fin n) (e : N.graph.AdjHom u v),
      (∑ s : Fin n, ∑ t : Fin n,
        if h : 0 < T s t then
          if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
        else 0) ≤ n * n := by
    intro route u v e
    calc
      (∑ s : Fin n, ∑ t : Fin n,
        if h : 0 < T s t then
          if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
        else 0)
          ≤ ∑ _s : Fin n, ∑ _t : Fin n, (1 : ℕ) := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro t _
            split_ifs with h1 h2
            · simp only [T, allPairsUnitTraffic]; split_ifs <;> omega
            · omega
            · omega
      _ = n * n := by simp
  refine ⟨?_, ?_, ?_, totalConnections_cycleSubnetwork n hn, ?_⟩
  · -- 1. Full network is F-SPND feasible.
    rw [CapacitatedNetwork.isFSPNDFeasible_iff]
    refine ⟨N.isSubnetwork_mult,
      fun s t h ↦ SimplePath.single ⟨hne_of_T h⟩ (hne_of_T h),
      fun s t h ↦ hdirect_short s t (hne_of_T h),
      fun s t h ↦ (CapacitatedNetwork.isActivePath_iff _).mpr fun a _ ↦ N.mult_pos a.2.2,
      fun u v e ↦ ?_⟩
    have hcap_eq : N.ccap e * N.mult e = n * n := by simp [N, completeUnitNetwork]
    rw [hcap_eq]
    exact hload_le_nn _ u v e
  · -- 2. Every F-SPND feasible subnetwork uses all `n * (n - 1)` connections.
    intro χ hfeas
    rw [CapacitatedNetwork.isFSPNDFeasible_iff] at hfeas
    obtain ⟨hsub, route, hfull, hact, _⟩ := hfeas
    have hχ_eq : χ = N.mult := by
      funext u v e
      have hne : u ≠ v := e.down
      have hpos : 0 < T u v := by simp [T, allPairsUnitTraffic, hne]
      have hreq : route u v hpos = SimplePath.single (G := N.graph) e hne :=
        CapacitatedNetwork.IsShortestActivePath.unique N (hfull u v hpos) (hdirect_short u v hne)
      have hmem : (⟨u, v, e⟩ : Arc N.graph) ∈ (route u v hpos).arrows := by
        rw [hreq]; simp
      have hge1 : 1 ≤ χ e := (CapacitatedNetwork.isActivePath_iff _).mp (hact u v hpos) _ hmem
      have hle1 : χ e ≤ 1 := (CapacitatedNetwork.isSubnetwork_iff _).mp hsub e
      change χ e = 1
      omega
    rw [hχ_eq]
    exact totalConnections_completeUnitNetwork_mult n hn
  · -- 3. `cycleSubnetwork n hn` is SPND feasible.
    have hsub_cyc : N.IsSubnetwork (cycleSubnetwork n hn) := by
      rw [CapacitatedNetwork.isSubnetwork_iff]
      intro u v e
      simp only [cycleSubnetwork, N, completeUnitNetwork]
      split_ifs <;> omega
    have hex_act : ∀ s t : Fin n, s ≠ t →
        ∃ p : SimplePath N.graph s t, N.IsActivePath (cycleSubnetwork n hn) p := by
      intro s t hst
      let k : ℕ := (t.val + n - s.val) % n
      have hk_lt : k < n := Nat.mod_lt _ (by omega)
      have hend : (⟨(s.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = t := by
        ext
        change (s.val + (t.val + n - s.val) % n) % n = t.val
        rw [Nat.add_mod_mod]
        have hsum : s.val + (t.val + n - s.val) = t.val + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
      have htr : ∀ (t' : Fin n) (heq : (⟨(s.val + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = t'),
          ∃ p : SimplePath N.graph s t', N.IsActivePath (cycleSubnetwork n hn) p := by
        rintro _ rfl
        refine ⟨⟨cycleWalk n hn s k, cycleWalk_isPath n hn s hk_lt⟩, ?_⟩
        rw [CapacitatedNetwork.isActivePath_iff]
        intro a ha
        rw [SimplePath.arrows_eq] at ha
        exact cycleWalk_active n hn s k a ha
      exact htr t hend
    classical
    choose route hroute using fun s t (h : 0 < T s t) ↦
      N.exists_isShortestActivePath ord (cycleSubnetwork n hn) (hex_act s t (hne_of_T h))
    rw [CapacitatedNetwork.isSPNDFeasible_iff, CapacitatedNetwork.isSPRRoutable_iff]
    refine ⟨hsub_cyc, route, hroute, fun u v e ↦ ?_⟩
    by_cases hv : v = cycleNext n hn u
    · have hcap_eq : N.ccap e * cycleSubnetwork n hn e = n * n := by
        simp [N, completeUnitNetwork, cycleSubnetwork, hv]
      rw [hcap_eq]
      exact hload_le_nn route u v e
    · have hzero : (∑ s : Fin n, ∑ t : Fin n,
          if h : 0 < T s t then
            if (⟨u, v, e⟩ : Arc N.graph) ∈ (route s t h).arrows then T s t else 0
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro s _
        apply Finset.sum_eq_zero; intro t _
        split_ifs with ht hmem
        · exfalso
          have hpos : 0 < cycleSubnetwork n hn e :=
            (CapacitatedNetwork.isActivePath_iff _).mp
              ((CapacitatedNetwork.isShortestActivePath_iff _).mp (hroute s t ht)).1
              ⟨u, v, e⟩ hmem
          simp [cycleSubnetwork, hv] at hpos
        · rfl
        · rfl
      rw [hzero]
      exact Nat.zero_le _
  · -- 4. Every SPND feasible subnetwork uses at least `n` active connections.
    intro χ hfeas
    rw [CapacitatedNetwork.isSPNDFeasible_iff, CapacitatedNetwork.isSPRRoutable_iff] at hfeas
    obtain ⟨_, route, hshort, _⟩ := hfeas
    rw [CapacitatedNetwork.totalConnections_eq_arrowSum, arrowSum_def]
    have hout : ∀ u : Fin n,
        1 ≤ ∑ v : Fin n, ∑ e : N.graph.AdjHom u v, χ e := by
      intro u
      let w : Fin n := cycleNext n hn u
      have huw : u ≠ w := cycleNext_ne n hn u
      have hpos : 0 < T u w := by simp [T, allPairsUnitTraffic, huw]
      let p := route u w hpos
      have hact_p : N.IsActivePath χ p :=
        ((CapacitatedNetwork.isShortestActivePath_iff _).mp (hshort u w hpos)).1
      obtain ⟨u', v', e', he'_mem, hu'_eq, _⟩ :=
        ArrowWalk.exists_mem_arrows_source_mem_target_notMem p.walk
          (C := {u}) (Set.mem_singleton u) (by simpa using huw.symm)
      have hu'_eq' : u' = u := Set.mem_singleton_iff.mp hu'_eq
      subst u'
      have hge1 : 1 ≤ χ e' :=
        (CapacitatedNetwork.isActivePath_iff _).mp hact_p ⟨u, v', e'⟩
          ((SimplePath.arrows_eq p).symm ▸ he'_mem)
      calc
        1 ≤ χ e' := hge1
        _ ≤ ∑ e : N.graph.AdjHom u v', χ e :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e')
        _ ≤ ∑ v : Fin n, ∑ e : N.graph.AdjHom u v, χ e :=
          Finset.single_le_sum
            (f := fun v ↦ ∑ e : N.graph.AdjHom u v, χ e)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v')
    calc
      n = ∑ _u : Fin n, (1 : ℕ) := by simp
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ e : N.graph.AdjHom u v, χ e :=
        Finset.sum_le_sum fun u _ ↦ hout u

end Papers.arxiv_2605_06319
