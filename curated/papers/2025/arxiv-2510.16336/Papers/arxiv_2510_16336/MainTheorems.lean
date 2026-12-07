module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu, "A
   (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates", arXiv:2510.16336,
   https://arxiv.org/abs/2510.16336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Foundations.Data.Finset.Density
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_16336.ConnectivitySketch
public import Papers.arxiv_2510_16336.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Papers.arxiv_2510_16336.SpanningForestRound

/-!
# Main Theorems of `arXiv:2510.16336`: Theorem 1.3, Corollary 1.4, and Non-Vacuity Witnesses

Headline theorems of Sawettamalya–Yu (`arXiv:2510.16336`, `main.tex:158-170`):

* **Theorem 1.3** (`theorem_main_thm`, `theorem_main_thm_ge_two`, `main.tex:158-161`):
  single-pass randomized dynamic streaming algorithm `connectivityStreamingAlg n k` solving
  `DynamicConnectivityProblem n k` (Problem 1.2) on streams of arbitrary length `m` with error
  probability at most `n⁻¹ ^ 5` and total memory (including the shared seed)
  `O(n * (log n)^2 * max k (log n * log k))` bits.
* **Corollary 1.4** (`corollary_main_dist`, `corollary_main_dist_ge_two`, `main.tex:167-170`):
  simultaneous-message randomized distributed sketching protocol
  `connectivityDistributedProtocol n k` where each vertex sends a message of
  `O((log n)^2 * max k (log n * log k))` bits depending solely on shared randomness and its own
  incident edges, and the central referee outputs a valid `k`-connectivity certificate with error
  probability at most `n⁻¹ ^ 5`.
* **Non-vacuity witnesses**: explicit non-degenerate witnesses on `Fin 4` for positive instances
  (`K_4` with `k = 3`), connected negative instances (`C_4` with `k = 3`), disconnected negative
  instances (`K_2 ⊔ K_2` with `k = 1`), valid dynamic streams containing both insertions and
  deletions, and `SupportFind` answers.
-/

public section

namespace Papers.arxiv_2510_16336

open Cslib.Streaming Cslib.WeightedCut Finset Fintype
open scoped BigOperators

/-! ### Theorem 1.3: Dynamic Streaming Algorithm (`main.tex:158-161`) -/

/-- Deterministic one-pass streaming algorithm associated to a fixed seed `seed : ConnSeed n k`:
initializes the sketch to `(seed, 0)`, updates via `connStreamUpdate` on each edge insertion or
deletion, and outputs a `k`-connectivity certificate via Algorithm 1 (`queryCertificate`). -/
noncomputable def connectivityDetAlg (n k : ℕ) (seed : ConnSeed n k) :
    Cslib.Streaming.Algorithm (ConnSketchState n k) (GraphStreamUpdate n)
      (ConnectivityCertificate n) where
  init := (seed, 0)
  update := connStreamUpdate
  output st := queryCertificate st.1 st.2

/-- Randomized one-pass dynamic streaming algorithm for $k$-connectivity certificates
(Theorem 1.3, `main.tex:158-161`): draws `seed : ConnSeed n k` uniformly at random and runs
`connectivityDetAlg n k seed`. Note that `ConnSketchState n k` stores the seed inside the memory
state, so the `SpaceLE` bound charges for the random seed as well. -/
noncomputable def connectivityStreamingAlg (n k : ℕ) :
    Cslib.Streaming.Randomized (ConnSketchState n k) (GraphStreamUpdate n)
      (ConnectivityCertificate n) :=
  (Cslib.Probability.PMF.uniformOfFintype (ConnSeed n k)).map (connectivityDetAlg n k)

/-- **Theorem 1.3** (`main_thm`, `main.tex:158-161`, all `n ≥ 2` and `k ≥ 1`): there exists a
universal constant `C > 0` such that for every `2 ≤ n` and `1 ≤ k`, `connectivityStreamingAlg n k`
is a single-pass randomized dynamic streaming algorithm solving `DynamicConnectivityProblem n k`
on streams of any length `m` with failure probability at most `n⁻¹ ^ 5`, using at most
`connTotalBits n k ≤ C * n * (log n)^2 * max k (log n * log (max 2 k))` bits of space. -/
theorem theorem_main_thm :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
      (∀ m : ℕ,
        (connectivityStreamingAlg n k).SpaceLE m (connTotalBits n k) ∧
        (connectivityStreamingAlg n k).Solves ((n : ℝ)⁻¹ ^ 5)
          (DynamicConnectivityProblem n k) m) ∧
      (connTotalBits n k : ℝ) ≤
        C * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
          max (k : ℝ) (Real.log (n : ℝ) * Real.log ((max 2 k : ℕ) : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := claim_sketch_size
  refine ⟨C, hCpos, fun {n k} hn hk ↦ ⟨fun m ↦ ⟨?_, ?_⟩, (hC hn hk).2⟩⟩
  · intro A _
    exact Cslib.Streaming.Algorithm.spaceLE_of_card_le (card_connSketchState_le_two_pow n k)
  · intro s _hs_len
    classical
    rw [connectivityStreamingAlg, Cslib.Streaming.Randomized.errorProb_map_uniformOfFintype]
    by_cases hvalid : IsValidGraphStream s
    · have hrun : ∀ seed : ConnSeed n k,
          (connectivityDetAlg n k seed).run s =
            queryCertificate seed
              (fun v ↦ connEncode n k seed (vertexIncidenceFin (streamGraph s) v)) := by
        intro seed
        change queryCertificate (s.foldl connStreamUpdate (seed, 0)).1
            (s.foldl connStreamUpdate (seed, 0)).2 = _
        rw [foldl_connStreamUpdate_eq seed hvalid]
      have hfilt :
          ({seed : ConnSeed n k |
              ¬ DynamicConnectivityProblem n k s ((connectivityDetAlg n k seed).run s)} :
              Finset (ConnSeed n k)) =
          Finset.univ.filter fun seed : ConnSeed n k ↦
            ¬ IsConnectivityCertificate (streamGraph s) k
              (queryCertificate seed
                (fun v ↦ connEncode n k seed (vertexIncidenceFin (streamGraph s) v))) := by
        ext seed
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          dynamicConnectivityProblem_of_valid hvalid, hrun]
      rw [hfilt]
      exact dens_queryCertificate_err_le hn hk (streamGraph s)
    · have hempty :
          ({seed : ConnSeed n k |
              ¬ DynamicConnectivityProblem n k s ((connectivityDetAlg n k seed).run s)} :
              Finset (ConnSeed n k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro seed _ hnot
        exact hnot (dynamicConnectivityProblem_of_not_valid hvalid _)
      rw [hempty, Finset.dens_empty]
      push_cast
      positivity

/-- **Theorem 1.3** (`main_thm`, `main.tex:158-161`) in literal `max k (log n * log k)` form for
all `2 ≤ n` and `2 ≤ k` (where `max 2 k = k`). -/
theorem theorem_main_thm_ge_two :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 2 ≤ n → 2 ≤ k →
      (∀ m : ℕ,
        (connectivityStreamingAlg n k).SpaceLE m (connTotalBits n k) ∧
        (connectivityStreamingAlg n k).Solves ((n : ℝ)⁻¹ ^ 5)
          (DynamicConnectivityProblem n k) m) ∧
      (connTotalBits n k : ℝ) ≤
        C * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
          max (k : ℝ) (Real.log (n : ℝ) * Real.log (k : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := theorem_main_thm
  refine ⟨C, hCpos, fun {n k} hn hk ↦ ?_⟩
  have h := hC hn (by omega : 1 ≤ k)
  rwa [max_eq_right hk] at h

/-! ### Corollary 1.4: Distributed Sketching Protocol (`main.tex:167-170`) -/

/-- Local incidence vector of vertex `v` computed solely from `v` and its own neighborhood
indicator `adj : Fin n → Bool` (requiring no access to any other vertex's edges). -/
noncomputable def localVertexIncidence {n : ℕ} (v : Fin n) (adj : Fin n → Bool)
    (idx : Fin (n.choose 2)) : ℤ :=
  let e := (orderedPairEquivFin n).symm idx
  if e.fst = v then
    if adj e.snd then 1 else 0
  else if e.snd = v then
    if adj e.fst then -1 else 0
  else 0

/-- Applying `localVertexIncidence` to `incidentEdges G v` reproduces `vertexIncidenceFin G v`
identically. -/
theorem localVertexIncidence_eq_vertexIncidenceFin {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    localVertexIncidence v (incidentEdges G v) = vertexIncidenceFin G v := by
  classical
  funext idx
  rw [vertexIncidenceFin_apply]
  unfold localVertexIncidence
  dsimp only
  set e := (orderedPairEquivFin n).symm idx
  by_cases h1 : e.fst = v
  · rw [ite_eq_left h1, vertexIncidence_of_fst G h1]
    by_cases hadj : G.Adj e.fst e.snd
    · have htrue : incidentEdges G v e.snd = true :=
        (incidentEdges_eq_true_iff G v e.snd).mpr (h1 ▸ hadj)
      simp [hadj, htrue]
    · have hfalse : incidentEdges G v e.snd = false := by
        cases hb : incidentEdges G v e.snd with
        | false => rfl
        | true =>
          exact False.elim (hadj (h1.symm ▸ (incidentEdges_eq_true_iff G v e.snd).mp hb))
      simp [hadj, hfalse]
  · rw [ite_eq_right h1]
    by_cases h2 : e.snd = v
    · rw [ite_eq_left h2, vertexIncidence_of_snd G h2]
      by_cases hadj : G.Adj e.fst e.snd
      · have htrue : incidentEdges G v e.fst = true :=
          (incidentEdges_eq_true_iff G v e.fst).mpr (h2 ▸ hadj.symm)
        simp [hadj, htrue]
      · have hfalse : incidentEdges G v e.fst = false := by
          cases hb : incidentEdges G v e.fst with
          | false => rfl
          | true =>
            exact False.elim (hadj ((h2.symm ▸ (incidentEdges_eq_true_iff G v e.fst).mp hb).symm))
        simp [hadj, hfalse]
    · rw [ite_eq_right h2, vertexIncidence_of_ne G h1 h2]

/-- Injective bit-string encoding of a per-vertex sketch into `Cslib.BitString (connVertexBits n k)`
witnessed by `card_connVertexSketch_le_two_pow`. -/
noncomputable def connVertexBitEnc (n k : ℕ) :
    ConnVertexSketch n k ↪ Cslib.BitString (connVertexBits n k) :=
  Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      card_connVertexSketch_le_two_pow n k

/-- Simultaneous-message randomized distributed sketching protocol for $k$-connectivity certificates
(Corollary 1.4, `main.tex:167-170`): each player `v` independently encodes its local incidence
vector into a `connVertexBits n k`-bit message using shared randomness `seed`, and the central
referee decodes the `n` sketches and runs Algorithm 1 (`queryCertificate`). -/
noncomputable def connectivityDistributedProtocol (n k : ℕ) :
    DistributedSketchingProtocol n (connVertexBits n k) (ConnSeed n k)
      (ConnectivityCertificate n) where
  playerMsg seed v adj :=
    connVertexBitEnc n k (connEncode n k seed (localVertexIncidence v adj))
  referee seed msgs :=
    queryCertificate seed fun v ↦ Function.invFun (connVertexBitEnc n k) (msgs v)

/-- Running `connectivityDistributedProtocol n k` on `G` with shared randomness `seed` produces
the exact output of Algorithm 1 on the vertex incidence sketches of `G`. -/
theorem connectivityDistributedProtocol_run_eq (n k : ℕ) (seed : ConnSeed n k)
    (G : SimpleGraph (Fin n)) :
    (connectivityDistributedProtocol n k).run seed G =
      queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)) := by
  change (connectivityDistributedProtocol n k).referee seed
      (fun v ↦ (connectivityDistributedProtocol n k).playerMsg seed v (incidentEdges G v)) = _
  unfold connectivityDistributedProtocol
  dsimp only
  congr 1
  funext v
  rw [Function.leftInverse_invFun (connVertexBitEnc n k).injective,
    localVertexIncidence_eq_vertexIncidenceFin]

/-- **Corollary 1.4** (`main_dist`, `main.tex:167-170`, all `n ≥ 2` and `k ≥ 1`): there exists a
universal constant `C > 0` such that for every `2 ≤ n` and `1 ≤ k`,
`connectivityDistributedProtocol n k` is a simultaneous-message distributed sketching protocol
where each vertex sends at most `connVertexBits n k ≤ C * (log n)^2 * max k (log n * log (max 2 k))`
bits to the central referee and the referee outputs a valid `k`-connectivity certificate of `G`
with error probability at most `n⁻¹ ^ 5`. -/
theorem corollary_main_dist :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 2 ≤ n → 1 ≤ k →
      (connVertexBits n k : ℝ) ≤
        C * (Real.log (n : ℝ)) ^ 2 *
          max (k : ℝ) (Real.log (n : ℝ) * Real.log ((max 2 k : ℕ) : ℝ)) ∧
      ∀ (G : SimpleGraph (Fin n))
        [DecidablePred fun seed : ConnSeed n k ↦
          ¬ IsConnectivityCertificate G k ((connectivityDistributedProtocol n k).run seed G)],
        ((Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ IsConnectivityCertificate G k
            ((connectivityDistributedProtocol n k).run seed G)).dens : ℝ) ≤ (n : ℝ)⁻¹ ^ 5 := by
  obtain ⟨C, hCpos, hC⟩ := claim_sketch_size
  refine ⟨C, hCpos, fun {n k} hn hk ↦ ⟨(hC hn hk).1, fun G _ ↦ ?_⟩⟩
  classical
  have hfilt :
      (Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ IsConnectivityCertificate G k
            ((connectivityDistributedProtocol n k).run seed G)) =
      (Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ IsConnectivityCertificate G k
            (queryCertificate seed (fun v ↦ connEncode n k seed (vertexIncidenceFin G v)))) := by
    ext seed
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      connectivityDistributedProtocol_run_eq]
  rw [hfilt]
  exact dens_queryCertificate_err_le hn hk G

/-- **Corollary 1.4** (`main_dist`, `main.tex:167-170`) in literal `max k (log n * log k)` form
for all `2 ≤ n` and `2 ≤ k` (where `max 2 k = k`). -/
theorem corollary_main_dist_ge_two :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ}, 2 ≤ n → 2 ≤ k →
      (connVertexBits n k : ℝ) ≤
        C * (Real.log (n : ℝ)) ^ 2 * max (k : ℝ) (Real.log (n : ℝ) * Real.log (k : ℝ)) ∧
      ∀ (G : SimpleGraph (Fin n))
        [DecidablePred fun seed : ConnSeed n k ↦
          ¬ IsConnectivityCertificate G k ((connectivityDistributedProtocol n k).run seed G)],
        ((Finset.univ.filter fun seed : ConnSeed n k ↦
          ¬ IsConnectivityCertificate G k
            ((connectivityDistributedProtocol n k).run seed G)).dens : ℝ) ≤ (n : ℝ)⁻¹ ^ 5 := by
  obtain ⟨C, hCpos, hC⟩ := corollary_main_dist
  refine ⟨C, hCpos, fun {n k} hn hk ↦ ?_⟩
  have h := hC hn (by omega : 1 ≤ k)
  rwa [max_eq_right hk] at h

/-! ### Non-vacuity witnesses on concrete 4-vertex graphs and dynamic streams -/

/-- Complete graph `K_4` on `Fin 4`. -/
def complete4Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

/-- 4-cycle graph `C_4` (`0 - 1 - 2 - 3 - 0`) on `Fin 4`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- Disconnected 4-vertex graph `K_2 ⊔ K_2` with edges `{0, 1}` and `{2, 3}`. -/
def twoEdges4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Positive-instance non-vacuity witness: `K_4` is `3`-edge-connected and `.pos complete4Graph`
is a valid `3`-connectivity certificate of `K_4`. -/
theorem witness_positive_complete4 :
    complete4Graph.IsEdgeConnected (3 : ℕ) ∧
      IsConnectivityCertificate complete4Graph 3 (.pos complete4Graph) := by
  have hconn : complete4Graph.IsEdgeConnected (3 : ℕ) := by
    rw [isEdgeConnected_iff_forall_cutEdges]
    intro S ⟨⟨u, hu⟩, hnu⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin 4, v ∉ S := by
      by_contra hall; push Not at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr hall)
    have hcard_S : 1 ≤ S.card ∧ S.card ≤ 3 := by
      have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨u, hu⟩
      have h2 : S.card < (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hnu)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    have hcard_eq : (cutEdges complete4Graph S).card = S.card * (4 - S.card) := by
      have hbij : (S ×ˢ (Finset.univ \ S)).card = (cutEdges complete4Graph S).card := by
        refine Finset.card_bij
          (fun p hp ↦
            have hne : p.1 ≠ p.2 := fun heq ↦
              (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
                (heq ▸ (Finset.mem_product.mp hp).1)
            if hlt : p.1 < p.2 then ⟨p.1, p.2, hlt⟩
            else ⟨p.2, p.1, lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩)
          ?_ ?_ ?_
        · intro ⟨x, y⟩ hxy
          obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
          have hyn : y ∉ S := (Finset.mem_sdiff.mp hy).2
          have hne : x ≠ y := fun heq ↦ hyn (heq ▸ hx)
          rw [mem_cutEdges]
          split_ifs with hlt
          · exact ⟨hne, ⟨fun _ ↦ hyn, fun _ ↦ hx⟩⟩
          · exact ⟨hne.symm, ⟨fun h ↦ False.elim (hyn h), fun h ↦ False.elim (h hx)⟩⟩
        · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
          obtain ⟨hx₁, hy₁⟩ := Finset.mem_product.mp h₁
          obtain ⟨hx₂, hy₂⟩ := Finset.mem_product.mp h₂
          have hyn₁ : y₁ ∉ S := (Finset.mem_sdiff.mp hy₁).2
          have hyn₂ : y₂ ∉ S := (Finset.mem_sdiff.mp hy₂).2
          split_ifs at heq with hlt₁ hlt₂ hlt₂
          · exact Prod.ext (congrArg OrderedPair.fst heq) (congrArg OrderedPair.snd heq)
          · have h : x₁ = y₂ := congrArg OrderedPair.fst heq
            exact False.elim (hyn₂ (h ▸ hx₁))
          · have h : y₁ = x₂ := congrArg OrderedPair.fst heq
            exact False.elim (hyn₁ (h.symm ▸ hx₂))
          · exact Prod.ext (congrArg OrderedPair.snd heq) (congrArg OrderedPair.fst heq)
        · intro e he
          rw [mem_cutEdges] at he
          by_cases h1 : e.fst ∈ S
          · have h2 : e.snd ∉ S := he.2.mp h1
            refine ⟨(e.fst, e.snd), Finset.mem_product.mpr
              ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩, ?_⟩
            simp [e.lt]
          · have h2 : e.snd ∈ S := by_contra fun hn ↦ h1 (he.2.mpr hn)
            refine ⟨(e.snd, e.fst), Finset.mem_product.mpr
              ⟨h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩, ?_⟩
            simp [not_lt_of_gt e.lt]
      rw [← hbij, Finset.card_product, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq]
    rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h | h | h
    · rw [h]
    · rw [h]; decide
    · rw [h]
  exact ⟨hconn, (isConnectivityCertificate_pos_iff _ _ _).mpr ⟨hconn, le_rfl, hconn⟩⟩

/-- Connected negative-instance non-vacuity witness: `C_4` is connected (`2`-edge-connected) but
not `3`-edge-connected, and `S = {0, 1}` with crossing edges `{(0, 3), (1, 2)}` is a valid
negative `3`-connectivity certificate. -/
theorem witness_negative_cycle4 :
    cycle4Graph.Connected ∧ ¬ cycle4Graph.IsEdgeConnected (3 : ℕ) ∧
      IsConnectivityCertificate cycle4Graph 3
        (.neg ({0, 1} : Finset (Fin 4))
          ({⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩} : Finset (OrderedPair 4))) := by
  have h01 : cycle4Graph.Adj 0 1 := Or.inl (by decide)
  have h12 : cycle4Graph.Adj 1 2 := Or.inl (by decide)
  have h23 : cycle4Graph.Adj 2 3 := Or.inl (by decide)
  have h30 : cycle4Graph.Adj 3 0 := Or.inl (by decide)
  have hconn : cycle4Graph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ x : Fin 4, cycle4Graph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h30.symm.reachable
    exact (h0 u).symm.trans (h0 v)
  let S : Finset (Fin 4) := {0, 1}
  let E : Finset (OrderedPair 4) := {⟨0, 3, by decide⟩, ⟨1, 2, by decide⟩}
  have hcut_eq : cutEdges cycle4Graph S = E := by
    ext ⟨a, b, hab⟩
    rw [mem_cutEdges]
    fin_cases a <;> fin_cases b <;>
      first | exact False.elim (not_lt_of_ge (by decide) hab) | simp_all [cycle4Graph, S, E]
  have hSnontriv : IsNonTrivialCut S := by
    refine ⟨⟨0, by simp [S]⟩, fun h ↦ ?_⟩
    have h2 : (2 : Fin 4) ∈ S := h ▸ Finset.mem_univ 2
    simp [S] at h2
  have hcardE : (cutEdges cycle4Graph S).card = 2 := by
    rw [hcut_eq]
    have hne : (⟨0, 3, by decide⟩ : OrderedPair 4) ≠ ⟨1, 2, by decide⟩ := by
      intro h
      have := congrArg OrderedPair.fst h
      simp at this
    exact Finset.card_pair hne
  have hnot3 : ¬ cycle4Graph.IsEdgeConnected (3 : ℕ) := by
    intro h3
    have hge := (isEdgeConnected_iff_forall_cutEdges cycle4Graph).mp h3 S hSnontriv
    omega
  refine ⟨hconn, hnot3, (isConnectivityCertificate_neg_iff _ _ _ _).mpr ?_⟩
  exact ⟨hnot3, hSnontriv, by change (cutEdges cycle4Graph S).card < 3; omega, hcut_eq.symm⟩

/-- Disconnected negative-instance non-vacuity witness: `twoEdges4Graph` is disconnected and
`S = {0, 1}` with empty crossing edge set is a valid negative `1`-connectivity certificate. -/
theorem witness_negative_disconnected4 :
    ¬ twoEdges4Graph.Connected ∧
      IsConnectivityCertificate twoEdges4Graph 1 (.neg ({0, 1} : Finset (Fin 4)) ∅) := by
  let S : Finset (Fin 4) := {0, 1}
  have hSnontriv : IsNonTrivialCut S := by
    refine ⟨⟨0, by simp [S]⟩, fun h ↦ ?_⟩
    have h2 : (2 : Fin 4) ∈ S := h ▸ Finset.mem_univ 2
    simp [S] at h2
  have hcut_empty : cutEdges twoEdges4Graph S = ∅ := by
    ext ⟨a, b, hab⟩
    rw [mem_cutEdges]
    fin_cases a <;> fin_cases b <;>
      first | exact False.elim (not_lt_of_ge (by decide) hab) | simp_all [twoEdges4Graph, S]
  have hnot1 : ¬ twoEdges4Graph.IsEdgeConnected (1 : ℕ) := by
    intro h1
    have hge := (isEdgeConnected_iff_forall_cutEdges twoEdges4Graph).mp h1 S hSnontriv
    rw [hcut_empty, Finset.card_empty] at hge
    omega
  have hnc : ¬ twoEdges4Graph.Connected := by
    intro hc
    obtain ⟨w⟩ := hc.preconnected 0 2
    have hstay : ∀ {x y : Fin 4}, twoEdges4Graph.Walk x y → x ∈ S → y ∈ S := by
      intro x y p hx
      induction p with
      | nil => exact hx
      | @cons a b c hab _ ih =>
        apply ih
        fin_cases a <;> fin_cases b <;> simp_all [twoEdges4Graph, S]
    have h2 : (2 : Fin 4) ∈ S := hstay w (by simp [S])
    simp [S] at h2
  refine ⟨hnc, (isConnectivityCertificate_neg_iff _ _ _ _).mpr ?_⟩
  exact ⟨hnot1, hSnontriv, by rw [hcut_empty]; decide, hcut_empty.symm⟩

/-- Valid dynamic graph stream non-vacuity witness containing both insertions (`isInsert = true`)
and a deletion (`isInsert = false`), reconstructing `cycle4Graph` as `streamGraph s`. -/
theorem witness_valid_dynamic_stream :
    ∃ s : List (GraphStreamUpdate 4),
      (∃ u ∈ s, u.isInsert = true) ∧ (∃ u ∈ s, u.isInsert = false) ∧
      IsValidGraphStream s ∧ streamGraph s = cycle4Graph := by
  let e01 : OrderedPair 4 := ⟨0, 1, by decide⟩
  let e02 : OrderedPair 4 := ⟨0, 2, by decide⟩
  let e12 : OrderedPair 4 := ⟨1, 2, by decide⟩
  let e23 : OrderedPair 4 := ⟨2, 3, by decide⟩
  let e03 : OrderedPair 4 := ⟨0, 3, by decide⟩
  let s : List (GraphStreamUpdate 4) :=
    [⟨e01, true⟩, ⟨e02, true⟩, ⟨e02, false⟩, ⟨e12, true⟩, ⟨e23, true⟩, ⟨e03, true⟩]
  have hcount : ∀ e : OrderedPair 4,
      edgeCount s e =
        (if e01 = e then (1 : ℤ) else 0) + (if e12 = e then 1 else 0) +
          (if e23 = e then 1 else 0) + (if e03 = e then 1 else 0) := by
    intro e
    simp only [s, edgeCount_cons, edgeCount_nil, GraphStreamUpdate.sign_true,
      GraphStreamUpdate.sign_false]
    by_cases h02 : e02 = e <;> simp [h02] <;> ring
  refine ⟨s, ⟨⟨e01, true⟩, by simp [s], rfl⟩, ⟨⟨e02, false⟩, by simp [s], rfl⟩, ?_, ?_⟩
  · intro ⟨a, b, hab⟩
    rw [hcount]
    fin_cases a <;> fin_cases b <;>
      first | exact False.elim (not_lt_of_ge (by decide) hab) |
        simp [e01, e12, e23, e03, OrderedPair.ext_iff]
  · ext u v
    rcases eq_or_ne u v with rfl | hne
    · simp [cycle4Graph]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [streamGraph_adj_iff s ⟨u, v, hlt⟩, hcount]
        fin_cases u <;> fin_cases v <;>
          first | exact False.elim (not_lt_of_ge (by decide) hlt) |
            simp [cycle4Graph, e01, e12, e23, e03, OrderedPair.ext_iff]
      · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := cycle4Graph),
          streamGraph_adj_iff s ⟨v, u, hgt⟩, hcount]
        fin_cases u <;> fin_cases v <;>
          first | exact False.elim (not_lt_of_ge (by decide) hgt) |
            simp [cycle4Graph, e01, e12, e23, e03, OrderedPair.ext_iff]

/-- Non-vacuity witness for `SupportFind` (Definition 2.1): a vector `x : Fin 4 → ℤ` of support
size `3` and a valid `k = 2` support answer `{0, 2}`. -/
theorem witness_support_find :
    ∃ (x : Fin 4 → ℤ) (ans : Finset (Fin 4)),
      (vectorSupport x).card = 3 ∧ IsSupportFindAnswer 2 x ans := by
  let x : Fin 4 → ℤ := fun i ↦ if i = 1 then 0 else (i.val : ℤ) + 1
  let ans : Finset (Fin 4) := {0, 2}
  have hsupp : vectorSupport x = {0, 2, 3} := by
    ext i
    rw [mem_vectorSupport]
    fin_cases i <;> simp [x]
  refine ⟨x, ans, by rw [hsupp]; decide, (isSupportFindAnswer_iff 2 x ans).mpr ?_⟩
  rw [hsupp]
  refine ⟨?_, by decide⟩
  intro i hi
  simp only [ans, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> decide

end Papers.arxiv_2510_16336
