module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merav Parter, Elad Tzalik, "Connectivity
   Certificate against Bounded-Degree Faults: Simpler, Better and Supporting Vertex Faults",
   arXiv:2411.11054, https://arxiv.org/abs/2411.11054. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2411_11054.Multigraph
public import Papers.arxiv_2411_11054.UpperBound

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for EFD Connectivity Certificates (Theorem 1.4) and Witnesses

Formalizes Theorem 1.4 (`thm:lb-fMFD`, `main.tex:241-243`, proved in Section 3,
`main.tex:428-442`) of Parter and Tzalik (`arXiv:2411.11054`), together with non-degenerate
intended-domain witnesses for the main structures and theorems.

## Main definitions

* `hypercubeBlowup d f`: the `f`-blowup of the `d`-dimensional hypercube `Q_d` (replacing each
  vertex by `f` copies and each edge by an `f × f` biclique, `main.tex:429`), built directly on
  `SimpleGraph.hypercubeGraph d` from `PaperLib`.

## Main results

* `card_edgeFinset_hypercubeBlowup`: exact edge count `f ^ 2 * (d * 2 ^ (d - 1))`.
* `eq_of_isEFDCertificate_hypercubeBlowup`: `hypercubeBlowup d f` admits no proper `f`-EFD
  connectivity certificate (`main.tex:431-436`).
* `exists_efdCertificate_lower_bound` and `exists_efdCertificate_lower_bound_omega`: Theorem 1.4
  (`thm:lb-fMFD`, `main.tex:241-243`) — for every `n > f ≥ 1`, there exists an `n`-vertex simple
  graph `G*` such that every `f`-EFD (hence every `f`-MFD) certificate has at least
  `(1 / 8) * f * n * log₂(n / f)` edges.
-/

public section

namespace Papers.arxiv_2411_11054

open scoped Graph

/-! ### Blown-up hypercube `G_f` (`main.tex:429`) -/

/-- The `f`-blowup of the `d`-dimensional hypercube `Q_d` (`main.tex:429`): each vertex of
`SimpleGraph.hypercubeGraph d` is replaced by `f` copies, and each edge by an `f × f` biclique. -/
@[nolint defsWithUnderscore]
def hypercubeBlowup (d f : ℕ) : SimpleGraph ((Fin d → Bool) × Fin f) :=
  (SimpleGraph.hypercubeGraph d).comap Prod.fst

theorem hypercubeBlowup_adj {d f : ℕ} {x y : (Fin d → Bool) × Fin f} :
    (hypercubeBlowup d f).Adj x y ↔ (SimpleGraph.hypercubeGraph d).Adj x.1 y.1 := by rfl

/-- Exact edge count of `hypercubeBlowup d f`: `f ^ 2 * (d * 2 ^ (d - 1))`. -/
theorem card_edgeFinset_hypercubeBlowup (d f : ℕ) :
    Nat.card (hypercubeBlowup d f).edgeSet = f ^ 2 * (d * 2 ^ (d - 1)) := by
  classical
  have hnc : Nat.card (hypercubeBlowup d f).edgeSet = (hypercubeBlowup d f).edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hnc]
  have hdeg : ∀ x : (Fin d → Bool) × Fin f, (hypercubeBlowup d f).degree x = d * f := by
    intro ⟨v, i⟩
    have hnf : (hypercubeBlowup d f).neighborFinset (v, i) =
        (SimpleGraph.hypercubeGraph d).neighborFinset v ×ˢ (Finset.univ : Finset (Fin f)) := by
      ext ⟨u, j⟩
      simp [SimpleGraph.mem_neighborFinset, hypercubeBlowup_adj]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.degree_hypercubeGraph]
  have htwo : 2 * (hypercubeBlowup d f).edgeFinset.card = 2 ^ d * f * (d * f) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  rcases d with _ | m
  · simp at htwo ⊢
    omega
  · simp only [Nat.add_sub_cancel]
    have hpow : 2 ^ (m + 1) * f * ((m + 1) * f) = 2 * (f ^ 2 * ((m + 1) * 2 ^ m)) := by ring
    omega

/-- Key lower-bound lemma (`main.tex:431-436`): `hypercubeBlowup d f` has no proper `f`-EFD
connectivity certificate. -/
theorem eq_of_isEFDCertificate_hypercubeBlowup {d f : ℕ}
    {H : SimpleGraph ((Fin d → Bool) × Fin f)}
    (hH : IsEFDCertificate (hypercubeBlowup d f) H f) :
    H = hypercubeBlowup d f := by
  classical
  rw [isEFDCertificate_iff] at hH
  refine le_antisymm hH.1 ?_
  rintro ⟨v, i⟩ ⟨u, j⟩ huv
  have hvu : (SimpleGraph.hypercubeGraph d).Adj v u := huv
  obtain ⟨k, hvk, hother⟩ := SimpleGraph.hypercubeGraph_adj.mp hvu
  let Mk : Set (Sym2 ((Fin d → Bool) × Fin f)) :=
    {e ∈ (hypercubeBlowup d f).edgeSet |
      ∃ x y : (Fin d → Bool) × Fin f, e = s(x, y) ∧ x.1 k ≠ y.1 k}
  let F : Set (Sym2 ((Fin d → Bool) × Fin f)) := Mk \ {s((v, i), (u, j))}
  have hFG : F ⊆ (hypercubeBlowup d f).edgeSet := fun _ he ↦ he.1.1
  have hFdeg : ∀ z : (Fin d → Bool) × Fin f, {w | s(z, w) ∈ F}.encard ≤ f := by
    rintro ⟨x, a⟩
    let x' : Fin d → Bool := Function.update x k (!x k)
    have hsub : {w : (Fin d → Bool) × Fin f | s((x, a), w) ∈ F} ⊆
        Set.range (fun b : Fin f ↦ (x', b)) := by
      rintro ⟨y, b⟩ hmem
      refine ⟨b, ?_⟩
      obtain ⟨⟨hadj_mem, p, q, hpq, hpqk⟩, _⟩ := hmem
      have hadj_xy : (SimpleGraph.hypercubeGraph d).Adj x y := by
        simpa only [SimpleGraph.mem_edgeSet, hypercubeBlowup_adj] using hadj_mem
      have hxk_ne : x k ≠ y k := by
        rw [Sym2.eq_iff] at hpq
        rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpqk
        · exact hpqk.symm
      obtain ⟨r, hxr, hxr_other⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj_xy
      have hrk : r = k := by
        by_contra hne
        exact hxk_ne (hxr_other k (Ne.symm hne))
      subst hrk
      have hy_eq : y = x' := by
        funext t
        by_cases ht : t = r
        · subst ht
          simp only [x', Function.update_self]
          cases hx : x t <;> cases hy : y t <;> simp_all
        · simp only [x', Function.update_of_ne ht]
          exact (hxr_other t ht).symm
      rw [hy_eq]
    calc
      {w : (Fin d → Bool) × Fin f | s((x, a), w) ∈ F}.encard
        ≤ (Set.range (fun b : Fin f ↦ (x', b))).encard := Set.encard_le_encard hsub
      _ ≤ (Set.univ : Set (Fin f)).encard := by
          rw [← Set.image_univ]
          exact Set.encard_image_le _ _
      _ = (f : ℕ∞) := by
          rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hreachG : ((hypercubeBlowup d f).deleteEdges F).Reachable (v, i) (u, j) := by
    have hadj : ((hypercubeBlowup d f).deleteEdges F).Adj (v, i) (u, j) := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huv, fun h ↦ h.2 rfl⟩
    exact hadj.reachable
  by_contra hnotH
  have hreachH : (H.deleteEdges F).Reachable (v, i) (u, j) :=
    (hH.2 F hFG hFdeg (v, i) (u, j)).mpr hreachG
  have hle_cut : H.deleteEdges F ≤ (hypercubeBlowup d f).deleteEdges Mk := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
    refine ⟨hH.1 hxy.1, fun hMk ↦ ?_⟩
    by_cases hEq : s(x, y) = s((v, i), (u, j))
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnotH hxy.1
      · exact hnotH hxy.1.symm
    · exact hxy.2 ⟨hMk, hEq⟩
  have hreach_cut : ((hypercubeBlowup d f).deleteEdges Mk).Reachable (v, i) (u, j) :=
    hreachH.mono hle_cut
  obtain ⟨p⟩ := hreach_cut
  have hinv : ∀ {a b : (Fin d → Bool) × Fin f},
      ((hypercubeBlowup d f).deleteEdges Mk).Walk a b → a.1 k = b.1 k := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [SimpleGraph.deleteEdges_adj] at hab
      have hsame : a.1 k = b.1 k := by
        by_contra hdiff
        exact hab.2 ⟨hab.1, a, b, rfl, hdiff⟩
      exact hsame.trans ih
  exact hvk (hinv p)

/-! ### Padding embeddings into `Fin n` -/

/-- Embed any simple graph `G` on `α` into `β` along an injection `emb : α ↪ β`, leaving vertices
outside `range emb` isolated. -/
@[nolint defsWithUnderscore]
def embedGraph {α β : Type*} (G : SimpleGraph α) (emb : α ↪ β) : SimpleGraph β where
  Adj u v := ∃ x y : α, emb x = u ∧ emb y = v ∧ G.Adj x y
  symm := ⟨fun _ _ ⟨x, y, hx, hy, hxy⟩ ↦ ⟨y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hx, hy, hxy⟩ ↦ hxy.ne (emb.injective (hx.trans hy.symm))⟩

private theorem card_edgeSet_embedGraph {α β : Type*} [Finite α] [Finite β]
    (G : SimpleGraph α) (emb : α ↪ β) :
    Nat.card (embedGraph G emb).edgeSet = Nat.card G.edgeSet := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map emb e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      have hmap : Sym2.map emb s(x, y) = s(emb x, emb y) := rfl
      rw [hmap, SimpleGraph.mem_edgeFinset]
      exact ⟨x, y, rfl, rfl, hxy⟩
  · intro e₁ _ e₂ _ hEq
    exact Sym2.map.injective emb.injective hEq
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (embedGraph G emb).Adj u v := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      obtain ⟨x, y, hx, hy, hxy⟩ := huv
      refine ⟨s(x, y), ?_, ?_⟩
      · simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hxy
      · change s(emb x, emb y) = s(u, v)
        rw [hx, hy]

private theorem isEFDCertificate_comap_embedGraph {α β : Type*} {G : SimpleGraph α}
    (emb : α ↪ β) {H : SimpleGraph β} {f : ℕ}
    (hH : IsEFDCertificate (embedGraph G emb) H f) :
    IsEFDCertificate G (H.comap emb) f := by
  rw [isEFDCertificate_iff] at hH ⊢
  refine ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, b, ha, hb, hab⟩ := hH.1 hxy
    rw [← emb.injective ha, ← emb.injective hb]
    exact hab
  · intro F hFG hdeg u v
    let F' : Set (Sym2 β) := Sym2.map emb '' F
    have hF'G : F' ⊆ (embedGraph G emb).edgeSet := by
      rintro _ ⟨e, heF, rfl⟩
      have heG : e ∈ G.edgeSet := hFG heF
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := by simpa only [SimpleGraph.mem_edgeSet] using heG
        change (embedGraph G emb).Adj (emb x) (emb y)
        exact ⟨x, y, rfl, rfl, hxy⟩
    have hF'deg : ∀ w : β, {z : β | s(w, z) ∈ F'}.encard ≤ f := by
      intro w
      by_cases hw : ∃ x : α, emb x = w
      · obtain ⟨x, rfl⟩ := hw
        have hsub : {z : β | s(emb x, z) ∈ F'} ⊆ emb '' {y : α | s(x, y) ∈ F} := by
          rintro z ⟨e, heF, hmap⟩
          induction e using Sym2.ind with
          | _ a b =>
            change s(emb a, emb b) = s(emb x, z) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨hax, hbz⟩ | ⟨haz, hbx⟩
            · have hxa : x = a := emb.injective hax.symm
              exact ⟨b, hxa ▸ heF, hbz⟩
            · have hxb : x = b := emb.injective hbx.symm
              exact ⟨a, by simpa [Sym2.eq_swap, hxb] using heF, haz⟩
        calc
          {z : β | s(emb x, z) ∈ F'}.encard
            ≤ (emb '' {y : α | s(x, y) ∈ F}).encard := Set.encard_le_encard hsub
          _ ≤ {y : α | s(x, y) ∈ F}.encard := Set.encard_image_le _ _
          _ ≤ f := hdeg x
      · have hempty : {z : β | s(w, z) ∈ F'} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨e, _, hmap⟩
          induction e using Sym2.ind with
          | _ a b =>
            change s(emb a, emb b) = s(w, z) at hmap
            rw [Sym2.eq_iff] at hmap
            rcases hmap with ⟨ha, _⟩ | ⟨_, hb⟩
            · exact hw ⟨a, ha⟩
            · exact hw ⟨b, hb⟩
        simp [hempty]
    have hreach_eq := hH.2 F' hF'G hF'deg (emb u) (emb v)
    have hmap_in_F' : ∀ x y : α, s(emb x, emb y) ∈ F' ↔ s(x, y) ∈ F := by
      intro x y
      constructor
      · rintro ⟨e, heF, hmap⟩
        have heq : e = s(x, y) := Sym2.map.injective emb.injective hmap
        exact heq ▸ heF
      · intro hxy
        exact ⟨s(x, y), hxy, rfl⟩
    have hwalkH_to : ((H.comap emb).deleteEdges F).Reachable u v →
        (H.deleteEdges F').Reachable (emb u) (emb v) := by
      clear hreach_eq
      rintro ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        rw [SimpleGraph.deleteEdges_adj] at hxy
        have hadj : (H.deleteEdges F').Adj (emb x) (emb y) := by
          rw [SimpleGraph.deleteEdges_adj, hmap_in_F']
          exact ⟨hxy.1, hxy.2⟩
        exact hadj.reachable.trans ih
    have hwalkH_from : (H.deleteEdges F').Reachable (emb u) (emb v) →
        ((H.comap emb).deleteEdges F).Reachable u v := by
      rintro ⟨p⟩
      have hwalk : ∀ {w₁ w₂ : β} (q : (H.deleteEdges F').Walk w₁ w₂),
          ∀ x y : α, w₁ = emb x → w₂ = emb y → ((H.comap emb).deleteEdges F).Reachable x y := by
        intro w₁ w₂ q
        induction q with
        | nil =>
          intro x y hx hy
          have hxy : x = y := emb.injective (hx.symm.trans hy)
          subst hxy
          exact SimpleGraph.Reachable.refl _
        | @cons w₁ w₂ w₃ hw rest ih =>
          intro x y hx hy
          rw [SimpleGraph.deleteEdges_adj] at hw
          obtain ⟨a, b, ha, hb, _⟩ := hH.1 hw.1
          have hax : a = x := emb.injective (ha.trans hx)
          subst hax
          have hstep : ((H.comap emb).deleteEdges F).Adj a b := by
            rw [SimpleGraph.deleteEdges_adj, ← hmap_in_F']
            exact ⟨by simpa [ha, hb] using hw.1, by simpa [ha, hb] using hw.2⟩
          exact hstep.reachable.trans (ih b y hb.symm hy)
      exact hwalk p u v rfl rfl
    have hwalkG_to : (G.deleteEdges F).Reachable u v →
        ((embedGraph G emb).deleteEdges F').Reachable (emb u) (emb v) := by
      clear hreach_eq hwalkH_to hwalkH_from
      rintro ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        rw [SimpleGraph.deleteEdges_adj] at hxy
        have hadj : ((embedGraph G emb).deleteEdges F').Adj (emb x) (emb y) := by
          rw [SimpleGraph.deleteEdges_adj, hmap_in_F']
          exact ⟨⟨x, y, rfl, rfl, hxy.1⟩, hxy.2⟩
        exact hadj.reachable.trans ih
    have hwalkG_from : ((embedGraph G emb).deleteEdges F').Reachable (emb u) (emb v) →
        (G.deleteEdges F).Reachable u v := by
      rintro ⟨p⟩
      have hwalk : ∀ {w₁ w₂ : β} (q : ((embedGraph G emb).deleteEdges F').Walk w₁ w₂),
          ∀ x y : α, w₁ = emb x → w₂ = emb y → (G.deleteEdges F).Reachable x y := by
        intro w₁ w₂ q
        induction q with
        | nil =>
          intro x y hx hy
          have hxy : x = y := emb.injective (hx.symm.trans hy)
          subst hxy
          exact SimpleGraph.Reachable.refl _
        | @cons w₁ w₂ w₃ hw rest ih =>
          intro x y hx hy
          rw [SimpleGraph.deleteEdges_adj] at hw
          obtain ⟨a, b, ha, hb, hab⟩ := hw.1
          have hax : a = x := emb.injective (ha.trans hx)
          subst hax
          have hstep : (G.deleteEdges F).Adj a b := by
            rw [SimpleGraph.deleteEdges_adj, ← hmap_in_F']
            exact ⟨hab, by simpa [ha, hb] using hw.2⟩
          exact hstep.reachable.trans (ih b y hb.symm hy)
      exact hwalk p u v rfl rfl
    exact ⟨fun h ↦ hwalkG_from (hreach_eq.mp (hwalkH_to h)),
      fun h ↦ hwalkH_from (hreach_eq.mpr (hwalkG_to h))⟩

private theorem eq_embedGraph_of_comap_eq {α β : Type*} {G : SimpleGraph α} (emb : α ↪ β)
    {H : SimpleGraph β} (hHG : H ≤ embedGraph G emb) (hcomap : H.comap emb = G) :
    H = embedGraph G emb := by
  refine le_antisymm hHG ?_
  intro u v huv
  obtain ⟨x, y, rfl, rfl, hxy⟩ := huv
  rw [← hcomap] at hxy
  exact hxy

/-! ### Theorem 1.4 (`thm:lb-fMFD`, `main.tex:241-243`): Lower bound for EFD certificates -/

/-- Theorem 1.4 (`thm:lb-fMFD`, `main.tex:241-243`): for every `n > f ≥ 1`, there exists an
`n`-vertex simple graph `G*` such that any `f`-EFD connectivity certificate `H` for `G*` has at
least `(1 / 8) * f * n * log₂(n / f)` edges. -/
theorem exists_efdCertificate_lower_bound {n f : ℕ} (hf : 1 ≤ f) (hn : f < n) :
    ∃ G : SimpleGraph (Fin n),
      ∀ H : SimpleGraph (Fin n), IsEFDCertificate G H f →
        (1 / 8 : ℝ) * (f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f) ≤ Nat.card H.edgeSet := by
  classical
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  by_cases h2f : 2 * f ≤ n
  · -- Regime `n ≥ 2 * f`: padded blown-up hypercube `G_f` (`main.tex:429-436`).
    let d : ℕ := Nat.log 2 (n / f)
    have hq2 : 2 ≤ n / f := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hd1 : 1 ≤ d := Nat.le_log_of_pow_le (by norm_num) (by simpa using hq2)
    have hpow_le_q : 2 ^ d ≤ n / f := Nat.pow_log_le_self 2 (by omega)
    have hcard_le : Fintype.card ((Fin d → Bool) × Fin f) ≤ n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin]
      exact (Nat.mul_le_mul_right f hpow_le_q).trans (Nat.div_mul_le_self n f)
    let emb : ((Fin d → Bool) × Fin f) ↪ Fin n :=
      (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard_le)
    let G := embedGraph (hypercubeBlowup d f) emb
    refine ⟨G, fun H hH ↦ ?_⟩
    have hcomap : H.comap emb = hypercubeBlowup d f :=
      eq_of_isEFDCertificate_hypercubeBlowup (isEFDCertificate_comap_embedGraph emb hH)
    have hHeq : H = G := eq_embedGraph_of_comap_eq emb (isEFDCertificate_iff.mp hH).1 hcomap
    rw [hHeq, card_edgeSet_embedGraph, card_edgeFinset_hypercubeBlowup]
    -- Show `(1 / 8) * f * n * log₂(n / f) ≤ f^2 * d * 2^(d - 1)`.
    have hq_lt : n / f < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / f)
    have hn_lt_mul : n < 2 ^ (d + 1) * f := by
      have h1 : n / f + 1 ≤ 2 ^ (d + 1) := hq_lt
      have h2 : n < (n / f + 1) * f := by
        have hrem := Nat.div_add_mod n f
        have hmod : n % f < f := Nat.mod_lt n (by omega)
        nlinarith
      exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right f h1)
    have hratio_le : (n : ℝ) / f ≤ (2 : ℝ) ^ (d + 1) := by
      rw [div_le_iff₀ hf_pos]
      have hR : (n : ℝ) ≤ ((2 ^ (d + 1) * f : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt hn_lt_mul
      simpa [Nat.cast_mul, Nat.cast_pow] using hR
    have hpow_eq : (2 : ℝ) ^ (d + 1) = 4 * (2 : ℝ) ^ (d - 1) := by
      have hd_eq : d + 1 = (d - 1) + 2 := by omega
      rw [hd_eq, pow_add]
      ring
    have hratio_4 : (n : ℝ) / f ≤ 4 * (2 : ℝ) ^ (d - 1) := hpow_eq ▸ hratio_le
    have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) / f := by
      rw [one_le_div hf_pos]
      exact_mod_cast Nat.le_of_lt hn
    have hlog_le : Real.logb 2 ((n : ℝ) / f) ≤ 2 * (d : ℝ) := by
      calc
        Real.logb 2 ((n : ℝ) / f)
          ≤ Real.logb 2 ((2 : ℝ) ^ (d + 1)) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) hratio_le
        _ = ((d + 1 : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 (d + 1)
        _ = (d : ℝ) + 1 := by rw [Real.logb_self_eq_one (by norm_num)]; push_cast; ring
        _ ≤ 2 * (d : ℝ) := by
            have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
            linarith
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / f) := Real.logb_nonneg (by norm_num) hratio_ge1
    have hprod : ((n : ℝ) / f) * Real.logb 2 ((n : ℝ) / f) ≤ 8 * ((d : ℝ) * (2 : ℝ) ^ (d - 1)) := by
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by positivity
      nlinarith
    have hmul_f2 : (f : ℝ) ^ 2 * (((n : ℝ) / f) * Real.logb 2 ((n : ℝ) / f)) ≤
        (f : ℝ) ^ 2 * (8 * ((d : ℝ) * (2 : ℝ) ^ (d - 1))) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    have hlhs : (f : ℝ) ^ 2 * (((n : ℝ) / f) * Real.logb 2 ((n : ℝ) / f)) =
        (f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f) := by
      field_simp
    have hcast : ((f ^ 2 * (d * 2 ^ (d - 1)) : ℕ) : ℝ) =
        (f : ℝ) ^ 2 * ((d : ℝ) * (2 : ℝ) ^ (d - 1)) := by
      push_cast
      ring
    rw [hcast]
    linarith
  · -- Regime `f < n < 2 * f`: padded complete graph `K_{f + 1}` on `Fin n`.
    have hn_lt_2f : n < 2 * f := Nat.lt_of_not_ge h2f
    have hle_n : f + 1 ≤ n := hn
    let emb : Fin (f + 1) ↪ Fin n := Fin.castLEEmb hle_n
    let G := embedGraph (⊤ : SimpleGraph (Fin (f + 1))) emb
    refine ⟨G, fun H hH ↦ ?_⟩
    have hcomap : H.comap emb = ⊤ :=
      eq_top_of_isEFDCertificate_top hf (by omega) (isEFDCertificate_comap_embedGraph emb hH)
    have hHeq : H = G := eq_embedGraph_of_comap_eq emb (isEFDCertificate_iff.mp hH).1 hcomap
    rw [hHeq, card_edgeSet_embedGraph]
    have hcard_top : Nat.card (⊤ : SimpleGraph (Fin (f + 1))).edgeSet = (f + 1) * f / 2 := by
      rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
        Nat.add_sub_cancel]
    have hcardR : (Nat.card (⊤ : SimpleGraph (Fin (f + 1))).edgeSet : ℝ) =
        ((f : ℝ) + 1) * (f : ℝ) / 2 := by
      rw [hcard_top]
      have heven : 2 ∣ (f + 1) * f := by
        simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (f + 1)).two_dvd
      have hmul : 2 * ((f + 1) * f / 2) = (f + 1) * f := Nat.mul_div_cancel' heven
      have hmulR : (2 : ℝ) * (((f + 1) * f / 2 : ℕ) : ℝ) = ((f : ℝ) + 1) * (f : ℝ) := by
        exact_mod_cast hmul
      linarith
    have hratio_le2 : (n : ℝ) / f ≤ 2 := by
      rw [div_le_iff₀ hf_pos]
      exact_mod_cast Nat.le_of_lt hn_lt_2f
    have hratio_pos : 0 < (n : ℝ) / f := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      positivity
    have hlog_le1 : Real.logb 2 ((n : ℝ) / f) ≤ 1 := by
      calc
        Real.logb 2 ((n : ℝ) / f)
          ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) hratio_pos hratio_le2
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    have hn_le_2f : (n : ℝ) ≤ 2 * (f : ℝ) := by exact_mod_cast Nat.le_of_lt hn_lt_2f
    have hfn_nn : (0 : ℝ) ≤ (f : ℝ) * (n : ℝ) := by positivity
    rw [hcardR]
    nlinarith

/-- Big-`Ω` form of Theorem 1.4 (`thm:lb-fMFD`, `main.tex:241-243`): there exists an absolute
constant `c > 0` such that for every `n > f ≥ 1`, there is an `n`-vertex simple graph `G*` whose
every `f`-EFD connectivity certificate has at least `c * f * n * log₂(n / f)` edges. -/
theorem exists_efdCertificate_lower_bound_omega :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n f : ℕ), 1 ≤ f → f < n →
        ∃ G : SimpleGraph (Fin n),
          ∀ H : SimpleGraph (Fin n), IsEFDCertificate G H f →
            c * (f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f) ≤ Nat.card H.edgeSet :=
  ⟨1 / 8, by norm_num, fun _ _ hf hn ↦ exists_efdCertificate_lower_bound hf hn⟩

/-! ### Non-degenerate intended-domain witnesses -/

/-- Non-vacuity witness for simple-graph MFD certificates and blocking sets: the complete graph
`K_4` admits a `1`-MFD connectivity certificate produced by Algorithm 1 together with a `1`-MFD
blocking set whose edge count satisfies the Theorem 1.3 bound. -/
theorem witness_complete_four_mfdCertificate :
    ∃ (H : SimpleGraph (Fin 4)) (B : ConnectivityBlockingSet H),
      IsMFDCertificate (⊤ : SimpleGraph (Fin 4)) H 1 ∧
      B.IsMFD 1 ∧
      (Nat.card H.edgeSet : ℝ) ≤ 20 * min ((1 : ℝ) * 4 * Real.logb 2 (4 / 1)) (4 ^ 2) := by
  classical
  let G : SimpleGraph (Fin 4) := ⊤
  let edges : List (Sym2 (Fin 4)) := G.edgeFinset.toList
  have hnodup : edges.Nodup := Finset.nodup_toList _
  have hedges : ∀ e, e ∈ edges ↔ e ∈ G.edgeSet := fun e ↦ by simp [edges]
  let H := ftGreedyMFDCertificate G 1 edges
  have hcert : IsMFDCertificate G H 1 := isMFDCertificate_ftGreedyMFDCertificate hnodup hedges
  obtain ⟨B, hB, _⟩ := ftGreedyMFDCertificate_has_mfdBlockingSet (f := 1) hnodup hedges
  have h1 : (Nat.card H.edgeSet : ℝ) ≤ 20 * ((1 : ℝ) * 4 * Real.logb 2 (4 / 1)) := by
    have h := card_edgeSet_le_of_mfdBlockingSet_of_two_mul_le (f := 1) (by omega)
      (by simp) B hB
    simpa [H, mul_assoc] using h
  have h2 : (Nat.card H.edgeSet : ℝ) ≤ 20 * (4 ^ 2 : ℝ) := by
    have hle : H.edgeFinset.card ≤ 16 := by
      have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono (isMFDCertificate_iff.mp hcert).1 he
      have htop : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
        decide
      exact (Finset.card_le_card hsub).trans (by omega)
    have hnc : Nat.card H.edgeSet = H.edgeFinset.card := by
      rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hnc]
    have hleR : (H.edgeFinset.card : ℝ) ≤ 16 := by exact_mod_cast hle
    linarith
  refine ⟨H, B, hcert, hB, ?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min h1 h2

/-- Non-vacuity witness for the blown-up hypercube lower bound: `hypercubeBlowup 2 2` has `16`
edges and admits no proper `2`-EFD connectivity certificate. -/
theorem witness_hypercubeBlowup_two_two :
    Nat.card (hypercubeBlowup 2 2).edgeSet = 16 ∧
      ∀ H : SimpleGraph ((Fin 2 → Bool) × Fin 2),
        IsEFDCertificate (hypercubeBlowup 2 2) H 2 → H = hypercubeBlowup 2 2 := by
  refine ⟨?_, fun _ hH ↦ eq_of_isEFDCertificate_hypercubeBlowup hH⟩
  rw [card_edgeFinset_hypercubeBlowup]
  norm_num

/-- Non-vacuity witness for the multigraph lower bound: `multigraphHypercube 4 2` is a loopless
`4`-vertex multigraph with `8` edges whose every `2`-EFD certificate retains all `8` edges. -/
theorem witness_multigraphHypercube_four_two :
    (multigraphHypercube 4 2).Loopless ∧
      Nat.card E(multigraphHypercube 4 2) = 8 ∧
      ∀ H : Graph (Fin 4) (Sym2 (Fin 4) × Fin 2),
        IsMultigraphEFDCertificate (multigraphHypercube 4 2) H 2 → Nat.card E(H) = 8 := by
  have hcard : Nat.card E(multigraphHypercube 4 2) = 8 := by
    rw [card_edgeSet_multigraphHypercube (by omega)]
    have hlog : Nat.log 2 4 = 2 := by decide
    rw [hlog]
    norm_num
  refine ⟨multigraphHypercube_loopless 4 2, hcard, fun H hH ↦ ?_⟩
  rw [edgeSet_eq_of_isMultigraphEFDCertificate_multigraphHypercube (by omega) hH, hcard]

end Papers.arxiv_2411_11054
