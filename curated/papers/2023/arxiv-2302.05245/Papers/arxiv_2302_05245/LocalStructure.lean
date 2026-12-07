module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Count-min
   sketch with variable number of hash functions: an experimental study", arXiv:2302.05245,
   https://arxiv.org/abs/2302.05245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05245.TreeSurvival
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Probabilistic Structure of Mixed Hash Hypergraphs

This module provides a clean finite-space uniform probability API (`eventProb`) and proves the
three quantitative local-structure bounds for the uniform mixed hash hypergraph ensemble
`MixedHashMap V m₁ m₂ k₁ k₂`:
1. expected size and Markov tail bound on the radius-`r` edge ball `edgeBall`,
2. `O(1 / |V|)` upper bound on local witness cycles (`HasWitnessCycle`),
3. `O(1 / |V|)` upper bound on short vertex-to-vertex paths (`HasVertexPath`) between distinct
   vertices.

## Main definitions

- `Papers.arxiv_2302_05245.eventProb`: uniform probability of an event on a finite sample space.
- `Papers.arxiv_2302_05245.SlotIdx`, `Papers.arxiv_2302_05245.mixedHashEquivFun`,
  `Papers.arxiv_2302_05245.mkSlot`: flattened coordinate representation of `MixedHashMap`.

## Main results

- `Papers.arxiv_2302_05245.expect_card_edgeBall_le`: expected size bound on `edgeBall`.
- `Papers.arxiv_2302_05245.eventProb_card_edgeBall_gt_le`: Markov tail bound on `edgeBall`.
- `Papers.arxiv_2302_05245.eventProb_hasWitnessCycle_le`: `O(1 / |V|)` local cycle bound.
- `Papers.arxiv_2302_05245.eventProb_hasVertexPath_le`: `O(1 / |V|)` short-path bound.
-/

public section

namespace Papers.arxiv_2302_05245

open Finset
open scoped BigOperators

section EventProb

/-- Uniform probability of an event `P : Ω → Prop` on a finite sample space `Ω`. -/
noncomputable def eventProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical exact ((Finset.univ.filter P).dens : ℝ)

lemma eventProb_eq_dens {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    eventProb P = ((Finset.univ.filter P).dens : ℝ) := by
  unfold eventProb
  apply congrArg (fun s : Finset Ω => (s.dens : ℝ))
  ext ω
  simp

lemma eventProb_eq_card_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    eventProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [eventProb_eq_dens, Finset.nnratCast_dens]

lemma eventProb_eq_expect_boole {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    eventProb P = 𝔼 ω : Ω, if P ω then (1 : ℝ) else 0 := by
  rw [eventProb_eq_dens, Fintype.expect_boole]

lemma eventProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : 0 ≤ eventProb P := by
  classical
  rw [eventProb_eq_card_div]
  positivity

lemma eventProb_le_one {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : eventProb P ≤ 1 := by
  classical
  rw [eventProb_eq_dens]
  exact_mod_cast (Finset.dens_le_one (s := Finset.univ.filter P))

lemma eventProb_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    eventProb (fun _ : Ω => True) = 1 := by
  classical
  rw [eventProb_eq_dens]
  simp

lemma eventProb_false {Ω : Type*} [Fintype Ω] :
    eventProb (fun _ : Ω => False) = 0 := by
  classical
  rw [eventProb_eq_dens]
  simp

lemma eventProb_congr {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) :
    eventProb P = eventProb Q := by
  classical
  rw [eventProb_eq_dens, eventProb_eq_dens]
  apply congrArg (fun s : Finset Ω => (s.dens : ℝ))
  ext ω
  simp [h]

lemma eventProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    eventProb P ≤ eventProb Q := by
  classical
  rw [eventProb_eq_dens, eventProb_eq_dens]
  exact_mod_cast Finset.dens_le_dens fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ω (Finset.mem_filter.mp hω).2⟩

lemma eventProb_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    eventProb (fun ω => P ω ∨ Q ω) ≤ eventProb P + eventProb Q := by
  classical
  rw [eventProb_eq_dens, eventProb_eq_dens, eventProb_eq_dens]
  have hsub : (Finset.univ.filter fun ω => P ω ∨ Q ω) ⊆
      (Finset.univ.filter P) ∪ (Finset.univ.filter Q) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with hp | hq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  have h1 : ((Finset.univ.filter fun ω => P ω ∨ Q ω).dens : ℝ) ≤
      (((Finset.univ.filter P) ∪ (Finset.univ.filter Q)).dens : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub
  have h2 : (((Finset.univ.filter P) ∪ (Finset.univ.filter Q)).dens : ℝ) ≤
      ((Finset.univ.filter P).dens : ℝ) + ((Finset.univ.filter Q).dens : ℝ) := by
    exact_mod_cast Finset.dens_union_le (Finset.univ.filter P) (Finset.univ.filter Q)
  exact h1.trans h2

lemma eventProb_exists_mem_le {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (P : ι → Ω → Prop) :
    eventProb (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, eventProb (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eventProb_false]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hrew : eventProb (fun ω => ∃ i ∈ insert a t, P i ω) =
        eventProb (fun ω => P a ω ∨ ∃ i ∈ t, P i ω) := by
      apply eventProb_congr
      intro ω
      simp
    rw [hrew]
    exact (eventProb_or_le _ _).trans (by linarith)

lemma eventProb_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (P : ι → Ω → Prop) :
    eventProb (fun ω => ∃ i : ι, P i ω) ≤ ∑ i : ι, eventProb (P i) := by
  have hrew : eventProb (fun ω => ∃ i : ι, P i ω) =
      eventProb (fun ω => ∃ i ∈ (Finset.univ : Finset ι), P i ω) := by
    apply eventProb_congr
    intro ω
    simp
  rw [hrew]
  exact eventProb_exists_mem_le Finset.univ P

lemma eventProb_disjoint_exists {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (P : ι → Ω → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ ω, ¬ (P i ω ∧ P j ω)) :
    eventProb (fun ω => ∃ i ∈ s, P i ω) = ∑ i ∈ s, eventProb (P i) := by
  classical
  simp_rw [eventProb_eq_card_div]
  rw [← Finset.sum_div]
  congr 1
  have heq : (Finset.univ.filter fun ω => ∃ i ∈ s, P i ω) =
      s.biUnion (fun i => Finset.univ.filter (P i)) := by
    ext ω; simp
  rw [heq, Finset.card_biUnion]
  · simp
  · intro i hi j hj hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω h1 h2
    exact hdisj i hi j hj hij ω ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩

lemma eventProb_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    eventProb (fun ω => ¬ P ω) = 1 - eventProb P := by
  classical
  have hdisj : eventProb (fun ω => P ω ∨ ¬ P ω) = eventProb P + eventProb (fun ω => ¬ P ω) := by
    have h1 := eventProb_disjoint_exists (Finset.univ : Finset Bool)
      (fun b ω => if b then P ω else ¬ P ω) (by
        intro i _ j _ hij ω ⟨h1, h2⟩
        cases i <;> cases j
        · exact absurd rfl hij
        · exact h1 h2
        · exact h2 h1
        · exact absurd rfl hij)
    have h2 : eventProb (fun ω => ∃ i ∈ (Finset.univ : Finset Bool),
        if i then P ω else ¬ P ω) = eventProb (fun ω => P ω ∨ ¬ P ω) := by
      apply eventProb_congr
      intro ω
      simp [or_comm]
    rw [h2] at h1
    simpa [add_comm] using h1
  have htrue : eventProb (fun ω => P ω ∨ ¬ P ω) = 1 := by
    rw [eventProb_congr (Q := fun _ => True) (fun ω => by simp [em]), eventProb_true]
  linarith

lemma eventProb_equiv {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (e : Ω₁ ≃ Ω₂) (P : Ω₂ → Prop) :
    eventProb (fun ω => P (e ω)) = eventProb P := by
  classical
  rw [eventProb_eq_dens, eventProb_eq_dens]
  have hmap : (Finset.univ.filter fun ω => P (e ω)).map e.toEmbedding = Finset.univ.filter P := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
  have hdens := Finset.dens_map_equiv e (s := Finset.univ.filter fun ω => P (e ω))
  rw [hmap] at hdens
  exact_mod_cast hdens.symm

lemma eventProb_prod_eq_expect {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (P : Ω₁ × Ω₂ → Prop) :
    eventProb P = 𝔼 ω₁ : Ω₁, eventProb (fun ω₂ => P (ω₁, ω₂)) := by
  classical
  rw [eventProb_eq_expect_boole, Fintype.expect_prod_type]
  congr 1
  ext ω₁
  exact (eventProb_eq_expect_boole _).symm

lemma eventProb_prod_and {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P : Ω₁ → Prop) (Q : Ω₂ → Prop) :
    eventProb (fun p : Ω₁ × Ω₂ => P p.1 ∧ Q p.2) = eventProb P * eventProb Q := by
  classical
  rw [eventProb_prod_eq_expect]
  have hcongr : ∀ ω₁ : Ω₁, eventProb (fun ω₂ : Ω₂ => P ω₁ ∧ Q ω₂) =
      (if P ω₁ then (1 : ℝ) else 0) * eventProb Q := by
    intro ω₁
    by_cases hp : P ω₁
    · simp only [hp, true_and, ↓reduceIte, one_mul]
    · simp only [hp, false_and, ↓reduceIte, zero_mul, eventProb_false]
  simp_rw [hcongr]
  rw [← Finset.expect_mul, ← eventProb_eq_expect_boole]

/-- Symmetric-difference stability: if `P` and `Q` agree outside an event `B`, then
`|eventProb P - eventProb Q| ≤ eventProb B`. -/
lemma eventProb_abs_sub_le_of_iff_of_not {Ω : Type*} [Fintype Ω] {P Q B : Ω → Prop}
    (h : ∀ ω, ¬ B ω → (P ω ↔ Q ω)) :
    |eventProb P - eventProb Q| ≤ eventProb B := by
  rw [abs_le]
  have h1 : eventProb P ≤ eventProb Q + eventProb B := by
    refine (eventProb_mono fun ω hp => ?_).trans (eventProb_or_le Q B)
    by_cases hb : B ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).mp hp)
  have h2 : eventProb Q ≤ eventProb P + eventProb B := by
    refine (eventProb_mono fun ω hq => ?_).trans (eventProb_or_le P B)
    by_cases hb : B ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).mpr hq)
  constructor <;> linarith

end EventProb

section ProbabilisticStructure

/-- Flattened slot index type for `MixedHashMap V m₁ m₂ k₁ k₂`. -/
abbrev SlotIdx (m₁ m₂ k₁ k₂ : ℕ) : Type :=
  (Fin m₁ × Fin k₁) ⊕ (Fin m₂ × Fin k₂)

/-- Equivalence between `MixedHashMap V m₁ m₂ k₁ k₂` and functions `SlotIdx m₁ m₂ k₁ k₂ → V`. -/
def mixedHashEquivFun (V : Type*) (m₁ m₂ k₁ k₂ : ℕ) :
    MixedHashMap V m₁ m₂ k₁ k₂ ≃ (SlotIdx m₁ m₂ k₁ k₂ → V) where
  toFun h := Sum.elim (fun p => h.1 p.1 p.2) (fun p => h.2 p.1 p.2)
  invFun g := (fun i a => g (Sum.inl (i, a)), fun j b => g (Sum.inr (j, b)))
  left_inv h := by rcases h with ⟨h₁, h₂⟩; rfl
  right_inv g := by funext s; cases s <;> rfl

/-- Extract the slot index in `SlotIdx` for edge `e : Fin m₁ ⊕ Fin m₂` and slot `a`. -/
def mkSlot {m₁ m₂ k₁ k₂ : ℕ} (e : Fin m₁ ⊕ Fin m₂) (a : Fin (mixedArity m₁ m₂ k₁ k₂ e)) :
    SlotIdx m₁ m₂ k₁ k₂ :=
  match e with
  | Sum.inl i => Sum.inl (i, a)
  | Sum.inr j => Sum.inr (j, a)

lemma mkSlot_edge_ne {m₁ m₂ k₁ k₂ : ℕ} {e₁ e₂ : Fin m₁ ⊕ Fin m₂} (hne : e₁ ≠ e₂)
    (a₁ : Fin (mixedArity m₁ m₂ k₁ k₂ e₁)) (a₂ : Fin (mixedArity m₁ m₂ k₁ k₂ e₂)) :
    mkSlot e₁ a₁ ≠ mkSlot e₂ a₂ := by
  cases e₁ <;> cases e₂ <;> intro h <;> cases h
  · exact hne rfl
  · exact hne rfl

lemma mkSlot_slot_ne {m₁ m₂ k₁ k₂ : ℕ} {e : Fin m₁ ⊕ Fin m₂}
    {a₁ a₂ : Fin (mixedArity m₁ m₂ k₁ k₂ e)} (hne : a₁ ≠ a₂) :
    mkSlot e a₁ ≠ mkSlot e a₂ := by
  cases e <;> intro h <;> cases h <;> exact hne rfl

lemma mem_toMultiHypergraph_inc_iff_slot {V : Type*} [Fintype V] {m₁ m₂ k₁ k₂ : ℕ}
    (h : MixedHashMap V m₁ m₂ k₁ k₂) {e : Fin m₁ ⊕ Fin m₂} {v : V} :
    v ∈ h.toMultiHypergraph.inc e ↔
      ∃ a : Fin (mixedArity m₁ m₂ k₁ k₂ e), mixedHashEquivFun V m₁ m₂ k₁ k₂ h (mkSlot e a) = v := by
  cases e with
  | inl i => exact h.mem_inc_inl_iff i v
  | inr j => exact h.mem_inc_inr_iff j v

/-- **Universal fresh-slot conditioning lemma**: if `P` and `target` are invariant under updating
coordinate `s : ι`, then requiring `g s = target g` multiplies `eventProb P` by `1 / |V|`. -/
private lemma eventProb_fresh_slot_eq {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [Nonempty V]
    {P : (ι → V) → Prop} {target : (ι → V) → V} (s : ι)
    (hP : ∀ g v, P (Function.update g s v) ↔ P g)
    (ht : ∀ g v, target (Function.update g s v) = target g) :
    eventProb (fun g : ι → V => P g ∧ g s = target g) =
      eventProb P / (Fintype.card V : ℝ) := by
  classical
  rw [eventProb_eq_expect_boole, eventProb_eq_expect_boole,
    ← Fintype.expect_expect_update (F := fun g : ι → V =>
      if P g ∧ g s = target g then (1 : ℝ) else 0) s]
  have hinner : ∀ g : ι → V,
      (𝔼 v : V, if P (Function.update g s v) ∧ Function.update g s v s =
          target (Function.update g s v) then (1 : ℝ) else 0) =
      (if P g then (1 : ℝ) else 0) / (Fintype.card V : ℝ) := by
    intro g
    have hcongr : ∀ v : V,
        (if P (Function.update g s v) ∧ Function.update g s v s =
            target (Function.update g s v) then (1 : ℝ) else 0) =
        (if P g then (1 : ℝ) else 0) * (if v = target g then (1 : ℝ) else 0) := by
      intro v
      rw [hP g v, Function.update_self, ht g v]
      by_cases hp : P g <;> by_cases hv : v = target g <;> simp [hp, hv]
    simp_rw [hcongr]
    rw [← Finset.mul_expect, Fintype.expect_boole, Finset.nnratCast_dens]
    have hfilt : (Finset.univ.filter fun v : V => v = target g) = {target g} := by
      ext v; simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one, mul_one_div]
  simp_rw [hinner, Finset.expect_div]

/-- Exact probability `1 / |V|^L` for a fixed slot-chain along `L + 1` distinct edges. -/
private lemma eventProb_slot_chain_eq {V : Type*} [Fintype V] [Nonempty V]
    {m₁ m₂ k₁ k₂ : ℕ} {L : ℕ} (f : Fin (L + 1) → Fin m₁ ⊕ Fin m₂) (hf : Function.Injective f)
    (a : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
    (b : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ))) :
    eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        ∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) =
      1 / (Fintype.card V : ℝ) ^ L := by
  classical
  induction L with
  | zero =>
    rw [pow_zero, div_one, eventProb_congr (Q := fun _ => True) (fun _ => by simp), eventProb_true]
  | succ L ih =>
    let f' : Fin (L + 1) → Fin m₁ ⊕ Fin m₂ := fun i => f i.castSucc
    have hf' : Function.Injective f' := hf.comp (Fin.castSucc_injective _)
    let a' : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f' i.castSucc)) := fun i => a i.castSucc
    let b' : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f' i.succ)) := fun i => b i.castSucc
    let P : (SlotIdx m₁ m₂ k₁ k₂ → V) → Prop := fun g =>
      ∀ i : Fin L, g (mkSlot (f' i.succ) (b' i)) = g (mkSlot (f' i.castSucc) (a' i))
    let sLast : SlotIdx m₁ m₂ k₁ k₂ := mkSlot (f (Fin.last (L + 1))) (b (Fin.last L))
    let target : (SlotIdx m₁ m₂ k₁ k₂ → V) → V := fun g =>
      g (mkSlot (f (Fin.last L).castSucc) (a (Fin.last L)))
    have hsplit :
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
          ∀ i : Fin (L + 1), g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) =
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V => P g ∧ g sLast = target g) := by
      apply eventProb_congr
      intro g
      constructor
      · intro h; exact ⟨fun i => h i.castSucc, h (Fin.last L)⟩
      · rintro ⟨h1, h2⟩ i; exact Fin.lastCases h2 h1 i
    rw [hsplit]
    have hP : ∀ g v, P (Function.update g sLast v) ↔ P g := by
      intro g v
      have hne1 : ∀ i : Fin L, mkSlot (f' i.succ) (b' i) ≠ sLast := fun i =>
        mkSlot_edge_ne (fun hEq => by
          have := congrArg Fin.val (hf hEq); simp at this; omega) _ _
      have hne2 : ∀ i : Fin L, mkSlot (f' i.castSucc) (a' i) ≠ sLast := fun i =>
        mkSlot_edge_ne (fun hEq => by
          have := congrArg Fin.val (hf hEq); simp at this; omega) _ _
      simp [P, Function.update_of_ne (hne1 _), Function.update_of_ne (hne2 _)]
    have ht : ∀ g v, target (Function.update g sLast v) = target g := by
      intro g v
      have hne : mkSlot (f (Fin.last L).castSucc) (a (Fin.last L)) ≠ sLast :=
        mkSlot_edge_ne (fun hEq => by
          have := congrArg Fin.val (hf hEq); simp at this) _ _
      exact Function.update_of_ne hne v g
    rw [eventProb_fresh_slot_eq sLast hP ht, ih f' hf' a' b', pow_succ, div_div]

/-- Exact probability `1 / |V|^(L + 1)` for a slot-chain plus one fresh closing slot equality on
`f (Fin.last L)`. -/
private lemma eventProb_slot_cycle_eq {V : Type*} [Fintype V] [Nonempty V]
    {m₁ m₂ k₁ k₂ : ℕ} {L : ℕ}
    (f : Fin (L + 1) → Fin m₁ ⊕ Fin m₂) (hf : Function.Injective f)
    (a : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
    (b : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ)))
    (s : Fin L)
    (c : Fin (mixedArity m₁ m₂ k₁ k₂ (f (Fin.last L))))
    (d : Fin (mixedArity m₁ m₂ k₁ k₂ (f s.castSucc)))
    (hc_ne : ∀ i : Fin L, mkSlot (f (Fin.last L)) c ≠ mkSlot (f i.succ) (b i)) :
    eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        (∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) ∧
          g (mkSlot (f (Fin.last L)) c) = g (mkSlot (f s.castSucc) d)) =
      1 / (Fintype.card V : ℝ) ^ (L + 1) := by
  classical
  let sClose : SlotIdx m₁ m₂ k₁ k₂ := mkSlot (f (Fin.last L)) c
  let P : (SlotIdx m₁ m₂ k₁ k₂ → V) → Prop := fun g =>
    ∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))
  let target : (SlotIdx m₁ m₂ k₁ k₂ → V) → V := fun g => g (mkSlot (f s.castSucc) d)
  have hP : ∀ g v, P (Function.update g sClose v) ↔ P g := by
    intro g v
    have hne1 : ∀ i : Fin L, mkSlot (f i.succ) (b i) ≠ sClose := fun i => (hc_ne i).symm
    have hne2 : ∀ i : Fin L, mkSlot (f i.castSucc) (a i) ≠ sClose := fun i =>
      mkSlot_edge_ne (fun hEq => by
        have := congrArg Fin.val (hf hEq); simp at this; omega) _ _
    simp [P, Function.update_of_ne (hne1 _), Function.update_of_ne (hne2 _)]
  have ht : ∀ g v, target (Function.update g sClose v) = target g := by
    intro g v
    have hne : mkSlot (f s.castSucc) d ≠ sClose :=
      mkSlot_edge_ne (fun hEq => by
        have := congrArg Fin.val (hf hEq); simp at this; omega) _ _
    exact Function.update_of_ne hne v g
  rw [eventProb_fresh_slot_eq sClose hP ht, eventProb_slot_chain_eq f hf a b, pow_succ, div_div]

/-- Exact probability `1 / |V|^(L + 2)` for a fixed `L`-edge slot path from `u` to `w` whose final
slot `c` is distinct from the initial slot and every incoming chain slot. -/
private lemma eventProb_slot_vertex_path_eq {V : Type*} [Fintype V] [Nonempty V]
    {m₁ m₂ k₁ k₂ : ℕ} {L : ℕ}
    (f : Fin (L + 1) → Fin m₁ ⊕ Fin m₂) (hf : Function.Injective f)
    (a0 : Fin (mixedArity m₁ m₂ k₁ k₂ (f 0)))
    (a : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
    (b : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ)))
    (c : Fin (mixedArity m₁ m₂ k₁ k₂ (f (Fin.last L))))
    (hc_ne_a0 : mkSlot (f (Fin.last L)) c ≠ mkSlot (f 0) a0)
    (hc_ne_b : ∀ i : Fin L, mkSlot (f (Fin.last L)) c ≠ mkSlot (f i.succ) (b i))
    (u w : V) :
    eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        g (mkSlot (f 0) a0) = u ∧
        (∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) ∧
        g (mkSlot (f (Fin.last L)) c) = w) =
      1 / (Fintype.card V : ℝ) ^ (L + 2) := by
  classical
  let sLast : SlotIdx m₁ m₂ k₁ k₂ := mkSlot (f (Fin.last L)) c
  let P₁ : (SlotIdx m₁ m₂ k₁ k₂ → V) → Prop := fun g =>
    g (mkSlot (f 0) a0) = u ∧
      ∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))
  have hrew₁ :
      eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        g (mkSlot (f 0) a0) = u ∧
        (∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) ∧
        g (mkSlot (f (Fin.last L)) c) = w) =
      eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V => P₁ g ∧ g sLast = w) :=
    eventProb_congr fun g => by simp [P₁, sLast, and_assoc]
  rw [hrew₁]
  have hne0 : mkSlot (f 0) a0 ≠ sLast := hc_ne_a0.symm
  have hneb : ∀ i : Fin L, mkSlot (f i.succ) (b i) ≠ sLast := fun i => (hc_ne_b i).symm
  have hne_a : ∀ i : Fin L, mkSlot (f i.castSucc) (a i) ≠ sLast := fun i =>
    mkSlot_edge_ne (fun hEq => by
      have := congrArg Fin.val (hf hEq); simp at this; omega) _ _
  have hP₁ : ∀ g v, P₁ (Function.update g sLast v) ↔ P₁ g := by
    intro g v
    simp [P₁, Function.update_of_ne hne0, Function.update_of_ne (hneb _),
      Function.update_of_ne (hne_a _)]
  rw [eventProb_fresh_slot_eq (target := fun _ => w) sLast hP₁ (fun _ _ => rfl)]
  suffices hchain : ∀ (M : ℕ) (fM : Fin (M + 1) → Fin m₁ ⊕ Fin m₂), Function.Injective fM →
      ∀ (a0M : Fin (mixedArity m₁ m₂ k₁ k₂ (fM 0)))
        (aM : ∀ i : Fin M, Fin (mixedArity m₁ m₂ k₁ k₂ (fM i.castSucc)))
        (bM : ∀ i : Fin M, Fin (mixedArity m₁ m₂ k₁ k₂ (fM i.succ))),
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
          g (mkSlot (fM 0) a0M) = u ∧
          ∀ i : Fin M, g (mkSlot (fM i.succ) (bM i)) = g (mkSlot (fM i.castSucc) (aM i))) =
        1 / (Fintype.card V : ℝ) ^ (M + 1) by
    rw [hchain L f hf a0 a b, div_div, ← pow_succ]
  intro M
  induction M with
  | zero =>
    intro fM _ a0M aM bM
    have hEq :
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
          g (mkSlot (fM 0) a0M) = u ∧
          ∀ i : Fin 0, g (mkSlot (fM i.succ) (bM i)) = g (mkSlot (fM i.castSucc) (aM i))) =
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V => True ∧ g (mkSlot (fM 0) a0M) = u) :=
      eventProb_congr fun g => by simp
    rw [hEq, eventProb_fresh_slot_eq (P := fun _ => True) (target := fun _ => u)
      (mkSlot (fM 0) a0M) (fun _ _ => Iff.rfl) (fun _ _ => rfl), eventProb_true, pow_one]
  | succ M ihM =>
    intro fM hfM a0M aM bM
    let f' : Fin (M + 1) → Fin m₁ ⊕ Fin m₂ := fun i => fM i.castSucc
    have hf' : Function.Injective f' := hfM.comp (Fin.castSucc_injective _)
    let sM : SlotIdx m₁ m₂ k₁ k₂ := mkSlot (fM (Fin.last (M + 1))) (bM (Fin.last M))
    let PM : (SlotIdx m₁ m₂ k₁ k₂ → V) → Prop := fun g =>
      g (mkSlot (f' 0) a0M) = u ∧
      ∀ i : Fin M, g (mkSlot (f' i.succ) (bM i.castSucc)) =
        g (mkSlot (f' i.castSucc) (aM i.castSucc))
    let tM : (SlotIdx m₁ m₂ k₁ k₂ → V) → V := fun g =>
      g (mkSlot (fM (Fin.last M).castSucc) (aM (Fin.last M)))
    have hsplitM :
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
          g (mkSlot (fM 0) a0M) = u ∧
          ∀ i : Fin (M + 1), g (mkSlot (fM i.succ) (bM i)) = g (mkSlot (fM i.castSucc) (aM i))) =
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V => PM g ∧ g sM = tM g) := by
      apply eventProb_congr
      intro g
      constructor
      · rintro ⟨hu0, h⟩; exact ⟨⟨hu0, fun i => h i.castSucc⟩, h (Fin.last M)⟩
      · rintro ⟨⟨hu0, h1⟩, h2⟩; exact ⟨hu0, fun i => Fin.lastCases h2 h1 i⟩
    rw [hsplitM]
    have hne0 : mkSlot (f' 0) a0M ≠ sM :=
      mkSlot_edge_ne (fun hEq => by
        have := congrArg Fin.val (hfM hEq); simp at this) _ _
    have hne1 : ∀ i : Fin M, mkSlot (f' i.succ) (bM i.castSucc) ≠ sM := fun i =>
      mkSlot_edge_ne (fun hEq => by
        have := congrArg Fin.val (hfM hEq); simp at this; omega) _ _
    have hne2 : ∀ i : Fin M, mkSlot (f' i.castSucc) (aM i.castSucc) ≠ sM := fun i =>
      mkSlot_edge_ne (fun hEq => by
        have := congrArg Fin.val (hfM hEq); simp at this; omega) _ _
    have hPM : ∀ g v, PM (Function.update g sM v) ↔ PM g := by
      intro g v
      simp [PM, Function.update_of_ne hne0, Function.update_of_ne (hne1 _),
        Function.update_of_ne (hne2 _)]
    have htM : ∀ g v, tM (Function.update g sM v) = tM g := by
      intro g v
      have hne : mkSlot (fM (Fin.last M).castSucc) (aM (Fin.last M)) ≠ sM :=
        mkSlot_edge_ne (fun hEq => by
          have := congrArg Fin.val (hfM hEq); simp at this) _ _
      exact Function.update_of_ne hne v g
    rw [eventProb_fresh_slot_eq sM hPM htM, ihM f' hf' a0M (fun i => aM i.castSucc)
      (fun i => bM i.castSucc), div_div, ← pow_succ]

/-- Deterministic simple-chain extraction for `edgeBall`: any `g ∈ edgeBall H r e₀` is reached
from `e₀` by an injective intersecting-edge chain of length `L ≤ r`. -/
private lemma exists_inj_chain_of_mem_edgeBall {V E : Type*} {H : MultiHypergraph V E}
    {r : ℕ} {e₀ g : E} (hg : g ∈ edgeBall H r e₀) :
    ∃ L ≤ r, ∃ f : Fin (L + 1) → E,
      Function.Injective f ∧ f 0 = e₀ ∧ f (Fin.last L) = g ∧
      ∀ i : Fin L, ∃ v, v ∈ H.inc (f i.castSucc) ∧ v ∈ H.inc (f i.succ) := by
  have hex : ∃ L ≤ r, ∃ f : Fin (L + 1) → E,
      f 0 = e₀ ∧ f (Fin.last L) = g ∧
      ∀ i : Fin L, ∃ v, v ∈ H.inc (f i.castSucc) ∧ v ∈ H.inc (f i.succ) := by
    induction r generalizing g with
    | zero =>
      rw [edgeBall_zero, Finset.mem_singleton] at hg
      subst hg
      exact ⟨0, le_rfl, fun _ => g, rfl, rfl, fun i => i.elim0⟩
    | succ r ih =>
      rcases mem_edgeBall_succ_iff.mp hg with h1 | ⟨_, g', hg', v, hvg', hvg⟩
      · rcases ih h1 with ⟨L, hL, f, hf0, hfg, hstep⟩
        exact ⟨L, Nat.le_succ_of_le hL, f, hf0, hfg, hstep⟩
      · rcases ih hg' with ⟨L, hL, f, hf0, hfg', hstep⟩
        refine ⟨L + 1, Nat.succ_le_succ hL, Fin.snoc (α := fun _ => E) f g, ?_, by simp, ?_⟩
        · change Fin.snoc (α := fun _ => E) f g (0 : Fin (L + 1)).castSucc = e₀
          simp [hf0]
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine ⟨v, ?_, ?_⟩
            · simp [hfg', hvg']
            · simp [hvg]
          · have h1 : Fin.snoc (α := fun _ => E) f g i'.castSucc.castSucc = f i'.castSucc := by
              simp
            have h2 : Fin.snoc (α := fun _ => E) f g i'.castSucc.succ = f i'.succ := by
              have hidx : i'.castSucc.succ = i'.succ.castSucc := Fin.ext (by simp)
              rw [hidx, Fin.snoc_castSucc]
            rw [h1, h2]
            exact hstep i'
  classical
  let L0 := Nat.find hex
  rcases Nat.find_spec hex with ⟨hL0_le, f, hf0, hfg, hstep⟩
  refine ⟨L0, hL0_le, f, ?_, hf0, hfg, hstep⟩
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this (i := j) (j := i) hij.symm (Ne.symm hne)
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let L' : ℕ := L0 - (j.val - i.val)
  have hL'_lt : L' < L0 := by omega
  let idx : Fin (L' + 1) → Fin (L0 + 1) := fun t =>
    if ht : t.val ≤ i.val then ⟨t.val, by omega⟩ else ⟨t.val + (j.val - i.val), by omega⟩
  have hshort : L' ≤ r ∧ ∃ f' : Fin (L' + 1) → E,
      f' 0 = e₀ ∧ f' (Fin.last L') = g ∧
      ∀ t : Fin L', ∃ v, v ∈ H.inc (f' t.castSucc) ∧ v ∈ H.inc (f' t.succ) := by
    refine ⟨by omega, fun t => f (idx t), ?_, ?_, ?_⟩
    · have h0 : idx 0 = 0 := Fin.ext (by simp [idx])
      dsimp only
      rw [h0, hf0]
    · dsimp only
      have hflast : f (idx (Fin.last L')) = f (Fin.last L0) := by
        dsimp only [idx]
        split_ifs with h
        · have hji : j = Fin.last L0 := Fin.ext (by simp only [Fin.val_last, L'] at h ⊢; omega)
          have hli : (⟨(Fin.last L').val, by omega⟩ : Fin (L0 + 1)) = i :=
            Fin.ext (by simp only [Fin.val_last, L'] at h ⊢; omega)
          rw [hli, hij, hji]
        · congr 1
          exact Fin.ext (by simp only [Fin.val_last, L'] at h ⊢; omega)
      rw [hflast, hfg]
    · intro t
      dsimp only
      by_cases h1 : t.val + 1 ≤ i.val
      · have hcast : idx t.castSucc = (⟨t.val, by omega⟩ : Fin L0).castSucc := by
          apply Fin.ext; simp [idx, show t.val ≤ i.val by omega]
        have hsucc : idx t.succ = (⟨t.val, by omega⟩ : Fin L0).succ := by
          apply Fin.ext; simp [idx, h1]
        rw [hcast, hsucc]
        exact hstep ⟨t.val, by omega⟩
      · by_cases h2 : t.val = i.val
        · have hcast : idx t.castSucc = i := Fin.ext (by simp [idx, h2])
          have hsucc : idx t.succ = (⟨j.val, by omega⟩ : Fin L0).succ := by
            apply Fin.ext
            dsimp only [idx]
            have hnot : ¬ t.val + 1 ≤ i.val := by omega
            simp [hnot]; omega
          rw [hcast, hij, hsucc]
          exact hstep ⟨j.val, by omega⟩
        · have hcast :
              idx t.castSucc = (⟨t.val + (j.val - i.val), by omega⟩ : Fin L0).castSucc := by
            apply Fin.ext
            dsimp only [idx]
            have hnot : ¬ t.val ≤ i.val := by omega
            simp [hnot]
          have hsucc : idx t.succ = (⟨t.val + (j.val - i.val), by omega⟩ : Fin L0).succ := by
            apply Fin.ext
            dsimp only [idx]
            have hnot : ¬ t.val + 1 ≤ i.val := by omega
            simp [hnot]; omega
          rw [hcast, hsucc]
          exact hstep ⟨t.val + (j.val - i.val), by omega⟩
  exact Nat.find_min hex hL'_lt hshort

/-- Expected size of `edgeBall H r e₀` in `MixedHashMap V m₁ m₂ k₁ k₂`:
`𝔼_h (#(edgeBall h.toMultiHypergraph r e₀))` is bounded by the geometric sum in
`((m₁ + m₂) * max k₁ k₂ ^ 2) / |V|`. -/
theorem expect_card_edgeBall_le {V : Type*} [Fintype V] [Nonempty V]
    (m₁ m₂ k₁ k₂ r : ℕ) (e₀ : Fin m₁ ⊕ Fin m₂) :
    (𝔼 h : MixedHashMap V m₁ m₂ k₁ k₂, (#(edgeBall h.toMultiHypergraph r e₀) : ℝ)) ≤
      ∑ L ∈ Finset.range (r + 1),
        (((m₁ + m₂ : ℕ) : ℝ) * ((max k₁ k₂ : ℕ) : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L := by
  classical
  have hsum_card : ∀ h : MixedHashMap V m₁ m₂ k₁ k₂,
      (#(edgeBall h.toMultiHypergraph r e₀) : ℝ) =
        ∑ g : Fin m₁ ⊕ Fin m₂, if g ∈ edgeBall h.toMultiHypergraph r e₀ then (1 : ℝ) else 0 := by
    intro h
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun g => g ∈ edgeBall h.toMultiHypergraph r e₀) =
        edgeBall h.toMultiHypergraph r e₀ := by
      ext g; simp
    rw [hfilt]
  simp_rw [hsum_card]
  rw [Finset.expect_sum_comm]
  have hterm_eq : ∀ g : Fin m₁ ⊕ Fin m₂,
      (𝔼 h : MixedHashMap V m₁ m₂ k₁ k₂,
        if g ∈ edgeBall h.toMultiHypergraph r e₀ then (1 : ℝ) else 0) =
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        g ∈ edgeBall h.toMultiHypergraph r e₀) := fun g => (eventProb_eq_expect_boole _).symm
  simp_rw [hterm_eq]
  let E := Fin m₁ ⊕ Fin m₂
  let kmax : ℕ := max k₁ k₂
  let chainPred (L : ℕ) (f : Fin (L + 1) → E) (h : MixedHashMap V m₁ m₂ k₁ k₂) : Prop :=
    ∀ i : Fin L, ∃ v, v ∈ h.toMultiHypergraph.inc (f i.castSucc) ∧
      v ∈ h.toMultiHypergraph.inc (f i.succ)
  have hsingle_chain : ∀ (L : ℕ) (f : Fin (L + 1) → E), Function.Injective f →
      eventProb (chainPred L f) ≤ ((kmax : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L := by
    intro L f hf
    let eEquiv := mixedHashEquivFun V m₁ m₂ k₁ k₂
    let S_slots := (∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc))) ×
      (∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ)))
    let slotPred (ab : S_slots) (g : SlotIdx m₁ m₂ k₁ k₂ → V) : Prop :=
      ∀ i : Fin L, g (mkSlot (f i.succ) (ab.2 i)) = g (mkSlot (f i.castSucc) (ab.1 i))
    have hrew : eventProb (chainPred L f) =
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V => chainPred L f (eEquiv.symm g)) :=
      (eventProb_equiv eEquiv.symm (chainPred L f)).symm
    rw [hrew]
    have hmono : eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V => chainPred L f (eEquiv.symm g)) ≤
        eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V => ∃ ab : S_slots, slotPred ab g) := by
      refine eventProb_mono fun g hg => ?_
      have hex_ab : ∀ i : Fin L,
          ∃ (a : Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
            (b : Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ))),
            g (mkSlot (f i.succ) b) = g (mkSlot (f i.castSucc) a) := by
        intro i
        rcases hg i with ⟨v, hv1, hv2⟩
        rcases (mem_toMultiHypergraph_inc_iff_slot (eEquiv.symm g)).mp hv1 with ⟨a, ha⟩
        rcases (mem_toMultiHypergraph_inc_iff_slot (eEquiv.symm g)).mp hv2 with ⟨b, hb⟩
        simp only [eEquiv, Equiv.apply_symm_apply] at ha hb
        exact ⟨a, b, hb.trans ha.symm⟩
      choose a b hab using hex_ab
      exact ⟨(a, b), hab⟩
    have hcard_S : Fintype.card S_slots ≤ (kmax ^ 2) ^ L := by
      dsimp only [S_slots]
      rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
      have h1 : ∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc))) ≤
          kmax ^ L := by
        calc ∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
            ≤ ∏ _i : Fin L, kmax := Finset.prod_le_prod fun i _ => by
              rw [Fintype.card_fin]
              cases f i.castSucc <;> simp [kmax]
          _ = kmax ^ L := by simp
      have h2 : ∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ))) ≤
          kmax ^ L := by
        calc ∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ)))
            ≤ ∏ _i : Fin L, kmax := Finset.prod_le_prod fun i _ => by
              rw [Fintype.card_fin]
              cases f i.succ <;> simp [kmax]
          _ = kmax ^ L := by simp
      calc (∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))) *
            (∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ))))
          ≤ kmax ^ L * kmax ^ L := Nat.mul_le_mul h1 h2
        _ = (kmax ^ 2) ^ L := by ring
    calc eventProb (fun g => chainPred L f (eEquiv.symm g))
        ≤ eventProb (fun g => ∃ ab : S_slots, slotPred ab g) := hmono
      _ ≤ ∑ ab : S_slots, eventProb (slotPred ab) := eventProb_exists_le slotPred
      _ = ∑ _ab : S_slots, (1 / (Fintype.card V : ℝ) ^ L) :=
          Finset.sum_congr rfl fun ab _ => eventProb_slot_chain_eq f hf ab.1 ab.2
      _ = (Fintype.card S_slots : ℝ) / (Fintype.card V : ℝ) ^ L := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      _ ≤ ((kmax ^ 2 : ℕ) : ℝ) ^ L / (Fintype.card V : ℝ) ^ L := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) L)
          exact_mod_cast hcard_S
      _ = ((kmax : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L := by
          rw [div_pow]; push_cast; rfl
  let goodChains (L : ℕ) (g : E) : Finset (Fin (L + 1) → E) :=
    Finset.univ.filter fun f => Function.Injective f ∧ f 0 = e₀ ∧ f (Fin.last L) = g
  have hg_bound : ∀ g : E,
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ => g ∈ edgeBall h.toMultiHypergraph r e₀) ≤
      ∑ L ∈ Finset.range (r + 1), ∑ f ∈ goodChains L g, eventProb (chainPred L f) := by
    intro g
    have hmono :
        eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ => g ∈ edgeBall h.toMultiHypergraph r e₀) ≤
        eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
          ∃ L ∈ Finset.range (r + 1), ∃ f ∈ goodChains L g, chainPred L f h) :=
      eventProb_mono fun h hh => by
        rcases exists_inj_chain_of_mem_edgeBall hh with ⟨L, hL, f, hf_inj, hf0, hfg, hstep⟩
        exact ⟨L, Finset.mem_range.mpr (Nat.lt_succ_of_le hL), f,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inj, hf0, hfg⟩, hstep⟩
    refine hmono.trans ((eventProb_exists_mem_le _ _).trans ?_)
    exact Finset.sum_le_sum fun L _ => eventProb_exists_mem_le (goodChains L g) (chainPred L)
  calc ∑ g : E, eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
          g ∈ edgeBall h.toMultiHypergraph r e₀)
      ≤ ∑ g : E, ∑ L ∈ Finset.range (r + 1), ∑ f ∈ goodChains L g, eventProb (chainPred L f) :=
        Finset.sum_le_sum fun g _ => hg_bound g
    _ = ∑ L ∈ Finset.range (r + 1), ∑ g : E, ∑ f ∈ goodChains L g, eventProb (chainPred L f) :=
        Finset.sum_comm
    _ ≤ ∑ L ∈ Finset.range (r + 1),
          (((m₁ + m₂ : ℕ) : ℝ) * ((kmax : ℕ) : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L := by
        refine Finset.sum_le_sum fun L _ => ?_
        have hinner : ∀ g : E, ∑ f ∈ goodChains L g, eventProb (chainPred L f) ≤
            (#(goodChains L g) : ℝ) * ((kmax : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L := by
          intro g
          calc ∑ f ∈ goodChains L g, eventProb (chainPred L f)
              ≤ ∑ _f ∈ goodChains L g, ((kmax : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L :=
                Finset.sum_le_sum fun f hf => hsingle_chain L f (Finset.mem_filter.mp hf).2.1
            _ = (#(goodChains L g) : ℝ) * ((kmax : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hsum_cards : ∑ g : E, #(goodChains L g) ≤ (m₁ + m₂) ^ L := by
          have hdisj :
              (↑(Finset.univ : Finset E) : Set E).PairwiseDisjoint (fun g => goodChains L g) := by
            intro g₁ _ g₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro f hf₁ hf₂
            exact hne ((Finset.mem_filter.mp hf₁).2.2.2.symm.trans
              (Finset.mem_filter.mp hf₂).2.2.2)
          rw [← Finset.card_biUnion hdisj]
          let allStart : Finset (Fin (L + 1) → E) := Finset.univ.filter fun f => f 0 = e₀
          have hsub_all : (Finset.univ.biUnion fun g => goodChains L g) ⊆ allStart := by
            intro f hf
            rcases Finset.mem_biUnion.mp hf with ⟨g, _, hfg⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hfg).2.2.1⟩
          have hcard_all : #allStart = (m₁ + m₂) ^ L := by
            let eTail : {f : Fin (L + 1) → E // f 0 = e₀} ≃ (Fin L → E) :=
              { toFun := fun f i => f.1 i.succ
                invFun := fun g => ⟨Fin.cons e₀ g, rfl⟩
                left_inv := fun ⟨f, hf0⟩ => Subtype.ext (by
                  funext i
                  refine Fin.cases ?_ (fun _ => rfl) i
                  exact hf0.symm)
                right_inv := fun g => by funext i; rfl }
            have hc1 : #allStart = Fintype.card {f : Fin (L + 1) → E // f 0 = e₀} := by
              rw [Fintype.card_subtype]
            rw [hc1, Fintype.card_congr eTail, Fintype.card_fun, Fintype.card_fin]
            simp [E]
          exact (Finset.card_le_card hsub_all).trans hcard_all.le
        calc ∑ g : E, ∑ f ∈ goodChains L g, eventProb (chainPred L f)
            ≤ ∑ g : E, (#(goodChains L g) : ℝ) * ((kmax : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L :=
              Finset.sum_le_sum fun g _ => hinner g
          _ = (∑ g : E, (#(goodChains L g) : ℝ)) * ((kmax : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (((m₁ + m₂) ^ L : ℕ) : ℝ) * ((kmax : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hsum_cards
          _ = (((m₁ + m₂ : ℕ) : ℝ) * ((kmax : ℕ) : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L := by
              push_cast
              rw [mul_div_assoc, mul_pow]

/-- Markov tail bound on `#(edgeBall H r e₀)` in `MixedHashMap V m₁ m₂ k₁ k₂`. -/
theorem eventProb_card_edgeBall_gt_le {V : Type*} [Fintype V] [Nonempty V]
    (m₁ m₂ k₁ k₂ r M : ℕ) (hM : 0 < M) (e₀ : Fin m₁ ⊕ Fin m₂) :
    eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        M < #(edgeBall h.toMultiHypergraph r e₀)) ≤
      (∑ L ∈ Finset.range (r + 1),
        (((m₁ + m₂ : ℕ) : ℝ) * ((max k₁ k₂ : ℕ) : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ L) /
        (M : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [le_div_iff₀ hMpos]
  have hmarkov : (M : ℝ) *
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        M < #(edgeBall h.toMultiHypergraph r e₀)) ≤
      𝔼 h : MixedHashMap V m₁ m₂ k₁ k₂, (#(edgeBall h.toMultiHypergraph r e₀) : ℝ) := by
    rw [eventProb_eq_expect_boole, Finset.mul_expect, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => ?_) (Nat.cast_nonneg _)
    split_ifs with hgt
    · rw [mul_one]; exact_mod_cast hgt.le
    · rw [mul_zero]; exact Nat.cast_nonneg _
  linarith [hmarkov.trans (expect_card_edgeBall_le (V := V) m₁ m₂ k₁ k₂ r e₀)]

/-- `O(1 / |V|)` upper bound on the probability of a local witness cycle near `e₀`. -/
theorem eventProb_hasWitnessCycle_le {V : Type*} [Fintype V] [Nonempty V]
    (m₁ m₂ k₁ k₂ r : ℕ) (e₀ : Fin m₁ ⊕ Fin m₂) :
    eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        HasWitnessCycle h.toMultiHypergraph r e₀) ≤
      (1 / (Fintype.card V : ℝ)) *
        ∑ L ∈ Finset.Icc 1 (r + 1),
          (L : ℝ) * ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * L + 2) *
            (((m₁ + m₂ : ℕ) : ℝ) / (Fintype.card V : ℝ)) ^ L := by
  classical
  let E := Fin m₁ ⊕ Fin m₂
  let kmax : ℕ := max k₁ k₂
  let eEquiv := mixedHashEquivFun V m₁ m₂ k₁ k₂
  let cycPred (L : ℕ) (f : Fin (L + 1) → E) (g : SlotIdx m₁ m₂ k₁ k₂ → V) : Prop :=
    ∃ (a : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
      (b : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ)))
      (s : Fin L)
      (c : Fin (mixedArity m₁ m₂ k₁ k₂ (f (Fin.last L))))
      (d : Fin (mixedArity m₁ m₂ k₁ k₂ (f s.castSucc))),
      (∀ i : Fin L, mkSlot (f (Fin.last L)) c ≠ mkSlot (f i.succ) (b i)) ∧
      (∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) ∧
      g (mkSlot (f (Fin.last L)) c) = g (mkSlot (f s.castSucc) d)
  have hcard_arity : ∀ e : E, mixedArity m₁ m₂ k₁ k₂ e ≤ kmax := fun e => by
    cases e <;> simp [kmax]
  have hcyc_bound : ∀ (L : ℕ) (f : Fin (L + 1) → E), Function.Injective f →
      eventProb (cycPred L f) ≤
        (L : ℝ) * ((kmax : ℝ) ^ (2 * L + 2)) / (Fintype.card V : ℝ) ^ (L + 1) := by
    intro L f hf
    let A := ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc))
    let B := ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ))
    have hcard_A : Fintype.card A ≤ kmax ^ L := by
      dsimp only [A]
      rw [Fintype.card_pi]
      calc ∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
          ≤ ∏ _i : Fin L, kmax := Finset.prod_le_prod fun i _ => by
            rw [Fintype.card_fin]; exact hcard_arity _
        _ = kmax ^ L := by simp
    have hcard_B : Fintype.card B ≤ kmax ^ L := by
      dsimp only [B]
      rw [Fintype.card_pi]
      calc ∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ)))
          ≤ ∏ _i : Fin L, kmax := Finset.prod_le_prod fun i _ => by
            rw [Fintype.card_fin]; exact hcard_arity _
        _ = kmax ^ L := by simp
    let Idx := A × B × Fin L × Fin (mixedArity m₁ m₂ k₁ k₂ (f (Fin.last L)))
    have hcard_Idx : (Fintype.card Idx : ℝ) ≤ (L : ℝ) * (kmax : ℝ) ^ (2 * L + 1) := by
      dsimp only [Idx]
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      have hA : (Fintype.card A : ℝ) ≤ (kmax : ℝ) ^ L := by exact_mod_cast hcard_A
      have hB : (Fintype.card B : ℝ) ≤ (kmax : ℝ) ^ L := by exact_mod_cast hcard_B
      have hC : (mixedArity m₁ m₂ k₁ k₂ (f (Fin.last L)) : ℝ) ≤ (kmax : ℝ) := by
        exact_mod_cast hcard_arity _
      have hpow : (kmax : ℝ) ^ L * ((kmax : ℝ) ^ L * ((L : ℝ) * (kmax : ℝ))) =
          (L : ℝ) * (kmax : ℝ) ^ (2 * L + 1) := by
        have h1 : (kmax : ℝ) ^ L * ((kmax : ℝ) ^ L * (kmax : ℝ)) = (kmax : ℝ) ^ (2 * L + 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        calc (kmax : ℝ) ^ L * ((kmax : ℝ) ^ L * ((L : ℝ) * (kmax : ℝ)))
            = (L : ℝ) * ((kmax : ℝ) ^ L * ((kmax : ℝ) ^ L * (kmax : ℝ))) := by ring
          _ = (L : ℝ) * (kmax : ℝ) ^ (2 * L + 1) := by rw [h1]
      rw [← hpow]
      gcongr
    let subPred (x : Idx) (g : SlotIdx m₁ m₂ k₁ k₂ → V) : Prop :=
      (∀ i : Fin L, mkSlot (f (Fin.last L)) x.2.2.2 ≠ mkSlot (f i.succ) (x.2.1 i)) ∧
      ∃ d : Fin (mixedArity m₁ m₂ k₁ k₂ (f x.2.2.1.castSucc)),
        (∀ i : Fin L, g (mkSlot (f i.succ) (x.2.1 i)) = g (mkSlot (f i.castSucc) (x.1 i))) ∧
        g (mkSlot (f (Fin.last L)) x.2.2.2) = g (mkSlot (f x.2.2.1.castSucc) d)
    have hmono : eventProb (cycPred L f) ≤ eventProb (fun g => ∃ x : Idx, subPred x g) := by
      refine eventProb_mono fun g ⟨a, b, s, c, d, hne, hch, hcl⟩ =>
        ⟨(a, b, s, c), hne, d, hch, hcl⟩
    have hsub : ∀ x : Idx, eventProb (subPred x) ≤ (kmax : ℝ) / (Fintype.card V : ℝ) ^ (L + 1) := by
      intro ⟨a, b, s, c⟩
      by_cases hne : ∀ i : Fin L, mkSlot (f (Fin.last L)) c ≠ mkSlot (f i.succ) (b i)
      · have hrew : eventProb (subPred (a, b, s, c)) =
            eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
              ∃ d : Fin (mixedArity m₁ m₂ k₁ k₂ (f s.castSucc)),
                (∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) ∧
                g (mkSlot (f (Fin.last L)) c) = g (mkSlot (f s.castSucc) d)) :=
          eventProb_congr fun g => by simp [subPred, hne]
        rw [hrew]
        refine (eventProb_exists_le _).trans ?_
        have hconst : ∀ d : Fin (mixedArity m₁ m₂ k₁ k₂ (f s.castSucc)),
            eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
              (∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) ∧
              g (mkSlot (f (Fin.last L)) c) = g (mkSlot (f s.castSucc) d)) =
            1 / (Fintype.card V : ℝ) ^ (L + 1) :=
          fun d => eventProb_slot_cycle_eq f hf a b s c d hne
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (hcard_arity (f s.castSucc))) (by positivity)
      · have hzero : eventProb (subPred (a, b, s, c)) = 0 := by
          rw [eventProb_congr (Q := fun _ => False) (fun _ => by simp [subPred, hne]),
            eventProb_false]
        rw [hzero]; positivity
    calc eventProb (cycPred L f)
        ≤ eventProb (fun g => ∃ x : Idx, subPred x g) := hmono
      _ ≤ ∑ x : Idx, eventProb (subPred x) := eventProb_exists_le subPred
      _ ≤ ∑ _x : Idx, ((kmax : ℝ) / (Fintype.card V : ℝ) ^ (L + 1)) :=
          Finset.sum_le_sum fun x _ => hsub x
      _ = (Fintype.card Idx : ℝ) * ((kmax : ℝ) / (Fintype.card V : ℝ) ^ (L + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((L : ℝ) * (kmax : ℝ) ^ (2 * L + 1)) * ((kmax : ℝ) / (Fintype.card V : ℝ) ^ (L + 1)) :=
          mul_le_mul_of_nonneg_right hcard_Idx (by positivity)
      _ = (L : ℝ) * (kmax : ℝ) ^ (2 * L + 2) / (Fintype.card V : ℝ) ^ (L + 1) := by
          have hpow : (kmax : ℝ) ^ (2 * L + 1) * (kmax : ℝ) = (kmax : ℝ) ^ (2 * L + 2) := by
            rw [← pow_succ]
          calc ((L : ℝ) * (kmax : ℝ) ^ (2 * L + 1)) * ((kmax : ℝ) / (Fintype.card V : ℝ) ^ (L + 1))
              = (L : ℝ) * ((kmax : ℝ) ^ (2 * L + 1) * (kmax : ℝ)) /
                  (Fintype.card V : ℝ) ^ (L + 1) := by ring
            _ = (L : ℝ) * (kmax : ℝ) ^ (2 * L + 2) / (Fintype.card V : ℝ) ^ (L + 1) := by
                rw [hpow]
  have hrew :
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ => HasWitnessCycle h.toMultiHypergraph r e₀) =
      eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        HasWitnessCycle (eEquiv.symm g).toMultiHypergraph r e₀) :=
    (eventProb_equiv eEquiv.symm _).symm
  rw [hrew]
  let startF (L : ℕ) : Finset (Fin (L + 1) → E) :=
    Finset.univ.filter fun f => Function.Injective f ∧ f 0 = e₀
  have hmono_all :
      eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        HasWitnessCycle (eEquiv.symm g).toMultiHypergraph r e₀) ≤
      eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        ∃ L ∈ Finset.Icc 1 (r + 1), ∃ f ∈ startF L, cycPred L f g) := by
    refine eventProb_mono fun g hwc => ?_
    let h := eEquiv.symm g
    let P_L : ℕ → Prop := fun L => 1 ≤ L ∧ L ≤ r + 1 ∧
      ∃ (f : Fin (L + 1) → E) (v : Fin L → V),
        Function.Injective f ∧ f 0 = e₀ ∧ (∀ i, f i ∈ h.toMultiHypergraph.edges) ∧
        Function.Injective v ∧
        (∀ i : Fin L, v i ∈ h.toMultiHypergraph.inc (f i.castSucc) ∧
          v i ∈ h.toMultiHypergraph.inc (f i.succ)) ∧
        ∃ (s : Fin L) (w : V),
          w ∈ h.toMultiHypergraph.inc (f (Fin.last L)) ∧
          w ∈ h.toMultiHypergraph.inc (f s.castSucc) ∧
          (s.val + 1 < L ∨ (s.val + 1 = L ∧ ∀ hlt : L - 1 < L, w ≠ v ⟨L - 1, hlt⟩))
    have hexL : ∃ L, P_L L := hwc
    let L0 := Nat.find hexL
    rcases Nat.find_spec hexL with
      ⟨hL1, hL2, f, v, hf_inj, hf0, hf_edges, hv_inj, hv_inc, s, w, hw_last, hw_s, hcond⟩
    have hex_ab : ∀ i : Fin L0,
        ∃ (a : Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
          (b : Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ))),
          g (mkSlot (f i.castSucc) a) = v i ∧ g (mkSlot (f i.succ) b) = v i := by
      intro i
      rcases (mem_toMultiHypergraph_inc_iff_slot h).mp (hv_inc i).1 with ⟨a, ha⟩
      rcases (mem_toMultiHypergraph_inc_iff_slot h).mp (hv_inc i).2 with ⟨b, hb⟩
      simp only [h, eEquiv, Equiv.apply_symm_apply] at ha hb
      exact ⟨a, b, ha, hb⟩
    choose a b hab using hex_ab
    rcases (mem_toMultiHypergraph_inc_iff_slot h).mp hw_last with ⟨c, hc⟩
    rcases (mem_toMultiHypergraph_inc_iff_slot h).mp hw_s with ⟨d, hd⟩
    simp only [h, eEquiv, Equiv.apply_symm_apply] at hc hd
    have hc_ne : ∀ i : Fin L0, mkSlot (f (Fin.last L0)) c ≠ mkSlot (f i.succ) (b i) := by
      intro i
      by_cases hi : i.val + 1 = L0
      · intro hEq
        have hi_eq : i = ⟨L0 - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hw_eq_vlast : w = v ⟨L0 - 1, by omega⟩ := by
          calc w = g (mkSlot (f (Fin.last L0)) c) := hc.symm
            _ = g (mkSlot (f i.succ) (b i)) := by rw [hEq]
            _ = v i := (hab i).2
            _ = v ⟨L0 - 1, by omega⟩ := congrArg v hi_eq
        rcases hcond with hlt | ⟨_, hne⟩
        · let L' := L0 - 1
          have hL'_lt : L' < L0 := by omega
          have hP' : P_L L' := by
            refine ⟨by omega, by omega, fun j => f ⟨j.val, by omega⟩,
              fun j => v ⟨j.val, by omega⟩, ?_, hf0, fun j => hf_edges _, ?_, ?_,
              ⟨s.val, by omega⟩, w, ?_, hw_s, ?_⟩
            · intro x y hxy
              exact Fin.ext (by simpa using congrArg Fin.val (hf_inj hxy))
            · intro x y hxy
              exact Fin.ext (by simpa using congrArg Fin.val (hv_inj hxy))
            · intro j; exact hv_inc ⟨j.val, by omega⟩
            · rw [hw_eq_vlast]
              exact (hv_inc ⟨L0 - 1, by omega⟩).1
            · by_cases hs' : s.val + 1 < L'
              · exact Or.inl hs'
              · refine Or.inr ⟨by dsimp only [L']; omega, fun hlt' => ?_⟩
                rw [hw_eq_vlast]
                intro hEqV
                have hval := congrArg Fin.val (hv_inj hEqV)
                dsimp only [Fin.val_mk, L'] at hval
                omega
          exact Nat.find_min hexL hL'_lt hP'
        · exact hne (by omega) hw_eq_vlast
      · exact mkSlot_edge_ne (fun hEq => by
          have := congrArg Fin.val (hf_inj hEq); simp at this; omega) _ _
    refine ⟨L0, Finset.mem_Icc.mpr ⟨hL1, hL2⟩, f,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inj, hf0⟩,
      a, b, s, c, d, hc_ne, fun i => (hab i).2.trans (hab i).1.symm, hc.trans hd.symm⟩
  refine hmono_all.trans ((eventProb_exists_mem_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun L _ => ?_
  refine (eventProb_exists_mem_le _ _).trans ?_
  have hcard_start : #(startF L) ≤ (m₁ + m₂) ^ L := by
    let allStart : Finset (Fin (L + 1) → E) := Finset.univ.filter fun f => f 0 = e₀
    have hsub : startF L ⊆ allStart := fun f hf =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.2⟩
    let eTail : {f : Fin (L + 1) → E // f 0 = e₀} ≃ (Fin L → E) :=
      { toFun := fun f i => f.1 i.succ
        invFun := fun g => ⟨Fin.cons e₀ g, rfl⟩
        left_inv := fun ⟨f, hf0⟩ => Subtype.ext (by
          funext i
          refine Fin.cases ?_ (fun _ => rfl) i
          exact hf0.symm)
        right_inv := fun g => by funext i; rfl }
    have hcard_all : #allStart = (m₁ + m₂) ^ L := by
      have hc1 : #allStart = Fintype.card {f : Fin (L + 1) → E // f 0 = e₀} := by
        rw [Fintype.card_subtype]
      rw [hc1, Fintype.card_congr eTail, Fintype.card_fun, Fintype.card_fin]
      simp [E]
    exact (Finset.card_le_card hsub).trans hcard_all.le
  calc ∑ f ∈ startF L, eventProb (cycPred L f)
      ≤ ∑ _f ∈ startF L, (L : ℝ) * (kmax : ℝ) ^ (2 * L + 2) / (Fintype.card V : ℝ) ^ (L + 1) :=
        Finset.sum_le_sum fun f hf => hcyc_bound L f (Finset.mem_filter.mp hf).2.1
    _ = (#(startF L) : ℝ) *
          ((L : ℝ) * (kmax : ℝ) ^ (2 * L + 2) / (Fintype.card V : ℝ) ^ (L + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((m₁ + m₂) ^ L : ℕ) : ℝ) *
          ((L : ℝ) * (kmax : ℝ) ^ (2 * L + 2) / (Fintype.card V : ℝ) ^ (L + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard_start
    _ = 1 / (Fintype.card V : ℝ) *
          ((L : ℝ) * (kmax : ℝ) ^ (2 * L + 2) *
            (((m₁ + m₂ : ℕ) : ℝ) / (Fintype.card V : ℝ)) ^ L) := by
        push_cast
        rw [pow_succ, div_pow]
        ring

/-- Deterministic minimal edge-sequence extraction from `HasVertexPath H r u w` when `u ≠ w`. -/
private lemma exists_min_vertex_path {V E : Type*} {H : MultiHypergraph V E}
    {r : ℕ} {u w : V} (huw : u ≠ w) (hp : HasVertexPath H r u w) :
    ∃ L, L < r ∧
      ∃ f : Fin (L + 1) → E,
        Function.Injective f ∧ (∀ i, f i ∈ H.edges) ∧
        u ∈ H.inc (f 0) ∧ w ∈ H.inc (f (Fin.last L)) ∧
        (∀ i : Fin L, ∃ x, x ∈ H.inc (f i.castSucc) ∧ x ∈ H.inc (f i.succ)) ∧
        (∀ L' < L, ¬ ∃ f' : Fin (L' + 1) → E,
          (∀ i, f' i ∈ H.edges) ∧ u ∈ H.inc (f' 0) ∧ w ∈ H.inc (f' (Fin.last L')) ∧
          ∀ i : Fin L', ∃ x, x ∈ H.inc (f' i.castSucc) ∧ x ∈ H.inc (f' i.succ)) := by
  have hex : ∃ L, L < r ∧
      ∃ f : Fin (L + 1) → E,
        (∀ i, f i ∈ H.edges) ∧ u ∈ H.inc (f 0) ∧ w ∈ H.inc (f (Fin.last L)) ∧
        ∀ i : Fin L, ∃ x, x ∈ H.inc (f i.castSucc) ∧ x ∈ H.inc (f i.succ) := by
    induction r generalizing u with
    | zero => exact absurd hp huw
    | succ r ih =>
      rcases hp with h0 | ⟨e, he, x, hx, hrest⟩
      · rcases ih huw h0 with ⟨L, hL, f, rest⟩
        exact ⟨L, Nat.lt_succ_of_lt hL, f, rest⟩
      · have ⟨he_edges, hue⟩ := MultiHypergraph.mem_incEdges_iff.mp he
        by_cases hxw : x = w
        · subst hxw
          exact ⟨0, Nat.zero_lt_succ r, fun _ => e, fun _ => he_edges, hue, hx, fun i => i.elim0⟩
        · rcases ih hxw hrest with ⟨L, hL, f, hf_edges, hxf0, hwfL, hstep⟩
          refine ⟨L + 1, Nat.succ_lt_succ hL, Fin.cons e f, ?_, hue, by simpa using hwfL, ?_⟩
          · intro i; exact Fin.cases he_edges hf_edges i
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · exact ⟨x, by simpa using hx, by simpa using hxf0⟩
            · exact hstep j
  classical
  let L0 := Nat.find hex
  rcases Nat.find_spec hex with ⟨hL0_lt, f, hf_edges, huf0, hwfL, hstep⟩
  refine ⟨L0, hL0_lt, f, ?_, hf_edges, huf0, hwfL, hstep, fun L' hL' hbad =>
    Nat.find_min hex hL' ⟨lt_trans hL' hL0_lt, hbad⟩⟩
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this (i := j) (j := i) hij.symm (Ne.symm hne)
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let L' : ℕ := L0 - (j.val - i.val)
  have hL'_lt : L' < L0 := by omega
  let idx : Fin (L' + 1) → Fin (L0 + 1) := fun t =>
    if ht : t.val ≤ i.val then ⟨t.val, by omega⟩ else ⟨t.val + (j.val - i.val), by omega⟩
  have hshort : L' < r ∧ ∃ f' : Fin (L' + 1) → E,
      (∀ t, f' t ∈ H.edges) ∧ u ∈ H.inc (f' 0) ∧ w ∈ H.inc (f' (Fin.last L')) ∧
      ∀ t : Fin L', ∃ x, x ∈ H.inc (f' t.castSucc) ∧ x ∈ H.inc (f' t.succ) := by
    refine ⟨by omega, fun t => f (idx t), fun t => hf_edges _, ?_, ?_, ?_⟩
    · have h0 : idx 0 = 0 := Fin.ext (by simp [idx])
      dsimp only
      rw [h0]; exact huf0
    · dsimp only
      have hflast : f (idx (Fin.last L')) = f (Fin.last L0) := by
        dsimp only [idx]
        split_ifs with h
        · have hji : j = Fin.last L0 := Fin.ext (by simp only [Fin.val_last, L'] at h ⊢; omega)
          have hli : (⟨(Fin.last L').val, by omega⟩ : Fin (L0 + 1)) = i :=
            Fin.ext (by simp only [Fin.val_last, L'] at h ⊢; omega)
          rw [hli, hij, hji]
        · congr 1
          exact Fin.ext (by simp only [Fin.val_last, L'] at h ⊢; omega)
      rw [hflast]; exact hwfL
    · intro t
      dsimp only
      by_cases h1 : t.val + 1 ≤ i.val
      · have hcast : idx t.castSucc = (⟨t.val, by omega⟩ : Fin L0).castSucc := by
          apply Fin.ext; simp [idx, show t.val ≤ i.val by omega]
        have hsucc : idx t.succ = (⟨t.val, by omega⟩ : Fin L0).succ := by
          apply Fin.ext; simp [idx, h1]
        rw [hcast, hsucc]
        exact hstep ⟨t.val, by omega⟩
      · by_cases h2 : t.val = i.val
        · have hcast : idx t.castSucc = i := Fin.ext (by simp [idx, h2])
          have hsucc : idx t.succ = (⟨j.val, by omega⟩ : Fin L0).succ := by
            apply Fin.ext
            dsimp only [idx]
            have hnot : ¬ t.val + 1 ≤ i.val := by omega
            simp [hnot]; omega
          rw [hcast, hij, hsucc]
          exact hstep ⟨j.val, by omega⟩
        · have hcast :
              idx t.castSucc = (⟨t.val + (j.val - i.val), by omega⟩ : Fin L0).castSucc := by
            apply Fin.ext
            dsimp only [idx]
            have hnot : ¬ t.val ≤ i.val := by omega
            simp [hnot]
          have hsucc : idx t.succ = (⟨t.val + (j.val - i.val), by omega⟩ : Fin L0).succ := by
            apply Fin.ext
            dsimp only [idx]
            have hnot : ¬ t.val + 1 ≤ i.val := by omega
            simp [hnot]; omega
          rw [hcast, hsucc]
          exact hstep ⟨t.val + (j.val - i.val), by omega⟩
  exact Nat.find_min hex hL'_lt hshort

/-- `O(1 / |V|)` upper bound on the probability that two fixed distinct vertices `u ≠ w` are
connected by a hyperedge path of length `≤ r` in `MixedHashMap V m₁ m₂ k₁ k₂`. -/
theorem eventProb_hasVertexPath_le {V : Type*} [Fintype V] [Nonempty V]
    (m₁ m₂ k₁ k₂ r : ℕ) {u w : V} (huw : u ≠ w) :
    eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ =>
        HasVertexPath h.toMultiHypergraph r u w) ≤
      (1 / (Fintype.card V : ℝ)) *
        ∑ L ∈ Finset.range r,
          ((max k₁ k₂ : ℕ) : ℝ) ^ (2 * (L + 1)) *
            (((m₁ + m₂ : ℕ) : ℝ) / (Fintype.card V : ℝ)) ^ (L + 1) := by
  classical
  let E := Fin m₁ ⊕ Fin m₂
  let kmax : ℕ := max k₁ k₂
  let eEquiv := mixedHashEquivFun V m₁ m₂ k₁ k₂
  let pathPred (L : ℕ) (f : Fin (L + 1) → E) (g : SlotIdx m₁ m₂ k₁ k₂ → V) : Prop :=
    ∃ (a0 : Fin (mixedArity m₁ m₂ k₁ k₂ (f 0)))
      (a : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
      (b : ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ)))
      (c : Fin (mixedArity m₁ m₂ k₁ k₂ (f (Fin.last L)))),
      mkSlot (f (Fin.last L)) c ≠ mkSlot (f 0) a0 ∧
      (∀ i : Fin L, mkSlot (f (Fin.last L)) c ≠ mkSlot (f i.succ) (b i)) ∧
      g (mkSlot (f 0) a0) = u ∧
      (∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) ∧
      g (mkSlot (f (Fin.last L)) c) = w
  have hcard_arity : ∀ e : E, mixedArity m₁ m₂ k₁ k₂ e ≤ kmax := fun e => by
    cases e <;> simp [kmax]
  have hpath_bound : ∀ (L : ℕ) (f : Fin (L + 1) → E), Function.Injective f →
      eventProb (pathPred L f) ≤
        ((kmax : ℝ) ^ (2 * (L + 1))) / (Fintype.card V : ℝ) ^ (L + 2) := by
    intro L f hf
    let A := ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc))
    let B := ∀ i : Fin L, Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ))
    have hcard_A : Fintype.card A ≤ kmax ^ L := by
      dsimp only [A]
      rw [Fintype.card_pi]
      calc ∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
          ≤ ∏ _i : Fin L, kmax := Finset.prod_le_prod fun i _ => by
            rw [Fintype.card_fin]; exact hcard_arity _
        _ = kmax ^ L := by simp
    have hcard_B : Fintype.card B ≤ kmax ^ L := by
      dsimp only [B]
      rw [Fintype.card_pi]
      calc ∏ i : Fin L, Fintype.card (Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ)))
          ≤ ∏ _i : Fin L, kmax := Finset.prod_le_prod fun i _ => by
            rw [Fintype.card_fin]; exact hcard_arity _
        _ = kmax ^ L := by simp
    let Idx := Fin (mixedArity m₁ m₂ k₁ k₂ (f 0)) × A × B ×
      Fin (mixedArity m₁ m₂ k₁ k₂ (f (Fin.last L)))
    have hcard_Idx : (Fintype.card Idx : ℝ) ≤ (kmax : ℝ) ^ (2 * (L + 1)) := by
      dsimp only [Idx]
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      have h0 : (mixedArity m₁ m₂ k₁ k₂ (f 0) : ℝ) ≤ (kmax : ℝ) := by
        exact_mod_cast hcard_arity _
      have hA : (Fintype.card A : ℝ) ≤ (kmax : ℝ) ^ L := by exact_mod_cast hcard_A
      have hB : (Fintype.card B : ℝ) ≤ (kmax : ℝ) ^ L := by exact_mod_cast hcard_B
      have hC : (mixedArity m₁ m₂ k₁ k₂ (f (Fin.last L)) : ℝ) ≤ (kmax : ℝ) := by
        exact_mod_cast hcard_arity _
      have hpow : (kmax : ℝ) * ((kmax : ℝ) ^ L * ((kmax : ℝ) ^ L * (kmax : ℝ))) =
          (kmax : ℝ) ^ (2 * (L + 1)) := by
        rw [← pow_succ, ← pow_add, ← pow_succ']
        congr 1; omega
      rw [← hpow]
      gcongr
    let subPred (x : Idx) (g : SlotIdx m₁ m₂ k₁ k₂ → V) : Prop :=
      mkSlot (f (Fin.last L)) x.2.2.2 ≠ mkSlot (f 0) x.1 ∧
      (∀ i : Fin L, mkSlot (f (Fin.last L)) x.2.2.2 ≠ mkSlot (f i.succ) (x.2.2.1 i)) ∧
      g (mkSlot (f 0) x.1) = u ∧
      (∀ i : Fin L, g (mkSlot (f i.succ) (x.2.2.1 i)) = g (mkSlot (f i.castSucc) (x.2.1 i))) ∧
      g (mkSlot (f (Fin.last L)) x.2.2.2) = w
    have hmono : eventProb (pathPred L f) ≤ eventProb (fun g => ∃ x : Idx, subPred x g) :=
      eventProb_mono fun g ⟨a0, a, b, c, h1, h2, h3, h4, h5⟩ => ⟨(a0, a, b, c), h1, h2, h3, h4, h5⟩
    have hsub : ∀ x : Idx, eventProb (subPred x) ≤ 1 / (Fintype.card V : ℝ) ^ (L + 2) := by
      intro ⟨a0, a, b, c⟩
      by_cases hne : mkSlot (f (Fin.last L)) c ≠ mkSlot (f 0) a0 ∧
          ∀ i : Fin L, mkSlot (f (Fin.last L)) c ≠ mkSlot (f i.succ) (b i)
      · have hrew : eventProb (subPred (a0, a, b, c)) =
            eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
              g (mkSlot (f 0) a0) = u ∧
              (∀ i : Fin L, g (mkSlot (f i.succ) (b i)) = g (mkSlot (f i.castSucc) (a i))) ∧
              g (mkSlot (f (Fin.last L)) c) = w) :=
          eventProb_congr fun g => by simp [subPred, hne.1, hne.2]
        rw [hrew, eventProb_slot_vertex_path_eq f hf a0 a b c hne.1 hne.2 u w]
      · have hzero : eventProb (subPred (a0, a, b, c)) = 0 := by
          rw [eventProb_congr (fun g => by
            constructor
            · rintro ⟨h1, h2, _⟩; exact hne ⟨h1, h2⟩
            · exact False.elim), eventProb_false]
        rw [hzero]; positivity
    calc eventProb (pathPred L f)
        ≤ eventProb (fun g => ∃ x : Idx, subPred x g) := hmono
      _ ≤ ∑ x : Idx, eventProb (subPred x) := eventProb_exists_le subPred
      _ ≤ ∑ _x : Idx, (1 / (Fintype.card V : ℝ) ^ (L + 2)) :=
          Finset.sum_le_sum fun x _ => hsub x
      _ = (Fintype.card Idx : ℝ) / (Fintype.card V : ℝ) ^ (L + 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      _ ≤ (kmax : ℝ) ^ (2 * (L + 1)) / (Fintype.card V : ℝ) ^ (L + 2) :=
          div_le_div_of_nonneg_right hcard_Idx (by positivity)
  have hrew :
      eventProb (fun h : MixedHashMap V m₁ m₂ k₁ k₂ => HasVertexPath h.toMultiHypergraph r u w) =
      eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        HasVertexPath (eEquiv.symm g).toMultiHypergraph r u w) :=
    (eventProb_equiv eEquiv.symm _).symm
  rw [hrew]
  let injF (L : ℕ) : Finset (Fin (L + 1) → E) :=
    Finset.univ.filter fun f => Function.Injective f
  have hmono_all :
      eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        HasVertexPath (eEquiv.symm g).toMultiHypergraph r u w) ≤
      eventProb (fun g : SlotIdx m₁ m₂ k₁ k₂ → V =>
        ∃ L ∈ Finset.range r, ∃ f ∈ injF L, pathPred L f g) := by
    refine eventProb_mono fun g hp => ?_
    let h := eEquiv.symm g
    rcases exists_min_vertex_path huw hp with
      ⟨L, hL, f, hf_inj, hf_edges, huf0, hwfL, hstep, hmin⟩
    rcases (mem_toMultiHypergraph_inc_iff_slot h).mp huf0 with ⟨a0, ha0⟩
    rcases (mem_toMultiHypergraph_inc_iff_slot h).mp hwfL with ⟨c, hc⟩
    simp only [h, eEquiv, Equiv.apply_symm_apply] at ha0 hc
    have hex_ab : ∀ i : Fin L,
        ∃ (a : Fin (mixedArity m₁ m₂ k₁ k₂ (f i.castSucc)))
          (b : Fin (mixedArity m₁ m₂ k₁ k₂ (f i.succ))),
          g (mkSlot (f i.succ) b) = g (mkSlot (f i.castSucc) a) := by
      intro i
      rcases hstep i with ⟨x, hx1, hx2⟩
      rcases (mem_toMultiHypergraph_inc_iff_slot h).mp hx1 with ⟨a, ha⟩
      rcases (mem_toMultiHypergraph_inc_iff_slot h).mp hx2 with ⟨b, hb⟩
      simp only [h, eEquiv, Equiv.apply_symm_apply] at ha hb
      exact ⟨a, b, hb.trans ha.symm⟩
    choose a b hab using hex_ab
    have hc_ne_a0 : mkSlot (f (Fin.last L)) c ≠ mkSlot (f 0) a0 := by
      intro hEq
      exact huw (ha0.symm.trans ((congrArg g hEq.symm).trans hc))
    have hc_ne_b : ∀ i : Fin L, mkSlot (f (Fin.last L)) c ≠ mkSlot (f i.succ) (b i) := by
      intro i
      by_cases hi : i.val + 1 = L
      · intro hEq
        have hw_prev : w ∈ h.toMultiHypergraph.inc (f i.castSucc) := by
          rw [mem_toMultiHypergraph_inc_iff_slot]
          refine ⟨a i, ?_⟩
          have hval : g (mkSlot (f i.castSucc) (a i)) = w := by
            calc g (mkSlot (f i.castSucc) (a i))
                = g (mkSlot (f i.succ) (b i)) := (hab i).symm
              _ = g (mkSlot (f (Fin.last L)) c) := by rw [← hEq]
              _ = w := hc
          simpa [h, eEquiv] using hval
        exact hmin i.val (by omega)
          ⟨fun j => f ⟨j.val, by omega⟩, fun j => hf_edges _, huf0, hw_prev,
            fun j => hstep ⟨j.val, by omega⟩⟩
      · exact mkSlot_edge_ne (fun hEq => by
          have := congrArg Fin.val (hf_inj hEq); simp at this; omega) _ _
    exact ⟨L, Finset.mem_range.mpr hL, f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inj⟩,
      a0, a, b, c, hc_ne_a0, hc_ne_b, ha0, hab, hc⟩
  refine hmono_all.trans ((eventProb_exists_mem_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun L _ => ?_
  refine (eventProb_exists_mem_le _ _).trans ?_
  have hcard_inj : #(injF L) ≤ (m₁ + m₂) ^ (L + 1) := by
    calc #(injF L) ≤ #(Finset.univ : Finset (Fin (L + 1) → E)) := Finset.card_filter_le _ _
      _ = (m₁ + m₂) ^ (L + 1) := by simp [E]
  calc ∑ f ∈ injF L, eventProb (pathPred L f)
      ≤ ∑ _f ∈ injF L, (kmax : ℝ) ^ (2 * (L + 1)) / (Fintype.card V : ℝ) ^ (L + 2) :=
        Finset.sum_le_sum fun f hf => hpath_bound L f (Finset.mem_filter.mp hf).2
    _ = (#(injF L) : ℝ) * ((kmax : ℝ) ^ (2 * (L + 1)) / (Fintype.card V : ℝ) ^ (L + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((m₁ + m₂) ^ (L + 1) : ℕ) : ℝ) *
          ((kmax : ℝ) ^ (2 * (L + 1)) / (Fintype.card V : ℝ) ^ (L + 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard_inj
    _ = 1 / (Fintype.card V : ℝ) *
          ((kmax : ℝ) ^ (2 * (L + 1)) *
            (((m₁ + m₂ : ℕ) : ℝ) / (Fintype.card V : ℝ)) ^ (L + 1)) := by
        push_cast
        rw [pow_succ, div_pow]
        ring

end ProbabilisticStructure

end Papers.arxiv_2302_05245
