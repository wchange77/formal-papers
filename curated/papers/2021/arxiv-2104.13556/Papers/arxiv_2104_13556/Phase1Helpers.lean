module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, "Topological Content
   Delivery with Feedback and Random Receiver Cache", arXiv:2104.13556 (v1),
   https://arxiv.org/abs/2104.13556, DOI: https://doi.org/10.1109/JSAIT.2021.3126209. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13556.LinearCoding

import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Phase-1 Slot Classification, Cache Partition, Marginal Concentration, and Asymptotic Helpers

Reusable operational coding utilities shared by the Section V achievability proofs of Alireza Vahid,
*Topological Content Delivery with Feedback and Random Receiver Cache* (`arXiv:2104.13556v1`,
Section V.B, ``).

Covers strictly causal Phase-1 non-$D$ counters and slot lists (`nonDCountPrefix`, `totalNonD`,
`nonDSlots`, `stateSlots`), cache-mask index partitions and zero-padded list slices
(`uncachedIndices`, `cachedIndices`, `getBitD`, `takePad`), product-PMF marginals and Chebyshev
tail wrappers on `codeJointPMF` and `fourTopologyPMF`, and asymptotic collision/ceiling limits.

## Formalization notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2104_13556

/-! ### Strictly causal Phase-1 non-D counter and slot classification -/

section SlotClassification

private lemma length_filter_finRange {N : ℕ} (p : Fin N → Bool) :
    ((List.finRange N).filter p).length = (Finset.univ.filter fun t : Fin N ↦ p t = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter p)]; congr 1; ext t; simp

private lemma count_prefix_filter_finRange_getElem {N : ℕ} (p : Fin N → Bool) {r : ℕ}
    (hr : r < ((List.finRange N).filter p).length) :
    let L := (List.finRange N).filter p
    (Finset.univ.filter fun s : Fin (L[r]).val ↦
      p ⟨s.val, s.isLt.trans (L[r]).isLt⟩ = true).card = r := by
  intro L
  have hpw := List.pairwise_iff_getElem.1 (List.Pairwise.filter p (List.pairwise_iff_getElem.2
    fun _ _ _ _ hij ↦ by simpa [List.getElem_finRange] using hij) : L.Pairwise (· < ·))
  have hcard : (Finset.univ : Finset (Fin r)).card = (Finset.univ.filter fun s : Fin (L[r]).val ↦
      p ⟨s.val, s.isLt.trans (L[r]).isLt⟩ = true).card :=
    Finset.card_bij (fun i _ ↦ (⟨(L[i.val]'(i.isLt.trans hr)).val,
        hpw i.val r (i.isLt.trans hr) hr i.isLt⟩ : Fin (L[r]).val))
      (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        convert (List.mem_filter.1 (List.getElem_mem (i.isLt.trans hr))).2⟩)
      (fun i _ j _ hij ↦ Fin.ext <| by
        have hv : L[i.val]'(i.isLt.trans hr) = L[j.val]'(j.isLt.trans hr) :=
          Fin.ext (by simpa using congrArg Fin.val hij)
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact absurd hv (ne_of_lt (hpw _ _ _ _ h))
        · exact h
        · exact absurd hv.symm (ne_of_lt (hpw _ _ _ _ h)))
      (fun s hs ↦ by
        rcases List.getElem_of_mem (List.mem_filter.2 ⟨List.mem_finRange _,
          (Finset.mem_filter.1 hs).2⟩ : (⟨s.val, s.isLt.trans (L[r]).isLt⟩ : Fin N) ∈ L)
          with ⟨j, hj, hLj⟩
        have hval : (L[j]).val = s.val := congrArg Fin.val hLj
        refine ⟨⟨j, ?_⟩, Finset.mem_univ _, Fin.ext hval⟩
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact absurd hval (ne_of_gt s.isLt)
        · exact absurd (hval ▸ hpw r j hr hj hlt') (not_lt_of_gt s.isLt))
  simpa using hcard.symm

/-- Number of past time slots strictly before time $k$ whose channel state is not Topology $D$. -/
def nonDCountPrefix {k : ℕ} (hist : Fin k → ChannelState) : ℕ :=
  (Finset.univ.filter fun s : Fin k ↦ hist s ≠ topologyD).card
lemma nonDCountPrefix_def {k : ℕ} (hist : Fin k → ChannelState) :
    nonDCountPrefix hist = (Finset.univ.filter fun s : Fin k ↦ hist s ≠ topologyD).card := by rfl

variable {N : ℕ}

/-- Total number of non-Topology-$D$ time slots in a length-$N$ trajectory. -/
def totalNonD (G : Fin N → ChannelState) : ℕ :=
  (Finset.univ.filter fun t : Fin N ↦ G t ≠ topologyD).card
lemma totalNonD_def (G : Fin N → ChannelState) :
    totalNonD G = (Finset.univ.filter fun t : Fin N ↦ G t ≠ topologyD).card := by rfl
/-- Ordered list of time slots in `Fin N` where channel trajectory `G` is not Topology $D$. -/
def nonDSlots (G : Fin N → ChannelState) : List (Fin N) :=
  (List.finRange N).filter (fun t ↦ decide (G t ≠ topologyD))
lemma nonDSlots_def (G : Fin N → ChannelState) :
    nonDSlots G = (List.finRange N).filter (fun t ↦ decide (G t ≠ topologyD)) := by rfl
/-- Ordered list of time slots in `Fin N` where channel trajectory `G` realizes state `g₀`. -/
def stateSlots (G : Fin N → ChannelState) (g₀ : ChannelState) : List (Fin N) :=
  (List.finRange N).filter (fun t ↦ decide (G t = g₀))
lemma stateSlots_def (G : Fin N → ChannelState) (g₀ : ChannelState) :
    stateSlots G g₀ = (List.finRange N).filter (fun t ↦ decide (G t = g₀)) := by rfl

theorem length_nonDSlots (G : Fin N → ChannelState) : (nonDSlots G).length = totalNonD G := by
  rw [nonDSlots_def, length_filter_finRange, totalNonD_def]; simp only [decide_eq_true_eq]
theorem length_stateSlots (G : Fin N → ChannelState) (g₀ : ChannelState) :
    (stateSlots G g₀).length = countState G g₀ := by
  rw [stateSlots_def, length_filter_finRange, countState_def]; simp only [decide_eq_true_eq]
@[simp, grind =] theorem mem_nonDSlots_iff (G : Fin N → ChannelState) (t : Fin N) :
    t ∈ nonDSlots G ↔ G t ≠ topologyD := by simp [nonDSlots_def]
theorem nodup_nonDSlots (G : Fin N → ChannelState) : (nonDSlots G).Nodup :=
  (List.nodup_finRange N).filter _
@[simp, grind =] theorem mem_stateSlots_iff (G : Fin N → ChannelState) (g₀ : ChannelState)
    (t : Fin N) : t ∈ stateSlots G g₀ ↔ G t = g₀ := by simp [stateSlots_def]
theorem nodup_stateSlots (G : Fin N → ChannelState) (g₀ : ChannelState) :
    (stateSlots G g₀).Nodup := (List.nodup_finRange N).filter _

/-- On any trajectory supported on `{A, B, C, D}`, `totalNonD G` equals `countState A + B + C`. -/
theorem totalNonD_eq_sum_of_support {G : Fin N → ChannelState}
    (hG : ∀ t : Fin N, G t = topologyA ∨ G t = topologyB ∨ G t = topologyC ∨ G t = topologyD) :
    totalNonD G = countState G topologyA + countState G topologyB + countState G topologyC := by
  let S (g : ChannelState) := Finset.univ.filter fun t : Fin N ↦ G t = g
  have hd : ∀ {a b}, a ≠ b → Disjoint (S a) (S b) := fun hab ↦
    Finset.disjoint_filter.2 fun _ _ ha hb ↦ hab (ha.symm.trans hb)
  have heq : (Finset.univ.filter fun t : Fin N ↦ G t ≠ topologyD) =
      S topologyA ∪ S topologyB ∪ S topologyC := by
    ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases hG t with h | h | h | h <;> simp [h, topologyA_ne_topologyD, topologyB_ne_topologyD,
      topologyC_ne_topologyD, topologyA_ne_topologyD.symm, topologyB_ne_topologyD.symm,
      topologyC_ne_topologyD.symm]
  rw [totalNonD_def, heq, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.2 ⟨hd topologyA_ne_topologyC, hd topologyB_ne_topologyC⟩),
    Finset.card_union_of_disjoint (hd topologyA_ne_topologyB),
    countState_def, countState_def, countState_def]

/-- The `r`-th entry of `nonDSlots G` has strictly causal non-$D$ prefix count `r` and state
$\ne D$. -/
theorem nonDCountPrefix_nonDSlots_getElem (G : Fin N → ChannelState) {r : ℕ}
    (hr : r < (nonDSlots G).length) :
    nonDCountPrefix (causalPrefix G ((nonDSlots G)[r])) = r ∧
      G ((nonDSlots G)[r]) ≠ topologyD := by
  refine ⟨?_, (mem_nonDSlots_iff G _).1 (List.getElem_mem hr)⟩
  have h := count_prefix_filter_finRange_getElem (fun t : Fin N ↦ decide (G t ≠ topologyD))
    (by simpa [nonDSlots_def] using hr)
  change (Finset.univ.filter fun s : Fin ((nonDSlots G)[r]).val ↦
    decide (G ⟨s.val, s.isLt.trans ((nonDSlots G)[r]).isLt⟩ ≠ topologyD) = true).card = r at h
  rw [nonDCountPrefix_def, causalPrefix_def]; exact (congrArg Finset.card (by ext s; simp)).trans h

theorem nonDCountPrefix_causalPrefix_lt_totalNonD {G : Fin N → ChannelState} {t : Fin N}
    (ht : G t ≠ topologyD) : nonDCountPrefix (causalPrefix G t) < totalNonD G := by
  rcases List.getElem_of_mem ((mem_nonDSlots_iff G t).2 ht) with ⟨r, hr, hrt⟩
  rw [← hrt, (nonDCountPrefix_nonDSlots_getElem G hr).1, ← length_nonDSlots]; exact hr

theorem nonDSlots_getElem_eq {G : Fin N → ChannelState} {t : Fin N} (ht : G t ≠ topologyD) :
    (nonDSlots G)[nonDCountPrefix (causalPrefix G t)]'(by
      rw [length_nonDSlots]; exact nonDCountPrefix_causalPrefix_lt_totalNonD ht) = t := by
  rcases List.getElem_of_mem ((mem_nonDSlots_iff G t).2 ht) with ⟨r, hr, hrt⟩
  have hcnt : nonDCountPrefix (causalPrefix G t) = r :=
    hrt ▸ (nonDCountPrefix_nonDSlots_getElem G hr).1
  simp_rw [hcnt]; exact hrt
end SlotClassification

/-! ### Cache mask index partition and list-to-vector padding -/

section CachePartitionAndPadding
variable {m : ℕ}

/-- Ordered list of uncached message bit indices ($\ell \in \mathrm{Fin}\,m$ with $e_\ell = 0$). -/
def uncachedIndices (e : Fin m → ZMod 2) : List (Fin m) :=
  (List.finRange m).filter (fun ℓ ↦ decide (e ℓ = 0))
lemma uncachedIndices_def (e : Fin m → ZMod 2) :
    uncachedIndices e = (List.finRange m).filter (fun ℓ ↦ decide (e ℓ = 0)) := by rfl
/-- Ordered list of cached message bit indices ($\ell \in \mathrm{Fin}\,m$ with $e_\ell = 1$). -/
def cachedIndices (e : Fin m → ZMod 2) : List (Fin m) :=
  (List.finRange m).filter (fun ℓ ↦ decide (e ℓ = 1))
lemma cachedIndices_def (e : Fin m → ZMod 2) :
    cachedIndices e = (List.finRange m).filter (fun ℓ ↦ decide (e ℓ = 1)) := by rfl

theorem length_uncachedIndices (e : Fin m → ZMod 2) :
    (uncachedIndices e).length = (Finset.univ.filter fun ℓ : Fin m ↦ e ℓ = 0).card := by
  rw [uncachedIndices_def, length_filter_finRange]; simp only [decide_eq_true_eq]
theorem length_cachedIndices (e : Fin m → ZMod 2) :
    (cachedIndices e).length = (Finset.univ.filter fun ℓ : Fin m ↦ e ℓ = 1).card := by
  rw [cachedIndices_def, length_filter_finRange]; simp only [decide_eq_true_eq]
theorem mem_uncached_or_cached (e : Fin m → ZMod 2) (ℓ : Fin m) : e ℓ = 0 ∨ e ℓ = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (e ℓ)
theorem length_uncachedIndices_add_cachedIndices (e : Fin m → ZMod 2) :
    (uncachedIndices e).length + (cachedIndices e).length = m := by
  rw [length_uncachedIndices, length_cachedIndices,
    show (Finset.univ.filter fun ℓ : Fin m ↦ e ℓ = 1) =
      Finset.univ.filter fun ℓ : Fin m ↦ ¬ e ℓ = 0 from by
      ext ℓ; simpa using (by decide : ∀ x : ZMod 2, x = 1 ↔ ¬ x = 0) (e ℓ)]
  simpa using Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun ℓ ↦ e ℓ = 0) (f := fun _ ↦ (1 : ℕ))
@[simp, grind =] theorem mem_uncachedIndices_iff (e : Fin m → ZMod 2) (ℓ : Fin m) :
    ℓ ∈ uncachedIndices e ↔ e ℓ = 0 := by simp [uncachedIndices_def]
@[simp, grind =] theorem mem_cachedIndices_iff (e : Fin m → ZMod 2) (ℓ : Fin m) :
    ℓ ∈ cachedIndices e ↔ e ℓ = 1 := by simp [cachedIndices_def]
theorem nodup_uncachedIndices (e : Fin m → ZMod 2) : (uncachedIndices e).Nodup :=
  (List.nodup_finRange m).filter _
theorem nodup_cachedIndices (e : Fin m → ZMod 2) : (cachedIndices e).Nodup :=
  (List.nodup_finRange m).filter _
theorem cacheOutput_eq_some_of_eq_one (e w : Fin m → ZMod 2) {ℓ : Fin m} (h : e ℓ = 1) :
    cacheOutput e w ℓ = some (w ℓ) := by simp [cacheOutput_apply, h]

/-- Converts a bit list `L` to a length-`k` vector by zero-padding past `L.length`. -/
def getBitD (L : List (ZMod 2)) (k : ℕ) : Fin k → ZMod 2 := fun j ↦ L.getD j.val 0
lemma getBitD_def (L : List (ZMod 2)) (k : ℕ) : getBitD L k = fun j ↦ L.getD j.val 0 := by rfl
@[simp, grind =] lemma getBitD_apply (L : List (ZMod 2)) (k : ℕ) (j : Fin k) :
    getBitD L k j = L.getD j.val 0 := by rfl
lemma getBitD_eq_getElem {L : List (ZMod 2)} {k : ℕ} {j : Fin k} (h : j.val < L.length) :
    getBitD L k j = L[j.val] := by simp [getBitD_apply, List.getElem?_eq_getElem h]

/-- Extracts a length-`k` slice starting at `offset` from `v`, zero-padding past `v.length`. -/
def takePad {k : ℕ} (v : List (ZMod 2)) (offset : ℕ) : Fin k → ZMod 2 :=
  fun j ↦ v.getD (offset + j.val) 0
lemma takePad_def {k : ℕ} (v : List (ZMod 2)) (offset : ℕ) :
    takePad (k := k) v offset = fun j ↦ v.getD (offset + j.val) 0 := by rfl
@[simp, grind =] lemma takePad_apply {k : ℕ} (v : List (ZMod 2)) (offset : ℕ) (j : Fin k) :
    takePad v offset j = v.getD (offset + j.val) 0 := by rfl
lemma takePad_eq_getElem {k : ℕ} {L : List (ZMod 2)} {offset : ℕ} {j : Fin k}
    (h : offset + j.val < L.length) : takePad L offset j = L[offset + j.val] := by
  simp [takePad_apply, List.getElem?_eq_getElem h]
end CachePartitionAndPadding

/-! ### Product-PMF marginals, union bounds, and Chebyshev wrappers -/

section ProductPMFMarginals

private lemma pmf_prob_map_filter {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (P : β → Prop) [DecidablePred P] :
    (∑ a : α with P (f a), (p a).toReal) = ∑ b : β with P b, (p.map f b).toReal := by
  classical
  have heq : (∑ b : β with P b, p.map f b) = ∑ a : α with P (f a), p a := by
    simp_rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    trans ∑ b : β, ∑ a : α, if P b then if b = f a then p a else 0 else 0
    · exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (f a) (fun _ _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [← ENNReal.toReal_sum (fun b _ ↦ (p.map f).apply_ne_top b),
    ← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), heq]

/-- Restricting `PMF.pi (fun _ : ι ↦ p)` along any embedding `f : κ ↪ ι` yields
`PMF.pi (fun _ : κ ↦ p)`. -/
theorem map_comp_emb_pmf_pi {ι κ α : Type*} [Fintype ι] [Fintype κ] (p : PMF α) (f : κ ↪ ι) :
    (PMF.pi fun _ : ι ↦ p).map (fun G ↦ G ∘ f) = PMF.pi fun _ : κ ↦ p := by
  classical
  let e : (ι → α) ≃ (κ → α) × ({j : ι // j ∉ Set.range f} → α) :=
    { toFun := fun G ↦ (G ∘ f, fun j ↦ G j.1)
      invFun := fun xy i ↦ if h : ∃ k, f k = i then xy.1 (Classical.choose h) else xy.2 ⟨i, h⟩
      left_inv := fun G ↦ funext fun i ↦ by
        dsimp only; split_ifs with h; exacts [congrArg G (Classical.choose_spec h), rfl]
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext fun k ↦ by
          have hex : ∃ k', f k' = f k := ⟨k, rfl⟩
          simp only [Function.comp_apply, hex, ↓reduceDIte]
          exact congrArg x (f.injective (Classical.choose_spec hex)))
        (funext fun ⟨i, hi⟩ ↦ by dsimp only; split_ifs with h; exacts [absurd h hi, rfl]) }
  have hcomp : ∀ x' y, e.symm (x', y) ∘ f = x' := fun x' y ↦ by
    simpa [e] using congrArg Prod.fst (e.right_inv (x', y))
  have hprod : ∀ x y, PMF.pi (fun _ : ι ↦ p) (e.symm (x, y)) =
      PMF.pi (fun _ : κ ↦ p) x * PMF.pi (fun _ : {j : ι // j ∉ Set.range f} ↦ p) y := fun x y ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ i ∈ Set.range f)]
    congr 1
    · rw [show (Finset.univ.filter fun i : ι ↦ i ∈ Set.range f) = Finset.univ.image f from by
        ext i; simp, Finset.prod_image (fun _ _ _ _ h ↦ f.injective h)]
      exact Finset.prod_congr rfl fun k _ ↦ congrArg p (congrFun (hcomp x y) k)
    · refine Finset.prod_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.1 hi).2⟩ : {j : ι // j ∉ range f}))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)
        (fun i hi ↦ by have hni : ¬ ∃ k, f k = i := (Finset.mem_filter.1 hi).2; simp [e, hni])
  ext x; rw [PMF.map_apply, ← e.symm.tsum_eq, _root_.tsum_prod']
  trans ∑' x' : κ → α, if x = x' then PMF.pi (fun _ : κ ↦ p) x' else 0
  · refine tsum_congr fun x' ↦ ?_; simp_rw [hcomp, hprod]
    by_cases hx : x = x'
    · simp only [hx, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp [hx]
  · rw [tsum_eq_single x (fun _ hx' ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hx')]
    exact ite_eq_left_iff.2 fun h ↦ absurd rfl h

section CodeJointMarginals
variable (P_G : PMF ChannelState) (ε : Fin 2 → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1)
  (n : ℕ) (m : Fin 2 → ℕ)

/-- Union bound for events under `codeJointPMF`. -/
theorem codeJointPMF_prob_filter_le_add (P Q : CodeSample n m → Prop) [DecidablePred P]
    [DecidablePred Q] :
    (∑ ω : CodeSample n m with P ω ∨ Q ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) ≤
      (∑ ω : CodeSample n m with P ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) +
      (∑ ω : CodeSample n m with Q ω, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) := by
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ ↦ by
    by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ, ENNReal.toReal_nonneg]

/-- Marginal distribution of user `i`'s cache mask `ω.2.1 i` under `codeJointPMF`. -/
theorem map_mask_codeJointPMF (i : Fin 2) :
    (codeJointPMF P_G ε hε0 hε1 n m).map (fun ω ↦ ω.2.1 i) =
      PMF.pi (fun _ : Fin (m i) ↦
        bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))) := by
  have hE : (codeJointPMF P_G ε hε0 hε1 n m).map (fun ω ↦ ω.2.1) =
      PMF.pi (fun j : Fin 2 ↦ PMF.pi fun _ : Fin (m j) ↦
        bernoulliBitPMF (ε (otherUser j)) (hε0 (otherUser j)) (hε1 (otherUser j))) := by
    rw [codeJointPMF_def, PMF.map_bind]
    simp_rw [PMF.map_bind, PMF.map_comp,
      show ∀ (W E : ∀ j : Fin 2, Fin (m j) → ZMod 2),
        (fun ω : CodeSample n m ↦ ω.2.1) ∘ (fun G ↦ (W, E, G)) = Function.const _ E from
        fun _ _ ↦ rfl, PMF.map_const, PMF.bind_pure, PMF.bind_const]
  rw [show (fun ω : CodeSample n m ↦ ω.2.1 i) = (fun E : ∀ j : Fin 2, Fin (m j) → ZMod 2 ↦ E i) ∘
      (fun ω ↦ ω.2.1) from rfl, ← PMF.map_comp, hE, map_eval_pi]

/-- Marginal distribution of the channel state trajectory `ω.2.2` under `codeJointPMF`. -/
theorem map_channel_codeJointPMF :
    (codeJointPMF P_G ε hε0 hε1 n m).map (fun ω ↦ ω.2.2) = PMF.pi (fun _ : Fin n ↦ P_G) := by
  rw [codeJointPMF_def, PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.map_comp,
    show ∀ (W E : ∀ j : Fin 2, Fin (m j) → ZMod 2),
      (fun ω : CodeSample n m ↦ ω.2.2) ∘ (fun G ↦ (W, E, G)) = id from fun _ _ ↦ rfl,
    PMF.map_id, PMF.bind_const]

/-- Marginal event probability for user `i`'s cache mask under `codeJointPMF`. -/
theorem codeJointPMF_prob_event_mask (i : Fin 2) (P : (Fin (m i) → ZMod 2) → Prop)
    [DecidablePred P] :
    (∑ ω : CodeSample n m with P (ω.2.1 i), (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) =
      ∑ e : Fin (m i) → ZMod 2 with P e,
        (PMF.pi (fun _ : Fin (m i) ↦
          bernoulliBitPMF (ε (otherUser i)) (hε0 (otherUser i)) (hε1 (otherUser i))) e).toReal := by
  rw [pmf_prob_map_filter _ (fun ω : CodeSample n m ↦ ω.2.1 i) P, map_mask_codeJointPMF]
/-- Marginal event probability for the full channel trajectory under `codeJointPMF`. -/
theorem codeJointPMF_prob_event_channel (P : (Fin n → ChannelState) → Prop) [DecidablePred P] :
    (∑ ω : CodeSample n m with P ω.2.2, (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) =
      ∑ G : Fin n → ChannelState with P G, (PMF.pi (fun _ : Fin n ↦ P_G) G).toReal := by
  rw [pmf_prob_map_filter _ (fun ω : CodeSample n m ↦ ω.2.2) P, map_channel_codeJointPMF]
/-- Marginal event probability for any embedded slice `ω.2.2 ∘ f` (`f : Fin k ↪ Fin n`). -/
theorem codeJointPMF_prob_event_channel_block {k : ℕ} (f : Fin k ↪ Fin n)
    (P : (Fin k → ChannelState) → Prop) [DecidablePred P] :
    (∑ ω : CodeSample n m with P (ω.2.2 ∘ f), (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) =
      ∑ G : Fin k → ChannelState with P G, (PMF.pi (fun _ : Fin k ↦ P_G) G).toReal := by
  rw [pmf_prob_map_filter _ (fun ω : CodeSample n m ↦ ω.2.2 ∘ f) P,
    show (fun ω : CodeSample n m ↦ ω.2.2 ∘ f) =
      (fun G : Fin n → ChannelState ↦ G ∘ f) ∘ (fun ω ↦ ω.2.2) from rfl,
    ← PMF.map_comp, map_channel_codeJointPMF, map_comp_emb_pmf_pi]

private lemma sum_filter_bernoulli_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ b : ZMod 2 with b = 0, (bernoulliBitPMF p hp0 hp1 b).toReal) = p := by
  rw [Finset.sum_filter, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp [hp0]
private lemma sum_filter_bernoulli_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ b : ZMod 2 with b = 1, (bernoulliBitPMF p hp0 hp1 b).toReal) = 1 - p := by
  rw [Finset.sum_filter, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp [sub_nonneg.2 hp1]

theorem prob_uncached_upper_le (i : Fin 2) {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ ω : CodeSample n m with
        (m i : ℝ) * ε (otherUser i) + t_dev ≤ ((uncachedIndices (ω.2.1 i)).length : ℝ),
      (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) ≤ (m i : ℝ) / (4 * t_dev ^ 2) := by
  rw [codeJointPMF_prob_event_mask _ _ _ _ _ _ i
    (fun e ↦ (m i : ℝ) * ε (otherUser i) + t_dev ≤ ((uncachedIndices e).length : ℝ))]
  simpa only [length_uncachedIndices, sum_filter_bernoulli_zero] using
    pmf_pi_chebyshev_upper (bernoulliBitPMF (ε (otherUser i)) (hε0 _) (hε1 _)) (· = 0) (m i) ht
theorem prob_uncached_lower_le (i : Fin 2) {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ ω : CodeSample n m with
        ((uncachedIndices (ω.2.1 i)).length : ℝ) ≤ (m i : ℝ) * ε (otherUser i) - t_dev,
      (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) ≤ (m i : ℝ) / (4 * t_dev ^ 2) := by
  rw [codeJointPMF_prob_event_mask _ _ _ _ _ _ i
    (fun e ↦ ((uncachedIndices e).length : ℝ) ≤ (m i : ℝ) * ε (otherUser i) - t_dev)]
  simpa only [length_uncachedIndices, sum_filter_bernoulli_zero] using
    pmf_pi_chebyshev_lower (bernoulliBitPMF (ε (otherUser i)) (hε0 _) (hε1 _)) (· = 0) (m i) ht
theorem prob_cached_upper_le (i : Fin 2) {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ ω : CodeSample n m with
        (m i : ℝ) * (1 - ε (otherUser i)) + t_dev ≤ ((cachedIndices (ω.2.1 i)).length : ℝ),
      (codeJointPMF P_G ε hε0 hε1 n m ω).toReal) ≤ (m i : ℝ) / (4 * t_dev ^ 2) := by
  rw [codeJointPMF_prob_event_mask _ _ _ _ _ _ i
    (fun e ↦ (m i : ℝ) * (1 - ε (otherUser i)) + t_dev ≤ ((cachedIndices e).length : ℝ))]
  simpa only [length_cachedIndices, sum_filter_bernoulli_one] using
    pmf_pi_chebyshev_upper (bernoulliBitPMF (ε (otherUser i)) (hε0 _) (hε1 _)) (· = 1) (m i) ht
end CodeJointMarginals

section FourTopologyChebyshev
variable (N : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)

theorem prob_countState_upper_le (g₀ : ChannelState) {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ G : Fin N → ChannelState with
        (N : ℝ) * (fourTopologyPMF δ hδ0 hδ1 g₀).toReal + t_dev ≤ (countState G g₀ : ℝ),
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) :=
  by simpa only [countState_def, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_singleton] using
    pmf_pi_chebyshev_upper (fourTopologyPMF δ hδ0 hδ1) (fun g ↦ g = g₀) N ht
theorem prob_countState_lower_le (g₀ : ChannelState) {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ G : Fin N → ChannelState with
        (countState G g₀ : ℝ) ≤ (N : ℝ) * (fourTopologyPMF δ hδ0 hδ1 g₀).toReal - t_dev,
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) :=
  by simpa only [countState_def, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_singleton] using
    pmf_pi_chebyshev_lower (fourTopologyPMF δ hδ0 hδ1) (fun g ↦ g = g₀) N ht

private lemma prob_fourTopology_pair_lower_le {g₁ g₂ : ChannelState} (hne : g₁ ≠ g₂)
    (hq : (∑ g : ChannelState with g = g₁ ∨ g = g₂, (fourTopologyPMF δ hδ0 hδ1 g).toReal) = 1 - δ)
    {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ G : Fin N → ChannelState with
        ((countState G g₁ + countState G g₂ : ℕ) : ℝ) ≤ (N : ℝ) * (1 - δ) - t_dev,
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) :=
  by
  have hcard : ∀ G : Fin N → ChannelState,
      (Finset.univ.filter fun t : Fin N ↦ G t = g₁ ∨ G t = g₂).card =
        countState G g₁ + countState G g₂ := fun G ↦ by
    rw [countState_def, countState_def, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)), ← Finset.filter_or]
  simpa only [hq, hcard] using
    pmf_pi_chebyshev_lower (fourTopologyPMF δ hδ0 hδ1) (fun g ↦ g = g₁ ∨ g = g₂) N ht

theorem prob_countState_AB_lower_le {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ G : Fin N → ChannelState with
        ((countState G topologyA + countState G topologyB : ℕ) : ℝ) ≤ (N : ℝ) * (1 - δ) - t_dev,
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) :=
  prob_fourTopology_pair_lower_le N δ hδ0 hδ1 topologyA_ne_topologyB (by
    rw [sum_filter_fourTopologyPMF_toReal]
    simp only [true_or, or_true, ↓reduceIte, topologyA_ne_topologyC.symm,
      topologyB_ne_topologyC.symm, topologyA_ne_topologyD.symm, topologyB_ne_topologyD.symm,
      or_self]; ring) ht
theorem prob_countState_AC_lower_le {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ G : Fin N → ChannelState with
        ((countState G topologyA + countState G topologyC : ℕ) : ℝ) ≤ (N : ℝ) * (1 - δ) - t_dev,
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) :=
  prob_fourTopology_pair_lower_le N δ hδ0 hδ1 topologyA_ne_topologyC (by
    rw [sum_filter_fourTopologyPMF_toReal]
    simp only [true_or, or_true, ↓reduceIte, topologyA_ne_topologyB.symm, topologyB_ne_topologyC,
      topologyA_ne_topologyD.symm, topologyC_ne_topologyD.symm, or_self]; ring) ht

private lemma sum_filter_fourTopologyPMF_nonD :
    (∑ g : ChannelState with g ≠ topologyD, (fourTopologyPMF δ hδ0 hδ1 g).toReal) = 1 - δ ^ 2 := by
  rw [sum_filter_fourTopologyPMF_toReal]
  simp only [ne_eq, topologyA_ne_topologyD, topologyB_ne_topologyD, topologyC_ne_topologyD,
    not_false_eq_true, ↓reduceIte, not_true_eq_false]; ring

theorem prob_totalNonD_lower_le {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ G : Fin N → ChannelState with (totalNonD G : ℝ) ≤ (N : ℝ) * (1 - δ ^ 2) - t_dev,
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) :=
  by simpa only [sum_filter_fourTopologyPMF_nonD, totalNonD_def] using
    pmf_pi_chebyshev_lower (fourTopologyPMF δ hδ0 hδ1) (fun g ↦ g ≠ topologyD) N ht
theorem prob_totalNonD_upper_le {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ G : Fin N → ChannelState with (N : ℝ) * (1 - δ ^ 2) + t_dev ≤ (totalNonD G : ℝ),
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) :=
  by simpa only [sum_filter_fourTopologyPMF_nonD, totalNonD_def] using
    pmf_pi_chebyshev_upper (fourTopologyPMF δ hδ0 hδ1) (fun g ↦ g ≠ topologyD) N ht
theorem prob_countState_ABC_lower_le {t_dev : ℝ} (ht : 0 < t_dev) :
    (∑ G : Fin N → ChannelState with
        ((countState G topologyA + countState G topologyB + countState G topologyC : ℕ) : ℝ) ≤
          (N : ℝ) * (1 - δ ^ 2) - t_dev,
      (PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G).toReal) ≤ (N : ℝ) / (4 * t_dev ^ 2) :=
  by
  refine (le_of_eq ?_).trans (prob_totalNonD_lower_le N δ hδ0 hδ1 ht)
  rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun G _ ↦ ?_
  by_cases hG : PMF.pi (fun _ : Fin N ↦ fourTopologyPMF δ hδ0 hδ1) G = 0
  · simp [hG]
  · rw [totalNonD_eq_sum_of_support (fourTopologyPMF_support_eq δ hδ0 hδ1 hG)]
end FourTopologyChebyshev
end ProductPMFMarginals

/-! ### Asymptotic collision-bound and linear-slack helpers -/

section AsymptoticHelpers

private lemma tendsto_two_pow_div_two_pow_linear (k c : ℕ → ℕ)
    (h : Filter.Tendsto (fun m ↦ (c m : ℝ) - (k m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m ↦ (2 : ℝ) ^ (k m) / (2 : ℝ) ^ (c m)) Filter.atTop (nhds 0) := by
  have hsub : Filter.Tendsto (fun m ↦ c m - k m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun M ↦ by
      filter_upwards [(Filter.tendsto_atTop.1 h) (M : ℝ)] with m hm
      have : k m + M ≤ c m := by exact_mod_cast (by linarith : (k m : ℝ) + M ≤ c m)
      omega
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp hsub)
  filter_upwards [(Filter.tendsto_atTop.1 h) 0] with m hm
  have hkc : k m ≤ c m := by exact_mod_cast (by linarith : (k m : ℝ) ≤ c m)
  rw [show (2 : ℝ) ^ (c m) = (2 : ℝ) ^ (k m) * (2 : ℝ) ^ (c m - k m) by
    rw [← pow_add, Nat.add_sub_of_le hkc], div_mul_eq_div_div, div_self (by positivity)]
  simp only [Function.comp_apply, one_div_pow]; exact le_rfl

/-- Exponential vanishing of $(2^{k(m)} - 1) / 2^{c(m)}$ whenever $c(m) - k(m) \to \infty$. -/
theorem tendsto_two_pow_sub_one_div_two_pow_linear (k c : ℕ → ℕ)
    (h : Filter.Tendsto (fun m ↦ (c m : ℝ) - (k m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m ↦ ((2 : ℝ) ^ (k m) - 1) / (2 : ℝ) ^ (c m)) Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ div_nonneg (sub_nonneg.2 (by exact_mod_cast Nat.one_le_two_pow))
      (by positivity)) (fun _ ↦ div_le_div_of_nonneg_right (by linarith) (by positivity))
    (tendsto_two_pow_div_two_pow_linear k c h)

/-- Exponential vanishing of $(2^{k_1(m)} - 1)(2^{k_2(m)} - 1) / 2^{c(m)}$ whenever
$c(m) - (k_1(m) + k_2(m)) \to \infty$. -/
theorem tendsto_two_pow_prod_div_two_pow_linear (k₁ k₂ c : ℕ → ℕ)
    (h : Filter.Tendsto (fun m ↦ (c m : ℝ) - ((k₁ m : ℝ) + (k₂ m : ℝ)))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m ↦ (((2 : ℝ) ^ (k₁ m) - 1) * ((2 : ℝ) ^ (k₂ m) - 1)) / (2 : ℝ) ^ (c m))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ div_nonneg (mul_nonneg (sub_nonneg.2 (by exact_mod_cast Nat.one_le_two_pow))
      (sub_nonneg.2 (by exact_mod_cast Nat.one_le_two_pow))) (by positivity))
    (fun _ ↦ div_le_div_of_nonneg_right (by
      rw [pow_add]; exact mul_le_mul (by linarith) (by linarith)
        (sub_nonneg.2 (by exact_mod_cast Nat.one_le_two_pow)) (by positivity)) (by positivity))
    (tendsto_two_pow_div_two_pow_linear (fun m ↦ k₁ m + k₂ m) c (by simpa only [Nat.cast_add]))

/-- Vanishing of $C / (c \cdot m)$ as $m \to \infty$. -/
theorem tendsto_inv_linear_zero (C c : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ C / (c * (m : ℝ))) Filter.atTop (nhds 0) := by
  rw [show (fun m : ℕ ↦ C / (c * (m : ℝ))) = fun m : ℕ ↦ (C / c) * (1 / (m : ℝ)) from
    funext fun _ ↦ by ring]
  simpa using (tendsto_const_nhds (x := C / c)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Convergence of $\lceil a m \rceil / m \to a$ as $m \to \infty$ for $a \ge 0$. -/
theorem tendsto_nat_ceil_div {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun m : ℕ ↦ (⌈a * (m : ℝ)⌉₊ : ℝ) / (m : ℝ)) Filter.atTop (nhds a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (by filter_upwards [Filter.eventually_gt_atTop 0] with m hm
        rw [le_div_iff₀ (Nat.cast_pos.2 hm)]; exact Nat.le_ceil _)
    (by filter_upwards [Filter.eventually_gt_atTop 0] with m hm
        have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
        rw [div_le_iff₀ hmpos, add_mul, inv_mul_cancel₀ hmpos.ne']
        exact (Nat.ceil_lt_add_one (mul_nonneg ha (Nat.cast_nonneg m))).le)

/-- Convergence of $\lceil a (m + 1) \rceil / \lceil a m \rceil \to 1$ for $a > 0$. -/
theorem tendsto_nat_ceil_succ_div {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun m : ℕ ↦ (⌈a * ((m + 1 : ℕ) : ℝ)⌉₊ : ℝ) / (⌈a * (m : ℝ)⌉₊ : ℝ))
      Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hratio : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) :=
    h1.congr' (by filter_upwards [Filter.eventually_gt_atTop 0] with m hm
                  have : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'; push_cast; field_simp)
  have hquot := (((tendsto_nat_ceil_div ha.le).comp (Filter.tendsto_add_atTop_nat 1)).mul
    hratio).div (tendsto_nat_ceil_div ha.le) ha.ne'
  rw [mul_one, div_self ha.ne'] at hquot
  refine hquot.congr' (by
    filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have hceil0 : (⌈a * (m : ℝ)⌉₊ : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 (Nat.ceil_pos.2 (mul_pos ha (Nat.cast_pos.2 hm)))).ne'
    change ((⌈a * ((m + 1 : ℕ) : ℝ)⌉₊ : ℝ) / ((m + 1 : ℕ) : ℝ) *
        (((m + 1 : ℕ) : ℝ) / (m : ℝ))) / ((⌈a * (m : ℝ)⌉₊ : ℝ) / (m : ℝ)) = _
    rw [div_mul_div_cancel₀ hm1, div_div_div_cancel_right₀ hm0])

end AsymptoticHelpers

/-! ### Phase-1 prefix slot counts and bit lists -/

section Phase1PrefixLists

/-- First `k` non-$D$ time slots in channel trajectory `G`. -/
def phase1PrefixSlots {N : ℕ} (G : Fin N → ChannelState) (k : ℕ) : List (Fin N) :=
  (nonDSlots G).take k

/-- Definitional unfolding of `phase1PrefixSlots`. -/
lemma phase1PrefixSlots_def {N : ℕ} (G : Fin N → ChannelState) (k : ℕ) :
    phase1PrefixSlots G k = (nonDSlots G).take k := by rfl

/-- Number of time slots realizing state `g₀` among the first `k` non-$D$ slots of `G`. -/
def phase1StateCount {N : ℕ} (G : Fin N → ChannelState) (k : ℕ) (g₀ : ChannelState) : ℕ :=
  ((phase1PrefixSlots G k).filter (fun t ↦ decide (G t = g₀))).length

/-- Definitional unfolding of `phase1StateCount`. -/
lemma phase1StateCount_def {N : ℕ} (G : Fin N → ChannelState) (k : ℕ) (g₀ : ChannelState) :
    phase1StateCount G k g₀ =
      ((phase1PrefixSlots G k).filter (fun t ↦ decide (G t = g₀))).length := by rfl

private lemma count_stateSlots_eq_length_filter_nonDSlots {N : ℕ} (G : Fin N → ChannelState)
    {g₀ : ChannelState} (hg₀ : g₀ ≠ topologyD) :
    countState G g₀ = ((nonDSlots G).filter (fun t ↦ decide (G t = g₀))).length := by
  rw [← length_stateSlots, stateSlots_def, nonDSlots_def, List.filter_filter]
  congr 1
  refine List.filter_congr fun t _ ↦ ?_
  by_cases ht : G t = g₀
  · simp [ht, hg₀]
  · simp [ht]

/-- Among the first `k` non-$D$ slots, the count of state `g₀` is at most the total count
`countState G g₀`. -/
theorem phase1StateCount_le_countState {N : ℕ} (G : Fin N → ChannelState) (k : ℕ)
    (g₀ : ChannelState) : phase1StateCount G k g₀ ≤ countState G g₀ := by
  by_cases hg₀ : g₀ = topologyD
  · subst hg₀
    have hzero : phase1StateCount G k topologyD = 0 := by
      rw [phase1StateCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t ht
      have hnd : G t ≠ topologyD :=
        (mem_nonDSlots_iff G t).1 (List.mem_of_mem_take (phase1PrefixSlots_def G k ▸ ht))
      simp [hnd]
    rw [hzero]
    exact Nat.zero_le _
  · rw [phase1StateCount_def, phase1PrefixSlots_def,
      count_stateSlots_eq_length_filter_nonDSlots G hg₀]
    exact ((List.take_sublist k (nonDSlots G)).filter _).length_le

/-- The total count `countState G g₀` exceeds the count in the first `k` non-$D$ slots by at most
`totalNonD G - k`. -/
theorem countState_le_phase1StateCount_add {N : ℕ} (G : Fin N → ChannelState) (k : ℕ)
    (g₀ : ChannelState) (hg₀ : g₀ ≠ topologyD) :
    countState G g₀ ≤ phase1StateCount G k g₀ + (totalNonD G - k) := by
  rw [count_stateSlots_eq_length_filter_nonDSlots G hg₀, phase1StateCount_def,
    phase1PrefixSlots_def]
  have hsplit : nonDSlots G = (nonDSlots G).take k ++ (nonDSlots G).drop k :=
    (List.take_append_drop k (nonDSlots G)).symm
  conv_lhs => rw [hsplit]
  rw [List.filter_append, List.length_append]
  refine Nat.add_le_add_left ?_ _
  calc ((nonDSlots G).drop k |>.filter (fun t ↦ decide (G t = g₀))).length
      ≤ ((nonDSlots G).drop k).length := List.length_filter_le _ _
    _ = (nonDSlots G).length - k := List.length_drop
    _ = totalNonD G - k := by rw [length_nonDSlots]

/-- Ordered list of coded bits transmitted in state-`g₀` slots among the first `k` non-$D$ slots of
`G`. -/
def phase1StateBits {N : ℕ} (G : Fin N → ChannelState) (k : ℕ) (u : Fin k → ZMod 2)
    (g₀ : ChannelState) : List (ZMod 2) :=
  ((phase1PrefixSlots G k).filter (fun t ↦ decide (G t = g₀))).map
    (fun t ↦ if h : nonDCountPrefix (causalPrefix G t) < k then u ⟨_, h⟩ else 0)

/-- Definitional unfolding of `phase1StateBits`. -/
lemma phase1StateBits_def {N : ℕ} (G : Fin N → ChannelState) (k : ℕ) (u : Fin k → ZMod 2)
    (g₀ : ChannelState) :
    phase1StateBits G k u g₀ =
      ((phase1PrefixSlots G k).filter (fun t ↦ decide (G t = g₀))).map
        (fun t ↦ if h : nonDCountPrefix (causalPrefix G t) < k then u ⟨_, h⟩ else 0) := by rfl

/-- The bit list `phase1StateBits G k u g₀` has length `phase1StateCount G k g₀`. -/
@[simp, grind =] theorem length_phase1StateBits {N : ℕ} (G : Fin N → ChannelState) (k : ℕ)
    (u : Fin k → ZMod 2) (g₀ : ChannelState) :
    (phase1StateBits G k u g₀).length = phase1StateCount G k g₀ := by
  rw [phase1StateBits_def, List.length_map, phase1StateCount_def]

end Phase1PrefixLists
end Papers.arxiv_2104_13556
end
