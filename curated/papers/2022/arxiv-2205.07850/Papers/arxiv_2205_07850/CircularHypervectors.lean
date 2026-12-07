module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Heddes, Igor Nunes, Tony Givargis,
   Alexandru Nicolau, Alex Veidenbaum, "Hyperdimensional Hashing: A Robust and Efficient Dynamic
   Hash Table", arXiv:2205.07850, https://arxiv.org/abs/2205.07850. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07850.Defs
public import Papers.arxiv_2205_07850.HypervectorGeometry

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circular-Hypervectors and Algorithm 1 (`arXiv:2205.07850`)

Formalizes Section 4, Algorithm 1, and Footnote 1 of
`main.tex` (`arXiv:2205.07850`) under standard Lean axioms:

* **FIFO queue semantics and source-discrepancy witnesses** (`main.tex:419-439`):
  proves that the literal loop bounds `{2, ..., n/2}` and `{n/2 + 1, ..., n}` of Algorithm 1
  cause empty-queue underflow at `i = n` (`literal_alg1_queue_underflow`) and premature cycle
  closure `c_{n-1} = c_1` (`literal_alg1_premature_closure`), and that the repaired loop bounds
  (`h` forward enqueues, `h - 1` FIFO dequeues) succeed and output `circularHypervectors`
  (`alg1RunRepaired_eq_some`). Also formalizes the Footnote 1 odd-cardinality symmetry witness
  (`footnote1_literal_breaks_symmetry`).
* **Master cyclic-arc XOR decomposition** (`circularHypervectors_add_eq_symmDiff_sum`):
  for every `a, b : Fin (2 * h)`, `v a + v b` is the XOR of exactly `cycDist a b`
  transformation hypervectors.
* **Deterministic disjoint-block circle isometry** (even `2 * h` and odd `n`):
  exact Hamming distance `w * cycDist a b` (`2 * w * cycDist a b` for odd `n`), exact bipolar
  cosine similarity, wrap-around continuity eliminating the level-hypervector boundary
  discontinuity, antipodal orthogonality/opposition, and cyclic shift/reversal invariance.
* **Probabilistic independent random `k`-bit flip model** (`main.tex:423`):
  exact expected bipolar cosine similarity `(1 - 2k/d) ^ (cycDist a b)` and expected Hamming
  distance `(d / 2) * (1 - (1 - 2k/d) ^ (cycDist a b))` over the uniform weight-`k` ensemble
  `weightKSphere d k`, plus strict monotonicity in `cycDist` for `0 < k < d / 2`.
-/

public section

namespace Papers.arxiv_2205_07850

/-! ### 1. FIFO Queue Semantics and Algorithm 1 Analysis -/

private theorem foldl_alg1ForwardStep_props {d : ℕ} (L : List (Hypervector d))
    (st : Alg1QueueState d) :
    let res := L.foldl alg1ForwardStep st
    res.queue = st.queue ++ L ∧
      res.curr = st.curr + L.sum ∧
      res.emitted = st.emitted ++
        List.ofFn (fun i : Fin L.length ↦ st.curr + (L.take (i.val + 1)).sum) := by
  induction L generalizing st with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hstep := ih (alg1ForwardStep st x)
    simp only [alg1ForwardStep_queue, alg1ForwardStep_curr, alg1ForwardStep_emitted] at hstep
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep.1, List.append_assoc, List.singleton_append]
    · rw [hstep.2.1, List.sum_cons, add_assoc]
    · rw [hstep.2.2, List.append_assoc, List.singleton_append]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        cases i with
        | zero =>
          simp
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, List.take_succ_cons,
            List.sum_cons, add_assoc]

private theorem alg1BackwardLoop_eq_none_of_length_lt {d : ℕ} :
    ∀ (k : ℕ) (st : Alg1QueueState d), st.queue.length < k → alg1BackwardLoop k st = none
  | 0, _, h => by omega
  | k + 1, ⟨[], curr, emitted⟩, _ => by simp
  | k + 1, ⟨t :: rest, curr, emitted⟩, h => by
    simp only [alg1BackwardLoop_succ, alg1BackwardStep_cons, Option.bind_some]
    apply alg1BackwardLoop_eq_none_of_length_lt k
    change rest.length < k
    simp only [List.length_cons] at h
    omega

private theorem alg1BackwardLoop_eq_some {d : ℕ} :
    ∀ (L₁ L₂ : List (Hypervector d)) (curr : Hypervector d) (emitted : List (Hypervector d)),
      alg1BackwardLoop L₁.length ⟨L₁ ++ L₂, curr, emitted⟩ =
        some ⟨L₂, curr + L₁.sum,
          emitted ++ List.ofFn (fun i : Fin L₁.length ↦ curr + (L₁.take (i.val + 1)).sum)⟩
  | [], L₂, curr, emitted => by simp
  | t :: rest, L₂, curr, emitted => by
    simp only [List.length_cons, List.cons_append, alg1BackwardLoop_succ, alg1BackwardStep_cons,
      Option.bind_some]
    rw [alg1BackwardLoop_eq_some rest L₂ (curr + t) (emitted ++ [curr + t])]
    apply congrArg some
    apply Alg1QueueState.ext
    · rfl
    · rw [List.sum_cons, add_assoc]
    · dsimp only
      rw [List.append_assoc, List.singleton_append]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        cases i with
        | zero => simp
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, List.take_succ_cons,
            List.sum_cons, add_assoc]

/-- Formalization Note 1 (Algorithm 1 queue underflow, `main.tex:419-432`):
for every even `n = 2 * h` (`1 ≤ h`), the literal forward loop `i ∈ {2, ..., h}` enqueues only
`h - 1` transformation vectors while the literal backward loop `i ∈ {h + 1, ..., 2h}` attempts
`h` dequeues, causing empty-queue underflow (`none`) on the final iteration `i = 2h`. -/
theorem literal_alg1_queue_underflow {h d : ℕ} (hh : 1 ≤ h) (c₀ : Hypervector d)
    (t : Fin (h - 1) → Hypervector d) :
    alg1RunLiteral c₀ t = none := by
  rw [alg1RunLiteral_eq]
  have hfwd := foldl_alg1ForwardStep_props (List.ofFn t) (alg1Init c₀)
  apply alg1BackwardLoop_eq_none_of_length_lt
  rw [hfwd.1, alg1Init_queue, List.nil_append, List.length_ofFn]
  omega

/-- Formalization Note 1 (Algorithm 1 premature cycle closure, `main.tex:419-432`):
after `h - 1` backward dequeue steps of the literal loops (just before underflow at `i = 2h`),
the FIFO queue is empty and the `(2h - 1)`-th hypervector already equals `c₀`. -/
theorem literal_alg1_premature_closure {h d : ℕ} (c₀ : Hypervector d)
    (t : Fin (h - 1) → Hypervector d) :
    ∃ st : Alg1QueueState d,
      alg1BackwardLoop (h - 1) ((List.ofFn t).foldl alg1ForwardStep (alg1Init c₀)) = some st ∧
        st.queue = [] ∧ st.curr = c₀ := by
  have hfwd := foldl_alg1ForwardStep_props (List.ofFn t) (alg1Init c₀)
  set fwd := (List.ofFn t).foldl alg1ForwardStep (alg1Init c₀)
  have hq : fwd.queue = List.ofFn t ++ [] := by
    rw [hfwd.1, alg1Init_queue, List.nil_append, List.append_nil]
  have hst : fwd = ⟨List.ofFn t ++ [], fwd.curr, fwd.emitted⟩ := Alg1QueueState.ext hq rfl rfl
  have hloop := alg1BackwardLoop_eq_some (List.ofFn t) [] fwd.curr fwd.emitted
  rw [List.length_ofFn] at hloop
  rw [hst, hloop]
  refine ⟨_, rfl, rfl, ?_⟩
  rw [hfwd.2.1, alg1Init_curr, add_assoc, hypervector_add_self, add_zero]

private theorem sum_take_ofFn_eq_filter {h d : ℕ} (t : Fin h → Hypervector d) (k : ℕ)
    (hk : k ≤ h) :
    ((List.ofFn t).take k).sum =
      ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val < k), t r := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    have hm : m < h := by omega
    have htake : (List.ofFn t).take (m + 1) = (List.ofFn t).take m ++ [t ⟨m, hm⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hm])]
      simp
    rw [htake, List.sum_append, List.sum_singleton, ih (by omega)]
    have hfilt :
        Finset.univ.filter (fun r : Fin h ↦ r.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun r : Fin h ↦ r.val < m)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert]
    · rw [add_comm]
    · simp

private theorem sum_ofFn_add_take_eq_filter {h d : ℕ} (t : Fin h → Hypervector d) (k : ℕ)
    (hk : k ≤ h) :
    (List.ofFn t).sum + ((List.ofFn t).take k).sum =
      ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ k ≤ r.val), t r := by
  have hall : (List.ofFn t).sum = ∑ r : Fin h, t r := by
    have htake : (List.ofFn t).take h = List.ofFn t := List.take_of_length_le (by simp)
    rw [← htake, sum_take_ofFn_eq_filter t h le_rfl]
    congr 1
    ext r
    simp
  rw [hall, sum_take_ofFn_eq_filter t k hk]
  have hpart :
      ∑ r : Fin h, t r =
        (∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val < k), t r) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ k ≤ r.val), t r) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin h ↦ r.val < k)]
    congr 1
    apply Finset.sum_congr
    · ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    · intro _ _; rfl
  rw [hpart]
  calc
    ((∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val < k), t r) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ k ≤ r.val), t r) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val < k), t r
      = ((∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val < k), t r) +
          ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val < k), t r) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ k ≤ r.val), t r := by abel
    _ = ∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ k ≤ r.val), t r := by
        rw [hypervector_add_self, zero_add]

/-- Repaired Algorithm 1 FIFO queue correctness (`\label{alg:create_periodic}`, `main.tex:409-438`):
executing `h` forward enqueues and `h - 1` FIFO dequeues (`1 ≤ h`) never underflows, leaves the
closing transformation vector `t ⟨h - 1, _⟩` in `Q`, and emits the exact sequence
`circularHypervectors c₀ t` of length `2 * h`. -/
theorem alg1RunRepaired_eq_some {h d : ℕ} (hh : 1 ≤ h) (c₀ : Hypervector d)
    (t : Fin h → Hypervector d) :
    ∃ st : Alg1QueueState d,
      alg1RunRepaired c₀ t = some st ∧
        st.queue = [t ⟨h - 1, by omega⟩] ∧
        st.emitted = List.ofFn (circularHypervectors c₀ t) := by
  rw [alg1RunRepaired_eq]
  have hfwd := foldl_alg1ForwardStep_props (List.ofFn t) (alg1Init c₀)
  set fwd := (List.ofFn t).foldl alg1ForwardStep (alg1Init c₀)
  set L := List.ofFn t
  have hLlen : L.length = h := List.length_ofFn
  set L₁ := L.take (h - 1)
  set L₂ := L.drop (h - 1)
  have hL₁_len : L₁.length = h - 1 := by simp [L₁, hLlen]
  have hL₂_eq : L₂ = [t ⟨h - 1, by omega⟩] := by
    apply List.ext_getElem
    · simp [L₂, hLlen]; omega
    · intro i hi₁ hi₂
      have hi0 : i = 0 := by simp at hi₂; omega
      subst hi0
      simp [L₂, L]
  have hq : fwd.queue = L₁ ++ L₂ := by
    rw [hfwd.1, alg1Init_queue, List.nil_append]
    exact (List.take_append_drop (h - 1) L).symm
  have hst : fwd = ⟨L₁ ++ L₂, fwd.curr, fwd.emitted⟩ := Alg1QueueState.ext hq rfl rfl
  have hloop := alg1BackwardLoop_eq_some L₁ L₂ fwd.curr fwd.emitted
  rw [hL₁_len] at hloop
  rw [hst, hloop]
  refine ⟨_, rfl, hL₂_eq, ?_⟩
  dsimp only
  rw [hfwd.2.2, alg1Init_emitted, alg1Init_curr]
  apply List.ext_getElem
  · simp [hLlen, hL₁_len]
    omega
  · intro i hi₁ hi₂
    have hi_lt : i < 2 * h := by simpa using hi₂
    rw [List.getElem_ofFn]
    by_cases hle : i ≤ h
    · rw [List.getElem_append_left (by simp [hLlen]; omega)]
      rw [circularHypervectors_of_le c₀ t hle]
      cases i with
      | zero =>
        simp
      | succ j =>
        simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_ofFn]
        exact congrArg (c₀ + ·) (sum_take_ofFn_eq_filter t (j + 1) hle)
    · have hgt : h < i := not_le.mp hle
      rw [List.getElem_append_right (by simp [hLlen]; omega)]
      rw [circularHypervectors_of_gt c₀ t hgt]
      simp only [List.length_append, List.length_singleton, List.length_ofFn, hLlen,
        List.getElem_ofFn]
      rw [hfwd.2.1, alg1Init_curr, add_assoc]
      have hidx : i - (1 + h) + 1 = i - h := by omega
      have htake_eq : L₁.take (i - (1 + h) + 1) = L.take (i - h) := by
        rw [hidx, List.take_take, Nat.min_eq_left (by omega)]
      rw [htake_eq]
      exact congrArg (c₀ + ·) (sum_ofFn_add_take_eq_filter t (i - h) (by omega))

/-- The closing step of repaired Algorithm 1 maps the final circular-hypervector `c_{2h}`
back to `c₁ = c₀` via the last queued transformation vector `t (h - 1)` (`main.tex:401-438`). -/
theorem circularHypervectors_wraparound {h d : ℕ} (hh : 1 ≤ h) (c₀ : Hypervector d)
    (t : Fin h → Hypervector d) :
    circularHypervectors c₀ t ⟨2 * h - 1, by omega⟩ + t ⟨h - 1, by omega⟩ = c₀ := by
  by_cases h1 : h = 1
  · subst h1
    rw [circularHypervectors_of_le c₀ t (by simp)]
    have hfilt : Finset.univ.filter (fun r : Fin 1 ↦ r.val < 1) = {⟨0, by omega⟩} := by
      ext r; fin_cases r; simp
    rw [hfilt, Finset.sum_singleton, add_assoc, hypervector_add_self, add_zero]
  · have hgt : h < 2 * h - 1 := by omega
    rw [circularHypervectors_of_gt c₀ t hgt]
    have hfilt :
        Finset.univ.filter (fun r : Fin h ↦ 2 * h - 1 - h ≤ r.val) =
          {⟨h - 1, by omega⟩} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, add_assoc, hypervector_add_self, add_zero]

/-! ### 2. Master Cyclic-Arc XOR Decomposition -/

/-- Index subset of transformation hypervectors active in `circularHypervectors c₀ t a`. -/
def circularIndexSet {h : ℕ} (a : Fin (2 * h)) : Finset (Fin h) :=
  if a.val ≤ h then
    Finset.univ.filter (fun r : Fin h ↦ r.val < a.val)
  else
    Finset.univ.filter (fun r : Fin h ↦ a.val - h ≤ r.val)

/-- Formula expressing `circularHypervectors c₀ t a` in terms of `circularIndexSet a`. -/
theorem circularHypervectors_eq_add_sum_indexSet {h d : ℕ} (c₀ : Hypervector d)
    (t : Fin h → Hypervector d) (a : Fin (2 * h)) :
    circularHypervectors c₀ t a = c₀ + ∑ r ∈ circularIndexSet a, t r := by
  unfold circularIndexSet
  split_ifs with hle
  · exact circularHypervectors_of_le c₀ t hle
  · exact circularHypervectors_of_gt c₀ t (not_le.mp hle)

/-- In characteristic 2, adding two Finset sums of binary hypervectors yields the sum over
their symmetric difference. -/
theorem sum_add_sum_eq_sum_symmDiff {α : Type*} [DecidableEq α] {d : ℕ}
    (t : α → Hypervector d) (A B : Finset α) :
    (∑ r ∈ A, t r) + (∑ r ∈ B, t r) = ∑ r ∈ symmDiff A B, t r := by
  have hA : ∑ r ∈ A, t r = (∑ r ∈ A \ B, t r) + ∑ r ∈ A ∩ B, t r := by
    have h := Finset.sum_sdiff (f := t) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  have hB : ∑ r ∈ B, t r = (∑ r ∈ B \ A, t r) + ∑ r ∈ A ∩ B, t r := by
    have h := Finset.sum_sdiff (f := t) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
    rw [Finset.sdiff_inter_self_right] at h
    exact h.symm
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_sdiff.mp hx₂).1
  rw [hA, hB]
  calc
    ((∑ r ∈ A \ B, t r) + ∑ r ∈ A ∩ B, t r) + ((∑ r ∈ B \ A, t r) + ∑ r ∈ A ∩ B, t r)
      = ((∑ r ∈ A \ B, t r) + ∑ r ∈ B \ A, t r) +
          ((∑ r ∈ A ∩ B, t r) + ∑ r ∈ A ∩ B, t r) := by abel
    _ = (∑ r ∈ A \ B, t r) + ∑ r ∈ B \ A, t r := by rw [hypervector_add_self, add_zero]
    _ = ∑ r ∈ symmDiff A B, t r := by
        rw [symmDiff_def, ← Finset.sum_union hdisj]

private lemma card_filter_fin_lt {h : ℕ} (k : ℕ) (hk : k ≤ h) :
    (Finset.univ.filter (fun r : Fin h ↦ r.val < k)).card = k := by
  have hcard :
      (Finset.univ.filter (fun r : Fin h ↦ r.val < k)).card =
        (Finset.range k).card := by
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr hr
    · intro r₁ _ r₂ _ hval; exact Fin.ext hval
    · intro m hm
      have hmlt : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, by simp [hmlt], rfl⟩
  rw [hcard, Finset.card_range]

private lemma card_filter_fin_Ico {h : ℕ} (lo hi : ℕ) (hhi : hi ≤ h) :
    (Finset.univ.filter (fun r : Fin h ↦ lo ≤ r.val ∧ r.val < hi)).card = hi - lo := by
  have hcard :
      (Finset.univ.filter (fun r : Fin h ↦ lo ≤ r.val ∧ r.val < hi)).card =
        (Finset.Ico lo hi).card := by
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr hr
    · intro r₁ _ r₂ _ hval; exact Fin.ext hval
    · intro m hm
      have hmem := Finset.mem_Ico.mp hm
      exact ⟨⟨m, by omega⟩, by simp [hmem.1, hmem.2], rfl⟩
  rw [hcard, Nat.card_Ico]

/-- Exact cardinality of the symmetric difference of circular index sets equals cyclic distance:
`#(circularIndexSet a ∆ circularIndexSet b) = cycDist a b`. -/
theorem card_symmDiff_circularIndexSet {h : ℕ} (a b : Fin (2 * h)) :
    (symmDiff (circularIndexSet a) (circularIndexSet b)).card = cycDist a b := by
  suffices hmain : ∀ x y : Fin (2 * h), x.val ≤ y.val →
      (symmDiff (circularIndexSet x) (circularIndexSet y)).card = cycDist x y by
    by_cases hle : a.val ≤ b.val
    · exact hmain a b hle
    · rw [symmDiff_comm, cycDist_comm]
      exact hmain b a (le_of_not_ge hle)
  intro x y hxy
  have hx := x.isLt
  have hy := y.isLt
  rw [cycDist_of_le hxy]
  by_cases hyh : y.val ≤ h
  · have hxh : x.val ≤ h := le_trans hxy hyh
    have hset :
        symmDiff (circularIndexSet x) (circularIndexSet y) =
          Finset.univ.filter (fun r : Fin h ↦ x.val ≤ r.val ∧ r.val < y.val) := by
      ext r
      simp only [Finset.mem_symmDiff, circularIndexSet, hxh, hyh, ↓reduceIte,
        Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hset, card_filter_fin_Ico x.val y.val hyh]
    omega
  · by_cases hxh : x.val ≤ h
    · by_cases hdiff : y.val - x.val ≤ h
      · have hset :
            symmDiff (circularIndexSet x) (circularIndexSet y) =
              Finset.univ.filter (fun r : Fin h ↦ r.val < y.val - h) ∪
                Finset.univ.filter (fun r : Fin h ↦ x.val ≤ r.val ∧ r.val < h) := by
          ext r
          simp only [Finset.mem_symmDiff, circularIndexSet, hxh, hyh, ↓reduceIte,
            Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have hr := r.isLt
          omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun r : Fin h ↦ r.val < y.val - h))
            (Finset.univ.filter (fun r : Fin h ↦ x.val ≤ r.val ∧ r.val < h)) := by
          rw [Finset.disjoint_filter]
          intro r _ hr₁ hr₂; omega
        rw [hset, Finset.card_union_of_disjoint hdisj,
          card_filter_fin_lt (y.val - h) (by omega),
          card_filter_fin_Ico x.val h le_rfl]
        omega
      · have hset :
            symmDiff (circularIndexSet x) (circularIndexSet y) =
              Finset.univ.filter (fun r : Fin h ↦ r.val < x.val) ∪
                Finset.univ.filter (fun r : Fin h ↦ y.val - h ≤ r.val ∧ r.val < h) := by
          ext r
          simp only [Finset.mem_symmDiff, circularIndexSet, hxh, hyh, ↓reduceIte,
            Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have hr := r.isLt
          omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun r : Fin h ↦ r.val < x.val))
            (Finset.univ.filter (fun r : Fin h ↦ y.val - h ≤ r.val ∧ r.val < h)) := by
          rw [Finset.disjoint_filter]
          intro r _ hr₁ hr₂; omega
        rw [hset, Finset.card_union_of_disjoint hdisj,
          card_filter_fin_lt x.val hxh,
          card_filter_fin_Ico (y.val - h) h le_rfl]
        omega
    · have hset :
          symmDiff (circularIndexSet x) (circularIndexSet y) =
            Finset.univ.filter (fun r : Fin h ↦ x.val - h ≤ r.val ∧ r.val < y.val - h) := by
        ext r
        simp only [Finset.mem_symmDiff, circularIndexSet, hxh, hyh, ↓reduceIte,
          Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hset, card_filter_fin_Ico (x.val - h) (y.val - h) (by omega)]
      omega

/-- Master cyclic-arc XOR decomposition for circular-hypervectors:
for all `a, b : Fin (2 * h)`, `v a + v b` equals the sum of `t r` over the symmetric difference
of `circularIndexSet a` and `circularIndexSet b` (which has cardinality `cycDist a b`). -/
theorem circularHypervectors_add_eq_symmDiff_sum {h d : ℕ} (c₀ : Hypervector d)
    (t : Fin h → Hypervector d) (a b : Fin (2 * h)) :
    circularHypervectors c₀ t a + circularHypervectors c₀ t b =
      ∑ r ∈ symmDiff (circularIndexSet a) (circularIndexSet b), t r := by
  rw [circularHypervectors_eq_add_sum_indexSet, circularHypervectors_eq_add_sum_indexSet]
  calc
    (c₀ + ∑ r ∈ circularIndexSet a, t r) + (c₀ + ∑ r ∈ circularIndexSet b, t r)
      = (c₀ + c₀) + ((∑ r ∈ circularIndexSet a, t r) + ∑ r ∈ circularIndexSet b, t r) := by abel
    _ = ∑ r ∈ symmDiff (circularIndexSet a) (circularIndexSet b), t r := by
        rw [hypervector_add_self, zero_add, sum_add_sum_eq_sum_symmDiff]

/-! ### 3. Deterministic Disjoint-Block Circle Isometry (Even & Odd `n`) -/

private theorem hammingNorm_add_of_disjoint {d : ℕ} {u v : Hypervector d}
    (hdisj : ∀ k : Fin d, u k = 0 ∨ v k = 0) :
    hammingNorm (u + v) = hammingNorm u + hammingNorm v := by
  have hdisj_filt : Disjoint
      (Finset.univ.filter (fun k : Fin d ↦ u k ≠ 0))
      (Finset.univ.filter (fun k : Fin d ↦ v k ≠ 0)) := by
    rw [Finset.disjoint_filter]
    intro k _ hu hv
    rcases hdisj k with h0 | h0
    · exact hu h0
    · exact hv h0
  have hunion :
      Finset.univ.filter (fun k : Fin d ↦ (u + v) k ≠ 0) =
        Finset.univ.filter (fun k : Fin d ↦ u k ≠ 0) ∪
          Finset.univ.filter (fun k : Fin d ↦ v k ≠ 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
    rcases hdisj k with h0 | h0
    · simp [h0]
    · simp [h0]
  change (Finset.univ.filter (fun k : Fin d ↦ (u + v) k ≠ 0)).card =
    (Finset.univ.filter (fun k : Fin d ↦ u k ≠ 0)).card +
      (Finset.univ.filter (fun k : Fin d ↦ v k ≠ 0)).card
  rw [hunion, Finset.card_union_of_disjoint hdisj_filt]

/-- Under `HasDisjointEqualSupports w t`, the Hamming weight of any sub-sum `∑ r ∈ S, t r`
equals `S.card * w`. -/
theorem hammingNorm_sum_of_disjoint {h d w : ℕ} {t : Fin h → Hypervector d}
    (ht : HasDisjointEqualSupports w t) (S : Finset (Fin h)) :
    hammingNorm (∑ r ∈ S, t r) = S.card * w := by
  induction S using Finset.cons_induction with
  | empty =>
    simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    have hdisj : ∀ k : Fin d, t a k = 0 ∨ (∑ r ∈ s, t r) k = 0 := by
      intro k
      by_cases hak : t a k = 0
      · exact Or.inl hak
      · right
        rw [Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro r hr
        have hne : a ≠ r := fun heq ↦ ha (heq ▸ hr)
        rcases (hasDisjointEqualSupports_iff.mp ht).2 a r hne k with h0 | h0
        · exact absurd h0 hak
        · exact h0
    rw [hammingNorm_add_of_disjoint hdisj, (hasDisjointEqualSupports_iff.mp ht).1 a, ih]
    ring

/-- Exact Hamming distance isometry for even-cardinality circular-hypervectors with disjoint
equal-weight transformation supports (`main.tex:399-438`):
`hammingDist (v a) (v b) = w * cycDist a b`. -/
theorem circularHypervectors_hammingDist_eq {h d w : ℕ} (c₀ : Hypervector d)
    {t : Fin h → Hypervector d} (ht : HasDisjointEqualSupports w t) (a b : Fin (2 * h)) :
    hammingDist (circularHypervectors c₀ t a) (circularHypervectors c₀ t b) = w * cycDist a b := by
  rw [hammingDist_eq_hammingNorm_add, circularHypervectors_add_eq_symmDiff_sum,
    hammingNorm_sum_of_disjoint ht, card_symmDiff_circularIndexSet, mul_comm]

/-- Exact bipolar cosine similarity for even-cardinality circular-hypervectors (`0 < d`):
`bipolarCosSim (v a) (v b) = 1 - 2 * (w * cycDist a b) / d` (`main.tex:392-399`). -/
theorem circularHypervectors_bipolarCosSim_eq {h d w : ℕ} (hd : 0 < d) (c₀ : Hypervector d)
    {t : Fin h → Hypervector d} (ht : HasDisjointEqualSupports w t) (a b : Fin (2 * h)) :
    bipolarCosSim (circularHypervectors c₀ t a) (circularHypervectors c₀ t b) =
      1 - 2 * ((w * cycDist a b : ℕ) : ℝ) / (d : ℝ) := by
  rw [bipolarCosSim_eq_hammingDist hd, circularHypervectors_hammingDist_eq c₀ ht]

/-- Continuity across the wrap-around boundary: the last and first circular-hypervectors differ
in exactly `w` bits — identical to any two consecutive nodes — eliminating the discontinuity of
level-hypervectors (`main.tex:399`). -/
theorem circularHypervectors_wraparound_hammingDist {h d w : ℕ} (hh : 1 ≤ h)
    (c₀ : Hypervector d) {t : Fin h → Hypervector d} (ht : HasDisjointEqualSupports w t) :
    hammingDist (circularHypervectors c₀ t ⟨2 * h - 1, by omega⟩)
      (circularHypervectors c₀ t ⟨0, by omega⟩) = w := by
  rw [circularHypervectors_hammingDist_eq c₀ ht]
  have hcyc : cycDist (⟨2 * h - 1, by omega⟩ : Fin (2 * h)) ⟨0, by omega⟩ = 1 := by
    rw [cycDist_of_gt (by simp; omega)]
    dsimp only
    simp only [min_def]
    split_ifs <;> omega
  rw [hcyc, mul_one]

/-- Antipodal nodes `0` and `h` in full-space (`d = h * w`) circular-hypervectors have
cosine similarity `-1` (maximally dissimilar). -/
theorem circularHypervectors_antipodal_opposite {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (c₀ : Hypervector (h * w)) {t : Fin h → Hypervector (h * w)}
    (ht : HasDisjointEqualSupports w t) :
    bipolarCosSim (circularHypervectors c₀ t ⟨0, by omega⟩)
      (circularHypervectors c₀ t ⟨h, by omega⟩) = -1 := by
  have hd : 0 < h * w := Nat.mul_pos (by omega) (by omega)
  rw [circularHypervectors_bipolarCosSim_eq hd c₀ ht]
  have hcyc : cycDist (⟨0, by omega⟩ : Fin (2 * h)) ⟨h, by omega⟩ = h := by
    rw [cycDist_of_le (by simp)]
    dsimp only
    simp only [min_def]
    split_ifs <;> omega
  rw [hcyc]
  have hne : ((h * w : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp [hne]
  ring

/-- Antipodal nodes `0` and `h` in half-space (`d = 2 * h * w`) circular-hypervectors are
exact orthogonal (`bipolarCosSim = 0`). -/
theorem circularHypervectors_antipodal_orthogonal {h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (c₀ : Hypervector (2 * h * w)) {t : Fin h → Hypervector (2 * h * w)}
    (ht : HasDisjointEqualSupports w t) :
    bipolarCosSim (circularHypervectors c₀ t ⟨0, by omega⟩)
      (circularHypervectors c₀ t ⟨h, by omega⟩) = 0 := by
  have hd : 0 < 2 * h * w := by positivity
  rw [circularHypervectors_bipolarCosSim_eq hd c₀ ht]
  have hcyc : cycDist (⟨0, by omega⟩ : Fin (2 * h)) ⟨h, by omega⟩ = h := by
    rw [cycDist_of_le (by simp)]
    dsimp only
    simp only [min_def]
    split_ifs <;> omega
  rw [hcyc]
  have hne : ((2 * h * w : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp [hne]
  ring

/-- Cyclic shifts preserve all pairwise Hamming distances of disjoint-block
circular-hypervectors. -/
theorem circularHypervectors_shift_hammingDist {h d w : ℕ} (hh : 0 < h) (c₀ : Hypervector d)
    {t : Fin h → Hypervector d} (ht : HasDisjointEqualSupports w t) (s : ℕ) (a b : Fin (2 * h)) :
    hammingDist (circularHypervectors c₀ t (circleShift (by omega) s a))
      (circularHypervectors c₀ t (circleShift (by omega) s b)) =
      hammingDist (circularHypervectors c₀ t a) (circularHypervectors c₀ t b) := by
  rw [circularHypervectors_hammingDist_eq c₀ ht, circularHypervectors_hammingDist_eq c₀ ht,
    cycDist_circleShift]

/-- Circle orientation reversal preserves all pairwise Hamming distances of disjoint-block
circular-hypervectors (`main.tex:364`). -/
theorem circularHypervectors_rev_hammingDist {h d w : ℕ} (hh : 0 < h) (c₀ : Hypervector d)
    {t : Fin h → Hypervector d} (ht : HasDisjointEqualSupports w t) (a b : Fin (2 * h)) :
    hammingDist (circularHypervectors c₀ t (circleRev (by omega) a))
      (circularHypervectors c₀ t (circleRev (by omega) b)) =
      hammingDist (circularHypervectors c₀ t a) (circularHypervectors c₀ t b) := by
  rw [circularHypervectors_hammingDist_eq c₀ ht, circularHypervectors_hammingDist_eq c₀ ht,
    cycDist_circleRev]

/-- Exact Hamming distance isometry for repaired Footnote 1 arbitrary/odd-cardinality
circular-hypervectors (`main.tex:439`): `hammingDist (u a) (u b) = 2 * w * cycDist a b`. -/
theorem oddCircularHypervectors_hammingDist_eq {n d w : ℕ} (c₀ : Hypervector d)
    {t : Fin n → Hypervector d} (ht : HasDisjointEqualSupports w t) (a b : Fin n) :
    hammingDist (oddCircularHypervectors c₀ t a) (oddCircularHypervectors c₀ t b) =
      2 * w * cycDist a b := by
  rw [oddCircularHypervectors_eq, oddCircularHypervectors_eq,
    circularHypervectors_hammingDist_eq c₀ ht, cycDist_two_mul]
  ring

/-- Exact bipolar cosine similarity for repaired Footnote 1 odd-cardinality circular-hypervectors
(`0 < d`, `main.tex:439`). -/
theorem oddCircularHypervectors_bipolarCosSim_eq {n d w : ℕ} (hd : 0 < d) (c₀ : Hypervector d)
    {t : Fin n → Hypervector d} (ht : HasDisjointEqualSupports w t) (a b : Fin n) :
    bipolarCosSim (oddCircularHypervectors c₀ t a) (oddCircularHypervectors c₀ t b) =
      1 - 4 * ((w * cycDist a b : ℕ) : ℝ) / (d : ℝ) := by
  rw [bipolarCosSim_eq_hammingDist hd, oddCircularHypervectors_hammingDist_eq c₀ ht]
  push_cast
  ring

/-- Formalization Note 2 (Footnote 1 indexing witness, `main.tex:439`):
for `n = 3` (`2n = 6`), the repaired odd-indexed set `{c₁, c₃, c₅}` (0-based indices `0, 2, 4`)
has uniform adjacent Hamming distance `2 * w`, whereas replacing `c₅` by the literal even index
`c₆` (0-based index `5`) breaks symmetry, yielding distance `w` to `c₁` and `3 * w` to `c₃`. -/
theorem footnote1_literal_breaks_symmetry {d w : ℕ} (hw : 0 < w) (c₀ : Hypervector d)
    {t : Fin 3 → Hypervector d} (ht : HasDisjointEqualSupports w t) :
    hammingDist (circularHypervectors c₀ t ⟨4, by omega⟩)
        (circularHypervectors c₀ t ⟨0, by omega⟩) = 2 * w ∧
      hammingDist (circularHypervectors c₀ t ⟨5, by omega⟩)
        (circularHypervectors c₀ t ⟨0, by omega⟩) = w ∧
      hammingDist (circularHypervectors c₀ t ⟨5, by omega⟩)
        (circularHypervectors c₀ t ⟨2, by omega⟩) = 3 * w ∧
      hammingDist (circularHypervectors c₀ t ⟨5, by omega⟩)
        (circularHypervectors c₀ t ⟨0, by omega⟩) ≠
        hammingDist (circularHypervectors c₀ t ⟨5, by omega⟩)
          (circularHypervectors c₀ t ⟨2, by omega⟩) := by
  have h40 : hammingDist (circularHypervectors c₀ t ⟨4, by omega⟩)
      (circularHypervectors c₀ t ⟨0, by omega⟩) = 2 * w := by
    rw [circularHypervectors_hammingDist_eq c₀ ht]
    have hcyc : cycDist (⟨4, by omega⟩ : Fin 6) ⟨0, by omega⟩ = 2 := by
      rw [cycDist_of_gt (by simp)]; simp
    rw [hcyc, mul_comm]
  have h50 : hammingDist (circularHypervectors c₀ t ⟨5, by omega⟩)
      (circularHypervectors c₀ t ⟨0, by omega⟩) = w := by
    rw [circularHypervectors_hammingDist_eq c₀ ht]
    have hcyc : cycDist (⟨5, by omega⟩ : Fin 6) ⟨0, by omega⟩ = 1 := by
      rw [cycDist_of_gt (by simp)]; simp
    rw [hcyc, mul_one]
  have h52 : hammingDist (circularHypervectors c₀ t ⟨5, by omega⟩)
      (circularHypervectors c₀ t ⟨2, by omega⟩) = 3 * w := by
    rw [circularHypervectors_hammingDist_eq c₀ ht]
    have hcyc : cycDist (⟨5, by omega⟩ : Fin 6) ⟨2, by omega⟩ = 3 := by
      rw [cycDist_of_gt (by simp)]; simp
    rw [hcyc, mul_comm]
  refine ⟨h40, h50, h52, ?_⟩
  omega

/-- Exact Hamming distance between level-hypervectors with disjoint equal-weight supports
(`main.tex:390`): `hammingDist (l a) (l b) = w * |a - b|`. -/
theorem levelHypervectors_hammingDist_eq {m d w : ℕ} (c₀ : Hypervector d)
    {t : Fin m → Hypervector d} (ht : HasDisjointEqualSupports w t) (a b : Fin (m + 1)) :
    hammingDist (levelHypervectors c₀ t a) (levelHypervectors c₀ t b) =
      w * (if a.val ≤ b.val then b.val - a.val else a.val - b.val) := by
  rw [hammingDist_eq_hammingNorm_add, levelHypervectors_eq, levelHypervectors_eq]
  have hadd :
      (c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < a.val), t r) +
        (c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < b.val), t r) =
      ∑ r ∈ symmDiff
          (Finset.univ.filter (fun r : Fin m ↦ r.val < a.val))
          (Finset.univ.filter (fun r : Fin m ↦ r.val < b.val)), t r := by
    calc
      (c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < a.val), t r) +
          (c₀ + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < b.val), t r)
        = (c₀ + c₀) + ((∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < a.val), t r) +
            ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.val < b.val), t r) := by abel
      _ = _ := by rw [hypervector_add_self, zero_add, sum_add_sum_eq_sum_symmDiff]
  rw [hadd, hammingNorm_sum_of_disjoint ht, mul_comm]
  congr 1
  by_cases hle : a.val ≤ b.val
  · simp only [hle, ↓reduceIte]
    have hset :
        symmDiff (Finset.univ.filter (fun r : Fin m ↦ r.val < a.val))
          (Finset.univ.filter (fun r : Fin m ↦ r.val < b.val)) =
          Finset.univ.filter (fun r : Fin m ↦ a.val ≤ r.val ∧ r.val < b.val) := by
      ext r; simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hset, card_filter_fin_Ico a.val b.val (by omega)]
  · simp only [hle, ↓reduceIte]
    have hset :
        symmDiff (Finset.univ.filter (fun r : Fin m ↦ r.val < a.val))
          (Finset.univ.filter (fun r : Fin m ↦ r.val < b.val)) =
          Finset.univ.filter (fun r : Fin m ↦ b.val ≤ r.val ∧ r.val < a.val) := by
      ext r; simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hset, card_filter_fin_Ico b.val a.val (by omega)]

/-- Boundary discontinuity of level-hypervectors (`main.tex:390, 399`):
for `m ≥ 2` and `w > 0`, the distance between the first and last level-hypervector is `w * m`,
strictly larger than the adjacent step distance `w`. -/
theorem levelHypervectors_boundary_discontinuity {m d w : ℕ} (hm : 2 ≤ m) (hw : 0 < w)
    (c₀ : Hypervector d) {t : Fin m → Hypervector d} (ht : HasDisjointEqualSupports w t) :
    hammingDist (levelHypervectors c₀ t ⟨0, by omega⟩)
        (levelHypervectors c₀ t ⟨m, by omega⟩) = w * m ∧
      hammingDist (levelHypervectors c₀ t ⟨0, by omega⟩)
        (levelHypervectors c₀ t ⟨1, by omega⟩) = w ∧
      hammingDist (levelHypervectors c₀ t ⟨0, by omega⟩)
        (levelHypervectors c₀ t ⟨1, by omega⟩) <
        hammingDist (levelHypervectors c₀ t ⟨0, by omega⟩)
          (levelHypervectors c₀ t ⟨m, by omega⟩) := by
  have h0m : hammingDist (levelHypervectors c₀ t ⟨0, by omega⟩)
      (levelHypervectors c₀ t ⟨m, by omega⟩) = w * m := by
    rw [levelHypervectors_hammingDist_eq c₀ ht]; simp
  have h01 : hammingDist (levelHypervectors c₀ t ⟨0, by omega⟩)
      (levelHypervectors c₀ t ⟨1, by omega⟩) = w := by
    rw [levelHypervectors_hammingDist_eq c₀ ht]; simp
  refine ⟨h0m, h01, ?_⟩
  rw [h01, h0m]
  calc
    w = w * 1 := (mul_one w).symm
    _ < w * m := Nat.mul_lt_mul_of_pos_left (by omega) hw

/-- The canonical full-space block transforms inhabit `HasDisjointEqualSupports w` for all
`h` and `w`. -/
theorem hasDisjointEqualSupports_canonicalBlockTransforms (h w : ℕ) :
    HasDisjointEqualSupports w (canonicalBlockTransforms h w) := by
  rw [hasDisjointEqualSupports_iff]
  constructor
  · intro r
    change (Finset.univ.filter (fun k : Fin (h * w) ↦
      canonicalBlockTransforms h w r k ≠ 0)).card = w
    have hfilt :
        Finset.univ.filter (fun k : Fin (h * w) ↦ canonicalBlockTransforms h w r k ≠ 0) =
          Finset.univ.filter (fun k : Fin (h * w) ↦
            r.val * w ≤ k.val ∧ k.val < (r.val + 1) * w) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalBlockTransforms_apply]
      split_ifs with hk <;> simp [hk]
    rw [hfilt, card_filter_fin_Ico (r.val * w) ((r.val + 1) * w)
      (Nat.mul_le_mul_right w r.isLt)]
    have hsub : (r.val + 1) * w - r.val * w = w := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    exact hsub
  · intro r₁ r₂ hne k
    rw [canonicalBlockTransforms_apply, canonicalBlockTransforms_apply]
    have hneq : r₁.val ≠ r₂.val := fun hval ↦ hne (Fin.ext hval)
    by_cases h1 : r₁.val * w ≤ k.val ∧ k.val < (r₁.val + 1) * w
    · right
      have hnot2 : ¬ (r₂.val * w ≤ k.val ∧ k.val < (r₂.val + 1) * w) := by
        intro h2
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · have hle : (r₁.val + 1) * w ≤ r₂.val * w := Nat.mul_le_mul_right w hlt
          omega
        · have hle : (r₂.val + 1) * w ≤ r₁.val * w := Nat.mul_le_mul_right w hgt
          omega
      simp [hnot2]
    · left; simp [h1]

/-- The canonical half-space block transforms inhabit `HasDisjointEqualSupports w` for all
`h` and `w`. -/
theorem hasDisjointEqualSupports_canonicalHalfBlockTransforms (h w : ℕ) :
    HasDisjointEqualSupports w (canonicalHalfBlockTransforms h w) := by
  rw [hasDisjointEqualSupports_iff]
  constructor
  · intro r
    change (Finset.univ.filter (fun k : Fin (2 * h * w) ↦
      canonicalHalfBlockTransforms h w r k ≠ 0)).card = w
    have hfilt :
        Finset.univ.filter (fun k : Fin (2 * h * w) ↦ canonicalHalfBlockTransforms h w r k ≠ 0) =
          Finset.univ.filter (fun k : Fin (2 * h * w) ↦
            r.val * w ≤ k.val ∧ k.val < (r.val + 1) * w) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalHalfBlockTransforms_apply]
      split_ifs with hk <;> simp [hk]
    have hhi : (r.val + 1) * w ≤ 2 * h * w := by
      apply Nat.mul_le_mul_right w
      have hr := r.isLt
      omega
    rw [hfilt, card_filter_fin_Ico (r.val * w) ((r.val + 1) * w) hhi]
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  · intro r₁ r₂ hne k
    rw [canonicalHalfBlockTransforms_apply, canonicalHalfBlockTransforms_apply]
    have hneq : r₁.val ≠ r₂.val := fun hval ↦ hne (Fin.ext hval)
    by_cases h1 : r₁.val * w ≤ k.val ∧ k.val < (r₁.val + 1) * w
    · right
      have hnot2 : ¬ (r₂.val * w ≤ k.val ∧ k.val < (r₂.val + 1) * w) := by
        intro h2
        rcases lt_or_gt_of_ne hneq with hlt | hgt
        · have hle : (r₁.val + 1) * w ≤ r₂.val * w := Nat.mul_le_mul_right w hlt
          omega
        · have hle : (r₂.val + 1) * w ≤ r₁.val * w := Nat.mul_le_mul_right w hgt
          omega
      simp [hnot2]
    · left; simp [h1]

/-! ### 4. Probabilistic Independent Random `k`-Bit Flip Model (Algorithm 1, `main.tex:423`) -/

/-- The weight-`k` Hamming sphere `weightKSphere d k` is nonempty whenever `k ≤ d`. -/
theorem weightKSphere_nonempty {d k : ℕ} (hk : k ≤ d) :
    (weightKSphere d k).Nonempty := by
  refine ⟨fun i : Fin d ↦ if i.val < k then 1 else 0, ?_⟩
  rw [mem_weightKSphere_iff]
  change (Finset.univ.filter (fun i : Fin d ↦ (if i.val < k then (1 : ZMod 2) else 0) ≠ 0)).card = k
  have hfilt :
      Finset.univ.filter (fun i : Fin d ↦ (if i.val < k then (1 : ZMod 2) else 0) ≠ 0) =
        Finset.univ.filter (fun i : Fin d ↦ i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi <;> simp [hi]
  rw [hfilt, card_filter_fin_lt k hk]

private theorem sum_bipolarCoord_weightKSphere_const {d k : ℕ} (j₁ j₂ : Fin d) :
    ∑ t ∈ weightKSphere d k, bipolarCoord (t j₁) =
      ∑ t ∈ weightKSphere d k, bipolarCoord (t j₂) := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap j₁ j₂
  refine Finset.sum_bij (fun t _ ↦ fun i ↦ t (σ i)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_weightKSphere_iff] at ht ⊢
    have hnorm : hammingNorm (fun i ↦ t (σ i)) = hammingNorm t := by
      change (Finset.univ.filter (fun i : Fin d ↦ t (σ i) ≠ 0)).card =
        (Finset.univ.filter (fun i : Fin d ↦ t i ≠ 0)).card
      refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ heq; exact σ.injective heq
      · intro i hi
        refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa using hi
    rw [hnorm, ht]
  · intro t₁ _ t₂ _ heq
    ext i
    have hcongr := congr_fun heq (σ.symm i)
    simpa using hcongr
  · intro t ht
    refine ⟨fun i ↦ t (σ.symm i), ?_, ?_⟩
    · rw [mem_weightKSphere_iff] at ht ⊢
      have hnorm : hammingNorm (fun i ↦ t (σ.symm i)) = hammingNorm t := by
        change (Finset.univ.filter (fun i : Fin d ↦ t (σ.symm i) ≠ 0)).card =
          (Finset.univ.filter (fun i : Fin d ↦ t i ≠ 0)).card
        refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i₁ _ i₂ _ heq; exact σ.symm.injective heq
        · intro i hi
          refine ⟨σ i, ?_, σ.symm_apply_apply i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simpa using hi
      rw [hnorm, ht]
    · ext i; simp
  · intro t _
    simp [σ]

/-- Coordinate expectation on the uniform weight-`k` sphere (`0 < d`):
`∑_{t ∈ Ω_k} bipolarCoord (t j) = |Ω_k| * (1 - 2k / d)`. -/
theorem sum_bipolarCoord_weightKSphere {d k : ℕ} (hd : 0 < d) (j : Fin d) :
    ∑ t ∈ weightKSphere d k, bipolarCoord (t j) =
      ((weightKSphere d k).card : ℝ) * (1 - 2 * (k : ℝ) / (d : ℝ)) := by
  have hsum_all :
      ∑ i : Fin d, ∑ t ∈ weightKSphere d k, bipolarCoord (t i) =
        ((weightKSphere d k).card : ℝ) * ((d : ℝ) - 2 * (k : ℝ)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ weightKSphere d k,
        ∑ i : Fin d, bipolarCoord (t i) = (d : ℝ) - 2 * (k : ℝ) := by
      intro t ht
      have hnorm : hammingNorm t = k := mem_weightKSphere_iff.mp ht
      have h0 : ∑ i : Fin d, bipolarCoord (t i) =
        (d : ℝ) - 2 * (hammingDist (0 : Hypervector d) t : ℝ) := by
        have h := inner_bipolarEmbed (0 : Hypervector d) t
        rw [inner_bipolarEmbed_eq_sum_bipolarCoord_add, zero_add] at h
        exact h
      rw [h0, hammingDist_zero_left, hnorm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hconst :
      ∑ i : Fin d, ∑ t ∈ weightKSphere d k, bipolarCoord (t i) =
        (d : ℝ) * ∑ t ∈ weightKSphere d k, bipolarCoord (t j) := by
    have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ∑ t ∈ weightKSphere d k, bipolarCoord (t i) =
          ∑ t ∈ weightKSphere d k, bipolarCoord (t j) := fun i _ ↦
      sum_bipolarCoord_weightKSphere_const i j
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [hconst] at hsum_all
  have hdiv :
      ∑ t ∈ weightKSphere d k, bipolarCoord (t j) =
        ((weightKSphere d k).card : ℝ) * ((d : ℝ) - 2 * (k : ℝ)) / (d : ℝ) := by
    rw [eq_div_iff hd_ne, mul_comm, hsum_all]
  rw [hdiv]
  field_simp [hd_ne]

private theorem bipolarCoord_sum_eq_prod {α : Type*} {d : ℕ}
    (S : Finset α) (t : α → Hypervector d) (j : Fin d) :
    bipolarCoord ((∑ r ∈ S, t r) j) = ∏ r ∈ S, bipolarCoord (t r j) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Pi.add_apply, bipolarCoord_add, Finset.prod_cons, ih]

private theorem sum_piFinset_prod {h d k : ℕ} (S : Finset (Fin h)) (j : Fin d) :
    ∑ T ∈ Fintype.piFinset (fun _ : Fin h ↦ weightKSphere d k),
        ∏ r ∈ S, bipolarCoord (T r j) =
      (∑ t ∈ weightKSphere d k, bipolarCoord (t j)) ^ S.card *
        ((weightKSphere d k).card : ℝ) ^ (h - S.card) := by
  let s := weightKSphere d k
  let f : Fin h → Hypervector d → ℝ := fun r t ↦ if r ∈ S then bipolarCoord (t j) else 1
  have hrew : ∀ T : Fin h → Hypervector d,
      ∏ r ∈ S, bipolarCoord (T r j) = ∏ r : Fin h, f r (T r) := by
    intro T
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin h ↦ r ∈ S)]
    have h1 : Finset.univ.filter (fun r : Fin h ↦ r ∈ S) = S := by ext r; simp
    have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin h ↦ r ∉ S), f r (T r) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by
        have hnot : r ∉ S := (Finset.mem_filter.mp hr).2
        simp [f, hnot]
    rw [h1, h2, mul_one]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp [f, hr]
  simp_rw [hrew]
  let e : (Fin h → ↥s) ≃ ↥(Fintype.piFinset (fun _ : Fin h ↦ s)) :=
    { toFun := fun g ↦ ⟨fun r ↦ (g r).1, Fintype.mem_piFinset.mpr fun r ↦ (g r).2⟩
      invFun := fun T r ↦ ⟨T.1 r, Fintype.mem_piFinset.mp T.2 r⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfact :
      ∑ T ∈ Fintype.piFinset (fun _ : Fin h ↦ s), ∏ r : Fin h, f r (T r) =
        ∏ r : Fin h, ∑ t ∈ s, f r t := by
    rw [← Finset.sum_coe_sort (Fintype.piFinset (fun _ : Fin h ↦ s))]
    rw [← Equiv.sum_comp e (fun T ↦ ∏ r : Fin h, f r (T.1 r))]
    change ∑ g : Fin h → ↥s, ∏ r : Fin h, f r (g r).1 = ∏ r : Fin h, ∑ t ∈ s, f r t
    rw [← Fintype.prod_sum (fun r (x : ↥s) ↦ f r x.1)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    exact Finset.sum_coe_sort s (fun t ↦ f r t)
  rw [hfact, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin h ↦ r ∈ S)]
  have h1 : Finset.univ.filter (fun r : Fin h ↦ r ∈ S) = S := by ext r; simp
  have hcomp_card : (Finset.univ.filter (fun r : Fin h ↦ r ∉ S)).card = h - S.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin h)))
      (p := fun r : Fin h ↦ r ∈ S)
    rw [h1, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [h1]
  have hp1 : ∏ r ∈ S, ∑ t ∈ s, f r t = (∑ t ∈ s, bipolarCoord (t j)) ^ S.card := by
    calc
      ∏ r ∈ S, ∑ t ∈ s, f r t = ∏ _r ∈ S, ∑ t ∈ s, bipolarCoord (t j) := by
        refine Finset.prod_congr rfl fun r hr ↦ Finset.sum_congr rfl fun t _ ↦ by simp [f, hr]
      _ = (∑ t ∈ s, bipolarCoord (t j)) ^ S.card := Finset.prod_const _
  have hp2 :
      ∏ r ∈ Finset.univ.filter (fun r : Fin h ↦ r ∉ S), ∑ t ∈ s, f r t =
        (s.card : ℝ) ^ (h - S.card) := by
    calc
      ∏ r ∈ Finset.univ.filter (fun r : Fin h ↦ r ∉ S), ∑ t ∈ s, f r t
        = ∏ _r ∈ Finset.univ.filter (fun r : Fin h ↦ r ∉ S), (s.card : ℝ) := by
            refine Finset.prod_congr rfl fun r hr ↦ ?_
            have hnot : r ∉ S := (Finset.mem_filter.mp hr).2
            simp [f, hnot]
      _ = (s.card : ℝ) ^ (Finset.univ.filter (fun r : Fin h ↦ r ∉ S)).card := Finset.prod_const _
      _ = (s.card : ℝ) ^ (h - S.card) := by rw [hcomp_card]
  rw [hp1, hp2]

/-- Exact expected bipolar cosine similarity for Algorithm 1 (`main.tex:423`) with `h` independent
uniform weight-`k` transformation hypervectors (`0 < d`, `k ≤ d`):
`E[bipolarCosSim (v a) (v b)] = (1 - 2k / d) ^ (cycDist a b)`. -/
theorem expected_circularHypervectors_bipolarCosSim {h d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (c₀ : Hypervector d) (a b : Fin (2 * h)) :
    let Ω := Fintype.piFinset (fun _ : Fin h ↦ weightKSphere d k)
    (∑ T ∈ Ω, bipolarCosSim (circularHypervectors c₀ T a) (circularHypervectors c₀ T b)) /
        (Ω.card : ℝ) =
      (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b := by
  intro Ω
  have hS_card : (symmDiff (circularIndexSet a) (circularIndexSet b)).card = cycDist a b :=
    card_symmDiff_circularIndexSet a b
  have hS_le : cycDist a b ≤ h := by
    have hle := cycDist_le_half a b
    omega
  have hΩ_card : Ω.card = (weightKSphere d k).card ^ h := by
    simp [Ω, Fintype.card_piFinset]
  have hpos_sphere : (0 : ℝ) < ((weightKSphere d k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos (weightKSphere_nonempty hk))
  have hΩ_ne : (Ω.card : ℝ) ≠ 0 := by
    rw [hΩ_card]; push_cast; positivity
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsum :
      ∑ T ∈ Ω, bipolarCosSim (circularHypervectors c₀ T a) (circularHypervectors c₀ T b) =
        (Ω.card : ℝ) * (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b := by
    simp_rw [bipolarCosSim_eq_sum_div, circularHypervectors_add_eq_symmDiff_sum,
      bipolarCoord_sum_eq_prod]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hcoord : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        ∑ T ∈ Ω, ∏ r ∈ symmDiff (circularIndexSet a) (circularIndexSet b),
            bipolarCoord (T r j) =
          (Ω.card : ℝ) * (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b := by
      intro j _
      rw [sum_piFinset_prod, sum_bipolarCoord_weightKSphere hd j, hS_card, hΩ_card, mul_pow]
      push_cast
      calc
        ((weightKSphere d k).card : ℝ) ^ cycDist a b *
            (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b *
            ((weightKSphere d k).card : ℝ) ^ (h - cycDist a b)
          = (((weightKSphere d k).card : ℝ) ^ cycDist a b *
              ((weightKSphere d k).card : ℝ) ^ (h - cycDist a b)) *
            (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b := by ring
        _ = ((weightKSphere d k).card : ℝ) ^ (cycDist a b + (h - cycDist a b)) *
            (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b := by rw [← pow_add]
        _ = ((weightKSphere d k).card : ℝ) ^ h *
            (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b := by
              rw [Nat.add_sub_of_le hS_le]
    rw [Finset.sum_congr rfl hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hd_ne]
  rw [hsum, mul_div_cancel_left₀ _ hΩ_ne]

/-- Exact expected Hamming distance for Algorithm 1 (`main.tex:423`) with `h` independent
uniform weight-`k` transformation hypervectors (`0 < d`, `k ≤ d`):
`E[hammingDist (v a) (v b)] = (d / 2) * (1 - (1 - 2k / d) ^ (cycDist a b))`. -/
theorem expected_circularHypervectors_hammingDist {h d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (c₀ : Hypervector d) (a b : Fin (2 * h)) :
    let Ω := Fintype.piFinset (fun _ : Fin h ↦ weightKSphere d k)
    (∑ T ∈ Ω, (hammingDist (circularHypervectors c₀ T a) (circularHypervectors c₀ T b) : ℝ)) /
        (Ω.card : ℝ) =
      (d : ℝ) / 2 * (1 - (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b) := by
  intro Ω
  have hcos := expected_circularHypervectors_bipolarCosSim (h := h) hd hk c₀ a b
  have hΩ_ne : (Ω.card : ℝ) ≠ 0 := by
    have hcard : Ω.card = (weightKSphere d k).card ^ h := by simp [Ω, Fintype.card_piFinset]
    have hpos : 0 < (weightKSphere d k).card :=
      Finset.Nonempty.card_pos (weightKSphere_nonempty hk)
    rw [hcard]; positivity
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrel :
      (∑ T ∈ Ω, bipolarCosSim (circularHypervectors c₀ T a) (circularHypervectors c₀ T b)) /
          (Ω.card : ℝ) =
        1 - 2 / (d : ℝ) *
          ((∑ T ∈ Ω, (hammingDist (circularHypervectors c₀ T a)
            (circularHypervectors c₀ T b) : ℝ)) / (Ω.card : ℝ)) := by
    simp_rw [bipolarCosSim_eq_hammingDist hd]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
      div_self hΩ_ne]
    congr 1
    have hmul : ∀ T : Fin h → Hypervector d,
        2 * (hammingDist (circularHypervectors c₀ T a) (circularHypervectors c₀ T b) : ℝ) /
            (d : ℝ) =
          (2 / (d : ℝ)) *
            (hammingDist (circularHypervectors c₀ T a) (circularHypervectors c₀ T b) : ℝ) := by
      intro T; ring
    simp_rw [hmul, ← Finset.mul_sum, mul_div_assoc]
  dsimp only at hcos
  rw [hrel] at hcos
  have hsolve :
      (∑ T ∈ Ω, (hammingDist (circularHypervectors c₀ T a) (circularHypervectors c₀ T b) : ℝ)) /
          (Ω.card : ℝ) =
        (d : ℝ) / 2 * (1 - (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b) := by
    have hmul2 :
        2 / (d : ℝ) *
          ((∑ T ∈ Ω, (hammingDist (circularHypervectors c₀ T a)
            (circularHypervectors c₀ T b) : ℝ)) / (Ω.card : ℝ)) =
          1 - (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b := by linarith
    calc
      (∑ T ∈ Ω, (hammingDist (circularHypervectors c₀ T a) (circularHypervectors c₀ T b) : ℝ)) /
          (Ω.card : ℝ)
        = (d : ℝ) / 2 * (2 / (d : ℝ) *
            ((∑ T ∈ Ω, (hammingDist (circularHypervectors c₀ T a)
              (circularHypervectors c₀ T b) : ℝ)) / (Ω.card : ℝ))) := by
          field_simp [hd_ne]
      _ = (d : ℝ) / 2 * (1 - (1 - 2 * (k : ℝ) / (d : ℝ)) ^ cycDist a b) := by rw [hmul2]
  exact hsolve

/-- Strict circular monotonicity in expectation for Algorithm 1 (`main.tex:381, 399, 423`):
whenever `0 < k` and `2 * k < d`, strictly closer nodes on the circle have strictly larger
expected bipolar cosine similarity. -/
theorem expected_circularHypervectors_strictAnti_of_lt_half {h d k : ℕ}
    (hk_pos : 0 < k) (hk_half : 2 * k < d) (c₀ : Hypervector d)
    {a₁ b₁ a₂ b₂ : Fin (2 * h)} (hdist : cycDist a₁ b₁ < cycDist a₂ b₂) :
    let Ω := Fintype.piFinset (fun _ : Fin h ↦ weightKSphere d k)
    (∑ T ∈ Ω, bipolarCosSim (circularHypervectors c₀ T a₂) (circularHypervectors c₀ T b₂)) /
        (Ω.card : ℝ) <
      (∑ T ∈ Ω, bipolarCosSim (circularHypervectors c₀ T a₁) (circularHypervectors c₀ T b₁)) /
        (Ω.card : ℝ) := by
  intro Ω
  have hd : 0 < d := by omega
  have hk_le : k ≤ d := by omega
  rw [expected_circularHypervectors_bipolarCosSim hd hk_le c₀ a₂ b₂,
    expected_circularHypervectors_bipolarCosSim hd hk_le c₀ a₁ b₁]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hbase_pos : 0 < 1 - 2 * (k : ℝ) / (d : ℝ) := by
    rw [sub_pos, div_lt_one hd_pos]
    exact_mod_cast hk_half
  have hbase_lt : 1 - 2 * (k : ℝ) / (d : ℝ) < 1 := by
    have hk_r : (0 : ℝ) < 2 * (k : ℝ) / (d : ℝ) := by positivity
    linarith
  exact pow_lt_pow_right_of_lt_one₀ hbase_pos hbase_lt hdist

/-- Exact expected bipolar cosine similarity for level-hypervectors with `m` independent uniform
weight-`k` transformation hypervectors (`main.tex:390`). -/
theorem expected_levelHypervectors_bipolarCosSim {m d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (c₀ : Hypervector d) (a b : Fin (m + 1)) :
    let Ω := Fintype.piFinset (fun _ : Fin m ↦ weightKSphere d k)
    (∑ T ∈ Ω, bipolarCosSim (levelHypervectors c₀ T a) (levelHypervectors c₀ T b)) /
        (Ω.card : ℝ) =
      (1 - 2 * (k : ℝ) / (d : ℝ)) ^ (if a.val ≤ b.val then b.val - a.val else a.val - b.val) := by
  intro Ω
  let A := Finset.univ.filter (fun r : Fin m ↦ r.val < a.val)
  let B := Finset.univ.filter (fun r : Fin m ↦ r.val < b.val)
  set dist := if a.val ≤ b.val then b.val - a.val else a.val - b.val
  have hS_card : (symmDiff A B).card = dist := by
    by_cases hle : a.val ≤ b.val
    · simp only [dist, hle, ↓reduceIte]
      have hset : symmDiff A B =
          Finset.univ.filter (fun r : Fin m ↦ a.val ≤ r.val ∧ r.val < b.val) := by
        ext r; simp only [A, B, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
          true_and]; omega
      rw [hset, card_filter_fin_Ico a.val b.val (by omega)]
    · simp only [dist, hle, ↓reduceIte]
      have hset : symmDiff A B =
          Finset.univ.filter (fun r : Fin m ↦ b.val ≤ r.val ∧ r.val < a.val) := by
        ext r; simp only [A, B, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ,
          true_and]; omega
      rw [hset, card_filter_fin_Ico b.val a.val (by omega)]
  have hS_le : dist ≤ m := by
    have ha := a.isLt
    have hb := b.isLt
    simp only [dist]; split_ifs <;> omega
  have hΩ_card : Ω.card = (weightKSphere d k).card ^ m := by
    simp [Ω, Fintype.card_piFinset]
  have hpos_sphere : (0 : ℝ) < ((weightKSphere d k).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos (weightKSphere_nonempty hk))
  have hΩ_ne : (Ω.card : ℝ) ≠ 0 := by rw [hΩ_card]; push_cast; positivity
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hadd : ∀ T : Fin m → Hypervector d,
      levelHypervectors c₀ T a + levelHypervectors c₀ T b = ∑ r ∈ symmDiff A B, T r := by
    intro T
    rw [levelHypervectors_eq, levelHypervectors_eq]
    calc
      (c₀ + ∑ r ∈ A, T r) + (c₀ + ∑ r ∈ B, T r)
        = (c₀ + c₀) + ((∑ r ∈ A, T r) + ∑ r ∈ B, T r) := by abel
      _ = ∑ r ∈ symmDiff A B, T r := by
          rw [hypervector_add_self, zero_add, sum_add_sum_eq_sum_symmDiff]
  have hsum :
      ∑ T ∈ Ω, bipolarCosSim (levelHypervectors c₀ T a) (levelHypervectors c₀ T b) =
        (Ω.card : ℝ) * (1 - 2 * (k : ℝ) / (d : ℝ)) ^ dist := by
    simp_rw [bipolarCosSim_eq_sum_div, hadd, bipolarCoord_sum_eq_prod]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hcoord : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        ∑ T ∈ Ω, ∏ r ∈ symmDiff A B, bipolarCoord (T r j) =
          (Ω.card : ℝ) * (1 - 2 * (k : ℝ) / (d : ℝ)) ^ dist := by
      intro j _
      rw [sum_piFinset_prod, sum_bipolarCoord_weightKSphere hd j, hS_card, hΩ_card, mul_pow]
      push_cast
      calc
        ((weightKSphere d k).card : ℝ) ^ dist * (1 - 2 * (k : ℝ) / (d : ℝ)) ^ dist *
            ((weightKSphere d k).card : ℝ) ^ (m - dist)
          = (((weightKSphere d k).card : ℝ) ^ dist *
              ((weightKSphere d k).card : ℝ) ^ (m - dist)) *
            (1 - 2 * (k : ℝ) / (d : ℝ)) ^ dist := by ring
        _ = ((weightKSphere d k).card : ℝ) ^ (dist + (m - dist)) *
            (1 - 2 * (k : ℝ) / (d : ℝ)) ^ dist := by rw [← pow_add]
        _ = ((weightKSphere d k).card : ℝ) ^ m * (1 - 2 * (k : ℝ) / (d : ℝ)) ^ dist := by
              rw [Nat.add_sub_of_le hS_le]
    rw [Finset.sum_congr rfl hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hd_ne]
  rw [hsum, mul_div_cancel_left₀ _ hΩ_ne]

end Papers.arxiv_2205_07850
