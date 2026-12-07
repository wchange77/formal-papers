module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.SuffixArrayDC3
public import Papers.arxiv_2508_05124.RMQ

/-!
# Linear-Time Kasai LCP Array & Constant-Time LCE Index

Deterministic linear-time construction of the inverse suffix array `iSA`, Kasai's linear-time
longest common prefix (`LCP`) array matching `Cslib.Algorithms.Lean.SuffixArray.lcpArray`, and a
linear-space `O(1)`-query Longest Common Extension (`LCE`) data structure backed by `RMQIndex`.

## Main definitions

* `buildInverseSA`: `O(n)`-step construction of `iSA` satisfying `iSA[SA[r]] = r`.
* `buildKasaiLCP`: `O(n)`-step Kasai LCP array construction matching `lcpArray`.
* `LCEIndex`, `buildLCEIndex`, `queryLCE`: linear-space `O(1)`-query LCE index.

## Main results

* `buildInverseSA_spec`: bijection invariant and `O(n)` step bound for `buildInverseSA`.
* `buildKasaiLCP_spec`: exact agreement with `Cslib.Algorithms.Lean.SuffixArray.lcpArray` in
  `≤ 12 * n + 3` steps.
* `lcpLen_suffix_interval_min`: `lcpLen(w[SA[a]..], w[SA[b]..]) = min_{a < r ≤ b} LCP[r]`.
* `buildLCEIndex_spec` & `queryLCE_spec`: `O((c + 1) * n)` build, `O(n)` space, `O(1)` LCE query.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray

/-! ## Inverse Suffix Array (`O(n)` Steps) -/

private def invSALoop (sa : Array ℕ) (r : ℕ) (isa : Array ℕ) : CostM (Array ℕ) :=
  if h : r < sa.size then
    (invSALoop sa (r + 1) (isa.setIfInBounds (sa[r]'h) r)).bind fun out => CostM.charge 3 out
  else
    CostM.charge 1 isa
termination_by sa.size - r

/-- Construct the inverse suffix array `iSA` (`iSA[SA[r]] = r`) in `O(sa.size)` steps. -/
def buildInverseSA (sa : Array ℕ) : CostM (Array ℕ) :=
  (CostM.replicate sa.size 0).bind fun isa0 =>
    invSALoop sa 0 isa0

private theorem invSALoop_spec {w : List ℕ} {sa : Array ℕ} (hsa : IsSuffixArray w sa.toList) :
    ∀ r (isa : Array ℕ), r ≤ sa.size → isa.size = sa.size →
      (∀ t < r, isa.getD (sa.getD t 0) 0 = t) →
      let res := invSALoop sa r isa
      res.val.size = sa.size ∧
      res.cost ≤ 3 * (sa.size - r) + 1 ∧
      ∀ t < sa.size, res.val.getD (sa.getD t 0) 0 = t := by
  have hlen : sa.size = w.length := by simpa using hsa.length_eq
  have hgetD : ∀ t (ht : t < sa.size), sa.getD t 0 = sa[t]'ht := by
    intro t ht
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
  intro r
  induction hrem : sa.size - r generalizing r with
  | zero =>
    intro isa hr hsz hprev
    have heq : r = sa.size := by omega
    subst heq
    rw [invSALoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro isa hr hsz hprev
    have hrlt : r < sa.size := by omega
    rw [invSALoop]
    simp only [hrlt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hlt_w : sa[r]'hrlt < isa.size := by
      rw [hsz, hlen]
      have := hsa.getElem_lt (r := r) (by simpa using hrlt)
      simpa [Array.getElem_toList] using this
    have hprev' : ∀ t < r + 1, (isa.setIfInBounds (sa[r]'hrlt) r).getD (sa.getD t 0) 0 = t := by
      intro t ht
      rw [array_getD_setIfInBounds isa (sa[r]'hrlt) r 0 hlt_w _]
      by_cases htr : t = r
      · subst htr; simp [hgetD t hrlt]
      · have htlt : t < sa.size := by omega
        have hne : sa[r]'hrlt ≠ sa.getD t 0 := by
          rw [hgetD t htlt]
          intro heq
          have hiff := hsa.getElem_eq_getElem_iff (r := r) (r' := t)
            (by simpa using hrlt) (by simpa using htlt)
          simp only [Array.getElem_toList] at hiff
          exact htr (hiff.mp heq).symm
        simp only [hne, ↓reduceIte]
        exact hprev t (by omega)
    obtain ⟨h1, h2, h3⟩ := ih (r + 1) (by omega) (isa.setIfInBounds (sa[r]'hrlt) r)
      (by omega) (by rw [Array.size_setIfInBounds, hsz]) hprev'
    exact ⟨h1, by omega, h3⟩

/-- Specification of `buildInverseSA`: produces the exact inverse permutation of `sa` in
`≤ 4 * sa.size + 2` deterministic steps. -/
theorem buildInverseSA_spec {w : List ℕ} {sa : Array ℕ} (hsa : IsSuffixArray w sa.toList) :
    let res := buildInverseSA sa
    res.val.size = sa.size ∧
    res.cost ≤ 4 * sa.size + 2 ∧
    (∀ r < sa.size, res.val.getD (sa.getD r 0) 0 = r) ∧
    (∀ i < sa.size, res.val.getD i 0 < sa.size ∧ sa.getD (res.val.getD i 0) 0 = i) := by
  unfold buildInverseSA
  simp only [CostM.val_replicate, CostM.cost_replicate, CostM.val_bind, CostM.cost_bind]
  obtain ⟨hsz, hcost, hinv⟩ := invSALoop_spec hsa 0 (Array.replicate sa.size 0)
    (Nat.zero_le _) Array.size_replicate (fun _ h => by omega)
  simp only [Nat.sub_zero] at hcost
  refine ⟨hsz, by omega, hinv, fun i hi => ?_⟩
  have hlen : sa.size = w.length := by simpa using hsa.length_eq
  obtain ⟨r, hr, hget⟩ := hsa.exists_getElem_eq (i := i) (by omega)
  have hr' : r < sa.size := by simpa using hr
  have hsar : sa.getD r 0 = i := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr', Option.getD_some]
    simpa [Array.getElem_toList] using hget
  have hisa : (invSALoop sa 0 (Array.replicate sa.size 0)).val.getD i 0 = r := by
    rw [← hsar]; exact hinv r hr'
  rw [hisa]
  exact ⟨hr', hsar⟩

/-! ## Kasai's Linear-Time LCP Algorithm (`O(n)` Steps) -/

private def extendLcpLoop (w : Array ℕ) (i j h : ℕ) : CostM ℕ :=
  if hi : i + h < w.size then
    if hj : j + h < w.size then
      if w[i + h]'hi = w[j + h]'hj then
        (extendLcpLoop w i j (h + 1)).bind fun out => CostM.charge 2 out
      else
        CostM.charge 2 h
    else
      CostM.charge 2 h
  else
    CostM.charge 2 h
termination_by w.size - h

private theorem extendLcpLoop_spec (w : Array ℕ) (i j : ℕ) :
    ∀ h, h ≤ w.size → h ≤ List.lcpLen (w.toList.drop j) (w.toList.drop i) →
      let res := extendLcpLoop w i j h
      res.val = List.lcpLen (w.toList.drop j) (w.toList.drop i) ∧
      res.val ≤ w.size ∧
      res.cost ≤ 2 * (res.val - h) + 2 := by
  intro h
  induction hrem : w.size - h generalizing h with
  | zero =>
    intro hh hle
    have heq : h = w.size := by omega
    subst heq
    rw [extendLcpLoop]
    have hni : ¬(i + w.size < w.size) := by omega
    simp only [hni, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    have hle_len : List.lcpLen (w.toList.drop j) (w.toList.drop i) ≤ w.size := by
      have := List.lcpLen_le_length_left (w.toList.drop j) (w.toList.drop i)
      simp only [List.length_drop, Array.length_toList] at this
      omega
    exact ⟨by omega, le_rfl, by omega⟩
  | succ rem ih =>
    intro hh hle
    rw [extendLcpLoop]
    have heq_drop := List.lcpLen_eq_add_lcpLen_drop hle
    simp only [List.drop_drop] at heq_drop
    by_cases hi : i + h < w.size
    · simp only [hi, ↓reduceDIte]
      have hdi : w.toList.drop (i + h) = w[i + h]'hi :: w.toList.drop (i + h + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simpa using hi)]; rfl
      by_cases hj : j + h < w.size
      · simp only [hj, ↓reduceDIte]
        have hdj : w.toList.drop (j + h) = w[j + h]'hj :: w.toList.drop (j + h + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simpa using hj)]; rfl
        rw [hdj, hdi, List.lcpLen_cons_cons] at heq_drop
        by_cases hch : w[i + h]'hi = w[j + h]'hj
        · simp only [hch, ↓reduceIte, CostM.val_bind, CostM.val_charge,
            CostM.cost_bind, CostM.cost_charge]
          have hch' : w[j + h]'hj = w[i + h]'hi := hch.symm
          simp only [hch', ↓reduceIte] at heq_drop
          obtain ⟨hv, hvs, hc⟩ := ih (h + 1) (by omega) (by omega) (by omega)
          exact ⟨hv, hvs, by omega⟩
        · simp only [hch, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
          have hch' : ¬(w[j + h]'hj = w[i + h]'hi) := fun e => hch e.symm
          simp only [hch', ↓reduceIte, Nat.add_zero] at heq_drop
          exact ⟨heq_drop.symm, by omega, by omega⟩
      · simp only [hj, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
        have hnil : w.toList.drop (j + h) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [hnil, List.lcpLen_nil_left, Nat.add_zero] at heq_drop
        exact ⟨heq_drop.symm, by omega, by omega⟩
    · simp only [hi, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
      have hnil : w.toList.drop (i + h) = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      rw [hnil, List.lcpLen_nil_right, Nat.add_zero] at heq_drop
      exact ⟨heq_drop.symm, by omega, by omega⟩

private def kasaiLoop (w sa isa : Array ℕ) (i h : ℕ) (lcp : Array ℕ) : CostM (Array ℕ) :=
  if i < w.size then
    let r := isa.getD i 0
    if r = 0 then
      (kasaiLoop w sa isa (i + 1) 0 (lcp.setIfInBounds 0 0)).bind fun out => CostM.charge 3 out
    else
      let j := sa.getD (r - 1) 0
      (extendLcpLoop w i j h).bind fun h1 =>
        let hNext := h1 - 1
        (kasaiLoop w sa isa (i + 1) hNext (lcp.setIfInBounds r h1)).bind fun out =>
          CostM.charge 3 out
  else
    CostM.charge 1 lcp
termination_by w.size - i

/-- Construct the Kasai LCP array of `w` given its suffix array `sa` and inverse suffix array `isa`,
in deterministic `O(w.size)` steps. -/
def buildKasaiLCP (w sa isa : Array ℕ) : CostM (Array ℕ) :=
  (CostM.replicate w.size 0).bind fun lcp0 =>
    kasaiLoop w sa isa 0 0 lcp0

private theorem kasaiLoop_spec (w sa isa : Array ℕ)
    (hsa : IsSuffixArray w.toList sa.toList)
    (hisa_sz : isa.size = w.size)
    (hisa_sa : ∀ r < w.size, isa.getD (sa.getD r 0) 0 = r)
    (hsa_isa : ∀ i < w.size, isa.getD i 0 < w.size ∧ sa.getD (isa.getD i 0) 0 = i) :
    ∀ i h (lcp : Array ℕ), (hi : i ≤ w.size) → h ≤ w.size → lcp.size = w.size →
      (∀ hi' : i < w.size, h ≤ (lcpArray w.toList sa.toList)[isa.getD i 0]'(by
        rw [length_lcpArray, hsa.length_eq]; exact (hsa_isa i hi').1)) →
      (∀ t (ht : t < i), lcp.getD (isa.getD t 0) 0 =
        (lcpArray w.toList sa.toList)[isa.getD t 0]'(by
          rw [length_lcpArray, hsa.length_eq]; exact (hsa_isa t (by omega)).1)) →
      let res := kasaiLoop w sa isa i h lcp
      res.val.size = w.size ∧
      res.cost ≤ 7 * (w.size - i) + 2 * (w.size - h) +
        (if sa.getD 0 0 < i then 0 else 2 * w.size) + 1 ∧
      ∀ t (ht : t < w.size), res.val.getD (isa.getD t 0) 0 =
        (lcpArray w.toList sa.toList)[isa.getD t 0]'(by
          rw [length_lcpArray, hsa.length_eq]; exact (hsa_isa t ht).1) := by
  have hsa_sz : sa.size = w.size := by simpa using hsa.length_eq
  have hlcp_len : (lcpArray w.toList sa.toList).length = w.size := by
    rw [length_lcpArray, hsa.length_eq]; simp
  have hisa_inj : ∀ t₁ t₂, t₁ < w.size → t₂ < w.size →
      isa.getD t₁ 0 = isa.getD t₂ 0 → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ heq
    have a := (hsa_isa t₁ h₁).2
    have b := (hsa_isa t₂ h₂).2
    rw [← a, ← b, heq]
  intro i
  induction hrem : w.size - i generalizing i with
  | zero =>
    intro h lcp hi hh hsz _ hprev
    have heq : i = w.size := by omega
    subst heq
    rw [kasaiLoop]
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro h lcp hi hh hsz hh_le hprev
    have hilt : i < w.size := by omega
    rw [kasaiLoop]
    simp only [hilt, ↓reduceIte]
    set r := isa.getD i 0
    obtain ⟨hr_lt, hsar_eq⟩ := hsa_isa i hilt
    have hr_lcp : r < (lcpArray w.toList sa.toList).length := by omega
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hsa0_eq : sa.getD 0 0 = i := by
        have h1 : sa.getD r 0 = i := hsar_eq
        rwa [hr0] at h1
      have hbonus_before : ¬(sa.getD 0 0 < i) := by rw [hsa0_eq]; omega
      have hbonus_after : sa.getD 0 0 < i + 1 := by rw [hsa0_eq]; omega
      have hprev' : ∀ t (ht : t < i + 1),
          (lcp.setIfInBounds 0 0).getD (isa.getD t 0) 0 =
            (lcpArray w.toList sa.toList)[isa.getD t 0]'(by
              rw [length_lcpArray, hsa.length_eq]; exact (hsa_isa t (by omega)).1) := by
        intro t ht
        rw [array_getD_setIfInBounds lcp 0 0 0 (by omega) _]
        by_cases hti : t = i
        · subst hti
          have h0 : isa.getD t 0 = 0 := hr0
          simp only [h0, ↓reduceIte]
          have := getElem_lcpArray_zero w.toList sa.toList (by omega)
          exact (Eq.trans (by congr 1) this).symm
        · have hne : 0 ≠ isa.getD t 0 := by
            intro h0
            have heq : isa.getD t 0 = isa.getD i 0 := by rw [← h0]; exact hr0.symm
            exact hti (hisa_inj t i (by omega) hilt heq)
          simp only [hne, ↓reduceIte]
          exact hprev t (by omega)
      obtain ⟨h1, h2, h3⟩ := ih (i + 1) (by omega) 0 (lcp.setIfInBounds 0 0)
        (by omega) (Nat.zero_le _) (by rw [Array.size_setIfInBounds, hsz])
        (fun _ => Nat.zero_le _) hprev'
      simp only [hbonus_before, hbonus_after, ↓reduceIte] at h2 ⊢
      exact ⟨h1, by omega, h3⟩
    · simp only [hr0, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hsa0_ne : sa.getD 0 0 ≠ i := by
        intro heq
        have := hisa_sa 0 (by omega)
        rw [heq] at this
        exact hr0 this
      have hbonus_iff : (sa.getD 0 0 < i + 1) ↔ (sa.getD 0 0 < i) := by omega
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      set j := sa.getD (r - 1) 0
      have hlcp_r : (lcpArray w.toList sa.toList)[r]'hr_lcp =
          List.lcpLen (w.toList.drop j) (w.toList.drop i) := by
        rw [getElem_lcpArray_of_pos w.toList sa.toList hr_lcp hrpos]
        have heq1 : sa.toList[r - 1]'(by simp; omega) = j := by
          rw [Array.getElem_toList]
          dsimp only [j]
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (show r - 1 < sa.size by omega), Option.getD_some]
        have heq2 : sa.toList[r]'(by simp; omega) = i := by
          rw [Array.getElem_toList]
          have : sa.getD r 0 = sa[r]'(by omega) := by
            rw [Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (show r < sa.size by omega), Option.getD_some]
          rw [← this, hsar_eq]
        rw [heq1, heq2]
      have hh_lcp : h ≤ List.lcpLen (w.toList.drop j) (w.toList.drop i) := by
        rw [← hlcp_r]; exact hh_le hilt
      obtain ⟨hext_v, hext_le, hext_c⟩ := extendLcpLoop_spec w i j h hh hh_lcp
      set h1 := (extendLcpLoop w i j h).val
      have hh1_eq : h1 = (lcpArray w.toList sa.toList)[r]'hr_lcp := by rw [hext_v, hlcp_r]
      have hnext_le : ∀ hi1 : i + 1 < w.size,
          h1 - 1 ≤ (lcpArray w.toList sa.toList)[isa.getD (i + 1) 0]'(by
            rw [length_lcpArray, hsa.length_eq]; exact (hsa_isa (i + 1) hi1).1) := by
        intro hi1
        obtain ⟨hr'_lt, hsar'_eq⟩ := hsa_isa (i + 1) hi1
        have hsucc : sa.toList[r]'(by simp; omega) + 1 =
            sa.toList[isa.getD (i + 1) 0]'(by rw [Array.length_toList, hsa_sz]; exact hr'_lt) := by
          simp only [Array.getElem_toList]
          have e1 : sa[r]'(by omega) = i := by
            have := hsar_eq
            rwa [Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (show r < sa.size by omega), Option.getD_some] at this
          have e2 : sa[isa.getD (i + 1) 0]'(by omega) = i + 1 := by
            have := hsar'_eq
            rwa [Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (show isa.getD (i + 1) 0 < sa.size by omega),
              Option.getD_some] at this
          rw [e1, e2]
        rw [hh1_eq]
        exact hsa.getElem_lcpArray_sub_one_le (r := r) (r' := isa.getD (i + 1) 0)
          (by simp; omega) (by rw [Array.length_toList, hsa_sz]; exact hr'_lt) hsucc
      have hprev' : ∀ t (ht : t < i + 1),
          (lcp.setIfInBounds r h1).getD (isa.getD t 0) 0 =
            (lcpArray w.toList sa.toList)[isa.getD t 0]'(by
              rw [length_lcpArray, hsa.length_eq]; exact (hsa_isa t (by omega)).1) := by
        intro t ht
        rw [array_getD_setIfInBounds lcp r h1 0 (by omega) _]
        by_cases hti : t = i
        · subst hti
          simp only [show isa.getD t 0 = r from rfl, ↓reduceIte]
          exact hh1_eq
        · have hne : r ≠ isa.getD t 0 := fun heq => hti (hisa_inj t i (by omega) hilt heq.symm)
          simp only [hne, ↓reduceIte]
          exact hprev t (by omega)
      obtain ⟨hA, hB, hC⟩ := ih (i + 1) (by omega) (h1 - 1) (lcp.setIfInBounds r h1)
        (by omega) (by omega) (by rw [Array.size_setIfInBounds, hsz]) hnext_le hprev'
      refine ⟨hA, ?_, hC⟩
      have hbon : (if sa.getD 0 0 < i + 1 then 0 else 2 * w.size) =
          (if sa.getD 0 0 < i then 0 else 2 * w.size) := by
        simp only [hbonus_iff]
      rw [hbon] at hB
      change (extendLcpLoop w i j h).cost +
        ((kasaiLoop w sa isa (i + 1) (h1 - 1) (lcp.setIfInBounds r h1)).cost + 3) ≤ _
      omega

/-- Exact specification of `buildKasaiLCP`: agrees 1:1 with
`Cslib.Algorithms.Lean.SuffixArray.lcpArray w.toList sa.toList` in deterministic `O(w.size)` steps
(`≤ 12 * w.size + 2`). -/
theorem buildKasaiLCP_spec (w sa isa : Array ℕ)
    (hsa : IsSuffixArray w.toList sa.toList)
    (hisa_sz : isa.size = w.size)
    (hisa_sa : ∀ r < w.size, isa.getD (sa.getD r 0) 0 = r)
    (hsa_isa : ∀ i < w.size, isa.getD i 0 < w.size ∧ sa.getD (isa.getD i 0) 0 = i) :
    let res := buildKasaiLCP w sa isa
    res.val.size = w.size ∧
    res.val.toList = lcpArray w.toList sa.toList ∧
    res.cost ≤ 12 * w.size + 2 := by
  unfold buildKasaiLCP
  simp only [CostM.val_replicate, CostM.cost_replicate, CostM.val_bind, CostM.cost_bind]
  obtain ⟨hsz, hcost, hval⟩ := kasaiLoop_spec w sa isa hsa hisa_sz hisa_sa hsa_isa
    0 0 (Array.replicate w.size 0) (Nat.zero_le _) (Nat.zero_le _) Array.size_replicate
    (fun _ => Nat.zero_le _) (fun _ h => by omega)
  simp only [Nat.sub_zero, Nat.not_lt_zero, ↓reduceIte] at hcost
  refine ⟨hsz, ?_, by omega⟩
  apply List.ext_getElem
  · rw [Array.length_toList, hsz, length_lcpArray, hsa.length_eq, Array.length_toList]
  · intro r hr1 hr2
    have hr' : r < w.size := by simpa [hsz] using hr1
    have hsa_sz : sa.size = w.size := by simpa using hsa.length_eq
    have hi_lt : sa.getD r 0 < w.size := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      have := hsa.getElem_lt (r := r) (by simp; omega)
      simpa [Array.getElem_toList] using this
    have hinv := hisa_sa r hr'
    have h1 := hval (sa.getD r 0) hi_lt
    have hget : (kasaiLoop w sa isa 0 0 (Array.replicate w.size 0)).val.getD r 0 =
        (kasaiLoop w sa isa 0 0 (Array.replicate w.size 0)).val.toList[r]'hr1 := by
      rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [← hget]
    calc (kasaiLoop w sa isa 0 0 (Array.replicate w.size 0)).val.getD r 0
      _ = (kasaiLoop w sa isa 0 0 (Array.replicate w.size 0)).val.getD
            (isa.getD (sa.getD r 0) 0) 0 := by rw [hinv]
      _ = (lcpArray w.toList sa.toList)[isa.getD (sa.getD r 0) 0]'(by
            rw [length_lcpArray, hsa.length_eq]; exact (hsa_isa _ hi_lt).1) := h1
      _ = (lcpArray w.toList sa.toList)[r]'hr2 := by congr 1

/-! ## Interval-Minimum LCP Theorem & `O(1)` LCE Index -/

/-- For any two distinct ranks `a < b` in a suffix array `sa` of `w`, the longest common prefix of
`w.drop sa[a]` and `w.drop sa[b]` equals `min_{a < r ≤ b} (lcpArray w sa)[r]`. -/
theorem lcpLen_suffix_interval_min {α : Type*} [LinearOrder α] {w : List α} {sa : List ℕ}
    (hsa : IsSuffixArray w sa) {a b : ℕ} (hab : a < b) (hb : b < sa.length) :
    (∀ r (hr : r < sa.length), a < r → r ≤ b →
      List.lcpLen (w.drop (sa[a]'(by omega))) (w.drop (sa[b]'hb)) ≤
        (lcpArray w sa)[r]'(by simpa [length_lcpArray] using hr)) ∧
    (∃ r, ∃ hr : r < sa.length, a < r ∧ r ≤ b ∧
      (lcpArray w sa)[r]'(by simpa [length_lcpArray] using hr) =
        List.lcpLen (w.drop (sa[a]'(by omega))) (w.drop (sa[b]'hb))) := by
  have hle_all : ∀ r (hr : r < sa.length), a < r → r ≤ b →
      List.lcpLen (w.drop (sa[a]'(by omega))) (w.drop (sa[b]'hb)) ≤
        (lcpArray w sa)[r]'(by simpa [length_lcpArray] using hr) := by
    intro r hr har hrb
    rw [getElem_lcpArray_of_pos w sa (by simpa [length_lcpArray] using hr) (by omega)]
    have h1 : w.drop (sa[a]'(by omega)) ≤ w.drop (sa[r - 1]'(by omega)) := by
      by_cases heq : a = r - 1
      · subst heq; exact le_rfl
      · exact le_of_lt (hsa.drop_lt_drop (by omega) (by omega))
    have h2 : w.drop (sa[r - 1]'(by omega)) ≤ w.drop (sa[r]'hr) :=
      le_of_lt (hsa.drop_lt_drop (by omega) hr)
    have h3 : w.drop (sa[r]'hr) ≤ w.drop (sa[b]'hb) := by
      by_cases heq : r = b
      · subst heq; exact le_rfl
      · exact le_of_lt (hsa.drop_lt_drop (by omega) hb)
    have hstep1 := List.lcpLen_le_lcpLen_of_le_of_le_left (le_trans h1 h2) h3
    have hstep2 := List.lcpLen_le_lcpLen_of_le_of_le_right h1 h2
    exact le_trans hstep1 hstep2
  refine ⟨hle_all, ?_⟩
  suffices h : ∀ d a b, b - a = d → (hab' : a < b) → (hb' : b < sa.length) →
      ∃ r, ∃ hr : r < sa.length, a < r ∧ r ≤ b ∧
        (lcpArray w sa)[r]'(by simpa [length_lcpArray] using hr) ≤
          List.lcpLen (w.drop (sa[a]'(by omega))) (w.drop (sa[b]'hb')) by
    obtain ⟨r, hr, h1, h2, hle⟩ := h (b - a) a b rfl hab hb
    exact ⟨r, hr, h1, h2, Nat.le_antisymm hle (hle_all r hr h1 h2)⟩
  intro d
  induction d with
  | zero => intro a b hd hab; omega
  | succ d ih =>
    intro a b hd hab hb
    by_cases hd0 : d = 0
    · have hba : b = a + 1 := by omega
      refine ⟨b, hb, hab, le_rfl, ?_⟩
      rw [getElem_lcpArray_of_pos w sa (by simpa [length_lcpArray] using hb) (by omega)]
      have hsub : b - 1 = a := by omega
      simp only [hsub, le_refl]
    · set m := List.lcpLen (w.drop (sa[a]'(by omega))) (w.drop (sa[b - 1]'(by omega)))
      set k := List.lcpLen (w.drop (sa[b - 1]'(by omega))) (w.drop (sa[b]'hb))
      have hmin_le : min m k ≤ List.lcpLen (w.drop (sa[a]'(by omega))) (w.drop (sa[b]'hb)) := by
        rw [List.le_lcpLen_iff]
        have hm := (List.le_lcpLen_iff.mp (Nat.min_le_left m k))
        have hk := (List.le_lcpLen_iff.mp (Nat.min_le_right m k))
        exact ⟨hm.1, hk.2.1, hm.2.2.trans hk.2.2⟩
      by_cases hmk : m ≤ k
      · obtain ⟨r, hr, h1, h2, hle⟩ := ih a (b - 1) (by omega) (by omega) (by omega)
        refine ⟨r, hr, h1, by omega, le_trans hle ?_⟩
        have : min m k = m := Nat.min_eq_left hmk
        omega
      · refine ⟨b, hb, hab, le_rfl, ?_⟩
        rw [getElem_lcpArray_of_pos w sa (by simpa [length_lcpArray] using hb) (by omega)]
        have : min m k = k := Nat.min_eq_right (by omega)
        omega

/-- Linear-space `O(1)`-query Longest Common Extension (LCE) index over an integer array `w`. -/
@[ext] structure LCEIndex where
  /-- Underlying integer string `w`. -/
  text : Array ℕ
  /-- Suffix array `SA(w)`. -/
  sa : Array ℕ
  /-- Inverse suffix array `iSA(w)`. -/
  isa : Array ℕ
  /-- LCP array `LCP(w)`. -/
  lcp : Array ℕ
  /-- Constant-time RMQ index over `LCP(w)`. -/
  rmq : RMQIndex
  deriving Repr

/-- Word space of an `LCEIndex`. -/
@[expose] def LCEIndex.wordSpace (idx : LCEIndex) : ℕ :=
  idx.text.size + idx.sa.size + idx.isa.size + idx.lcp.size + idx.rmq.wordSpace + 4

/-- Validity invariant of an `LCEIndex` for input array `w`. -/
def LCEIndex.Valid (idx : LCEIndex) (w : Array ℕ) : Prop :=
  idx.text = w ∧
  IsSuffixArray w.toList idx.sa.toList ∧
  idx.sa.size = w.size ∧
  idx.isa.size = w.size ∧
  (∀ r < w.size, idx.isa.getD (idx.sa.getD r 0) 0 = r) ∧
  (∀ i < w.size, idx.isa.getD i 0 < w.size ∧ idx.sa.getD (idx.isa.getD i 0) 0 = i) ∧
  idx.lcp.size = w.size ∧
  idx.lcp.toList = lcpArray w.toList idx.sa.toList ∧
  idx.rmq.Valid idx.lcp

/-- Build an `LCEIndex` for `w` over `[0, (max w.size 2)^c)` in deterministic `O((c + 1) * n)` steps
and `O(n)` word space. -/
def buildLCEIndex (w : Array ℕ) (c : ℕ) : CostM LCEIndex :=
  (buildSuffixArray w c).bind fun sa =>
    (buildInverseSA sa).bind fun isa =>
      (buildKasaiLCP w sa isa).bind fun lcp =>
        (buildRMQ lcp).bind fun rmq =>
          CostM.charge 4 ⟨w, sa, isa, lcp, rmq⟩

/-- Answer a Longest Common Extension query `LCE(i, j)` in worst-case `O(1)` (`≤ 30`) steps. -/
def queryLCE (idx : LCEIndex) (i j : ℕ) : CostM ℕ :=
  if i = j then
    CostM.charge 2 (idx.text.size - i)
  else if i < idx.text.size ∧ j < idx.text.size then
    let ri := idx.isa.getD i 0
    let rj := idx.isa.getD j 0
    let lo := min ri rj + 1
    let hi := max ri rj
    (queryRMQ idx.rmq lo hi).bind fun pos =>
      CostM.charge 6 (idx.lcp.getD pos 0)
  else
    CostM.charge 2 0

/-- `buildLCEIndex w c` constructs a valid `LCEIndex` in `O((c + 1) * n)` steps and `O(n)` words.
-/
theorem buildLCEIndex_spec (w : Array ℕ) (c : ℕ)
    (hbound : ∀ i (hi : i < w.size), w[i]'hi < (max w.size 2) ^ c) :
    let res := buildLCEIndex w c
    res.val.Valid w ∧
    res.val.wordSpace ≤ 30 * w.size + 76 ∧
    res.cost ≤ (14 * c + 563) * w.size + 12 * c + 10616 := by
  unfold buildLCEIndex
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  obtain ⟨hsa, _, hsa_sz, hsa_cost⟩ := buildSuffixArray_spec w c hbound
  set sa := (buildSuffixArray w c).val
  obtain ⟨hisa_sz, hisa_cost, hisa_sa, hsa_isa⟩ := buildInverseSA_spec hsa
  set isa := (buildInverseSA sa).val
  rw [hsa_sz] at hisa_sz hisa_cost hisa_sa hsa_isa
  obtain ⟨hlcp_sz, hlcp_list, hlcp_cost⟩ :=
    buildKasaiLCP_spec w sa isa hsa hisa_sz hisa_sa hsa_isa
  set lcp := (buildKasaiLCP w sa isa).val
  obtain ⟨hrmq_val, _, hrmq_sp, hrmq_cost⟩ := buildRMQ_spec lcp
  rw [hlcp_sz] at hrmq_sp hrmq_cost
  refine ⟨⟨rfl, hsa, hsa_sz, hisa_sz, hisa_sa, hsa_isa, hlcp_sz, hlcp_list, hrmq_val⟩,
    ?_, ?_⟩
  · unfold LCEIndex.wordSpace
    dsimp only
    omega
  · have hmul : (14 * c + 563) * w.size = (14 * c + 347) * w.size + 216 * w.size := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    change (buildSuffixArray w c).cost +
      ((buildInverseSA sa).cost +
        ((buildKasaiLCP w sa isa).cost + ((buildRMQ lcp).cost + 4))) ≤ _
    omega

/-- `queryLCE idx i j` returns the exact `List.lcpLen (w.toList.drop i) (w.toList.drop j)` in
worst-case `O(1)` (`≤ 30`) steps. -/
theorem queryLCE_spec {idx : LCEIndex} {w : Array ℕ} (hval : idx.Valid w) (i j : ℕ) :
    let res := queryLCE idx i j
    res.val = List.lcpLen (w.toList.drop i) (w.toList.drop j) ∧
    res.cost ≤ 30 := by
  obtain ⟨htext, hsa, hsa_sz, hisa_sz, hisa_sa, hsa_isa, hlcp_sz, hlcp_list, hrmq_val⟩ := hval
  unfold queryLCE
  rw [htext]
  by_cases heq : i = j
  · subst heq
    simp only [↓reduceIte, CostM.val_charge, CostM.cost_charge, List.lcpLen_self,
      List.length_drop, Array.length_toList]
    exact ⟨trivial, by omega⟩
  · simp only [heq, ↓reduceIte]
    by_cases hin : i < w.size ∧ j < w.size
    · simp only [hin.1, hin.2, and_self, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      set ri := idx.isa.getD i 0
      set rj := idx.isa.getD j 0
      obtain ⟨hri_lt, hsari⟩ := hsa_isa i hin.1
      obtain ⟨hrj_lt, hsarj⟩ := hsa_isa j hin.2
      have hne_r : ri ≠ rj := fun e => heq (by dsimp only [ri, rj] at e; rw [← hsari, ← hsarj, e])
      set lo := min ri rj + 1
      set hi := max ri rj
      have hmin_lt : min ri rj < hi := by dsimp only [hi]; omega
      have hlo_le : lo ≤ hi := by dsimp only [lo, hi]; omega
      have hhi_lt : hi < idx.lcp.size := by dsimp only [hi]; omega
      obtain ⟨hp1, hp2, hp3, hqc⟩ := queryRMQ_spec hrmq_val hlo_le hhi_lt
      set pos := (queryRMQ idx.rmq lo hi).val
      have hpos_lt : pos < idx.lcp.size := by omega
      obtain ⟨hall_ge, rMin, hrMin_lt, hrMin_lo, hrMin_hi, hrMin_eq⟩ :=
        lcpLen_suffix_interval_min hsa hmin_lt (by simpa [hsa_sz] using (show hi < w.size by omega))
      have hswap : List.lcpLen (w.toList.drop (idx.sa.toList[min ri rj]'(by simp; omega)))
          (w.toList.drop (idx.sa.toList[hi]'(by simp; omega))) =
          List.lcpLen (w.toList.drop i) (w.toList.drop j) := by
        have hget_r : ∀ r (hr : r < w.size),
            idx.sa.toList[r]'(by simp; omega) = idx.sa.getD r 0 := by
          intro r hr
          rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hget_r _ (by omega), hget_r _ (by omega)]
        by_cases hlt : ri ≤ rj
        · have e1 : min ri rj = ri := Nat.min_eq_left hlt
          have e2 : hi = rj := Nat.max_eq_right hlt
          rw [e1, e2, hsari, hsarj]
        · have e1 : min ri rj = rj := Nat.min_eq_right (by omega)
          have e2 : hi = ri := Nat.max_eq_left (by omega)
          rw [e1, e2, hsari, hsarj, List.lcpLen_comm]
      have hlcp_get : ∀ r (hr : r < idx.lcp.size),
          idx.lcp.getD r 0 = (lcpArray w.toList idx.sa.toList)[r]'(by
            rw [← hlcp_list, Array.length_toList]; exact hr) := by
        intro r hr
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr, Option.getD_some,
          ← Array.getElem_toList]
        congr 1
      have hle1 : idx.lcp.getD pos 0 ≤ List.lcpLen (w.toList.drop i) (w.toList.drop j) := by
        have hrm : idx.lcp.getD pos 0 ≤
            idx.lcp[rMin]'(by simpa [hsa_sz, hlcp_sz] using hrMin_lt) :=
          hp3 rMin (by simpa [hsa_sz, hlcp_sz] using hrMin_lt) (by dsimp only [lo]; omega) hrMin_hi
        have hr_eq : idx.lcp[rMin]'(by simpa [hsa_sz, hlcp_sz] using hrMin_lt) =
            (lcpArray w.toList idx.sa.toList)[rMin]'(by
              simpa [length_lcpArray] using hrMin_lt) := by
          have := hlcp_get rMin (by simpa [hsa_sz, hlcp_sz] using hrMin_lt)
          rw [Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by simpa [hsa_sz, hlcp_sz] using hrMin_lt),
            Option.getD_some] at this
          exact this
        rw [← hswap, ← hrMin_eq, ← hr_eq]
        exact hrm
      have hle2 : List.lcpLen (w.toList.drop i) (w.toList.drop j) ≤ idx.lcp.getD pos 0 := by
        rw [← hswap, hlcp_get pos hpos_lt]
        exact hall_ge pos (by simpa [hsa_sz, hlcp_sz] using hpos_lt)
          (by dsimp only [lo] at hp1; omega) hp2
      exact ⟨Nat.le_antisymm hle1 hle2, by omega⟩
    · simp only [hin, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
      by_cases hi : i < w.size
      · have hj : w.toList.length ≤ j := by simp; omega
        rw [List.drop_eq_nil_of_le hj, List.lcpLen_nil_right]
        exact ⟨rfl, by omega⟩
      · have hi' : w.toList.length ≤ i := by simp; omega
        rw [List.drop_eq_nil_of_le hi', List.lcpLen_nil_left]
        exact ⟨rfl, by omega⟩

end Papers.arxiv_2508_05124
