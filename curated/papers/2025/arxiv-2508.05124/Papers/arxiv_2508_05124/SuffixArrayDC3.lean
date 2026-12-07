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

public import Papers.arxiv_2508_05124.SuffixArrayBase

/-!
# Linear-Time DC3 / Skew Suffix Array Construction

Self-contained deterministic `O((c + 1) * n)`-step construction of the suffix array `SA` for integer
strings over `[0, (max n 2)^c)`, implementing the Kärkkäinen–Sanders DC3 (Skew) algorithm and
bridging directly to `Cslib.Algorithms.Lean.SuffixArray.{IsSuffixArray, suffixArray}`.

## Main definitions

* `dc3SA`: Kärkkäinen–Sanders DC3 linear-time suffix array algorithm (`O(n)` steps on positive
  alphabets `1 ≤ s[i] < K ≤ n + 2`).
* `buildSuffixArray`: alphabet rank-compression + `dc3SA` in `O((c + 1) * n)` deterministic steps.

## Main results

* `dc3SA_spec`: `IsSuffixArray s.toList (dc3SA s K).val.toList` in `O(n)` steps.
* `buildSuffixArray_spec`: exact agreement with `Cslib.Algorithms.Lean.SuffixArray.suffixArray`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray
/-- Kärkkäinen–Sanders DC3 / Skew deterministic linear-time suffix array algorithm.
For any positive-alphabet array `s` with `1 ≤ s[i] < K ≤ s.size + 2`, computes the exact suffix
array of `s` in `O(s.size)` primitive RAM steps. -/
def dc3SA (s : Array ℕ) (K : ℕ) : CostM (Array ℕ) :=
  if s.size < 16 then
    smallSA s
  else
    let n := s.size
    let n1 := (n + 1) / 3
    let n2 := n / 3
    let n12 := n1 + n2
    let nR := n12 + 1
    (buildS12Loop n1 n2 0 #[]).bind fun s12 =>
      (countingSortCost s12 (fun i => s.getD (i + 2) 0) K).bind fun t2 =>
        (countingSortCost t2 (fun i => s.getD (i + 1) 0) K).bind fun t1 =>
          (countingSortCost t1 (fun i => s.getD i 0) K).bind fun sorted12 =>
            (CostM.replicate nR 1).bind fun R0 =>
              (fillRLoop s sorted12 n1 0 (0, 0, 0) 2 R0).bind fun R =>
                if _ : R.size < s.size then
                  (dc3SA R (nR + 2)).bind fun saR =>
                    (CostM.replicate (n + 3) 0).bind fun rank0 =>
                      (extractSA12Loop saR n1 0 #[] rank0).bind fun ⟨sa12, rank12⟩ =>
                        let s0init := if n % 3 = 1 then #[n - 1] else #[]
                        (collectS0Loop sa12 0 s0init).bind fun s0 =>
                          (countingSortCost s0 (fun i => s.getD i 0) K).bind fun sa0 =>
                            (mergeSA012 s rank12 sa0 sa12 0 0 #[]).bind fun sa =>
                              CostM.charge 10 sa
                else
                  CostM.charge 1 #[]
termination_by s.size
decreasing_by
  assumption


/-- Exact specification of `dc3SA`: for any positive-alphabet array `s` with
`1 ≤ s[i] < K ≤ s.size + 2`, returns the exact suffix array `IsSuffixArray s.toList sa.toList`
in deterministic `O(s.size)` steps (`≤ 340 * s.size + 10000`). -/
theorem dc3SA_spec :
    ∀ n (s : Array ℕ) (K : ℕ), s.size ≤ n →
      (∀ t (ht : t < s.size), 1 ≤ s[t]'ht ∧ s[t]'ht < K) →
      K ≤ s.size + 2 →
      let res := dc3SA s K
      IsSuffixArray s.toList res.val.toList ∧
      res.cost ≤ 340 * s.size + 10000 := by
  intro n
  induction n with
  | zero =>
    intro s K hsn _ _
    have h0 : s.size = 0 := by omega
    rw [dc3SA]
    simp only [show s.size < 16 by omega, ↓reduceIte]
    obtain ⟨_, hsa, hcost⟩ := smallSA_spec s
    rw [h0] at hcost
    exact ⟨hsa, by omega⟩
  | succ n ih =>
    intro s K hsn hbound hK
    by_cases hsmall : s.size < 16
    · rw [dc3SA]
      simp only [hsmall, ↓reduceIte]
      obtain ⟨_, hsa, hcost⟩ := smallSA_spec s
      have hs15 : s.size ≤ 15 := by omega
      have hle : (2 * s.size + 4) * (s.size * s.size) ≤ 34 * 225 :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hs15 hs15)
      exact ⟨hsa, by omega⟩
    · rw [dc3SA]
      simp only [hsmall, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
      set m := s.size
      set n1 := (m + 1) / 3
      set n2 := m / 3
      set n12 := n1 + n2
      set nR := n12 + 1
      have hpos : ∀ t (ht : t < m), 1 ≤ s[t]'ht := fun t ht => (hbound t ht).1
      have hKpos : 0 < K := by have := hbound 0 (by omega); omega
      have hltK : ∀ t (ht : t < m), s[t]'ht < K := fun t ht => (hbound t ht).2
      have hnR_le : 4 * nR ≤ 3 * m := by omega
      have hnR_lt : nR < m := by omega
      obtain ⟨hs12_sz, hs12_cost, hs12_val⟩ :=
        buildS12Loop_spec n1 n2 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
      set s12 := (buildS12Loop n1 n2 0 #[]).val
      have hs12_mem : ∀ x, x ∈ s12.toList ↔ x < m ∧ x % 3 ≠ 0 := by
        intro x
        rw [List.mem_iff_getElem]
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hp' : p < n12 := by simpa [hs12_sz] using hp
          have hg := hs12_val p hp'
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
            Option.getD_some] at hg
          rw [Array.getElem_toList, hg]; split_ifs <;> omega
        · rintro ⟨hxm, hx3⟩
          refine ⟨if x % 3 = 1 then x / 3 else n1 + x / 3, ?_, ?_⟩
          · simp only [Array.length_toList, hs12_sz]; split_ifs <;> omega
          · have hp' : (if x % 3 = 1 then x / 3 else n1 + x / 3) < n12 := by split_ifs <;> omega
            have hg := hs12_val _ hp'
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
              Option.getD_some] at hg
            rw [Array.getElem_toList, hg]; split_ifs <;> omega
      have hs12_nodup : s12.toList.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨p, hp⟩ ⟨q, hq⟩ heq
        have hp' : p < n12 := by simpa [hs12_sz] using hp
        have hq' : q < n12 := by simpa [hs12_sz] using hq
        have hgp := hs12_val p hp'
        have hgq := hs12_val q hq'
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at hgp hgq
        simp only [Array.getElem_toList] at heq
        rw [hgp, hgq] at heq
        apply Fin.ext; dsimp only
        split_ifs at heq <;> omega
      obtain ⟨hsort_sz, hsort_perm, hsort_pw, hsort_cost⟩ :=
        triple_radix_spec s s12 K hKpos hltK
      set t2 := (countingSortCost s12 (fun i => s.getD (i + 2) 0) K).val
      set t1 := (countingSortCost t2 (fun i => s.getD (i + 1) 0) K).val
      set sorted12 := (countingSortCost t1 (fun i => s.getD i 0) K).val
      have hsort_mem : ∀ x, x ∈ sorted12.toList ↔ x < m ∧ x % 3 ≠ 0 := fun x =>
        hsort_perm.mem_iff.trans (hs12_mem x)
      have hsort_nodup : sorted12.toList.Nodup := hsort_perm.nodup_iff.mpr hs12_nodup
      have hidx_bounds : ∀ j (hj : j < sorted12.size),
          idxToR n1 (sorted12[j]'hj) < nR ∧ idxToR n1 (sorted12[j]'hj) ≠ n1 := by
        intro j hj
        have hm : sorted12[j]'hj ∈ sorted12.toList := by
          rw [← Array.getElem_toList]; exact List.getElem_mem _
        obtain ⟨h1, h2⟩ := (hsort_mem _).mp hm
        rw [idxToR_eq_ite]; split_ifs <;> omega
      have hidx_inj : ∀ j₁ j₂ (h₁ : j₁ < sorted12.size) (h₂ : j₂ < sorted12.size),
          idxToR n1 (sorted12[j₁]'h₁) = idxToR n1 (sorted12[j₂]'h₂) → j₁ = j₂ := by
        intro j₁ j₂ h₁ h₂ heq
        have hm1 : sorted12[j₁]'h₁ ∈ sorted12.toList := by
          rw [← Array.getElem_toList]; exact List.getElem_mem _
        have hm2 : sorted12[j₂]'h₂ ∈ sorted12.toList := by
          rw [← Array.getElem_toList]; exact List.getElem_mem _
        obtain ⟨a1, a2⟩ := (hsort_mem _).mp hm1
        obtain ⟨b1, b2⟩ := (hsort_mem _).mp hm2
        have hval_eq : sorted12.toList[j₁]'(by simpa using h₁) =
            sorted12.toList[j₂]'(by simpa using h₂) := by
          simp only [Array.getElem_toList]
          rw [idxToR_eq_ite, idxToR_eq_ite] at heq; split_ifs at heq <;> omega
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hsort_nodup)
          (a₁ := ⟨j₁, by simpa using h₁⟩)
          (a₂ := ⟨j₂, by simpa using h₂⟩) hval_eq)
      obtain ⟨hR_sz, hR_cost, hR_sep, hR_rng, hR_ord⟩ :=
        fillRLoop_spec s sorted12 n1 hsort_pw (fun j hj => (hidx_bounds j hj).2) hidx_inj
          0 (0, 0, 0) 2 (Array.replicate nR 1) (Nat.zero_le _)
          (fun j hj => by simp only [Array.size_replicate]; exact (hidx_bounds j hj).1)
          (by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, Array.getElem_replicate])
          le_rfl (by simp) (fun h => by omega) (fun _ h => by omega) (fun _ _ h => by omega)
      simp only [Array.size_replicate, Nat.sub_zero] at hR_sz hR_cost
      set R := (fillRLoop s sorted12 n1 0 (0, 0, 0) 2 (Array.replicate nR 1)).val
      have hR_lt_s : R.size < s.size := by rw [hR_sz]; exact hnR_lt
      have hR_lt_s' :
          (fillRLoop s sorted12 n1 0 (0, 0, 0) 2 (CostM.replicate nR 1).val).val.size < m :=
        hR_lt_s
      rw [dite_eq_left_of_eq_true (eq_true hR_lt_s')]
      simp only [CostM.val_replicate, CostM.cost_replicate, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hfind_p : ∀ p, p < R.size → p ≠ n1 →
          ∃ j < sorted12.size, idxToR n1 (sorted12.getD j 0) = p ∧
            sorted12.getD j 0 = rToIdx n1 p := by
        intro p hp hpn
        have hxm : rToIdx n1 p < m ∧ rToIdx n1 p % 3 ≠ 0 := by
          rw [rToIdx_eq_ite]; split_ifs <;> omega
        have hmem : rToIdx n1 p ∈ sorted12.toList := (hsort_mem _).mpr hxm
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
        have hj' : j < sorted12.size := by simpa using hj
        have hgD : sorted12.getD j 0 = rToIdx n1 p := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some]
          simpa [Array.getElem_toList] using hget
        refine ⟨j, hj', ?_, hgD⟩
        rw [hgD, idxToR_eq_ite, rToIdx_eq_ite]; split_ifs <;> omega
      have hR_ge2 : ∀ p < R.size, p ≠ n1 → 2 ≤ R.getD p 0 := by
        intro p hp hpn
        obtain ⟨j, hj, hjp, _⟩ := hfind_p p hp hpn
        rw [← hjp]; exact (hR_rng j hj).1
      have hR_bound : ∀ t (ht : t < R.size), 1 ≤ R[t]'ht ∧ R[t]'ht < nR + 2 := by
        intro t ht
        have hg : R.getD t 0 = R[t]'ht := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
        rw [← hg]
        by_cases htn : t = n1
        · subst htn; rw [hR_sep]; omega
        · obtain ⟨j, hj, hjt, _⟩ := hfind_p t ht htn
          rw [← hjt]
          have := hR_rng j hj
          omega
      have hR_ord_pq : ∀ p q, p < R.size → q < R.size → p ≠ n1 → q ≠ n1 →
          (R.getD p 0 < R.getD q 0 ↔
            tripleLt (tripleOf s (rToIdx n1 p)) (tripleOf s (rToIdx n1 q))) ∧
          (R.getD p 0 = R.getD q 0 ↔
            tripleOf s (rToIdx n1 p) = tripleOf s (rToIdx n1 q)) := by
        intro p q hp hq hpn hqn
        obtain ⟨j₁, hj₁, h1p, h1r⟩ := hfind_p p hp hpn
        obtain ⟨j₂, hj₂, h2q, h2r⟩ := hfind_p q hq hqn
        have hlt1 := hR_ord j₁ j₂ hj₁ hj₂
        have hlt2 := hR_ord j₂ j₁ hj₂ hj₁
        rw [h1p, h2q, h1r, h2r] at hlt1 hlt2
        refine ⟨hlt1, ⟨fun heq => ?_, fun heq => ?_⟩⟩
        · rcases tripleLt_trichotomy (tripleOf s (rToIdx n1 p)) (tripleOf s (rToIdx n1 q)) with
            h | h | h
          · have := hlt1.mpr h; omega
          · exact h
          · have := hlt2.mpr h; omega
        · by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have := hlt1.mp h; rw [heq] at this; exact tripleLt_irrefl _ this
          · have := hlt2.mp h; rw [heq] at this; exact tripleLt_irrefl _ this
      have hdrop_R_s := drop_R_lt_iff_drop_s_lt hpos hR_sz hR_sep hR_ge2 hR_ord_pq
      obtain ⟨hsaR_sa, hsaR_cost⟩ := ih R (nR + 2) (by omega) hR_bound (by omega)
      set saR := (dc3SA R (nR + 2)).val
      obtain ⟨hsaR_perm, hsaR_pw⟩ := isSuffixArray_iff.mp hsaR_sa
      have hsaR_sz : saR.size = nR := by
        have := hsaR_perm.length_eq; simpa [hR_sz] using this
      have hsaR_nodup : saR.toList.Nodup := hsaR_perm.nodup_iff.mpr List.nodup_range
      have hsaR_mem : ∀ p, p ∈ saR.toList ↔ p < nR := fun p => by
        rw [hsaR_perm.mem_iff, List.mem_range, Array.length_toList, hR_sz]
      have hsaR_zero : saR[0]'(by omega) = n1 := by
        have hmem_n1 : n1 ∈ saR.toList := (hsaR_mem n1).mpr (by omega)
        obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem_n1
        by_contra hne
        have hrpos : 0 < r := by
          rcases r with _ | r
          · simp only [Array.getElem_toList] at hget; exact absurd hget hne
          · omega
        have hlt := List.pairwise_iff_getElem.mp hsaR_pw 0 r (by simp; omega) hr hrpos
        rw [hget] at hlt
        have hp0 : saR.toList[0]'(by simp; omega) < R.size := by
          rw [hR_sz]; exact (hsaR_mem _).mp (List.getElem_mem _)
        have hR0 : 2 ≤ R.getD (saR.toList[0]'(by simp; omega)) 0 :=
          hR_ge2 _ hp0 (by simpa [Array.getElem_toList] using hne)
        have hRpos : ∀ t (ht : t < R.size), 1 ≤ R[t]'ht := fun t ht => (hR_bound t ht).1
        rw [drop_lt_one_step hRpos] at hlt
        rcases hlt with h | ⟨h, _⟩ <;> omega
      have hsaR_valid : ∀ j (hj : j + 1 < saR.size),
          saR[j + 1]'hj < saR.size ∧ saR[j + 1]'hj ≠ n1 := by
        intro j hj
        have hmem : saR[j + 1]'hj ∈ saR.toList := by
          rw [← Array.getElem_toList]; exact List.getElem_mem _
        refine ⟨by rw [hsaR_sz]; exact (hsaR_mem _).mp hmem, fun heq => ?_⟩
        have hfin := (List.nodup_iff_injective_getElem.mp hsaR_nodup)
          (a₁ := ⟨0, by simp; omega⟩) (a₂ := ⟨j + 1, by simpa using hj⟩)
          (by simp only [Array.getElem_toList, hsaR_zero, heq])
        have : 0 = j + 1 := congrArg Fin.val hfin
        omega
      have hsaR_inj : ∀ j₁ j₂ (h₁ : j₁ + 1 < saR.size) (h₂ : j₂ + 1 < saR.size),
          saR[j₁ + 1]'h₁ = saR[j₂ + 1]'h₂ → j₁ = j₂ := by
        intro j₁ j₂ h₁ h₂ heq
        have hfin := (List.nodup_iff_injective_getElem.mp hsaR_nodup)
          (a₁ := ⟨j₁ + 1, by simpa using h₁⟩)
          (a₂ := ⟨j₂ + 1, by simpa using h₂⟩)
          (by simpa [Array.getElem_toList] using heq)
        have : j₁ + 1 = j₂ + 1 := congrArg Fin.val hfin
        omega
      obtain ⟨hsa12_sz, hrank_sz, hext_cost, hsa12_val, hrank_pos, hrank_zero⟩ :=
        extractSA12Loop_spec saR n1 m hsaR_sz rfl hsaR_valid hsaR_inj
          0 #[] (Array.replicate (m + 3) 0) (Nat.zero_le _) rfl (Array.size_replicate)
          (fun _ h => by omega) (fun _ h => by omega)
          (fun x _ => by
            rw [Array.getD_eq_getD_getElem?]
            by_cases h : x < m + 3
            · rw [Array.getElem?_eq_getElem (by simpa using h), Option.getD_some,
                Array.getElem_replicate]
            · rw [Array.getElem?_eq_none (by simpa using h), Option.getD_none])
      simp only [Nat.sub_zero] at hext_cost
      set extRes := extractSA12Loop saR n1 0 #[] (Array.replicate (m + 3) 0)
      set sa12 := extRes.val.1
      set rank12 := extRes.val.2
      have hsa12_sz' : sa12.size = n12 := by omega
      have hsa12_pw : sa12.toList.Pairwise fun a b => s.toList.drop a < s.toList.drop b := by
        rw [List.pairwise_iff_getElem]
        intro j₁ j₂ h₁ h₂ hlt
        have hj1 : j₁ < saR.size - 1 := by simpa [hsa12_sz] using h₁
        have hj2 : j₂ < saR.size - 1 := by simpa [hsa12_sz] using h₂
        have hg1 := hsa12_val j₁ hj1
        have hg2 := hsa12_val j₂ hj2
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
          at hg1 hg2
        simp only [Array.getElem_toList]
        rw [hg1, hg2]
        have hp1 : saR.getD (j₁ + 1) 0 = saR[j₁ + 1]'(by omega) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
        have hp2 : saR.getD (j₂ + 1) 0 = saR[j₂ + 1]'(by omega) := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hp1, hp2]
        obtain ⟨v1a, v1b⟩ := hsaR_valid j₁ (by omega)
        obtain ⟨v2a, v2b⟩ := hsaR_valid j₂ (by omega)
        rw [← hdrop_R_s _ _ (by omega) (by omega) v1b v2b]
        have hltR := List.pairwise_iff_getElem.mp hsaR_pw (j₁ + 1) (j₂ + 1)
          (by simp; omega) (by simp; omega) (by omega)
        simpa [Array.getElem_toList] using hltR
      have hsa12_mem : ∀ x, x ∈ sa12.toList ↔ x < m ∧ x % 3 ≠ 0 := by
        intro x
        rw [List.mem_iff_getElem]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj' : j < saR.size - 1 := by simpa [hsa12_sz] using hj
          have hg := hsa12_val j hj'
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
            at hg
          have hp : saR.getD (j + 1) 0 = saR[j + 1]'(by omega) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
          obtain ⟨v1, v2⟩ := hsaR_valid j (by omega)
          rw [Array.getElem_toList, hg, hp, rToIdx_eq_ite]; split_ifs <;> omega
        · rintro ⟨hxm, hx3⟩
          have hp_lt : idxToR n1 x < nR := by rw [idxToR_eq_ite]; split_ifs <;> omega
          have hp_ne : idxToR n1 x ≠ n1 := by rw [idxToR_eq_ite]; split_ifs <;> omega
          have hmem_p : idxToR n1 x ∈ saR.toList := (hsaR_mem _).mpr hp_lt
          obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem_p
          have hrpos : 0 < r := by
            rcases r with _ | r
            · simp only [Array.getElem_toList, hsaR_zero] at hget; exact absurd hget.symm hp_ne
            · omega
          refine ⟨r - 1, by simp only [Array.length_toList, hsa12_sz]; simp at hr; omega, ?_⟩
          have hj' : r - 1 < saR.size - 1 := by simp at hr; omega
          have hg := hsa12_val (r - 1) hj'
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
            at hg
          have hp : saR.getD (r - 1 + 1) 0 = idxToR n1 x := by
            have hr' : r - 1 + 1 = r := by omega
            rw [hr', Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (by simpa using hr), Option.getD_some]
            simpa [Array.getElem_toList] using hget
          rw [Array.getElem_toList, hg, hp, rToIdx_eq_ite, idxToR_eq_ite]; split_ifs <;> omega
      have hfind_sa12 : ∀ x, x < m → x % 3 ≠ 0 →
          ∃ j < saR.size - 1, rToIdx n1 (saR.getD (j + 1) 0) = x := by
        intro x hxm hx3
        have hxmem : x ∈ sa12.toList := (hsa12_mem x).mpr ⟨hxm, hx3⟩
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hxmem
        have hj' : j < saR.size - 1 := by simpa [hsa12_sz] using hj
        refine ⟨j, hj', ?_⟩
        rw [← hsa12_val j hj', Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by omega), Option.getD_some]
        simpa [Array.getElem_toList] using hget
      have hrank_pos' : ∀ x, x < m → x % 3 ≠ 0 → 1 ≤ rank12.getD x 0 := by
        intro x hxm hx3
        obtain ⟨j, hj, hjeq⟩ := hfind_sa12 x hxm hx3
        rw [← hjeq, hrank_pos j hj]; omega
      have hrank_zero' : ∀ x, m ≤ x → rank12.getD x 0 = 0 := by
        intro x hxm
        refine hrank_zero x fun t ht heq => ?_
        have hmem : rToIdx n1 (saR.getD (t + 1) 0) ∈ sa12.toList := by
          rw [← hsa12_val t ht, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by omega), Option.getD_some, ← Array.getElem_toList]
          exact List.getElem_mem _
        have hlt := ((hsa12_mem _).mp hmem).1
        omega
      have hrank_ord : ∀ a b, a < m → b < m → a % 3 ≠ 0 → b % 3 ≠ 0 →
          (rank12.getD a 0 < rank12.getD b 0 ↔ s.toList.drop a < s.toList.drop b) := by
        intro a b ha hb ha3 hb3
        obtain ⟨j₁, hj₁, h1⟩ := hfind_sa12 a ha ha3
        obtain ⟨j₂, hj₂, h2⟩ := hfind_sa12 b hb hb3
        rw [← h1, ← h2, hrank_pos j₁ hj₁, hrank_pos j₂ hj₂]
        have hg1 : sa12.toList[j₁]'(by simp; omega) = rToIdx n1 (saR.getD (j₁ + 1) 0) := by
          rw [Array.getElem_toList, ← hsa12_val j₁ hj₁, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by omega), Option.getD_some]
        have hg2 : sa12.toList[j₂]'(by simp; omega) = rToIdx n1 (saR.getD (j₂ + 1) 0) := by
          rw [Array.getElem_toList, ← hsa12_val j₂ hj₂, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [← hg1, ← hg2]
        constructor
        · intro hlt
          exact List.pairwise_iff_getElem.mp hsa12_pw j₁ j₂ (by simp; omega) (by simp; omega)
            (by omega)
        · intro hlt
          by_contra hge
          by_cases heq : j₁ = j₂
          · subst heq; exact lt_irrefl _ hlt
          · have hrev := List.pairwise_iff_getElem.mp hsa12_pw j₂ j₁
              (by simp; omega) (by simp; omega) (by omega)
            exact lt_asymm hlt hrev
      set s0init := if m % 3 = 1 then #[m - 1] else #[]
      obtain ⟨hs0_list, hs0_cost⟩ := collectS0Loop_spec sa12 0 s0init (Nat.zero_le _)
      simp only [List.drop_zero, Nat.sub_zero] at hs0_list hs0_cost
      set s0 := (collectS0Loop sa12 0 s0init).val
      have hs0_mem : ∀ x, x ∈ s0.toList ↔ x < m ∧ x % 3 = 0 := by
        intro x
        rw [hs0_list, List.mem_append, List.mem_filterMap]
        constructor
        · rintro (hinit | ⟨idx, hidx, hsome⟩)
          · by_cases hm1 : m % 3 = 1
            · simp only [s0init, hm1, ↓reduceIte, List.toList_toArray,
                List.mem_singleton] at hinit
              omega
            · simp only [s0init, hm1, ↓reduceIte] at hinit; cases hinit
          · by_cases hmod : idx % 3 = 1
            · simp only [hmod, ↓reduceIte, Option.some.injEq] at hsome
              have := ((hsa12_mem idx).mp hidx).1; omega
            · simp only [hmod, ↓reduceIte] at hsome; cases hsome
        · rintro ⟨hxm, hx3⟩
          by_cases hxlast : x = m - 1
          · left
            have hm1 : m % 3 = 1 := by omega
            simp only [s0init, hm1, ↓reduceIte, List.toList_toArray, List.mem_singleton, hxlast]
          · right
            refine ⟨x + 1, (hsa12_mem (x + 1)).mpr ⟨by omega, by omega⟩, ?_⟩
            simp [show (x + 1) % 3 = 1 by omega]
      have hs0_pw :
          s0.toList.Pairwise fun a b => s.toList.drop (a + 1) < s.toList.drop (b + 1) := by
        rw [hs0_list, List.pairwise_append]
        have hfm_pw : (sa12.toList.filterMap fun idx =>
            if idx % 3 = 1 then some (idx - 1) else none).Pairwise fun a b =>
              s.toList.drop (a + 1) < s.toList.drop (b + 1) := by
          have hpw_map : ∀ l : List ℕ,
              l.Pairwise (fun a b => s.toList.drop a < s.toList.drop b) →
              (l.filterMap fun idx => if idx % 3 = 1 then some (idx - 1) else none).Pairwise
                fun a b => s.toList.drop (a + 1) < s.toList.drop (b + 1) := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons hd tl ihL =>
              intro hpwL
              rw [List.pairwise_cons] at hpwL
              rw [List.filterMap_cons]
              by_cases hm : hd % 3 = 1
              · simp only [hm, ↓reduceIte, List.pairwise_cons]
                refine ⟨fun y hy => ?_, ihL hpwL.2⟩
                obtain ⟨idx, hidx, hsome⟩ := List.mem_filterMap.mp hy
                by_cases hi1 : idx % 3 = 1
                · simp only [hi1, ↓reduceIte, Option.some.injEq] at hsome
                  have e1 : hd - 1 + 1 = hd := by omega
                  have e2 : y + 1 = idx := by omega
                  rw [e1, e2]; exact hpwL.1 idx hidx
                · simp only [hi1, ↓reduceIte] at hsome; cases hsome
              · simp only [hm, ↓reduceIte]; exact ihL hpwL.2
          exact hpw_map sa12.toList hsa12_pw
        refine ⟨?_, hfm_pw, fun x hx y hy => ?_⟩
        · by_cases hm1 : m % 3 = 1
          · simp only [s0init, hm1, ↓reduceIte]; exact List.pairwise_singleton _ _
          · simp only [s0init, hm1, ↓reduceIte]; exact List.Pairwise.nil
        · have hx_eq : x = m - 1 := by
            by_cases hm1 : m % 3 = 1
            · simp only [s0init, hm1, ↓reduceIte, List.toList_toArray, List.mem_singleton] at hx
              exact hx
            · simp only [s0init, hm1, ↓reduceIte] at hx; cases hx
          obtain ⟨idx, hidx, hsome⟩ := List.mem_filterMap.mp hy
          have hylt : y + 1 < m := by
            by_cases hi1 : idx % 3 = 1
            · simp only [hi1, ↓reduceIte, Option.some.injEq] at hsome
              have := ((hsa12_mem idx).mp hidx).1; omega
            · simp only [hi1, ↓reduceIte] at hsome; cases hsome
          rw [hx_eq, show m - 1 + 1 = m by omega, List.drop_eq_nil_of_le (by simp [m]),
            ← List.cons_getElem_drop_succ (h := by simpa [m] using hylt)]
          exact (List.lt_iff_lex_lt _ _).mpr List.Lex.nil
      have hs0_nodup : s0.toList.Nodup := hs0_pw.imp fun h => by
        intro heq; rw [heq] at h; exact lt_irrefl _ h
      have hs0_sz : s0.size + sa12.size = m := by
        have hdisj : ∀ x ∈ s0.toList, ∀ y ∈ sa12.toList, x ≠ y := fun x hx0 y hy12 heq => by
          subst heq
          have := ((hs0_mem x).mp hx0).2
          have := ((hsa12_mem x).mp hy12).2
          omega
        have hsa12_nodup : sa12.toList.Nodup := hsa12_pw.imp fun h heq => by
          rw [heq] at h; exact lt_irrefl _ h
        have hperm_all : (s0.toList ++ sa12.toList).Perm (List.range m) := by
          refine (List.perm_ext_iff_of_nodup
            (List.nodup_append.mpr ⟨hs0_nodup, hsa12_nodup, hdisj⟩)
            List.nodup_range).mpr fun x => ?_
          rw [List.mem_append, hs0_mem, hsa12_mem, List.mem_range]
          by_cases hx3 : x % 3 = 0 <;> tauto
        have := hperm_all.length_eq
        simpa using this
      obtain ⟨hsa0_sz, hsa0_cost, hsa0_perm, _, hsa0_stab⟩ :=
        countingSortCost_spec s0 (fun i => s.getD i 0) K (fun idx hidx => by
          rw [Array.getD_eq_getD_getElem?]
          by_cases h : s0[idx]'hidx < s.size
          · rw [Array.getElem?_eq_getElem h, Option.getD_some]; exact hltK _ h
          · rw [Array.getElem?_eq_none (by omega), Option.getD_none]; exact hKpos)
      set sa0 := (countingSortCost s0 (fun i => s.getD i 0) K).val
      have hsa0_pw : sa0.toList.Pairwise fun a b => s.toList.drop a < s.toList.drop b := by
        refine (hsa0_stab _ (hs0_pw.imp fun {x y} h (_ : s.getD x 0 = s.getD y 0) => h)).imp ?_
        intro a b hab
        rw [drop_lt_one_step hpos]
        exact hab
      have hsa0_mem : ∀ x, x ∈ sa0.toList ↔ x < m ∧ x % 3 = 0 := fun x =>
        hsa0_perm.mem_iff.trans (hs0_mem x)
      have hcmp_all : ∀ i0 ∈ sa0.toList, ∀ i12 ∈ sa12.toList,
          (cmp012 s rank12 i0 i12 = true ↔ s.toList.drop i0 < s.toList.drop i12) ∧
          s.toList.drop i0 ≠ s.toList.drop i12 := by
        intro i0 hi0 i12 hi12
        obtain ⟨a1, a2⟩ := (hsa0_mem i0).mp hi0
        obtain ⟨b1, b2⟩ := (hsa12_mem i12).mp hi12
        refine ⟨cmp012_spec hpos hrank_pos' hrank_zero' hrank_ord a1 a2 b1 b2, fun heq => ?_⟩
        have hlen := congrArg List.length heq
        simp only [List.length_drop, Array.length_toList] at hlen
        omega
      obtain ⟨hmg_perm, hmg_pw, hmg_cost⟩ :=
        mergeSA012_spec s rank12 sa0 sa12 hcmp_all hsa0_pw hsa12_pw 0 0 #[]
          (Nat.zero_le _) (Nat.zero_le _) List.Pairwise.nil
          (fun _ h => by cases h) (fun _ h => by cases h)
      simp only [List.nil_append, List.drop_zero, Nat.sub_zero] at hmg_perm hmg_cost
      have hsa_perm_range :
          (mergeSA012 s rank12 sa0 sa12 0 0 #[]).val.toList.Perm (List.range m) := by
        have hdisj : ∀ x ∈ sa0.toList, ∀ y ∈ sa12.toList, x ≠ y := fun x hx0 y hy12 heq => by
          subst heq
          have := ((hsa0_mem x).mp hx0).2
          have := ((hsa12_mem x).mp hy12).2
          omega
        have hsa0_nodup : sa0.toList.Nodup := hsa0_perm.nodup_iff.mpr hs0_nodup
        have hsa12_nodup : sa12.toList.Nodup := hsa12_pw.imp fun h heq => by
          rw [heq] at h; exact lt_irrefl _ h
        refine hmg_perm.trans ?_
        refine (List.perm_ext_iff_of_nodup
          (List.nodup_append.mpr ⟨hsa0_nodup, hsa12_nodup, hdisj⟩)
          List.nodup_range).mpr fun x => ?_
        rw [List.mem_append, hsa0_mem, hsa12_mem, List.mem_range]
        by_cases hx3 : x % 3 = 0 <;> tauto
      refine ⟨isSuffixArray_iff.mpr ⟨by simpa [m] using hsa_perm_range, hmg_pw⟩, ?_⟩
      change (buildS12Loop n1 n2 0 #[]).cost +
        ((countingSortCost s12 (fun i => s.getD (i + 2) 0) K).cost +
          ((countingSortCost t2 (fun i => s.getD (i + 1) 0) K).cost +
            ((countingSortCost t1 (fun i => s.getD i 0) K).cost +
              ((nR + 1) +
                ((fillRLoop s sorted12 n1 0 (0, 0, 0) 2 (Array.replicate nR 1)).cost +
                  ((dc3SA R (nR + 2)).cost +
                    ((m + 3 + 1) +
                      (extRes.cost +
                        ((collectS0Loop sa12 0 s0init).cost +
                          ((countingSortCost s0 (fun i => s.getD i 0) K).cost +
                            ((mergeSA012 s rank12 sa0 sa12 0 0 #[]).cost + 10))))))))))) ≤ _
      omega


/-- Deterministic `O((c + 1) * w.size)` suffix array construction for any integer string
`w : Array ℕ` over `[0, (max w.size 2)^c)`, combining `rankCompress` with `dc3SA`. -/
def buildSuffixArray (w : Array ℕ) (c : ℕ) : CostM (Array ℕ) :=
  if w.size = 0 then
    CostM.charge 1 #[]
  else
    (rankCompress w c).bind fun ranks =>
      (dc3SA ranks (w.size + 1)).bind fun sa =>
        CostM.charge 2 sa

/-- Exact specification of `buildSuffixArray`: outputs the unique suffix array
`Cslib.Algorithms.Lean.SuffixArray.suffixArray w.toList` in `O((c + 1) * w.size)` deterministic
steps. -/
theorem buildSuffixArray_spec (w : Array ℕ) (c : ℕ)
    (hbound : ∀ i (hi : i < w.size), w[i]'hi < (max w.size 2) ^ c) :
    let res := buildSuffixArray w c
    IsSuffixArray w.toList res.val.toList ∧
    res.val.toList = suffixArray w.toList ∧
    res.val.size = w.size ∧
    res.cost ≤ (14 * c + 347) * w.size + 12 * c + 10008 := by
  unfold buildSuffixArray
  by_cases h0 : w.size = 0
  · simp only [h0, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    have hnil : w.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    have hsa : IsSuffixArray w.toList (#[] : Array ℕ).toList := by
      rw [hnil, isSuffixArray_iff]; simp
    have heq : (#[] : Array ℕ).toList = suffixArray w.toList :=
      hsa.unique (isSuffixArray_suffixArray w.toList)
    exact ⟨hsa, heq, by simp, by omega⟩
  · simp only [h0, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hr_sz, hr_cost, hr_rng, hr_ord⟩ := rankCompress_spec w c hbound
    set ranks := (rankCompress w c).val
    have hr_bound : ∀ t (ht : t < ranks.size),
        1 ≤ ranks[t]'ht ∧ ranks[t]'ht < w.size + 1 := by
      intro t ht
      have hg : ranks.getD t 0 = ranks[t]'ht := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
      have := hr_rng t (by omega)
      omega
    obtain ⟨hsa_r, hsa_cost⟩ :=
      dc3SA_spec ranks.size ranks (w.size + 1) le_rfl hr_bound (by omega)
    have hsa_w : IsSuffixArray w.toList (dc3SA ranks (w.size + 1)).val.toList := by
      refine (isSuffixArray_of_order_iso
        (w := ranks.toList) (w' := w.toList) (by simp [hr_sz]) ?_).mpr hsa_r
      intro i j hi hj
      have hiw : i < w.size := by simpa [hr_sz] using hi
      have hjw : j < w.size := by simpa [hr_sz] using hj
      have h1 : ranks.getD i 0 = ranks.toList[i]'hi := by
        rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simpa using hi), Option.getD_some]
      have h2 : ranks.getD j 0 = ranks.toList[j]'hj := by
        rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simpa using hj), Option.getD_some]
      have h3 : w.getD i 0 = w.toList[i]'(by simpa using hiw) := by
        rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hiw, Option.getD_some]
      have h4 : w.getD j 0 = w.toList[j]'(by simpa using hjw) := by
        rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hjw, Option.getD_some]
      obtain ⟨hlt_iff, heq_iff⟩ := hr_ord i j hiw hjw
      rw [h1, h2, h3, h4] at hlt_iff heq_iff
      exact ⟨hlt_iff.symm, heq_iff.symm⟩
    have heq : (dc3SA ranks (w.size + 1)).val.toList = suffixArray w.toList :=
      hsa_w.unique (isSuffixArray_suffixArray w.toList)
    have hsz : (dc3SA ranks (w.size + 1)).val.size = w.size := by
      have := (isSuffixArray_iff.mp hsa_w).1.length_eq
      simpa using this
    have hmul : (14 * c + 347) * w.size = (14 * c + 7) * w.size + 340 * w.size := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    refine ⟨hsa_w, heq, hsz, ?_⟩
    rw [hr_sz] at hsa_cost
    omega

end Papers.arxiv_2508_05124
