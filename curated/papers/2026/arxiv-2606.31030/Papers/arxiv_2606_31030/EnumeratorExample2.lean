module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.EnumeratorTree
import Mathlib.Tactic.Linarith

/-!
# Concrete Verification of Figure 3 and Example 2 (`main.tex:484-558`)

This module verifies Figure 3 (`fig:example-enumerator-tree`, `main.tex:484-520`) and Example 2
(`main.tex:556-558`) on `"alabaralalabarda$"` (`ex1Text`), `P = "a"` (`[1]`), `λ = 2`,
establishing all four maximal internal node weights of `𝒯` (`w("alabar") = 3`, `w("a") = 4`,
`w("") = 5`, `w("ala") = 6`, while `"la"` has left-closure `"ala"` and shares node `"ala"`),
the weighted-ancestor jump `u* = sinkNode` yielding right-context `"rd"` at position 12, and all
five right-contexts (`"rd"`, `""`, `"la"`, `"ba"`, `"ra"`) with `occ = 7`.

## Main definitions

* `Papers.arxiv_2606_31030.Enumerator.ex2DefaultChoice`: the brown default right-edges of
  Figure 3 (`main.tex:484-520`).

## Main results

* `Papers.arxiv_2606_31030.Enumerator.example2_alabaralalabarda`: concrete verification of
  Figure 3 and Example 2 (`main.tex:484-558`).
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings

/-- The brown default right-edges of Figure 3 (`main.tex:484-520`) for `"alabaralalabarda$"`:
`"" →_a "a" →_r "alabar" →_d sink`, `"ala" →_b "alabar"`. -/
def ex2DefaultChoice : RightDefaultChoice ex1Body 0 where
  edge u hns :=
    let lbl := nodeLabel ex1Body 0 u
    if h1 : lbl = [] ∧ 1 ∈ rightExts ex1Body 0 lbl then mkRightEdge ex1Body 0 u 1
    else if h2 : lbl = [1] ∧ 5 ∈ rightExts ex1Body 0 lbl then mkRightEdge ex1Body 0 u 5
    else if h3 : lbl = [1, 4, 1, 2, 1, 5] ∧ 3 ∈ rightExts ex1Body 0 lbl then
      mkRightEdge ex1Body 0 u 3
    else if h4 : lbl = [1, 4, 1] ∧ 2 ∈ rightExts ex1Body 0 lbl then mkRightEdge ex1Body 0 u 2
    else (rightEdgesFrom ex1Body 0 u)[0]'(by have := outDegRight_ge_two hns; omega)
  mem_edges u hns := by
    dsimp only
    split_ifs with h1 h2 h3 h4
    · exact mem_rightEdgesFrom_iff.mpr ⟨hns, 1, h1.2, rfl⟩
    · exact mem_rightEdgesFrom_iff.mpr ⟨hns, 5, h2.2, rfl⟩
    · exact mem_rightEdgesFrom_iff.mpr ⟨hns, 3, h3.2, rfl⟩
    · exact mem_rightEdgesFrom_iff.mpr ⟨hns, 2, h4.2, rfl⟩
    · exact List.getElem_mem _

private theorem rightExts_eq_of_endPos_eq {S w₁ w₂ : List ℕ} {sentinel : ℕ}
    (hend : endPos S w₁ = endPos S w₂) :
    rightExts S sentinel w₁ = rightExts S sentinel w₂ := by
  rw [rightExts_eq_endPos_image, rightExts_eq_endPos_image, hend]

private theorem ex2_internal_edge {w₁ w₂ s : List ℕ} {c : ℕ}
    (hm₁ : IsMaximal ex1Body 0 w₁) (hm₂ : IsMaximal ex1Body 0 w₂)
    (hc : c ∈ rightExts ex1Body 0 w₁)
    (h2occ : ∃ j₁ j₂, j₁ ∈ occursPos ex1Body w₁ ∧ j₂ ∈ occursPos ex1Body w₁ ∧
      rightExtChar ex1Body 0 (j₁ + w₁.length) = c ∧
      rightExtChar ex1Body 0 (j₂ + w₁.length) = c ∧ j₁ ≠ j₂)
    (hrm : IsRightMaximal ex1Body 0 (w₁ ++ s))
    (hocc : occursPos ex1Body (w₁ ++ s) = occursPos ex1Body (w₁ ++ [c]))
    (hend : endPos ex1Body w₂ = endPos ex1Body (w₁ ++ s)) :
    (mkRightEdge ex1Body 0 (nodeOfMaximal ex1Body 0 w₁) c).dst = nodeOfMaximal ex1Body 0 w₂ ∧
    (mkRightEdge ex1Body 0 (nodeOfMaximal ex1Body 0 w₁) c).label = s := by
  have hno : (0 : ℕ) ∉ ex1Body := by decide
  set u := nodeOfMaximal ex1Body 0 w₁
  set v := nodeOfMaximal ex1Body 0 w₂
  have hl₁ := nodeLabel_nodeOfMaximal hm₁
  have hl₂ := nodeLabel_nodeOfMaximal hm₂
  have hns₁ := nodeOfMaximal_ne_sink hm₁
  have hns₂ := nodeOfMaximal_ne_sink hm₂
  have hsp := mkRightEdge_spec hno hns₁ (by rw [hl₁]; exact hc)
  have hns_dst : (mkRightEdge ex1Body 0 u c).dst ≠ sinkNode ex1Body 0 := by
    intro hs
    have h1 := hsp.2.2.2.1 hs
    rw [hl₁] at h1
    obtain ⟨j₁, j₂, hj₁, hj₂, hr₁, hr₂, hne⟩ := h2occ
    have e1 := h1.2.2.1 j₁ hj₁ hr₁
    have e2 := h1.2.2.1 j₂ hj₂ hr₂
    exact hne (e1.trans e2.symm)
  have h2 := hsp.2.2.2.2 hns_dst
  have hlab : (mkRightEdge ex1Body 0 u c).label = s := by
    have heq_occ : occursPos ex1Body (w₁ ++ (mkRightEdge ex1Body 0 u c).label) =
        occursPos ex1Body (w₁ ++ s) := by
      have := h2.2.2.2.2.2.1; rw [hl₁] at this; exact this.trans hocc.symm
    have hrm' : IsRightMaximal ex1Body 0 (w₁ ++ (mkRightEdge ex1Body 0 u c).label) := by
      have hend' : endPos ex1Body (w₁ ++ (mkRightEdge ex1Body 0 u c).label) =
          endPos ex1Body (nodeLabel ex1Body 0 (mkRightEdge ex1Body 0 u c).dst) := by
        have := h2.2.2.2.2.1; rwa [hl₁] at this
      have hre := rightExts_eq_of_endPos_eq (sentinel := 0) hend'
      rw [isRightMaximal_iff, hre]
      exact (nodeLabel_isMaximal hns_dst).1
    have hcat := rightClosure_eq_of_occursPos_eq hrm' hrm heq_occ
    exact List.append_cancel_left hcat
  have hdst : (mkRightEdge ex1Body 0 u c).dst = v := by
    apply nodeLabel_injective_nonSink hns_dst hns₂
    rw [hl₂]
    refine leftClosure_eq_of_endPos_eq (nodeLabel_isMaximal hns_dst).2 hm₂.2 ?_
    have hend' := h2.2.2.2.2.1
    rw [hl₁, hlab] at hend'
    exact hend'.symm.trans hend.symm
  exact ⟨hdst, hlab⟩

/-- **Concrete verification of Figure 3 & Example 2 (`main.tex:484-558`)**: on
`T = "alabaralalabarda$"` (`ex1Text`), `P = "a"` (`[1]`), `λ = 2`, under Figure 3's default-edge
tree `𝒯 = rightEnumTree _ ex2DefaultChoice`:
* All four maximal internal node weights match Figure 3: `w("alabar") = 3`, `w("a") = 4`,
  `w("") = 5`, `w("ala") = 6` (and `"la"` has left-closure `"ala"`, mapping to node `"ala"`).
* From locus `u = "a"` (`h = 1`), the weighted ancestor jump `rJump` reaches `sinkNode` with
  `rLeafParent u = "alabar"`, yielding the first right-context `"rd"` (`[5, 3]`) at position 12.
* The five right-contexts of Example 2 (`"rd"`, `""` padded `"$$"`, `"la"`, `"ba"`, `"ra"`) and
  total count `occ = 7` hold unconditionally. -/
theorem example2_alabaralalabarda :
    let hno : (0 : ℕ) ∉ ex1Body := by decide
    let uRoot := nodeOfMaximal ex1Body 0 []
    let uA := nodeOfMaximal ex1Body 0 [1]
    let uAla := nodeOfMaximal ex1Body 0 [1, 4, 1]
    let uAlabar := nodeOfMaximal ex1Body 0 [1, 4, 1, 2, 1, 5]
    rWeight ex2DefaultChoice uAlabar = 3 ∧
    rWeight ex2DefaultChoice uA = 4 ∧
    rWeight ex2DefaultChoice uRoot = 5 ∧
    rWeight ex2DefaultChoice uAla = 6 ∧
    leftClosure ex1Body 0 [4, 1] = [1, 4, 1] ∧
    rJump hno ex2DefaultChoice 1 2 uA 1 = sinkNode ex1Body 0 ∧
    rLeafParent hno ex2DefaultChoice uA = uAlabar ∧
    rJumpFirstOut hno ex2DefaultChoice 1 2 uA 1 = [12] ∧
    rightContext ex1Text 0 2 12 1 = [5, 3] ∧
    rightContext ex1Text 0 2 15 1 = [0, 0] ∧
    rightContext ex1Text 0 2 0 1 = [4, 1] ∧
    rightContext ex1Text 0 2 2 1 = [2, 1] ∧
    rightContext ex1Text 0 2 4 1 = [5, 1] ∧
    occ ex1Text [1] 0 2 = 7 := by
  have hno : (0 : ℕ) ∉ ex1Body := by decide
  have hmRoot : IsMaximal ex1Body 0 [] := by decide
  have hmA : IsMaximal ex1Body 0 [1] := by decide
  have hmAla : IsMaximal ex1Body 0 [1, 4, 1] := by decide
  have hmAlabar : IsMaximal ex1Body 0 [1, 4, 1, 2, 1, 5] := by decide
  dsimp only
  set uRoot := nodeOfMaximal ex1Body 0 []
  set uA := nodeOfMaximal ex1Body 0 [1]
  set uAla := nodeOfMaximal ex1Body 0 [1, 4, 1]
  set uAlabar := nodeOfMaximal ex1Body 0 [1, 4, 1, 2, 1, 5]
  have hlRoot := nodeLabel_nodeOfMaximal hmRoot
  have hlA := nodeLabel_nodeOfMaximal hmA
  have hlAla := nodeLabel_nodeOfMaximal hmAla
  have hlAlabar := nodeLabel_nodeOfMaximal hmAlabar
  have hnsRoot := nodeOfMaximal_ne_sink hmRoot
  have hnsA := nodeOfMaximal_ne_sink hmA
  have hnsAla := nodeOfMaximal_ne_sink hmAla
  have hnsAlabar := nodeOfMaximal_ne_sink hmAlabar
  have he_alabar : ex2DefaultChoice.edge uAlabar hnsAlabar = mkRightEdge ex1Body 0 uAlabar 3 := by
    have h3 : (3 : ℕ) ∈ rightExts ex1Body 0 [1, 4, 1, 2, 1, 5] := by decide
    unfold ex2DefaultChoice; dsimp only; rw [hlAlabar]
    simp [h3]
  have he_alabar_spec : (mkRightEdge ex1Body 0 uAlabar 3).dst = sinkNode ex1Body 0 ∧
      (mkRightEdge ex1Body 0 uAlabar 3).label.length = 3 ∧
      (mkRightEdge ex1Body 0 uAlabar 3).occPos = 8 := by
    have hsp := mkRightEdge_spec hno hnsAlabar (by rw [hlAlabar]; decide : (3 : ℕ) ∈ _)
    have hds : (mkRightEdge ex1Body 0 uAlabar 3).dst = sinkNode ex1Body 0 := by
      by_contra hne
      have h2 := hsp.2.2.2.2 hne
      have hcard_ge := outDegRight_ge_two hne
      rw [rightEdgesFrom_length hne] at hcard_ge
      have h1 : (rightExts ex1Body 0
          (nodeLabel ex1Body 0 (mkRightEdge ex1Body 0 uAlabar 3).dst)).card ≤
          (occursPos ex1Body (nodeLabel ex1Body 0 (mkRightEdge ex1Body 0 uAlabar 3).dst)).card :=
        Finset.card_image_le
      have hcard_end : ∀ w : List ℕ, (endPos ex1Body w).card = (occursPos ex1Body w).card :=
        fun w => Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
      have hcard_eq : (occursPos ex1Body
          (nodeLabel ex1Body 0 (mkRightEdge ex1Body 0 uAlabar 3).dst)).card =
          (occursPos ex1Body ([1, 4, 1, 2, 1, 5] ++ [3])).card := by
        rw [← hcard_end, ← h2.2.2.2.2.1, hcard_end, h2.2.2.2.2.2.1, hlAlabar]
      have huniq : (occursPos ex1Body ([1, 4, 1, 2, 1, 5] ++ [3])).card = 1 := by decide
      omega
    have h1 := hsp.2.2.2.1 hds
    have hocc8 : (mkRightEdge ex1Body 0 uAlabar 3).occPos = 8 := by
      have hm1 := h1.1; have hre := h1.2.1; rw [hlAlabar] at hm1 hre
      have h8 : occursPos ex1Body [1, 4, 1, 2, 1, 5] = {0, 8} := by decide
      rw [h8] at hm1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
      rcases hm1 with h0 | h8'
      · rw [h0] at hre; exact absurd hre (by decide)
      · exact h8'
    refine ⟨hds, ?_, hocc8⟩
    have hlen_eq := h1.2.2.2.2
    rw [hocc8, hlAlabar] at hlen_eq
    have h6 : ([1, 4, 1, 2, 1, 5] : List ℕ).length = 6 := rfl
    have h16 : ex1Body.length = 16 := rfl
    rw [h6, h16] at hlen_eq
    change (mkRightEdge ex1Body 0 (nodeOfMaximal ex1Body 0 [1, 4, 1, 2, 1, 5]) 3).label.length = 3
    omega
  have he_a : ex2DefaultChoice.edge uA hnsA = mkRightEdge ex1Body 0 uA 5 := by
    have h5 : (5 : ℕ) ∈ rightExts ex1Body 0 [1] := by decide
    unfold ex2DefaultChoice; dsimp only; rw [hlA]; simp [h5]
  have he_a_spec : (mkRightEdge ex1Body 0 uA 5).dst = uAlabar ∧
      (mkRightEdge ex1Body 0 uA 5).label = [5] :=
    ex2_internal_edge hmA hmAlabar (by decide)
      ⟨4, 12, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide)
  have he_root : ex2DefaultChoice.edge uRoot hnsRoot = mkRightEdge ex1Body 0 uRoot 1 := by
    have h1 : (1 : ℕ) ∈ rightExts ex1Body 0 [] := by decide
    unfold ex2DefaultChoice; dsimp only; rw [hlRoot]; simp [h1]
  have he_root_spec : (mkRightEdge ex1Body 0 uRoot 1).dst = uA ∧
      (mkRightEdge ex1Body 0 uRoot 1).label = [1] :=
    ex2_internal_edge hmRoot hmA (by decide)
      ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide)
  have he_ala : ex2DefaultChoice.edge uAla hnsAla = mkRightEdge ex1Body 0 uAla 2 := by
    have h2 : (2 : ℕ) ∈ rightExts ex1Body 0 [1, 4, 1] := by decide
    unfold ex2DefaultChoice; dsimp only; rw [hlAla]; simp [h2]
  have he_ala_spec : (mkRightEdge ex1Body 0 uAla 2).dst = uAlabar ∧
      (mkRightEdge ex1Body 0 uAla 2).label = [2, 1, 5] :=
    ex2_internal_edge hmAla hmAlabar (by decide)
      ⟨0, 8, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide)
  have hlc_la : leftClosure ex1Body 0 [4, 1] = [1, 4, 1] := by
    have hsp := leftClosure_spec hno (w := [4, 1]) (by decide)
    exact leftClosure_eq_of_endPos_eq hsp.2.2 hmAla.2 (by rw [hsp.2.1]; decide)
  -- Weights of all 4 genuine maximal internal nodes in Figure 3
  have hw_alabar : rWeight ex2DefaultChoice uAlabar = 3 := by
    rw [rWeight_nonSink hno _ hnsAlabar, he_alabar, he_alabar_spec.1, he_alabar_spec.2.1,
      rWeight_sink]
  have hw_a : rWeight ex2DefaultChoice uA = 4 := by
    rw [rWeight_nonSink hno _ hnsA, he_a, he_a_spec.1, he_a_spec.2, hw_alabar]; rfl
  have hw_root : rWeight ex2DefaultChoice uRoot = 5 := by
    rw [rWeight_nonSink hno _ hnsRoot, he_root, he_root_spec.1, he_root_spec.2, hw_a]; rfl
  have hw_ala : rWeight ex2DefaultChoice uAla = 6 := by
    rw [rWeight_nonSink hno _ hnsAla, he_ala, he_ala_spec.1, he_ala_spec.2, hw_alabar]; rfl
  -- rJump and rLeafParent on uA ("a", h = 1, m = 1, lam = 2)
  have hjump : rJump hno ex2DefaultChoice 1 2 uA 1 = sinkNode ex1Body 0 := by
    set T := rightEnumTree hno ex2DefaultChoice
    rw [rJump_of_ge hno ex2DefaultChoice (by rw [hw_a]; omega)]
    rw [hw_a]
    have hwa : T.IsWeightedAncestor (rWeight ex2DefaultChoice) uA 2 (sinkNode ex1Body 0) := by
      have hroot : T.root = sinkNode ex1Body 0 := rightEnumTree_root hno ex2DefaultChoice
      refine ⟨hroot ▸ T.isAncestor_root uA, by rw [rWeight_sink]; omega, fun b hb hbt => ?_⟩
      by_cases hbs : b = sinkNode ex1Body 0
      · subst hbs; exact T.isAncestor_refl _
      · have hpar_a : T.parent uA = uAlabar := by
          rw [rightEnumTree_parent_nonSink hno _ hnsA, he_a, he_a_spec.1]
        have hpar_al : T.parent uAlabar = sinkNode ex1Body 0 := by
          rw [rightEnumTree_parent_nonSink hno _ hnsAlabar, he_alabar, he_alabar_spec.1]
        rcases (T.isAncestor_of_ne_root_iff (by rwa [hroot])).mp hb with rfl | hb1
        · rw [hw_a] at hbt; omega
        · rw [hpar_a] at hb1
          rcases (T.isAncestor_of_ne_root_iff (by rwa [hroot])).mp hb1 with rfl | hb2
          · rw [hw_alabar] at hbt; omega
          · rw [hpar_al] at hb2
            have h1 := hb2.1; rw [← hroot, T.depth_root] at h1
            exact absurd ((T.depth_eq_zero_iff b).mp (by omega)) (by rwa [hroot])
    have hsome := (T.weightedAncestor_eq_some_iff
      (rWeight_weaklyIncreasing hno ex2DefaultChoice)).mpr hwa
    change (T.weightedAncestor (rWeight ex2DefaultChoice) uA 2).getD (sinkNode ex1Body 0) =
      sinkNode ex1Body 0
    rw [hsome]; rfl
  have hlp_a : rLeafParent hno ex2DefaultChoice uA = uAlabar := by
    rw [rLeafParent_of_parent_nonSink hno ex2DefaultChoice hnsA
      (by rw [he_a, he_a_spec.1]; exact hnsAlabar)]
    rw [he_a, he_a_spec.1]
    exact rLeafParent_of_parent_sink hno ex2DefaultChoice hnsAlabar
      (by rw [he_alabar, he_alabar_spec.1])
  have hfirst12 : rJumpFirstOut hno ex2DefaultChoice 1 2 uA 1 = [12] := by
    rw [rJumpFirstOut_of_sink hno ex2DefaultChoice hnsA hjump]
    change [(ex2DefaultChoice.edge (rLeafParent hno ex2DefaultChoice uA)
      (rLeafParent_ne_sink hno ex2DefaultChoice hnsA)).occPos +
      ((nodeLabel ex1Body 0 (rLeafParent hno ex2DefaultChoice uA)).length -
        (1 + (rWeight ex2DefaultChoice uA -
          rWeight ex2DefaultChoice (rLeafParent hno ex2DefaultChoice uA))))] = [12]
    have hlen_al : (nodeLabel ex1Body 0 uAlabar).length = 6 := by rw [hlAlabar]; rfl
    simp only [hlp_a, he_alabar, he_alabar_spec.2.2, hlen_al, hw_a, hw_alabar]
  exact ⟨hw_alabar, hw_a, hw_root, hw_ala, hlc_la, hjump, hlp_a, hfirst12,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end Papers.arxiv_2606_31030.Enumerator
