module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Tobias
   Oechtering, "Extremal Mechanisms for Pointwise Maximal Leakage", arXiv:2310.07381 (v1),
   https://arxiv.org/abs/2310.07381v1, DOI: https://doi.org/10.1109/TIFS.2024.3449556. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07381.HighPrivacyVertices

/-!
# Extremal Mechanisms for Pointwise Maximal Leakage: High-Privacy Optimality

Extremal mechanism structures with full and reduced output support, column-merging preservation
of extremality, single-column split decomposition, zero-column domination via the data-processing
inequality (Lemmas 3–7), and optimality of `highPrivacyOptimalMechanism pX ε` across
$\varepsilon \in [0, \varepsilon_1(P_X))$ (Theorem 3) for `arXiv:2310.07381v1` ("Extremal Mechanisms
for Pointwise Maximal Leakage", Leonhard Grosse, Sara Saeidian, Tobias Oechtering, 2023; IEEE
TIFS 2024, DOI `10.1109/TIFS.2024.3449556`).

## Main declarations

- `Papers.arxiv_2310_07381.extremePoint_fullSupport_structure`: **Lemma 3**
  (`lem:optimalstructure`), showing that every full-support extreme point has $N - 1$ extremal
  entries per column, distinct non-extremal row indices $r(j)$, and is column-permutation
  equivalent to `highPrivacyOptimalMechanism pX ε`.
- `Papers.arxiv_2310_07381.extremePoint_lowerSupport_structure`: **Lemma 4**
  (`lem:loweralphabetoptimalstructure`), showing that every extreme point with $k$ all-zero
  columns has two-valued positive columns with $m_j \in \{1, \dots, k + 1\}$ non-extremal entries
  summing to $N$ and a unique non-extremal positive entry per row.
- `Papers.arxiv_2310_07381.mergeColumns_mem_extremePoints`: **Lemma 5** (`lem:mergeisoptimal`),
  proving that merging two positive-marginal columns of an extreme point produces an extreme point
  with one fewer positive-marginal column.
- `Papers.arxiv_2310_07381.exists_extremePoint_merge_eq`: **Lemma 6**
  (`lem:mergeexactlyonecolumn`), proving that every extreme point with fewer than $N$
  positive-marginal columns arises by merging two columns of an extreme point with one more
  positive-marginal column.
- `Papers.arxiv_2310_07381.exists_fullSupport_extremePoint_ge`: **Lemma 7**
  (`lem:nooptimalzerocolumns`), proving via the data-processing inequality that every extreme
  point is dominated in sub-convex utility by a full-support extreme point.
- `Papers.arxiv_2310_07381.highPrivacyOptimalMechanism_optimal`,
  `Papers.arxiv_2310_07381.highPrivacyOptimalMechanism_optimal_general`: **Theorem 3**
  (`thrm:highprivacymechanism`).

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07381v1`):

- `sections/high_privacy.tex`: `\label{thrm:highprivacymechanism}`.
- `sections/appendix.tex`: `\label{lem:optimalstructure}`, and `\label{lem:nooptimalzerocolumns}`.

## Formalization Notes

None for the declarations in this module.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07381

open InformationTheory ProbabilityTheory Real

section HighPrivacyOptimalityProof

/-- **Lemma 3 (`lem:optimalstructure`)**: any extreme point `P` of $\mathcal{M}_N(\varepsilon)$ on
$0 < \varepsilon < \varepsilon_1(P_X)$ with full output support ($\forall j, P_Y(y_j) > 0$) has
$N - 1$ extremal entries in every column, a distinct non-extremal row index $r(j)$ for each
column $j$, and is column-permutation equivalent to `highPrivacyOptimalMechanism pX ε`. -/
theorem extremePoint_fullSupport_structure {N : ℕ} (hN : 1 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < privacyThreshold pX 1) {P : Fin N → Fin N → ℝ}
    (hP : P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε))
    (hfull : ∀ j : Fin N, 0 < outputMarginal pX P j) :
    ∃ r : Equiv.Perm (Fin N),
      (∀ j : Fin N, {i : Fin N | IsExtremalEntry pX P ε i j}.ncard = N - 1) ∧
      (∀ i j : Fin N, ¬ IsExtremalEntry pX P ε i j ↔ i = r j) ∧
      AreColumnEquiv P (highPrivacyOptimalMechanism pX ε) := by
  classical
  obtain ⟨c, hc_supp, hc_marg, hc_entry⟩ := extremePoint_closed_form hN hpX hε_pos hε1 hP
  have hsurj : Function.Surjective c := fun j ↦ (hc_supp j).mp (hfull j)
  have hbij : Function.Bijective c :=
    (Fintype.bijective_iff_surjective_and_card c).mpr ⟨hsurj, rfl⟩
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective c hbij
  let r : Equiv.Perm (Fin N) := σ.symm
  have hr_iff (i j : Fin N) : c i = j ↔ i = r j := by
    constructor
    · intro h
      have h1 : σ i = j := h
      exact (Equiv.eq_symm_apply σ).mpr h1
    · intro h
      subst h
      exact Equiv.apply_symm_apply σ j
  have hmarg_r (j : Fin N) : outputMarginal pX P j = pX (r j) := by
    rw [hc_marg j]
    have hfilt : (Finset.univ.filter fun i : Fin N ↦ c i = j) = {r j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact hr_iff i j
    rw [hfilt, Finset.sum_singleton]
  have hnonext_iff (i j : Fin N) : ¬ IsExtremalEntry pX P ε i j ↔ i = r j := by
    rw [← hr_iff i j, isExtremalEntry_iff, hc_entry i j]
    simp only [hfull j, ↓reduceIte]
    split_ifs with hcij
    · simp only [hcij, iff_true]
      intro heq
      linarith [Real.one_lt_exp_iff.mpr hε_pos]
    · simp [hcij]
  refine ⟨r, fun j ↦ ?_, hnonext_iff, ?_⟩
  · have hset : {i : Fin N | IsExtremalEntry pX P ε i j} =
        ((Finset.univ.erase (r j) : Finset (Fin N)) : Set (Fin N)) := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      simpa using not_congr (hnonext_iff i j)
    rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · refine areColumnEquiv_iff.mpr ⟨σ, fun i j ↦ ?_⟩
    have hmr : r (σ j) = j := Equiv.symm_apply_apply σ j
    have hcij : c i = σ j ↔ i = j := by rw [hr_iff i (σ j), hmr]
    rw [hc_entry i (σ j), highPrivacyOptimalMechanism_apply, hmarg_r (σ j), hmr]
    simp only [hpX.pos j, hcij, ↓reduceIte]
    split_ifs with h1
    · rw [h1]
    · rfl

/-- **Lemma 4 (`lem:loweralphabetoptimalstructure`)**: for any extreme point `P` of
$\mathcal{M}_N(\varepsilon)$ on $0 < \varepsilon < \varepsilon_1(P_X)$ having $k$ all-zero columns,
each positive-marginal column $j$ takes values only in
$\{e^\varepsilon P_Y(y_j), 1 - e^\varepsilon (1 - P_Y(y_j))\}$ with $m_j \in \{1, \dots, k + 1\}$
non-extremal entries summing to $N$, and each row contains a unique non-extremal positive entry. -/
theorem extremePoint_lowerSupport_structure {N : ℕ} (hN : 1 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < privacyThreshold pX 1) {P : Fin N → Fin N → ℝ}
    (hP : P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε)) :
    let Pos : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX P j
    let k : ℕ := (Finset.univ.filter fun j : Fin N ↦ outputMarginal pX P j = 0).card
    (∀ j ∈ Pos, ∀ i : Fin N,
      P i j = Real.exp ε * outputMarginal pX P j ∨
        P i j = 1 - Real.exp ε * (1 - outputMarginal pX P j)) ∧
    (∀ j ∈ Pos,
      1 ≤ {i : Fin N | ¬ IsExtremalEntry pX P ε i j}.ncard ∧
      {i : Fin N | ¬ IsExtremalEntry pX P ε i j}.ncard ≤ k + 1) ∧
    (∑ j ∈ Pos, {i : Fin N | ¬ IsExtremalEntry pX P ε i j}.ncard = N) ∧
    (∀ i : Fin N, ∃! j : Fin N, j ∈ Pos ∧ ¬ IsExtremalEntry pX P ε i j) := by
  classical
  intro Pos k
  have hP_mem : P ∈ feasibleMechanismsN N pX ε := extremePoints_subset hP
  obtain ⟨hPK, _⟩ := mem_feasibleMechanismsN_iff.mp hP_mem
  obtain ⟨c, hc_supp, hc_marg, hc_entry⟩ := extremePoint_closed_form hN hpX hε_pos hε1 hP
  have hnonext_col (j : Fin N) (hj : j ∈ Pos) :
      (Finset.univ.filter fun i : Fin N ↦ ¬ IsExtremalEntry pX P ε i j) =
        Finset.univ.filter fun i : Fin N ↦ c i = j := by
    have hjpos : 0 < outputMarginal pX P j := (Finset.mem_filter.mp hj).2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isExtremalEntry_iff, hc_entry i j]
    simp only [hjpos, ↓reduceIte]
    split_ifs with hcij
    · simp only [hcij, iff_true]
      intro heq
      have hexp1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε_pos
      have hexp_ne : Real.exp ε - 1 ≠ 0 := by linarith
      have hmarg1 : outputMarginal pX P j = 1 := by
        have : (Real.exp ε - 1) * outputMarginal pX P j = (Real.exp ε - 1) * 1 := by linarith
        exact mul_left_cancel₀ hexp_ne this
      linarith
    · simp [hcij]
  have hsum_mj :
      ∑ j ∈ Pos, (Finset.univ.filter fun i : Fin N ↦ ¬ IsExtremalEntry pX P ε i j).card = N := by
    have h1 : ∑ j ∈ Pos, (Finset.univ.filter fun i : Fin N ↦ c i = j).card = N := by
      have hall : ∑ j : Fin N, (Finset.univ.filter fun i : Fin N ↦ c i = j).card = N := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j ∈ Pos) = Pos := by ext j; simp
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∉ Pos),
          (Finset.univ.filter fun i : Fin N ↦ c i = j).card = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' : ¬ 0 < outputMarginal pX P j :=
          fun h ↦ (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hcij
        exact hj' ((hc_supp j).mpr ⟨i, hcij⟩)
      calc
        ∑ j ∈ Pos, (Finset.univ.filter fun i : Fin N ↦ c i = j).card
            = (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∈ Pos),
                (Finset.univ.filter fun i : Fin N ↦ c i = j).card) +
              (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∉ Pos),
                (Finset.univ.filter fun i : Fin N ↦ c i = j).card) := by
              rw [hfilt, hz, add_zero]
        _ = ∑ j : Fin N, (Finset.univ.filter fun i : Fin N ↦ c i = j).card :=
              Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j ∈ Pos) _
        _ = N := hall
    exact (Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card (hnonext_col j hj)).trans h1
  have hPos_k : Pos.card + k = N := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun j : Fin N ↦ 0 < outputMarginal pX P j) (fun _ : Fin N ↦ (1 : ℕ))
    have hneg : Finset.univ.filter (fun j : Fin N ↦ ¬ 0 < outputMarginal pX P j) =
        Finset.univ.filter (fun j : Fin N ↦ outputMarginal pX P j = 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ le_antisymm (not_lt.mp h)
        (outputMarginal_nonneg hpX.isProbDist.nonneg hPK.nonneg j), fun h ↦ by linarith⟩
    rw [hneg] at hpart
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart
  have hncard_eq (j : Fin N) :
      {i : Fin N | ¬ IsExtremalEntry pX P ε i j}.ncard =
        (Finset.univ.filter fun i : Fin N ↦ ¬ IsExtremalEntry pX P ε i j).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  refine ⟨fun j hj i ↦ ?_, fun j hj ↦ ?_, ?_, fun i ↦ ?_⟩
  · have hjpos : 0 < outputMarginal pX P j := (Finset.mem_filter.mp hj).2
    rw [hc_entry i j]
    simp only [hjpos, ↓reduceIte]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rw [hncard_eq j, hnonext_col j hj]
    have hjpos : 0 < outputMarginal pX P j := (Finset.mem_filter.mp hj).2
    obtain ⟨i₀, hi₀⟩ := (hc_supp j).mp hjpos
    have hge1 : 1 ≤ (Finset.univ.filter fun i : Fin N ↦ c i = j).card :=
      Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    have hle_k1 : (Finset.univ.filter fun i : Fin N ↦ c i = j).card ≤ k + 1 := by
      have hrest : ∑ j' ∈ Pos.erase j, 1 ≤
          ∑ j' ∈ Pos.erase j,
            (Finset.univ.filter fun i : Fin N ↦ ¬ IsExtremalEntry pX P ε i j').card := by
        refine Finset.sum_le_sum fun j' hj' ↦ ?_
        have hj'mem : j' ∈ Pos := Finset.mem_of_mem_erase hj'
        rw [hnonext_col j' hj'mem]
        obtain ⟨i₁, hi₁⟩ := (hc_supp j').mp (Finset.mem_filter.mp hj'mem).2
        exact Finset.one_le_card.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
      have hsplit := hsum_mj
      rw [← Finset.add_sum_erase _ _ hj, hnonext_col j hj] at hsplit
      simp only [Finset.sum_const, Finset.card_erase_of_mem hj, smul_eq_mul, mul_one] at hrest
      omega
    exact ⟨hge1, hle_k1⟩
  · simp_rw [hncard_eq]
    exact hsum_mj
  · have hmem_ci : c i ∈ Pos :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc_supp (c i)).mpr ⟨i, rfl⟩⟩
    have hnonext_ci : ¬ IsExtremalEntry pX P ε i (c i) := by
      intro hext
      have hmem : i ∈ Finset.univ.filter (fun x : Fin N ↦ ¬ IsExtremalEntry pX P ε x (c i)) := by
        rw [hnonext_col (c i) hmem_ci]
        simp
      exact (Finset.mem_filter.mp hmem).2 hext
    refine ⟨c i, ⟨hmem_ci, hnonext_ci⟩, fun j ⟨hjPos, hjNonext⟩ ↦ ?_⟩
    have hmem : i ∈ Finset.univ.filter (fun x : Fin N ↦ ¬ IsExtremalEntry pX P ε x j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjNonext⟩
    rw [hnonext_col j hjPos, Finset.mem_filter] at hmem
    exact hmem.2.symm

/-- **Lemma 5 (`lem:mergeisoptimal`)**: merging two distinct positive-marginal columns `u ≠ v` of
an extreme point `P` of $\mathcal{M}_N(\varepsilon)$ ($0 < \varepsilon < \varepsilon_1(P_X)$)
produces another extreme point `compKernel P (mergeColumnsKernel N u v)` whose positive-marginal
column count decreases by `1`. -/
theorem mergeColumns_mem_extremePoints {N : ℕ} (hN : 1 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < privacyThreshold pX 1) {P : Fin N → Fin N → ℝ}
    (hP : P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε))
    {u v : Fin N} (huv : u ≠ v) (hu : 0 < outputMarginal pX P u) (hv : 0 < outputMarginal pX P v) :
    let Q := compKernel P (mergeColumnsKernel N u v)
    Q ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε) ∧
      (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX Q j).card + 1 =
        (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX P j).card := by
  intro Q
  obtain ⟨c, hc_supp, hc_marg, hc_entry⟩ := extremePoint_closed_form hN hpX hε_pos hε1 hP
  let c' : Fin N → Fin N := fun i ↦ if c i = u then v else c i
  have hQ_eq : Q = fun i j ↦
      if ∃ i' : Fin N, c' i' = j then
        (if c' i = j then 1 - Real.exp ε * (1 - ∑ i' : Fin N with c' i' = j, pX i')
         else Real.exp ε * ∑ i' : Fin N with c' i' = j, pX i')
      else 0 := by
    ext i j
    dsimp only [Q]
    rw [compKernel_mergeColumnsKernel_apply P huv i j]
    by_cases hju : j = u
    · rw [hju]
      have hno : ¬ ∃ i' : Fin N, c' i' = u := by
        rintro ⟨i', hi'⟩
        dsimp only [c'] at hi'
        split_ifs at hi' with hci
        · exact huv hi'.symm
        · exact hci hi'
      simp [hno]
    · by_cases hjv : j = v
      · rw [hjv]
        have hex : ∃ i' : Fin N, c' i' = v := by
          obtain ⟨i', hi'⟩ := (hc_supp v).mp hv
          refine ⟨i', ?_⟩
          dsimp only [c']
          split_ifs with hciu
          · rfl
          · exact hi'
        have hfib_sum : (∑ i' : Fin N with c' i' = v, pX i') =
            outputMarginal pX P u + outputMarginal pX P v := by
          rw [hc_marg u, hc_marg v]
          have hdisj : Disjoint (Finset.univ.filter fun i' : Fin N ↦ c i' = u)
              (Finset.univ.filter fun i' : Fin N ↦ c i' = v) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1.symm.trans h2)
          have hunion : (Finset.univ.filter fun i' : Fin N ↦ c' i' = v) =
              (Finset.univ.filter fun i' : Fin N ↦ c i' = u) ∪
                (Finset.univ.filter fun i' : Fin N ↦ c i' = v) := by
            ext i'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, c']
            split_ifs with hciu
            · simp [hciu]
            · simp [hciu]
          rw [hunion, Finset.sum_union hdisj]
        simp only [huv.symm, ↓reduceIte, hex, hfib_sum]
        rw [hc_entry i u, hc_entry i v]
        simp only [hu, hv, ↓reduceIte, c']
        by_cases hciu : c i = u
        · simp only [hciu, huv, ↓reduceIte]
          ring
        · simp only [hciu, ↓reduceIte]
          split_ifs <;> ring
      · have hfib_eq : (Finset.univ.filter fun i' : Fin N ↦ c' i' = j) =
            (Finset.univ.filter fun i' : Fin N ↦ c i' = j) := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, c']
          split_ifs with hciu
          · simp [Ne.symm hjv, hciu, Ne.symm hju]
          · rfl
        have hex_iff : (∃ i' : Fin N, c' i' = j) ↔ 0 < outputMarginal pX P j := by
          rw [hc_supp j]
          refine ⟨fun ⟨i', hi'⟩ ↦ ⟨i', ?_⟩, fun ⟨i', hi'⟩ ↦ ⟨i', ?_⟩⟩
          · dsimp only [c'] at hi'
            split_ifs at hi' with hciu
            · exact False.elim (hjv hi'.symm)
            · exact hi'
          · dsimp only [c']
            simp [hi', show j ≠ u from hju]
        simp only [hju, hjv, ↓reduceIte]
        rw [hc_entry i j]
        by_cases hjpos : 0 < outputMarginal pX P j
        · have hex : ∃ i' : Fin N, c' i' = j := hex_iff.mpr hjpos
          have hc'_iff : c' i = j ↔ c i = j := by
            dsimp only [c']
            split_ifs with hciu
            · simp only [Ne.symm hjv, hciu, Ne.symm hju]
            · rfl
          simp only [hjpos, hex, ↓reduceIte, hfib_eq]
          rw [hc_marg j]
          split_ifs with h1 h2 h3
          · rfl
          · exact False.elim (h2 (hc'_iff.mpr h1))
          · exact False.elim (h1 (hc'_iff.mp h3))
          · rfl
        · have hno : ¬ ∃ i' : Fin N, c' i' = j := fun h ↦ hjpos (hex_iff.mp h)
          simp only [hjpos, hno, ↓reduceIte]
  have hQ_ext : Q ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε) := by
    rw [hQ_eq]
    exact fiberPartition_mem_extremePoints hN hpX hε_pos hε1 c'
  have hPos_Q : (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX Q j) =
      (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX P j).erase u := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    have hmarg_Q : outputMarginal pX Q j =
        if j = u then 0 else if j = v then outputMarginal pX P u + outputMarginal pX P v
        else outputMarginal pX P j := by
      simp only [outputMarginal_apply, Q, compKernel_mergeColumnsKernel_apply P huv]
      split_ifs with hju hjv
      · simp
      · simp_rw [mul_add, Finset.sum_add_distrib]
      · rfl
    rw [hmarg_Q]
    split_ifs with hju hjv
    · simp [hju]
    · rw [hjv]
      simp only [huv.symm, ne_eq, not_false_eq_true, true_and]
      refine iff_of_true (add_pos ?_ ?_) ?_
      · simpa [outputMarginal_apply] using hu
      · simpa [outputMarginal_apply] using hv
      · simpa [outputMarginal_apply] using hv
    · simp [hju]
  refine ⟨hQ_ext, ?_⟩
  rw [hPos_Q, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)]

/-- **Lemma 6 (`lem:mergeexactlyonecolumn`)**: if an extreme point `Q` of
$\mathcal{M}_N(\varepsilon)$ ($0 < \varepsilon < \varepsilon_1(P_X)$) has strictly fewer than $N$
positive-marginal columns, then there exist an extreme point `P` with one additional
positive-marginal column and two distinct indices `u ≠ v` such that
`Q = compKernel P (mergeColumnsKernel N u v)`. -/
theorem exists_extremePoint_merge_eq {N : ℕ} (hN : 1 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < privacyThreshold pX 1) {Q : Fin N → Fin N → ℝ}
    (hQ : Q ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε))
    (hlt : (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX Q j).card < N) :
    ∃ (P : Fin N → Fin N → ℝ) (u v : Fin N),
      P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε) ∧
      u ≠ v ∧ 0 < outputMarginal pX P u ∧ 0 < outputMarginal pX P v ∧
      (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX P j).card =
        (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX Q j).card + 1 ∧
      compKernel P (mergeColumnsKernel N u v) = Q := by
  classical
  obtain ⟨c, hc_supp, hc_marg, hc_entry⟩ := extremePoint_closed_form hN hpX hε_pos hε1 hQ
  let PosQ : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX Q j
  have hex_u : ∃ u : Fin N, u ∉ PosQ := by
    by_contra hall
    push Not at hall
    have huniv : (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX Q j) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Finset.mem_filter.mp (hall j)).2
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hlt
    exact Nat.lt_irrefl N hlt
  obtain ⟨u, hu_not⟩ := hex_u
  have hu_zero : ¬ 0 < outputMarginal pX Q u :=
    fun h ↦ hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
  have hno_u (i' : Fin N) : c i' ≠ u := fun h ↦ hu_zero ((hc_supp u).mpr ⟨i', h⟩)
  have hex_v : ∃ v ∈ PosQ, 2 ≤ (Finset.univ.filter fun i : Fin N ↦ c i = v).card := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ j ∈ PosQ, (Finset.univ.filter fun i : Fin N ↦ c i = j).card ≤ PosQ.card := by
      have h1 : ∑ j ∈ PosQ, (Finset.univ.filter fun i : Fin N ↦ c i = j).card ≤ ∑ _j ∈ PosQ, 1 :=
        Finset.sum_le_sum fun j hj ↦ Nat.lt_succ_iff.mp (hall j hj)
      simpa using h1
    have hsum_eq : ∑ j ∈ PosQ, (Finset.univ.filter fun i : Fin N ↦ c i = j).card = N := by
      have hall_N : ∑ j : Fin N, (Finset.univ.filter fun i : Fin N ↦ c i = j).card = N := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j ∈ PosQ) = PosQ := by ext j; simp
      have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∉ PosQ),
          (Finset.univ.filter fun i : Fin N ↦ c i = j).card = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' : ¬ 0 < outputMarginal pX Q j :=
          fun h ↦ (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hcij
        exact hj' ((hc_supp j).mpr ⟨i, hcij⟩)
      calc
        ∑ j ∈ PosQ, (Finset.univ.filter fun i : Fin N ↦ c i = j).card
            = (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∈ PosQ),
                (Finset.univ.filter fun i : Fin N ↦ c i = j).card) +
              (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ∉ PosQ),
                (Finset.univ.filter fun i : Fin N ↦ c i = j).card) := by
              rw [hfilt, hz, add_zero]
        _ = ∑ j : Fin N, (Finset.univ.filter fun i : Fin N ↦ c i = j).card :=
              Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j ∈ PosQ) _
        _ = N := hall_N
    have hlt' : PosQ.card < N := hlt
    omega
  obtain ⟨v, hv_pos, hv_card⟩ := hex_v
  have hv_pos' : 0 < outputMarginal pX Q v := (Finset.mem_filter.mp hv_pos).2
  have huv : u ≠ v := fun h ↦ hu_not (h ▸ hv_pos)
  obtain ⟨i₀, hi₀, i₁, hi₁, hi₀₁⟩ := Finset.one_lt_card.mp hv_card
  have hci₀ : c i₀ = v := (Finset.mem_filter.mp hi₀).2
  have hci₁ : c i₁ = v := (Finset.mem_filter.mp hi₁).2
  let c_split : Fin N → Fin N := fun i ↦ if i = i₀ then u else c i
  let P : Fin N → Fin N → ℝ := fun i j ↦
    if ∃ i' : Fin N, c_split i' = j then
      (if c_split i = j then 1 - Real.exp ε * (1 - ∑ i' : Fin N with c_split i' = j, pX i')
       else Real.exp ε * ∑ i' : Fin N with c_split i' = j, pX i')
    else 0
  have hP_ext : P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε) :=
    fiberPartition_mem_extremePoints hN hpX hε_pos hε1 c_split
  have hP_marg (j : Fin N) :
      outputMarginal pX P j = ∑ i' : Fin N with c_split i' = j, pX i' := by
    by_cases hex : ∃ i' : Fin N, c_split i' = j
    · have hterm (i : Fin N) :
          pX i * P i j =
            (Real.exp ε * ∑ i' : Fin N with c_split i' = j, pX i') * pX i +
              (if c_split i = j then pX i * (1 - Real.exp ε) else 0) := by
        dsimp only [P]
        simp only [hex, ↓reduceIte]
        split_ifs <;> ring
      have hsum_eq : ∑ i : Fin N, pX i * P i j = ∑ i' : Fin N with c_split i' = j, pX i' := by
        calc
          ∑ i : Fin N, pX i * P i j
              = ∑ i : Fin N, ((Real.exp ε * ∑ i' : Fin N with c_split i' = j, pX i') * pX i +
                  (if c_split i = j then pX i * (1 - Real.exp ε) else 0)) :=
                Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = (Real.exp ε * ∑ i' : Fin N with c_split i' = j, pX i') * ∑ i : Fin N, pX i +
                ∑ i : Fin N with c_split i = j, pX i * (1 - Real.exp ε) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
          _ = ∑ i' : Fin N with c_split i' = j, pX i' := by
                rw [hpX.isProbDist.sum_eq_one, mul_one, ← Finset.sum_mul]
                ring
      rwa [← outputMarginal_apply] at hsum_eq
    · rw [outputMarginal_apply]
      have hzero : ∀ i : Fin N, P i j = 0 := fun i ↦ by dsimp only [P]; simp [hex]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero]
      symm
      exact Finset.sum_eq_zero fun i hi ↦ False.elim (hex ⟨i, (Finset.mem_filter.mp hi).2⟩)
  have hPu_pos : 0 < outputMarginal pX P u := by
    rw [hP_marg u]
    exact Finset.sum_pos (fun x _ ↦ hpX.pos x)
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [c_split]⟩⟩
  have hPv_pos : 0 < outputMarginal pX P v := by
    rw [hP_marg v]
    exact Finset.sum_pos (fun x _ ↦ hpX.pos x)
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, by simp [c_split, hi₀₁.symm, hci₁]⟩⟩
  have hmerge : compKernel P (mergeColumnsKernel N u v) = Q := by
    ext i j
    rw [compKernel_mergeColumnsKernel_apply P huv i j]
    by_cases hju : j = u
    · rw [hju, hc_entry i u]
      simp only [hu_zero, ↓reduceIte]
    · by_cases hjv : j = v
      · rw [hjv]
        have hex_u : ∃ i' : Fin N, c_split i' = u := ⟨i₀, by simp [c_split]⟩
        have hex_v : ∃ i' : Fin N, c_split i' = v := ⟨i₁, by simp [c_split, hi₀₁.symm, hci₁]⟩
        have hsum_uv :
            (∑ i' : Fin N with c_split i' = u, pX i') +
              (∑ i' : Fin N with c_split i' = v, pX i') =
            outputMarginal pX Q v := by
          rw [hc_marg v]
          have hdisj : Disjoint (Finset.univ.filter fun i' : Fin N ↦ c_split i' = u)
              (Finset.univ.filter fun i' : Fin N ↦ c_split i' = v) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1.symm.trans h2)
          have hunion :
              (Finset.univ.filter fun i' : Fin N ↦ c_split i' = u) ∪
                (Finset.univ.filter fun i' : Fin N ↦ c_split i' = v) =
              Finset.univ.filter fun i' : Fin N ↦ c i' = v := by
            ext i'
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, c_split]
            by_cases hi'0 : i' = i₀
            · subst hi'0; simp [hci₀]
            · simp [hi'0, hno_u i']
          rw [← Finset.sum_union hdisj, hunion]
        simp only [huv.symm, ↓reduceIte]
        rw [hc_entry i v]
        simp only [hv_pos', ↓reduceIte]
        dsimp only [P]
        simp only [hex_u, hex_v, ↓reduceIte]
        by_cases hi0 : i = i₀
        · have hcs_u : c_split i = u := by simp [c_split, hi0]
          have hci_v : c i = v := hi0 ▸ hci₀
          simp only [hcs_u, huv, hci_v, ↓reduceIte]
          linear_combination Real.exp ε * hsum_uv
        · have hcs_eq : c_split i = c i := by simp [c_split, hi0]
          rw [hcs_eq]
          simp only [hno_u i, ↓reduceIte]
          split_ifs with hciv
          · linear_combination Real.exp ε * hsum_uv
          · linear_combination Real.exp ε * hsum_uv
      · have hfib_eq : (Finset.univ.filter fun i' : Fin N ↦ c_split i' = j) =
            (Finset.univ.filter fun i' : Fin N ↦ c i' = j) := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, c_split]
          split_ifs with hi'0
          · subst hi'0; simp only [Ne.symm hju, Ne.symm hjv, hci₀]
          · rfl
        have hex_iff : (∃ i' : Fin N, c_split i' = j) ↔ 0 < outputMarginal pX Q j := by
          rw [hc_supp j]
          refine ⟨fun ⟨i', hi'⟩ ↦ ⟨i', ?_⟩, fun ⟨i', hi'⟩ ↦ ⟨i', ?_⟩⟩
          · dsimp only [c_split] at hi'
            split_ifs at hi' with hi'0
            · exact False.elim (hju hi'.symm)
            · exact hi'
          · dsimp only [c_split]
            split_ifs with hi'0
            · subst hi'0; exact False.elim (hjv (hi'.symm.trans hci₀))
            · exact hi'
        simp only [hju, hjv, ↓reduceIte]
        rw [hc_entry i j]
        dsimp only [P]
        by_cases hjpos : 0 < outputMarginal pX Q j
        · have hex : ∃ i' : Fin N, c_split i' = j := hex_iff.mpr hjpos
          have hcs_iff : c_split i = j ↔ c i = j := by
            dsimp only [c_split]
            split_ifs with hi0
            · subst hi0; simp [Ne.symm hju, Ne.symm hjv, hci₀]
            · rfl
          simp only [hjpos, hex, ↓reduceIte, hfib_eq]
          rw [hc_marg j]
          split_ifs with h1 h2 h3
          · rfl
          · exact False.elim (h2 (hcs_iff.mp h1))
          · exact False.elim (h1 (hcs_iff.mpr h3))
          · rfl
        · have hno : ¬ ∃ i' : Fin N, c_split i' = j := fun h ↦ hjpos (hex_iff.mp h)
          simp only [hjpos, hno, ↓reduceIte]
  have hcard_eq : (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX P j).card =
      PosQ.card + 1 := by
    have hmerge_card :=
      (mergeColumns_mem_extremePoints hN hpX hε_pos hε1 hP_ext huv hPu_pos hPv_pos).2
    rw [hmerge] at hmerge_card
    exact hmerge_card.symm
  exact ⟨P, u, v, hP_ext, huv, hPu_pos, hPv_pos, hcard_eq, hmerge⟩

/-- **Lemma 7 (`lem:nooptimalzerocolumns`)**: every extreme point `Q` of
$\mathcal{M}_N(\varepsilon)$ ($0 < \varepsilon < \varepsilon_1(P_X)$) is dominated in any sub-convex
utility by an extreme point `P` having full output support ($\forall j, P_Y(y_j) > 0$). -/
theorem exists_fullSupport_extremePoint_ge {N : ℕ} (hN : 1 < N) {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε_pos : 0 < ε)
    (hε1 : ε < privacyThreshold pX 1) {Q : Fin N → Fin N → ℝ}
    (hQ : Q ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε))
    (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    ∃ P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε),
      (∀ j : Fin N, 0 < outputMarginal pX P j) ∧
      subconvexUtility μ Q ≤ subconvexUtility μ P := by
  let defect (R : Fin N → Fin N → ℝ) : ℕ :=
    N - (Finset.univ.filter fun j : Fin N ↦ 0 < outputMarginal pX R j).card
  suffices h : ∀ d : ℕ, ∀ R ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε),
      defect R = d →
      ∃ P ∈ Set.extremePoints ℝ (feasibleMechanismsN N pX ε),
        (∀ j : Fin N, 0 < outputMarginal pX P j) ∧
        subconvexUtility μ R ≤ subconvexUtility μ P by
    exact h (defect Q) Q hQ rfl
  intro d
  induction d with
  | zero =>
    intro R hR hd0
    refine ⟨R, hR, fun j ↦ ?_, le_rfl⟩
    have hle : (Finset.univ.filter fun j' : Fin N ↦ 0 < outputMarginal pX R j').card ≤ N := by
      simpa using (Finset.univ.filter fun j' : Fin N ↦ 0 < outputMarginal pX R j').card_le_univ
    have hge : N ≤ (Finset.univ.filter fun j' : Fin N ↦ 0 < outputMarginal pX R j').card := by
      dsimp only [defect] at hd0; omega
    have huniv : (Finset.univ.filter fun j' : Fin N ↦ 0 < outputMarginal pX R j') = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    have hmem : j ∈ Finset.univ.filter fun j' : Fin N ↦ 0 < outputMarginal pX R j' := by
      rw [huniv]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hmem).2
  | succ d ih =>
    intro R hR hdd
    have hle : (Finset.univ.filter fun j' : Fin N ↦ 0 < outputMarginal pX R j').card ≤ N := by
      simpa using (Finset.univ.filter fun j' : Fin N ↦ 0 < outputMarginal pX R j').card_le_univ
    have hlt : (Finset.univ.filter fun j' : Fin N ↦ 0 < outputMarginal pX R j').card < N := by
      dsimp only [defect] at hdd; omega
    obtain ⟨P₁, u, v, hP₁, huv, _, _, hcard_eq, hmerge⟩ :=
      exists_extremePoint_merge_eq hN hpX hε_pos hε1 hR hlt
    have hd₁ : defect P₁ = d := by
      dsimp only [defect] at hdd ⊢; omega
    obtain ⟨P, hP, hfull, hle_P⟩ := ih P₁ hP₁ hd₁
    have hdpi : subconvexUtility μ R ≤ subconvexUtility μ P₁ := by
      rw [← hmerge]
      have hP₁_nn := (mem_feasibleMechanismsN_iff.mp (extremePoints_subset hP₁)).1.nonneg
      exact hμ.subconvexUtility_compKernel_le hP₁_nn
        (mergeColumnsKernel_isDiscreteMarkovKernel N u v)
    exact ⟨P, hP, hfull, hdpi.trans hle_P⟩

/-- **Theorem 3 (`thrm:highprivacymechanism`, square $N \times N$ formulation)**: for any
full-support ordered prior `pX`, privacy level $\varepsilon \in [0, \varepsilon_1(P_X))$, sub-linear
column functional `μ`, and feasible mechanism $Q \in \mathcal{M}_N(\varepsilon)$,
`highPrivacyOptimalMechanism pX ε` achieves at least as much sub-convex utility as $Q$. -/
theorem highPrivacyOptimalMechanism_optimal {N : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < privacyThreshold pX 1) {Q : Fin N → Fin N → ℝ}
    (hQ : Q ∈ feasibleMechanismsN N pX ε) (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    subconvexUtility μ Q ≤ subconvexUtility μ (highPrivacyOptimalMechanism pX ε) := by
  have hN_pos : 0 < N := hpX.card_pos
  have hN : 1 < N := by
    by_contra hle
    have hN1 : N = 1 := by omega
    subst hN1
    simp [privacyThreshold_apply] at hε1
    linarith
  by_cases hε_zero : ε = 0
  · subst hε_zero
    obtain ⟨hQK, hQPML⟩ := mem_feasibleMechanismsN_iff.mp hQ
    have hlin := (isEpsPML_iff_linear hpX.isProbDist.nonneg hQK.nonneg le_rfl).mp hQPML
    have hQ_const (i j : Fin N) : Q i j = outputMarginal pX Q j := by
      have hle : Q i j ≤ outputMarginal pX Q j := by
        simpa using hlin i (hpX.pos i) j
      by_contra hne
      have hlt : Q i j < outputMarginal pX Q j := lt_of_le_of_ne hle hne
      have hsum_lt : outputMarginal pX Q j < outputMarginal pX Q j := by
        rw [outputMarginal_apply]
        calc
          ∑ x : Fin N, pX x * Q x j < ∑ x : Fin N, pX x * outputMarginal pX Q j := by
            refine Finset.sum_lt_sum (fun x _ ↦ mul_le_mul_of_nonneg_left
              (by simpa using hlin x (hpX.pos x) j) (hpX.pos x).le)
              ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hpX.pos i)⟩
          _ = outputMarginal pX Q j := by
            rw [← Finset.sum_mul, hpX.isProbDist.sum_eq_one, one_mul]
      exact lt_irrefl _ hsum_lt
    have hU_Q : subconvexUtility μ Q = μ (fun _ : Fin N ↦ (1 : ℝ)) := by
      simp only [subconvexUtility_apply]
      have hterm (j : Fin N) : μ (fun x : Fin N ↦ Q x j) =
          outputMarginal pX Q j * μ (fun _ : Fin N ↦ (1 : ℝ)) := by
        have hvec : (fun x : Fin N ↦ Q x j) = outputMarginal pX Q j • fun _ : Fin N ↦ (1 : ℝ) := by
          ext x; simp [hQ_const x j]
        rw [hvec, hμ.smul (outputMarginal_nonneg hpX.isProbDist.nonneg hQK.nonneg j)
          (fun _ ↦ zero_le_one)]
      simp_rw [hterm, ← Finset.sum_mul, (isProbDist_outputMarginal hpX.isProbDist hQK).sum_eq_one,
        one_mul]
    have hU_star : subconvexUtility μ (highPrivacyOptimalMechanism pX 0) =
        μ (fun _ : Fin N ↦ (1 : ℝ)) := by
      simp only [subconvexUtility_apply]
      have hterm (j : Fin N) : μ (fun x : Fin N ↦ highPrivacyOptimalMechanism pX 0 x j) =
          pX j * μ (fun _ : Fin N ↦ (1 : ℝ)) := by
        have hvec : (fun x : Fin N ↦ highPrivacyOptimalMechanism pX 0 x j) =
            pX j • fun _ : Fin N ↦ (1 : ℝ) := by
          ext x
          rw [highPrivacyOptimalMechanism_apply]
          simp only [Real.exp_zero, one_mul, Pi.smul_apply, smul_eq_mul, mul_one]
          split_ifs with hxj
          · subst hxj; ring
          · rfl
        rw [hvec, hμ.smul (hpX.pos j).le (fun _ ↦ zero_le_one)]
      simp_rw [hterm, ← Finset.sum_mul, hpX.isProbDist.sum_eq_one, one_mul]
    linarith
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    obtain ⟨E, hE, hle_E⟩ := exists_mem_extremePoints_feasibleMechanismsN_ge hpX hε0 hQ μ hμ
    obtain ⟨P, hP, hfull, hle_P⟩ :=
      exists_fullSupport_extremePoint_ge hN hpX hε_pos hε1 hE μ hμ
    obtain ⟨_, _, _, hequiv⟩ := extremePoint_fullSupport_structure hN hpX hε_pos hε1 hP hfull
    have heq := subconvexUtility_eq_of_areColumnEquiv μ hequiv
    linarith

/-- **Theorem 3 (`thrm:highprivacymechanism`, general $N \times M$ output alphabet)**: for any
full-support ordered prior `pX`, $\varepsilon \in [0, \varepsilon_1(P_X))$, sub-linear `μ`, and
arbitrary finite output alphabet mechanism $Q \in \mathcal{M}_{N,M}(\varepsilon)$,
`highPrivacyOptimalMechanism pX ε` achieves at least as much sub-convex utility as $Q$. -/
theorem highPrivacyOptimalMechanism_optimal_general {N M : ℕ} {pX : Fin N → ℝ}
    (hpX : IsFullSupportOrderedPrior pX) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < privacyThreshold pX 1) {Q : Fin N → Fin M → ℝ}
    (hQ : Q ∈ feasibleMechanismsNM N M pX ε) (μ : (Fin N → ℝ) → ℝ) (hμ : IsSublinear μ) :
    subconvexUtility μ Q ≤ subconvexUtility μ (highPrivacyOptimalMechanism pX ε) := by
  obtain ⟨Q', hQ', hle⟩ := exists_mem_feasibleMechanismsN_ge hpX.isProbDist hε0 hQ μ hμ
  exact hle.trans (highPrivacyOptimalMechanism_optimal hpX hε0 hε1 hQ' μ hμ)

end HighPrivacyOptimalityProof

end Papers.arxiv_2310_07381

end
