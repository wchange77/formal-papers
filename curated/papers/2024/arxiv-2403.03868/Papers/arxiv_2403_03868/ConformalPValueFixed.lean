module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Zhimei Ren, "Confidence on the
   Focal: Conformal Prediction with Selection-Conditional Coverage", arXiv:2403.03868 (v3),
   https://arxiv.org/abs/2403.03868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03868.ReferenceSet

/-!
# JOMI for Conformal P-Values with a Fixed Threshold

Formalization of the fixed-threshold conformal p-value selection rule (`implementation.tex:221`),
Appendix E.3 **Lemma 3** (`\label{lem:fixed_pval}`, `appendix.tex:2583-2608`), and the
specialized two-regime reference-set and prediction-set reductions instantiated from Section 4.2
Proposition 4 / Algorithm 2 (`implementation.tex:264-336`) in Jin and Ren, *Confidence on the
Focal: Conformal Prediction with Selection-Conditional Coverage* (`arXiv:2403.03868v3`), under
standard Lean axioms:

1. **Shared conformal p-value score pool `\mathcal{T}`**:
   - Selection score evaluation `pvalScore` (`\widehat{S}_k = S(X_k, c_k)`) and joint finite score
     pool `pvalScorePool` (`\mathcal{T}`), together with calibration/test membership,
     calibration-permutation invariance `pvalScorePool_comp_perm`, and outcome-independent swap
     invariance `pvalScorePool_swap`.
2. **Fixed-threshold conformal p-value selection and stopping-time representation**:
   - Fixed-threshold selection rule `fixedPValSelection`
     (`\widehat{\mathcal{S}}_{\mathrm{fixed}} = \{j \in [m] : p_j \le q\}`) and its
     calibration-permutation invariance `isCalibPermInvariant_fixedPValSelection`.
   - Stopping time `fixedPValStopTime` (`T`) and **Lemma 3** (`\label{lem:fixed_pval}`,
     `fixedPValSelection_eq_tilde`, `appendix.tex:2583-2608`), paired with a counterexample
     `exists_fixedPValSelection_ne_ge_threshold` to the reversed inequality printed in
     `appendix.tex:2588`.
   - Swapped stopping time `fixedSwapStopTime` (`T^{\mathrm{swap}(i,j)}(y)`) and swapped selection
     characterization `swapSelection_fixedPValSelection_eq`.
3. **Two-regime reference-set reduction and tractable prediction set** (fixed-threshold
   specialization of Section 4.2 Proposition 4 and Algorithm 2):
   - Candidate thresholds `fixedPValThreshold` (`T_j^{\mathrm{fixed}}(k, \ell)`) and closed-form
     reference sets `fixedPValRefSet` (`\widehat{\mathcal{R}}_{n+j}^{\mathrm{fixed}, k}`).
   - Stopping-time coincidence identities for `y \le c_{n+j}` and `c_{n+j} < y`.
   - Exact reference-set reduction `refSet_fixedPValSelection_eq` and exact agreement
     `jomiPredictionSet_fixedPValSelection_eq` between `fixedPValPredictionSet` and
     `jomiPredictionSet`.

## Main declarations

- `Papers.arxiv_2403_03868.pvalScore`
- `Papers.arxiv_2403_03868.pvalScorePool`
- `Papers.arxiv_2403_03868.pvalScorePool_swap`
- `Papers.arxiv_2403_03868.fixedPValSelection`
- `Papers.arxiv_2403_03868.isCalibPermInvariant_fixedPValSelection`
- `Papers.arxiv_2403_03868.fixedPValStopTime`
- `Papers.arxiv_2403_03868.fixedPValSelection_eq_tilde`
- `Papers.arxiv_2403_03868.exists_fixedPValSelection_ne_ge_threshold`
- `Papers.arxiv_2403_03868.fixedSwapStopTime`
- `Papers.arxiv_2403_03868.fixedPValThreshold`
- `Papers.arxiv_2403_03868.fixedPValRefSet`
- `Papers.arxiv_2403_03868.refSet_fixedPValSelection_eq`
- `Papers.arxiv_2403_03868.fixedPValPredictionSet`
- `Papers.arxiv_2403_03868.jomiPredictionSet_fixedPValSelection_eq`

## Source correspondence

- `implementation.tex:189, 200-224`: `pvalScore`, `pvalScorePool`, `fixedPValSelection`,
  `isCalibPermInvariant_fixedPValSelection`.
- **Lemma 3** (`\label{lem:fixed_pval}`, `appendix.tex:2583-2608`): `fixedPValStopTime`,
  `fixedPValSelection_eq_tilde`, `exists_fixedPValSelection_ne_ge_threshold`.
- Fixed-threshold specialization of Section 4.2 Proposition 4 and Algorithm 2
  (`implementation.tex:264-336`): `fixedSwapStopTime`, `fixedPValThreshold`, `fixedPValRefSet`,
  `refSet_fixedPValSelection_eq`, `fixedPValPredictionSet`,
  `jomiPredictionSet_fixedPValSelection_eq`.

## Formalization note

In **Lemma 3** (`\label{lem:fixed_pval}`, `appendix.tex:2587-2588`), the display defining the
stopping time `T` prints `\ge q(n+1)` instead of `\le q(n+1)`, whereas the proof at
`appendix.tex:2597, 2604` uses `\le q(n+1)`. We formalize `T` with `\le q(n+1)` in
`fixedPValStopTime`, prove `fixedPValSelection_eq_tilde`, and provide
`exists_fixedPValSelection_ne_ge_threshold`; see `Papers/arxiv_2403_03868/README.md`.
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2403_03868

/-! ### Shared conformal p-value score pool `\mathcal{T}` -/

section ScorePool

variable {𝒳 : Type*} {n m : ℕ}

/-- Selection score `\widehat{S}_k = S(X_k, c_k)` evaluated on a covariate-threshold pair
`xc = (X_k, c_k)` (`implementation.tex:189`). -/
def pvalScore (S : 𝒳 → ℝ → ℝ) (xc : 𝒳 × ℝ) : ℝ :=
  S xc.1 xc.2

theorem pvalScore_def (S : 𝒳 → ℝ → ℝ) :
    pvalScore S = fun xc : 𝒳 × ℝ ↦ S xc.1 xc.2 := by rfl

@[simp, grind =]
theorem pvalScore_apply (S : 𝒳 → ℝ → ℝ) (xc : 𝒳 × ℝ) :
    pvalScore S xc = S xc.1 xc.2 := by rfl

/-- Finite candidate score pool `\mathcal{T} = \{\widehat{S}_k : k \in [n + m]\}` collecting all
calibration and test selection scores (`implementation.tex:189, 239-243`). -/
noncomputable def pvalScorePool (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) : Finset ℝ :=
  @Finset.image (Fin n ⊕ Fin m) ℝ (Classical.decEq ℝ)
    (Sum.elim (fun i : Fin n ↦ S (dc i).1.1 (dc i).1.2)
      (fun ℓ : Fin m ↦ S (dt ℓ).1 (dt ℓ).2))
    Finset.univ

theorem pvalScorePool_def (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) :
    pvalScorePool S dc dt =
      @Finset.image (Fin n ⊕ Fin m) ℝ (Classical.decEq ℝ)
        (Sum.elim (fun i : Fin n ↦ S (dc i).1.1 (dc i).1.2)
          (fun ℓ : Fin m ↦ S (dt ℓ).1 (dt ℓ).2))
        Finset.univ := by rfl

@[simp, grind =]
theorem mem_pvalScorePool_iff (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (t : ℝ) :
    t ∈ pvalScorePool S dc dt ↔
      (∃ i : Fin n, S (dc i).1.1 (dc i).1.2 = t) ∨
        (∃ ℓ : Fin m, S (dt ℓ).1 (dt ℓ).2 = t) := by
  rw [pvalScorePool_def, @Finset.mem_image]
  constructor
  · rintro ⟨i | ℓ, _, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨ℓ, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨ℓ, rfl⟩)
    · exact ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
    · exact ⟨Sum.inr ℓ, Finset.mem_univ _, rfl⟩

/-- Every calibration selection score `\widehat{S}_i = S(X_i, c_i)` belongs to `pvalScorePool`. -/
theorem calib_mem_pvalScorePool (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (i : Fin n) :
    S (dc i).1.1 (dc i).1.2 ∈ pvalScorePool S dc dt :=
  (mem_pvalScorePool_iff S dc dt _).mpr (Or.inl ⟨i, rfl⟩)

/-- Every test selection score `\widehat{S}_{n+\ell} = S(X_{n+\ell}, c_{n+\ell})` belongs to
`pvalScorePool`. -/
theorem test_mem_pvalScorePool (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (ℓ : Fin m) :
    S (dt ℓ).1 (dt ℓ).2 ∈ pvalScorePool S dc dt :=
  (mem_pvalScorePool_iff S dc dt _).mpr (Or.inr ⟨ℓ, rfl⟩)

/-- Permuting the calibration dataset `dc` preserves `pvalScorePool`. -/
theorem pvalScorePool_comp_perm (S : 𝒳 → ℝ → ℝ) (σ : Equiv.Perm (Fin n))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) :
    pvalScorePool S (dc ∘ σ) dt = pvalScorePool S dc dt := by
  ext t
  simp only [mem_pvalScorePool_iff, Function.comp_apply]
  exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨σ i, hi⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨σ.symm i, by simp [hi]⟩) Or.inr⟩

/-- Swapping calibration unit `i` with test unit `j` at any hypothesized outcome `y` leaves
`pvalScorePool` invariant (`implementation.tex:239-243`). -/
@[simp]
theorem pvalScorePool_swap (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (i : Fin n) (j : Fin m) (y : ℝ) :
    pvalScorePool S (swapCalib dc dt i j y) (swapTest dc dt i j) = pvalScorePool S dc dt := by
  ext t
  simp only [mem_pvalScorePool_iff]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨ℓ, rfl⟩)
    · by_cases hki : k = i
      · subst hki; rw [swapCalib_self]; exact Or.inr ⟨j, rfl⟩
      · exact Or.inl ⟨k, by rw [← swapCalib_of_ne dc dt j y hki]⟩
    · by_cases hℓj : ℓ = j
      · subst hℓj; rw [swapTest_self]; exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨ℓ, by rw [← swapTest_of_ne dc dt i hℓj]⟩
  · rintro (⟨k, rfl⟩ | ⟨ℓ, rfl⟩)
    · by_cases hki : k = i
      · subst hki; exact Or.inr ⟨j, by rw [swapTest_self]⟩
      · exact Or.inl ⟨k, by rw [swapCalib_of_ne dc dt j y hki]⟩
    · by_cases hℓj : ℓ = j
      · subst hℓj; exact Or.inl ⟨i, by rw [swapCalib_self]⟩
      · exact Or.inr ⟨ℓ, by rw [swapTest_of_ne dc dt i hℓj]⟩

end ScorePool

/-! ### Fixed-threshold p-value selection and stopping-time equivalence -/

section FixedThresholdSelection

variable {𝒳 : Type*} {n m : ℕ}

/-- Fixed-threshold conformal p-value selection rule
`\widehat{\mathcal{S}}_{\mathrm{fixed}} = \{j \in [m] : p_j \le q\}`
(`implementation.tex:215-221`). -/
noncomputable def fixedPValSelection (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ conformalPValue S dc dt j ≤ q)
    (Classical.decPred _) Finset.univ

theorem fixedPValSelection_def (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) :
    fixedPValSelection S q dc dt =
      @Finset.filter (Fin m) (fun j ↦ conformalPValue S dc dt j ≤ q)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_fixedPValSelection_iff (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    j ∈ fixedPValSelection S q dc dt ↔ conformalPValue S dc dt j ≤ q := by
  simp [fixedPValSelection_def]

/-- `fixedPValSelection` is invariant under permutations of the calibration dataset. -/
theorem isCalibPermInvariant_fixedPValSelection (S : 𝒳 → ℝ → ℝ) (q : ℝ) :
    IsCalibPermInvariant (fixedPValSelection (𝒳 := 𝒳) (n := n) (m := m) S q) := by
  intro σ dc dt
  ext j
  simp [conformalPValue_comp_perm]

/-- Extended-real stopping time `T = \inf \{t \in \mathcal{T} :
1 + \sum_{i \in [n]} \mathbf{1}\{\widehat{S}_i \ge t, Y_i \le c_i\} \le q(n + 1)\}`
associated with fixed-threshold p-value selection (`\label{lem:fixed_pval}`,
`appendix.tex:2587-2588, 2597, 2604`). -/
noncomputable def fixedPValStopTime (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) : WithTop ℝ :=
  finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
    1 + (#(@Finset.filter (Fin n)
      (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) : ℝ) ≤ q * ((n : ℝ) + 1))

theorem fixedPValStopTime_def (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) :
    fixedPValStopTime S q dc dt =
      finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
        1 + (#(@Finset.filter (Fin n)
          (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ) ≤ q * ((n : ℝ) + 1)) := by rfl

private lemma card_calibNull_le_of_le (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (#(@Finset.filter (Fin n)
        (fun i ↦ t₂ ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) : ℝ) ≤
      (#(@Finset.filter (Fin n)
        (fun i ↦ t₁ ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) : ℝ) := by
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨ht.trans hi.1, hi.2⟩

/-- Stopping-time reformulation of fixed-threshold p-value selection (`\label{lem:fixed_pval}`,
`appendix.tex:2583-2608`): `\widehat{\mathcal{S}}_{\mathrm{fixed}}` coincides with
`\{j \in [m] : \widehat{S}_{n+j} \ge T\}`. -/
theorem fixedPValSelection_eq_tilde (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) :
    fixedPValSelection S q dc dt =
      @Finset.filter (Fin m)
        (fun j ↦ fixedPValStopTime S q dc dt ≤ (S (dt j).1 (dt j).2 : WithTop ℝ))
        (Classical.decPred _) Finset.univ := by
  ext j
  simp only [mem_fixedPValSelection_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    fixedPValStopTime_def, conformalPValue_def]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos,
    finiteThresholdInf_le_coe_iff_of_upward _ (test_mem_pvalScorePool S dc dt j)]
  intro t₁ t₂ ht hP
  have hcard := card_calibNull_le_of_le S dc ht
  linarith

/-- Elementwise form of `fixedPValSelection_eq_tilde`: test unit `j` is selected if and only if
its selection score lies at or above `fixedPValStopTime S q dc dt`. -/
theorem mem_fixedPValSelection_iff_stopTime_le (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    j ∈ fixedPValSelection S q dc dt ↔
      fixedPValStopTime S q dc dt ≤ (S (dt j).1 (dt j).2 : WithTop ℝ) := by
  rw [fixedPValSelection_eq_tilde]
  simp

/-- Counterexample to the literal `\ge q(n + 1)` inequality printed in `appendix.tex:2588` of
`\label{lem:fixed_pval}`: for `n = 1`, `m = 1`, `q = 1 / 4 \in (0, 1)`, and an antitone score
function `S`, `fixedPValSelection S q dc dt = ∅` (since `p_0 = 1 > 1 / 4`), whereas replacing
`\le q(n + 1)` by `\ge q(n + 1)` in the stopping time yields `{0} ≠ ∅`. -/
theorem exists_fixedPValSelection_ne_ge_threshold :
    ∃ (S : Unit → ℝ → ℝ) (q : ℝ) (dc : Fin 1 → (Unit × ℝ) × ℝ) (dt : Fin 1 → Unit × ℝ),
      0 < q ∧ q < 1 ∧ (∀ x : Unit, Antitone (S x)) ∧
      fixedPValSelection S q dc dt = ∅ ∧
      fixedPValSelection S q dc dt ≠
        @Finset.filter (Fin 1)
          (fun j ↦
            finiteThresholdInf (pvalScorePool S dc dt)
              (fun t ↦ q * ((1 : ℝ) + 1) ≤
                1 + (#(@Finset.filter (Fin 1)
                  (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
                  (Classical.decPred _) Finset.univ) : ℝ)) ≤
              (S (dt j).1 (dt j).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ := by
  let S : Unit → ℝ → ℝ := fun _ _ ↦ 0
  let dc : Fin 1 → (Unit × ℝ) × ℝ := fun _ ↦ (((), 0), 0)
  let dt : Fin 1 → Unit × ℝ := fun _ ↦ ((), 0)
  have huniv :
      @Finset.filter (Fin 1)
        (fun i : Fin 1 ↦ S (dt 0).1 (dt 0).2 ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ = Finset.univ := by
    ext i
    simp [S, dc, dt]
  have hempty : fixedPValSelection S (1 / 4) dc dt = ∅ := by
    ext j
    rw [Subsingleton.elim j 0]
    simp only [mem_fixedPValSelection_iff, Finset.notMem_empty, iff_false, conformalPValue_def,
      huniv]
    norm_num
  refine ⟨S, 1 / 4, dc, dt, by norm_num, by norm_num, fun _ _ _ _ ↦ le_rfl, hempty, ?_⟩
  rw [hempty]
  intro hEq
  have hmem : (0 : Fin 1) ∈ (∅ : Finset (Fin 1)) := by
    rw [hEq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine finiteThresholdInf_le_coe_of_mem (test_mem_pvalScorePool S dc dt 0) ?_
    rw [huniv]
    norm_num
  exact Finset.notMem_empty 0 hmem

private lemma card_filter_univ_eq_erase_add_ite (p : Fin n → Prop) (i : Fin n) :
    (#(@Finset.filter (Fin n) p (Classical.decPred _) Finset.univ) : ℝ) =
      (#(@Finset.filter (Fin n) p (Classical.decPred _) (Finset.univ.erase i)) : ℝ) +
        @ite ℝ (p i) (Classical.propDecidable _) 1 0 := by
  classical
  have hconv₁ :
      @Finset.filter (Fin n) p (Classical.decPred _) Finset.univ = Finset.univ.filter p := by
    congr!
  have hconv₂ :
      @Finset.filter (Fin n) p (Classical.decPred _) (Finset.univ.erase i) =
        (Finset.univ.erase i).filter p := by congr!
  have hite : @ite ℝ (p i) (Classical.propDecidable _) 1 0 = if p i then 1 else 0 := by congr!
  rw [hconv₁, hconv₂, hite]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i), Finset.filter_insert]
  split_ifs with hp
  · have hni : i ∉ (Finset.univ.erase i).filter p := by simp
    rw [Finset.card_insert_of_notMem hni]
    push_cast
    ring
  · ring

/-- Swapped stopping time `T^{\mathrm{swap}(i,j)}(y)` (`appendix.tex:1022-1025`) obtained after
swapping calibration unit `i` with test unit `j` at hypothesized outcome `y`. -/
noncomputable def fixedSwapStopTime (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) : WithTop ℝ :=
  finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
    1 + (#(@Finset.filter (Fin n)
      (fun ℓ ↦ t ≤ S (dc ℓ).1.1 (dc ℓ).1.2 ∧ (dc ℓ).2 ≤ (dc ℓ).1.2)
      (Classical.decPred _) (Finset.univ.erase i)) : ℝ) +
      @ite ℝ (t ≤ S (dt j).1 (dt j).2 ∧ y ≤ (dt j).2) (Classical.propDecidable _) 1 0 ≤
      q * ((n : ℝ) + 1))

theorem fixedSwapStopTime_def (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) :
    fixedSwapStopTime S q dc dt i j y =
      finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
        1 + (#(@Finset.filter (Fin n)
          (fun ℓ ↦ t ≤ S (dc ℓ).1.1 (dc ℓ).1.2 ∧ (dc ℓ).2 ≤ (dc ℓ).1.2)
          (Classical.decPred _) (Finset.univ.erase i)) : ℝ) +
          @ite ℝ (t ≤ S (dt j).1 (dt j).2 ∧ y ≤ (dt j).2) (Classical.propDecidable _) 1 0 ≤
          q * ((n : ℝ) + 1)) := by rfl

/-- Evaluating `fixedPValStopTime` on the swapped datasets yields `fixedSwapStopTime`
(`appendix.tex:1022-1025`). -/
theorem fixedSwapStopTime_eq (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) :
    fixedPValStopTime S q (swapCalib dc dt i j y) (swapTest dc dt i j) =
      fixedSwapStopTime S q dc dt i j y := by
  rw [fixedPValStopTime_def, fixedSwapStopTime_def, pvalScorePool_swap]
  congr 1
  ext t
  rw [card_filter_univ_eq_erase_add_ite _ i, ← add_assoc]
  have herase :
      @Finset.filter (Fin n)
        (fun ℓ ↦ t ≤ S (swapCalib dc dt i j y ℓ).1.1 (swapCalib dc dt i j y ℓ).1.2 ∧
          (swapCalib dc dt i j y ℓ).2 ≤ (swapCalib dc dt i j y ℓ).1.2)
        (Classical.decPred _) (Finset.univ.erase i) =
      @Finset.filter (Fin n)
        (fun ℓ ↦ t ≤ S (dc ℓ).1.1 (dc ℓ).1.2 ∧ (dc ℓ).2 ≤ (dc ℓ).1.2)
        (Classical.decPred _) (Finset.univ.erase i) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_congr_right fun hℓi ↦ by rw [swapCalib_of_ne dc dt j y hℓi]
  rw [herase, swapCalib_self]

/-- Stopping-time characterization of the swapped fixed-threshold selection set
`\widehat{\mathcal{S}}^{\mathrm{swap}(i,j)}(y)` (`appendix.tex:1020-1025`). -/
theorem swapSelection_fixedPValSelection_eq (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) :
    swapSelection (fixedPValSelection S q) dc dt i j y =
      @Finset.filter (Fin m)
        (fun ℓ ↦ fixedSwapStopTime S q dc dt i j y ≤
          (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
        (Classical.decPred _) Finset.univ := by
  rw [swapSelection_def, fixedPValSelection_eq_tilde, fixedSwapStopTime_eq]

end FixedThresholdSelection

/-! ### Two-regime reference sets and tractable JOMI prediction sets -/

section ReferenceSetReduction

variable {𝒳 : Type*} {n m : ℕ}

/-- Candidate stopping-time threshold `T_j^{\mathrm{fixed}}(k, \ell)` (`\label{eq:fixed_pval_T}`,
`implementation.tex:281-288`). -/
noncomputable def fixedPValThreshold (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (k ℓ : ℕ) : WithTop ℝ :=
  finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
    (ℓ : ℝ) + (#(@Finset.filter (Fin n)
      (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) : ℝ) +
      (k : ℝ) * @ite ℝ (t ≤ S (dt j).1 (dt j).2) (Classical.propDecidable _) 1 0 ≤
      q * ((n : ℝ) + 1))

theorem fixedPValThreshold_def (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (k ℓ : ℕ) :
    fixedPValThreshold S q dc dt j k ℓ =
      finiteThresholdInf (pvalScorePool S dc dt) (fun t ↦
        (ℓ : ℝ) + (#(@Finset.filter (Fin n)
          (fun i ↦ t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ) +
          (k : ℝ) * @ite ℝ (t ≤ S (dt j).1 (dt j).2) (Classical.propDecidable _) 1 0 ≤
          q * ((n : ℝ) + 1)) := by rfl

/-- Closed-form two-regime reference set `\widehat{\mathcal{R}}_{n+j}^{\mathrm{fixed}, k}`
(`\label{eq:fixed_pval_ref}`, `implementation.tex:274-279`). -/
noncomputable def fixedPValRefSet (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k : ℕ) :
    Finset (Fin n) :=
  @Finset.filter (Fin n)
      (fun i ↦ (dc i).2 ≤ (dc i).1.2 ∧
        fixedPValThreshold S q dc dt j k 0 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ fixedPValThreshold S q dc dt j k 0 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ ∪
    @Finset.filter (Fin n)
      (fun i ↦ (dc i).1.2 < (dc i).2 ∧
        fixedPValThreshold S q dc dt j k 1 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ fixedPValThreshold S q dc dt j k 1 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ

theorem fixedPValRefSet_def (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k : ℕ) :
    fixedPValRefSet S q 𝔖 dc dt j k =
      @Finset.filter (Fin n)
          (fun i ↦ (dc i).2 ≤ (dc i).1.2 ∧
            fixedPValThreshold S q dc dt j k 0 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
            (@Finset.filter (Fin m)
              (fun ℓ ↦ fixedPValThreshold S q dc dt j k 0 ≤
                (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
              (Classical.decPred _) Finset.univ) ∈ 𝔖)
          (Classical.decPred _) Finset.univ ∪
        @Finset.filter (Fin n)
          (fun i ↦ (dc i).1.2 < (dc i).2 ∧
            fixedPValThreshold S q dc dt j k 1 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
            (@Finset.filter (Fin m)
              (fun ℓ ↦ fixedPValThreshold S q dc dt j k 1 ≤
                (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
              (Classical.decPred _) Finset.univ) ∈ 𝔖)
          (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_fixedPValRefSet_iff (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k : ℕ) (i : Fin n) :
    i ∈ fixedPValRefSet S q 𝔖 dc dt j k ↔
      ((dc i).2 ≤ (dc i).1.2 ∧
        fixedPValThreshold S q dc dt j k 0 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ fixedPValThreshold S q dc dt j k 0 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖) ∨
      ((dc i).1.2 < (dc i).2 ∧
        fixedPValThreshold S q dc dt j k 1 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ fixedPValThreshold S q dc dt j k 1 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖) := by
  simp [fixedPValRefSet_def]

private lemma finiteThresholdInf_eq_of_min_le_coe {calT : Finset ℝ} {P Q : ℝ → Prop} {x : ℝ}
    (hPQ : ∀ t ≤ x, P t ↔ Q t)
    (hmin : min (finiteThresholdInf calT P) (finiteThresholdInf calT Q) ≤ (x : WithTop ℝ)) :
    finiteThresholdInf calT P = finiteThresholdInf calT Q := by
  rcases le_total (finiteThresholdInf calT P) (finiteThresholdInf calT Q) with hle | hle
  · obtain ⟨t₀, ht₀, hPt₀, ht₀x, heq⟩ :=
      exists_mem_le_of_finiteThresholdInf_le_coe (min_eq_left hle ▸ hmin)
    exact le_antisymm hle
      ((finiteThresholdInf_le_coe_of_mem ht₀ ((hPQ t₀ ht₀x).mp hPt₀)).trans_eq heq)
  · obtain ⟨t₀, ht₀, hQt₀, ht₀x, heq⟩ :=
      exists_mem_le_of_finiteThresholdInf_le_coe (min_eq_right hle ▸ hmin)
    exact le_antisymm
      ((finiteThresholdInf_le_coe_of_mem ht₀ ((hPQ t₀ ht₀x).mpr hQt₀)).trans_eq heq) hle

/-- First stopping-time identity for `y \le c_{n+j}` (`\label{lemma:fixed_smally}`,
`appendix.tex:1039-1076`): when `Y_i \le c_i` and
`\min(T_j^{\mathrm{fixed}}(1, 0), T^{\mathrm{swap}(i,j)}(y)) \le \widehat{S}_i`, the swapped
stopping time equals `T_j^{\mathrm{fixed}}(1, 0)`. -/
theorem fixedSwapStopTime_eq_one_zero_of_le (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : y ≤ (dt j).2)
    (hi : (dc i).2 ≤ (dc i).1.2)
    (hmin : min (fixedPValThreshold S q dc dt j 1 0) (fixedSwapStopTime S q dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    fixedSwapStopTime S q dc dt i j y = fixedPValThreshold S q dc dt j 1 0 := by
  rw [fixedSwapStopTime_def, fixedPValThreshold_def] at hmin ⊢
  refine (finiteThresholdInf_eq_of_min_le_coe (fun t ht ↦ ?_) hmin).symm
  rw [card_filter_univ_eq_erase_add_ite _ i]
  simp only [ht, hi, and_self, ↓reduceIte, hy, and_true, Nat.cast_zero, Nat.cast_one,
    zero_add, one_mul]
  constructor <;> intro h <;> linarith

/-- Second stopping-time identity for `y \le c_{n+j}` (`\label{lemma:fixed_smally}`,
`appendix.tex:1080-1120`): when `c_i < Y_i`, the swapped stopping time equals
`T_j^{\mathrm{fixed}}(1, 1)`. -/
theorem fixedSwapStopTime_eq_one_one_of_gt (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : y ≤ (dt j).2)
    (hi : (dc i).1.2 < (dc i).2) :
    fixedSwapStopTime S q dc dt i j y = fixedPValThreshold S q dc dt j 1 1 := by
  rw [fixedSwapStopTime_def, fixedPValThreshold_def]
  congr 1
  ext t
  rw [card_filter_univ_eq_erase_add_ite _ i]
  have hnpi : ¬(t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2) :=
    fun h ↦ not_le_of_gt hi h.2
  simp [hnpi, hy]

/-- First stopping-time identity for `c_{n+j} < y` (`\label{lemma:fixed_bigy}`,
`appendix.tex:1170-1240`): when `Y_i \le c_i` and
`\min(T_j^{\mathrm{fixed}}(0, 0), T^{\mathrm{swap}(i,j)}(y)) \le \widehat{S}_i`, the swapped
stopping time equals `T_j^{\mathrm{fixed}}(0, 0)`. -/
theorem fixedSwapStopTime_eq_zero_zero_of_le (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : (dt j).2 < y)
    (hi : (dc i).2 ≤ (dc i).1.2)
    (hmin : min (fixedPValThreshold S q dc dt j 0 0) (fixedSwapStopTime S q dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    fixedSwapStopTime S q dc dt i j y = fixedPValThreshold S q dc dt j 0 0 := by
  rw [fixedSwapStopTime_def, fixedPValThreshold_def] at hmin ⊢
  refine (finiteThresholdInf_eq_of_min_le_coe (fun t ht ↦ ?_) hmin).symm
  rw [card_filter_univ_eq_erase_add_ite _ i]
  have hny : ¬(y ≤ (dt j).2) := not_le_of_gt hy
  simp only [ht, hi, and_self, ↓reduceIte, hny, and_false, Nat.cast_zero, zero_add,
    zero_mul, add_zero]
  constructor <;> intro h <;> linarith

/-- Second stopping-time identity for `c_{n+j} < y` (`\label{lemma:fixed_bigy}`,
`appendix.tex:1250-1420`): when `c_i < Y_i`, the swapped stopping time equals
`T_j^{\mathrm{fixed}}(0, 1)`. -/
theorem fixedSwapStopTime_eq_zero_one_of_gt (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : (dt j).2 < y)
    (hi : (dc i).1.2 < (dc i).2) :
    fixedSwapStopTime S q dc dt i j y = fixedPValThreshold S q dc dt j 0 1 := by
  rw [fixedSwapStopTime_def, fixedPValThreshold_def]
  congr 1
  ext t
  rw [card_filter_univ_eq_erase_add_ite _ i]
  have hnpi : ¬(t ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2) :=
    fun h ↦ not_le_of_gt hi h.2
  have hny : ¬(y ≤ (dt j).2) := not_le_of_gt hy
  simp [hnpi, hny]

private lemma refSet_fixedPValSelection_eq_of_stopTime_cases (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (y : ℝ) (k : ℕ)
    (hle : ∀ i : Fin n, (dc i).2 ≤ (dc i).1.2 →
      min (fixedPValThreshold S q dc dt j k 0) (fixedSwapStopTime S q dc dt i j y) ≤
        (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) →
      fixedSwapStopTime S q dc dt i j y = fixedPValThreshold S q dc dt j k 0)
    (hgt : ∀ i : Fin n, (dc i).1.2 < (dc i).2 →
      fixedSwapStopTime S q dc dt i j y = fixedPValThreshold S q dc dt j k 1) :
    refSet (fixedPValSelection S q) 𝔖 dc dt j y = fixedPValRefSet S q 𝔖 dc dt j k := by
  ext i
  rw [mem_refSet_iff, swapSelection_fixedPValSelection_eq, mem_fixedPValRefSet_iff]
  have hj_mem :
      j ∈ @Finset.filter (Fin m)
        (fun ℓ ↦ fixedSwapStopTime S q dc dt i j y ≤
          (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
        (Classical.decPred _) Finset.univ ↔
        fixedSwapStopTime S q dc dt i j y ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) := by
    simp [swapTest_self]
  rw [hj_mem]
  rcases le_or_gt (dc i).2 (dc i).1.2 with hi | hi
  · have hni : ¬((dc i).1.2 < (dc i).2) := not_lt_of_ge hi
    refine ⟨fun ⟨hsw, hS⟩ ↦ ?_, fun h ↦ ?_⟩
    · have heq := hle i hi (min_le_of_right_le hsw)
      exact heq ▸ Or.inl ⟨hi, hsw, hS⟩
    · rcases h with ⟨_, hth, hS⟩ | ⟨hlt, _⟩
      · exact (hle i hi (min_le_of_left_le hth)).symm ▸ ⟨hth, hS⟩
      · exact False.elim (hni hlt)
  · have hni : ¬((dc i).2 ≤ (dc i).1.2) := not_le_of_gt hi
    rw [hgt i hi]
    exact ⟨fun ⟨hth, hS⟩ ↦ Or.inr ⟨hi, hth, hS⟩,
      fun h ↦ h.elim (fun ⟨hle', _⟩ ↦ False.elim (hni hle')) fun ⟨_, hth, hS⟩ ↦ ⟨hth, hS⟩⟩

/-- Reference-set simplification for fixed-threshold p-value selection when `c_{n+j} < y`
(`\label{prop:general_conf_pval}`, `implementation.tex:274`, `appendix.tex:1165-1420`):
`\widehat{\mathcal{R}}_{n+j}(y) = \widehat{\mathcal{R}}_{n+j}^{\mathrm{fixed}, 0}`. -/
theorem refSet_fixedPValSelection_of_gt (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {y : ℝ}
    (hy : (dt j).2 < y) :
    refSet (fixedPValSelection S q) 𝔖 dc dt j y = fixedPValRefSet S q 𝔖 dc dt j 0 :=
  refSet_fixedPValSelection_eq_of_stopTime_cases S q 𝔖 dc dt j y 0
    (fun i hi hmin ↦ fixedSwapStopTime_eq_zero_zero_of_le S q dc dt i j hy hi hmin)
    (fun i hi ↦ fixedSwapStopTime_eq_zero_one_of_gt S q dc dt i j hy hi)

/-- Reference-set simplification for fixed-threshold p-value selection when `y \le c_{n+j}`
(`\label{prop:general_conf_pval}`, `implementation.tex:275`, `appendix.tex:1035-1160`):
`\widehat{\mathcal{R}}_{n+j}(y) = \widehat{\mathcal{R}}_{n+j}^{\mathrm{fixed}, 1}`. -/
theorem refSet_fixedPValSelection_of_le (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {y : ℝ}
    (hy : y ≤ (dt j).2) :
    refSet (fixedPValSelection S q) 𝔖 dc dt j y = fixedPValRefSet S q 𝔖 dc dt j 1 :=
  refSet_fixedPValSelection_eq_of_stopTime_cases S q 𝔖 dc dt j y 1
    (fun i hi hmin ↦ fixedSwapStopTime_eq_one_zero_of_le S q dc dt i j hy hi hmin)
    (fun i hi ↦ fixedSwapStopTime_eq_one_one_of_gt S q dc dt i j hy hi)

/-- Combined two-regime reference-set reduction for fixed-threshold conformal p-value selection
(`\label{prop:general_conf_pval}`, `implementation.tex:264-290`): for every `y \in \mathbb{R}`,
`\widehat{\mathcal{R}}_{n+j}(y)` equals `\widehat{\mathcal{R}}_{n+j}^{\mathrm{fixed}, 0}` when
`c_{n+j} < y` and `\widehat{\mathcal{R}}_{n+j}^{\mathrm{fixed}, 1}` when `y \le c_{n+j}`. -/
theorem refSet_fixedPValSelection_eq (S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (y : ℝ) :
    refSet (fixedPValSelection S q) 𝔖 dc dt j y =
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (fixedPValRefSet S q 𝔖 dc dt j 0) (fixedPValRefSet S q 𝔖 dc dt j 1) := by
  classical
  have hite :
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (fixedPValRefSet S q 𝔖 dc dt j 0) (fixedPValRefSet S q 𝔖 dc dt j 1) =
      if (dt j).2 < y then fixedPValRefSet S q 𝔖 dc dt j 0
      else fixedPValRefSet S q 𝔖 dc dt j 1 := by congr!
  rw [hite]
  split_ifs with hy
  · exact refSet_fixedPValSelection_of_gt S q 𝔖 dc dt j hy
  · exact refSet_fixedPValSelection_of_le S q 𝔖 dc dt j (le_of_not_gt hy)

/-- Closed-form two-regime JOMI prediction set for fixed-threshold conformal p-value selection
(`\label{alg:pval_fix}`, `implementation.tex:312-336`). -/
def fixedPValPredictionSet (V S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (α : ℝ) (j : Fin m) : Set ℝ :=
  {y : ℝ | (dt j).2 < y ∧
      (V (dt j).1 y : EReal) ≤
        augmentedQuantile (1 - α) (fixedPValRefSet S q 𝔖 dc dt j 0)
          (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)} ∪
    {y : ℝ | y ≤ (dt j).2 ∧
      (V (dt j).1 y : EReal) ≤
        augmentedQuantile (1 - α) (fixedPValRefSet S q 𝔖 dc dt j 1)
          (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)}

theorem fixedPValPredictionSet_def (V S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (α : ℝ) (j : Fin m) :
    fixedPValPredictionSet V S q 𝔖 dc dt α j =
      {y : ℝ | (dt j).2 < y ∧
          (V (dt j).1 y : EReal) ≤
            augmentedQuantile (1 - α) (fixedPValRefSet S q 𝔖 dc dt j 0)
              (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)} ∪
        {y : ℝ | y ≤ (dt j).2 ∧
          (V (dt j).1 y : EReal) ≤
            augmentedQuantile (1 - α) (fixedPValRefSet S q 𝔖 dc dt j 1)
              (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)} := by rfl

@[simp, grind =]
theorem mem_fixedPValPredictionSet_iff (V S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (α : ℝ) (j : Fin m) (y : ℝ) :
    y ∈ fixedPValPredictionSet V S q 𝔖 dc dt α j ↔
      ((dt j).2 < y ∧
        (V (dt j).1 y : EReal) ≤
          augmentedQuantile (1 - α) (fixedPValRefSet S q 𝔖 dc dt j 0)
            (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)) ∨
      (y ≤ (dt j).2 ∧
        (V (dt j).1 y : EReal) ≤
          augmentedQuantile (1 - α) (fixedPValRefSet S q 𝔖 dc dt j 1)
            (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)) := by rfl

/-- Exact agreement between `jomiPredictionSet` (with nonconformity score `V` lifted to
`(X_k, c_k) \in \mathcal{X} \times \mathbb{R}`) and the closed-form two-regime prediction set
`fixedPValPredictionSet` (`\label{alg:pval_fix}`, `implementation.tex:312-336`). -/
theorem jomiPredictionSet_fixedPValSelection_eq (V S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (α : ℝ) (j : Fin m) :
    jomiPredictionSet (fun xc : 𝒳 × ℝ ↦ V xc.1) (fixedPValSelection S q) 𝔖 dc dt α j =
      fixedPValPredictionSet V S q 𝔖 dc dt α j := by
  ext y
  rw [mem_jomiPredictionSet_iff, mem_fixedPValPredictionSet_iff]
  rcases lt_or_ge (dt j).2 y with hy | hy
  · rw [refSet_fixedPValSelection_of_gt S q 𝔖 dc dt j hy]
    have hny : ¬(y ≤ (dt j).2) := not_le_of_gt hy
    simp [hy, hny]
  · rw [refSet_fixedPValSelection_of_le S q 𝔖 dc dt j hy]
    have hny : ¬((dt j).2 < y) := not_lt_of_ge hy
    simp [hy, hny]

end ReferenceSetReduction

end Papers.arxiv_2403_03868
