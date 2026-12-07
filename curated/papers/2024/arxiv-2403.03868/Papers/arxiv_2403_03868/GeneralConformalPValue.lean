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

public import Papers.arxiv_2403_03868.ConformalPValueBH
public import Papers.arxiv_2403_03868.SelectiveCoverage

import Papers.arxiv_2403_03868.ConditionalValidity

/-!
# General Conformal P-Value Selection: Proposition 4 and Algorithm 2

Formalization of Section 4.2 **Proposition 4** (`\label{prop:general_conf_pval}`,
`implementation.tex:234-290`, proof in `appendix.tex:1016-1421`) and **Algorithm 2**
(`\label{alg:pval_fix}`, `implementation.tex:291-336`) in Jin and Ren, *Confidence on the Focal:
Conformal Prediction with Selection-Conditional Coverage* (`arXiv:2403.03868v3`), under standard
Lean axioms:

1. **Partial-sum filtration and adapted stopping-time selection**:
   - Partial calibration and test score counts `cpPartialCalib` (`A_s`) and `cpPartialTest` (`B_s`)
     (`\eqref{eq:partial_sum}`, `implementation.tex:239-243`).
   - Filtration adaptation `IsAdaptedStopThreshold` and its functional representation
     `isAdaptedStopThreshold_iff_exists_func` (`1{τ ≤ t} = f_t({A_s}_{s ≤ t}, {B_s}_{s ≤ t})`).
   - General stopping-time conformal p-value selection `cpStopSelection`
     (`\widehat{\mathcal{S}}_\cp`) and its calibration-permutation invariance
     `isCalibPermInvariant_cpStopSelection`.
2. **Proposition 4 and Algorithm 2**:
   - Adjusted partial counts `cpAdjPartialCalib` (`A_s^{(j)}(k, \ell)`), `cpAdjPartialTest`
     (`B_s^{(j)}`), adjusted threshold `cpAdjThreshold` (`τ^{(j)}(k, \ell)`), and swapped threshold
     `cpSwapThreshold` (`τ^{\mathrm{swap}(i,j)}(y)`).
   - Closed-form two-regime reference set `cpGeneralRefSet` (`\widehat{\mathcal{R}}_{n+j}^{\cp, k}`)
     and unconditional **Proposition 4** reductions `refSet_cpStopSelection_of_le`,
     `refSet_cpStopSelection_of_gt`, `refSet_cpStopSelection_eq`, and
     `refSet_cpStopSelection_eq_of_func`.
   - Algorithm 2 prediction set `cpGeneralPredictionSet`, exact JOMI equivalence
     `jomiPredictionSet_cpStopSelection_eq`, and finite-sample coverage
     `cpGeneralPredictionSet_hasStrongSelectionCoverage`.
3. **Fixed-grid instantiations and non-degenerate witness**:
   - Fixed-threshold and Benjamini--Hochberg stopping times `fixedGridStopThreshold` and
     `bhGridStopThreshold` on any fixed finite grid `T₀ : Finset ℝ`, proving
     `IsAdaptedStopThreshold` and recovering both Proposition 4's two-regime reference sets and the
     specialized `fixedPValSelection` / `bhPValSelection` procedures when `pvalScorePool ⊆ T₀`.
   - Non-degenerate joint-hypothesis witness `exists_cpStopSelection_nontrivial_witness` (`n = 2,
     m = 2`) with distinct scores and distinct nonempty reference sets across the two regimes.

## Main declarations

- `Papers.arxiv_2403_03868.cpPartialCalib`
- `Papers.arxiv_2403_03868.cpPartialTest`
- `Papers.arxiv_2403_03868.IsAdaptedStopThreshold`
- `Papers.arxiv_2403_03868.isAdaptedStopThreshold_iff_exists_func`
- `Papers.arxiv_2403_03868.cpStopSelection`
- `Papers.arxiv_2403_03868.isCalibPermInvariant_cpStopSelection`
- `Papers.arxiv_2403_03868.cpAdjPartialCalib`
- `Papers.arxiv_2403_03868.cpAdjPartialTest`
- `Papers.arxiv_2403_03868.cpAdjThreshold`
- `Papers.arxiv_2403_03868.cpSwapThreshold`
- `Papers.arxiv_2403_03868.cpGeneralRefSet`
- `Papers.arxiv_2403_03868.refSet_cpStopSelection_of_le`
- `Papers.arxiv_2403_03868.refSet_cpStopSelection_of_gt`
- `Papers.arxiv_2403_03868.refSet_cpStopSelection_eq`
- `Papers.arxiv_2403_03868.refSet_cpStopSelection_eq_of_func`
- `Papers.arxiv_2403_03868.cpGeneralPredictionSet`
- `Papers.arxiv_2403_03868.jomiPredictionSet_cpStopSelection_eq`
- `Papers.arxiv_2403_03868.cpGeneralPredictionSet_hasStrongSelectionCoverage`
- `Papers.arxiv_2403_03868.fixedGridStopThreshold`
- `Papers.arxiv_2403_03868.bhGridStopThreshold`
- `Papers.arxiv_2403_03868.exists_cpStopSelection_nontrivial_witness`

## Source correspondence

- `\eqref{eq:partial_sum}` (`implementation.tex:234-246`): `cpPartialCalib`, `cpPartialTest`,
  `IsAdaptedStopThreshold`, `isAdaptedStopThreshold_iff_exists_func`, `cpStopSelection`,
  `isCalibPermInvariant_cpStopSelection`.
- **Proposition 4** (`\label{prop:general_conf_pval}`, `implementation.tex:264-290`,
  `appendix.tex:1016-1421`):
  `cpAdjPartialCalib`, `cpAdjPartialTest`, `cpAdjThreshold`, `cpSwapThreshold`,
  `cpGeneralRefSet`, `refSet_cpStopSelection_of_le`, `refSet_cpStopSelection_of_gt`,
  `refSet_cpStopSelection_eq`, `refSet_cpStopSelection_eq_of_func`.
- **Algorithm 2** (`\label{alg:pval_fix}`, `implementation.tex:291-336`):
  `cpGeneralPredictionSet`, `jomiPredictionSet_cpStopSelection_eq`,
  `cpGeneralPredictionSet_hasStrongSelectionCoverage`.
- Fixed-threshold and BH specializations (`implementation.tex:220-231, 248-249`):
  `fixedGridStopThreshold`, `bhGridStopThreshold`.
-/

public section

open MeasureTheory Set
open scoped Finset

namespace Papers.arxiv_2403_03868

/-! ### Partial-sum filtration, adapted stopping thresholds, and selection rule -/

section AdaptedStoppingTime

variable {𝒳 : Type*} {n m : ℕ}

/-- Partial calibration count `A_s = 1 + ∑_{i ∈ [n]} 1{Ŝ_i ≥ s, Y_i ≤ c_i}`
(`\eqref{eq:partial_sum}`, `implementation.tex:241`). -/
noncomputable def cpPartialCalib (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (s : ℝ) : ℕ :=
  1 + #(@Finset.filter (Fin n)
    (fun i ↦ s ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
    (Classical.decPred _) Finset.univ)

theorem cpPartialCalib_def (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ) (s : ℝ) :
    cpPartialCalib S dc s =
      1 + #(@Finset.filter (Fin n)
        (fun i ↦ s ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) := by rfl

/-- Partial test count `B_s = ∑_{j ∈ [m]} 1{Ŝ_{n+j} ≥ s}` (`\eqref{eq:partial_sum}`,
`implementation.tex:242`). -/
noncomputable def cpPartialTest (S : 𝒳 → ℝ → ℝ) (dt : Fin m → 𝒳 × ℝ) (s : ℝ) : ℕ :=
  #(@Finset.filter (Fin m) (fun j ↦ s ≤ S (dt j).1 (dt j).2)
    (Classical.decPred _) Finset.univ)

theorem cpPartialTest_def (S : 𝒳 → ℝ → ℝ) (dt : Fin m → 𝒳 × ℝ) (s : ℝ) :
    cpPartialTest S dt s =
      #(@Finset.filter (Fin m) (fun j ↦ s ≤ S (dt j).1 (dt j).2)
        (Classical.decPred _) Finset.univ) := by rfl

/-- `cpPartialCalib S dc` is antitone in the threshold `s`. -/
theorem antitone_cpPartialCalib (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ) :
    Antitone (cpPartialCalib S dc) := by
  intro s₁ s₂ hs
  rw [cpPartialCalib_def, cpPartialCalib_def]
  refine Nat.add_le_add_left (Finset.card_le_card fun i hi ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hs.trans hi.1, hi.2⟩

/-- `cpPartialTest S dt` is antitone in the threshold `s`. -/
theorem antitone_cpPartialTest (S : 𝒳 → ℝ → ℝ) (dt : Fin m → 𝒳 × ℝ) :
    Antitone (cpPartialTest S dt) := by
  intro s₁ s₂ hs
  rw [cpPartialTest_def, cpPartialTest_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hs.trans hj

/-- Permuting the calibration dataset leaves `cpPartialCalib` unchanged. -/
theorem cpPartialCalib_comp_perm (S : 𝒳 → ℝ → ℝ) (σ : Equiv.Perm (Fin n))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) :
    cpPartialCalib S (dc ∘ σ) = cpPartialCalib S dc := by
  funext s
  rw [cpPartialCalib_def, cpPartialCalib_def]
  congr 1
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ (fun _ _ _ _ h ↦ σ.injective h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨σ.symm k, by
      simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply,
        Equiv.apply_symm_apply, true_and]
      exact hk, σ.apply_symm_apply k⟩

/-- Filtration-adaptation property (`implementation.tex:237-246`): `τ(A, B) ≤ t` depends on
`(A, B)` solely through their histories `{A_s}_{s ≤ t}` and `{B_s}_{s ≤ t}`. -/
def IsAdaptedStopThreshold (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) : Prop :=
  ∀ (t : ℝ) (A₁ B₁ A₂ B₂ : ℝ → ℕ),
    (∀ s ≤ t, A₁ s = A₂ s) → (∀ s ≤ t, B₁ s = B₂ s) →
      (τ A₁ B₁ ≤ (t : WithTop ℝ) ↔ τ A₂ B₂ ≤ (t : WithTop ℝ))

theorem isAdaptedStopThreshold_iff (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) :
    IsAdaptedStopThreshold τ ↔
      ∀ (t : ℝ) (A₁ B₁ A₂ B₂ : ℝ → ℕ),
        (∀ s ≤ t, A₁ s = A₂ s) → (∀ s ≤ t, B₁ s = B₂ s) →
          (τ A₁ B₁ ≤ (t : WithTop ℝ) ↔ τ A₂ B₂ ≤ (t : WithTop ℝ)) :=
  Iff.rfl

/-- Equivalence between `IsAdaptedStopThreshold` and an explicit family of adapted functionals
`1{τ(A, B) ≤ t} = f_t({A_s}_{s ≤ t}, {B_s}_{s ≤ t})` (`implementation.tex:244-246`). -/
theorem isAdaptedStopThreshold_iff_exists_func (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) :
    IsAdaptedStopThreshold τ ↔
      ∃ f : (t : ℝ) → (Set.Iic t → ℕ) → (Set.Iic t → ℕ) → Prop,
        ∀ (A B : ℝ → ℕ) (t : ℝ),
          τ A B ≤ (t : WithTop ℝ) ↔ f t (fun s ↦ A s.1) (fun s ↦ B s.1) := by
  classical
  constructor
  · intro hτ
    refine ⟨fun t a b ↦
        τ (fun s ↦ if h : s ≤ t then a ⟨s, h⟩ else 0)
          (fun s ↦ if h : s ≤ t then b ⟨s, h⟩ else 0) ≤ (t : WithTop ℝ), fun A B t ↦ ?_⟩
    exact hτ t A B _ _
      (fun s hs ↦ by simp only [hs, ↓reduceDIte])
      (fun s hs ↦ by simp only [hs, ↓reduceDIte])
  · rintro ⟨f, hf⟩ t A₁ B₁ A₂ B₂ hA hB
    have hA' : (fun s : Set.Iic t ↦ A₁ s.1) = fun s : Set.Iic t ↦ A₂ s.1 :=
      funext fun s ↦ hA s.1 s.2
    have hB' : (fun s : Set.Iic t ↦ B₁ s.1) = fun s : Set.Iic t ↦ B₂ s.1 :=
      funext fun s ↦ hB s.1 s.2
    rw [hf A₁ B₁ t, hf A₂ B₂ t, hA', hB']

/-- Key coincidence lemma for adapted stopping thresholds (`appendix.tex:1056-1085`): if `A₁, A₂`
and `B₁, B₂` agree on `(-∞, x]` and `min (τ A₁ B₁) (τ A₂ B₂) ≤ x`, then `τ A₁ B₁ = τ A₂ B₂`. -/
theorem eq_of_isAdaptedStopThreshold_of_min_le_coe
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    {x : ℝ} {A₁ B₁ A₂ B₂ : ℝ → ℕ}
    (hA : ∀ s ≤ x, A₁ s = A₂ s) (hB : ∀ s ≤ x, B₁ s = B₂ s)
    (hmin : min (τ A₁ B₁) (τ A₂ B₂) ≤ (x : WithTop ℝ)) :
    τ A₁ B₁ = τ A₂ B₂ := by
  rcases le_total (τ A₁ B₁) (τ A₂ B₂) with hle | hle
  · have hle_x : τ A₁ B₁ ≤ (x : WithTop ℝ) := (min_eq_left hle).symm ▸ hmin
    have hne : τ A₁ B₁ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle_x
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have htx : t ≤ x := WithTop.coe_le_coe.mp (ht ▸ hle_x)
    have hiff := hτ t A₁ B₁ A₂ B₂ (fun s hs ↦ hA s (hs.trans htx))
      (fun s hs ↦ hB s (hs.trans htx))
    exact le_antisymm hle (ht ▸ hiff.mp (ht ▸ le_rfl))
  · have hle_x : τ A₂ B₂ ≤ (x : WithTop ℝ) := (min_eq_right hle).symm ▸ hmin
    have hne : τ A₂ B₂ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle_x
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have htx : t ≤ x := WithTop.coe_le_coe.mp (ht ▸ hle_x)
    have hiff := hτ t A₁ B₁ A₂ B₂ (fun s hs ↦ hA s (hs.trans htx))
      (fun s hs ↦ hB s (hs.trans htx))
    exact le_antisymm (ht ▸ hiff.mpr (ht ▸ le_rfl)) hle

/-- General conformal p-value selection set `\widehat{\mathcal{S}}_{\mathrm{cp}} =
\{j \in [m] : \widehat{S}_{n+j} \ge \tau(A, B)\}` (`implementation.tex:235, 265`). -/
noncomputable def cpStopSelection (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) : Finset (Fin m) :=
  @Finset.filter (Fin m)
    (fun j ↦ τ (cpPartialCalib S dc) (cpPartialTest S dt) ≤ (S (dt j).1 (dt j).2 : WithTop ℝ))
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_cpStopSelection_iff (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    j ∈ cpStopSelection S τ dc dt ↔
      τ (cpPartialCalib S dc) (cpPartialTest S dt) ≤ (S (dt j).1 (dt j).2 : WithTop ℝ) := by
  simp only [cpStopSelection, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `cpStopSelection` is invariant under permutations of the calibration dataset. -/
theorem isCalibPermInvariant_cpStopSelection (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) :
    IsCalibPermInvariant (cpStopSelection (𝒳 := 𝒳) (n := n) (m := m) S τ) := by
  intro σ dc dt
  ext j
  simp only [mem_cpStopSelection_iff, cpPartialCalib_comp_perm]

end AdaptedStoppingTime

/-! ### Proposition 4 and Algorithm 2 for general stopping-time selection -/

section Proposition4AndAlgorithm2

variable {𝒳 : Type*} {n m : ℕ}

/-- Adjusted partial calibration count `A_s^{(j)}(k, \ell)` (`\label{eq:conf_pval_T}`,
`implementation.tex:284-285`). -/
noncomputable def cpAdjPartialCalib (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k ℓ : ℕ) (s : ℝ) : ℕ :=
  ℓ + #(@Finset.filter (Fin n)
    (fun i ↦ s ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
    (Classical.decPred _) Finset.univ) +
    k * @ite ℕ (s ≤ S (dt j).1 (dt j).2) (Classical.propDecidable _) 1 0

theorem cpAdjPartialCalib_def (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k ℓ : ℕ) (s : ℝ) :
    cpAdjPartialCalib S dc dt j k ℓ s =
      ℓ + #(@Finset.filter (Fin n)
        (fun i ↦ s ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) +
        k * @ite ℕ (s ≤ S (dt j).1 (dt j).2) (Classical.propDecidable _) 1 0 := by rfl

/-- Adjusted partial test count `B_s^{(j)} = 1 + \sum_{r \ne j} 1{\widehat{S}_{n+r} \ge s}`
(`\label{eq:conf_pval_T}`, `implementation.tex:287`). -/
noncomputable def cpAdjPartialTest (S : 𝒳 → ℝ → ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (s : ℝ) : ℕ :=
  1 + #(@Finset.filter (Fin m) (fun r ↦ s ≤ S (dt r).1 (dt r).2)
    (Classical.decPred _) (Finset.univ.erase j))

theorem cpAdjPartialTest_def (S : 𝒳 → ℝ → ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (s : ℝ) :
    cpAdjPartialTest S dt j s =
      1 + #(@Finset.filter (Fin m) (fun r ↦ s ≤ S (dt r).1 (dt r).2)
        (Classical.decPred _) (Finset.univ.erase j)) := by rfl

/-- Adjusted stopping threshold `\tau^{(j)}(k, \ell) = \tau(A^{(j)}(k, \ell), B^{(j)})`
(`\label{eq:conf_pval_T}`, `implementation.tex:280-288`). -/
noncomputable def cpAdjThreshold (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (k ℓ : ℕ) : WithTop ℝ :=
  τ (cpAdjPartialCalib S dc dt j k ℓ) (cpAdjPartialTest S dt j)

theorem cpAdjThreshold_def (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (k ℓ : ℕ) :
    cpAdjThreshold S τ dc dt j k ℓ =
      τ (cpAdjPartialCalib S dc dt j k ℓ) (cpAdjPartialTest S dt j) := by rfl

/-- Swapped stopping threshold `\tau^{\mathrm{swap}(i,j)}(y)` (`appendix.tex:1026-1028`). -/
noncomputable def cpSwapThreshold (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) : WithTop ℝ :=
  τ (cpPartialCalib S (swapCalib dc dt i j y)) (cpPartialTest S (swapTest dc dt i j))

theorem cpSwapThreshold_def (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) :
    cpSwapThreshold S τ dc dt i j y =
      τ (cpPartialCalib S (swapCalib dc dt i j y))
        (cpPartialTest S (swapTest dc dt i j)) := by rfl

/-- Stopping-time characterization of `swapSelection (cpStopSelection S τ)`
(`appendix.tex:1033-1036`). -/
theorem swapSelection_cpStopSelection_eq (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) (y : ℝ) :
    swapSelection (cpStopSelection S τ) dc dt i j y =
      @Finset.filter (Fin m)
        (fun ℓ ↦ cpSwapThreshold S τ dc dt i j y ≤
          (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
        (Classical.decPred _) Finset.univ := by
  rfl

private lemma card_filter_univ_nat_eq_erase_add_ite {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : κ → Prop) (i : κ) :
    #(@Finset.filter κ p (Classical.decPred _) Finset.univ) =
      #(@Finset.filter κ p (Classical.decPred _) (Finset.univ.erase i)) +
        @ite ℕ (p i) (Classical.propDecidable _) 1 0 := by
  classical
  have h₁ : @Finset.filter κ p (Classical.decPred _) Finset.univ = Finset.univ.filter p := by
    congr!
  have h₂ : @Finset.filter κ p (Classical.decPred _) (Finset.univ.erase i) =
      (Finset.univ.erase i).filter p := by congr!
  have h₃ : @ite ℕ (p i) (Classical.propDecidable _) 1 0 = if p i then 1 else 0 := by congr!
  rw [h₁, h₂, h₃]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i), Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        not_false_eq_true])]
  · rfl

private lemma cpPartialTest_swap_eq_of_le (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (i : Fin n) (j : Fin m) {s : ℝ}
    (hs : s ≤ S (dc i).1.1 (dc i).1.2) :
    cpPartialTest S (swapTest dc dt i j) s = cpAdjPartialTest S dt j s := by
  rw [cpPartialTest_def, cpAdjPartialTest_def, card_filter_univ_nat_eq_erase_add_ite _ j]
  have herase :
      @Finset.filter (Fin m) (fun r ↦ s ≤ S (swapTest dc dt i j r).1 (swapTest dc dt i j r).2)
        (Classical.decPred _) (Finset.univ.erase j) =
      @Finset.filter (Fin m) (fun r ↦ s ≤ S (dt r).1 (dt r).2)
        (Classical.decPred _) (Finset.univ.erase j) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_congr_right fun hrj ↦ by rw [swapTest_of_ne dc dt i hrj]
  rw [herase, swapTest_self, ite_eq_left_iff.mpr fun h ↦ False.elim (h hs), Nat.add_comm]

private lemma cpPartialCalib_swap_eq_of_le (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (i : Fin n) (j : Fin m) (y : ℝ) {s : ℝ}
    (hs : s ≤ S (dc i).1.1 (dc i).1.2) :
    cpPartialCalib S (swapCalib dc dt i j y) s =
      cpAdjPartialCalib S dc dt j
        (@ite ℕ (y ≤ (dt j).2) (Classical.propDecidable _) 1 0)
        (@ite ℕ ((dc i).2 ≤ (dc i).1.2) (Classical.propDecidable _) 0 1) s := by
  rw [cpPartialCalib_def, cpAdjPartialCalib_def, card_filter_univ_nat_eq_erase_add_ite _ i,
    card_filter_univ_nat_eq_erase_add_ite _ i]
  have herase :
      @Finset.filter (Fin n)
        (fun r ↦ s ≤ S (swapCalib dc dt i j y r).1.1 (swapCalib dc dt i j y r).1.2 ∧
          (swapCalib dc dt i j y r).2 ≤ (swapCalib dc dt i j y r).1.2)
        (Classical.decPred _) (Finset.univ.erase i) =
      @Finset.filter (Fin n)
        (fun r ↦ s ≤ S (dc r).1.1 (dc r).1.2 ∧ (dc r).2 ≤ (dc r).1.2)
        (Classical.decPred _) (Finset.univ.erase i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_congr_right fun hri ↦ by rw [swapCalib_of_ne dc dt j y hri]
  rw [herase, swapCalib_self]
  by_cases hy : y ≤ (dt j).2
  · by_cases hi : (dc i).2 ≤ (dc i).1.2
    · simp only [hy, hi, hs, and_true, and_self, ↓reduceIte, zero_add, one_mul]; ring
    · simp only [hy, hi, hs, and_true, and_false, ↓reduceIte, one_mul, add_zero]; ring
  · by_cases hi : (dc i).2 ≤ (dc i).1.2
    · simp only [hy, hi, hs, and_false, and_self, ↓reduceIte, zero_add, zero_mul, add_zero]; ring
    · simp only [hy, hi, hs, and_false, ↓reduceIte, zero_mul, add_zero]

/-- First stopping-time identity for `y ≤ c_{n+j}` (`appendix.tex:1039-1092, 1143-1194`). -/
theorem cpSwapThreshold_eq_one_zero_of_le (S : 𝒳 → ℝ → ℝ)
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : y ≤ (dt j).2)
    (hi : (dc i).2 ≤ (dc i).1.2)
    (hmin : min (cpAdjThreshold S τ dc dt j 1 0) (cpSwapThreshold S τ dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    cpSwapThreshold S τ dc dt i j y = cpAdjThreshold S τ dc dt j 1 0 := by
  refine (eq_of_isAdaptedStopThreshold_of_min_le_coe hτ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hmin).symm
  · simpa only [hy, hi, ↓reduceIte] using (cpPartialCalib_swap_eq_of_le S dc dt i j y hs).symm
  · exact (cpPartialTest_swap_eq_of_le S dc dt i j hs).symm

/-- Second stopping-time identity for `y ≤ c_{n+j}` (`appendix.tex:1094-1137, 1196-1236`). -/
theorem cpSwapThreshold_eq_one_one_of_gt (S : 𝒳 → ℝ → ℝ)
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : y ≤ (dt j).2)
    (hi : (dc i).1.2 < (dc i).2)
    (hmin : min (cpAdjThreshold S τ dc dt j 1 1) (cpSwapThreshold S τ dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    cpSwapThreshold S τ dc dt i j y = cpAdjThreshold S τ dc dt j 1 1 := by
  refine (eq_of_isAdaptedStopThreshold_of_min_le_coe hτ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hmin).symm
  · simpa only [hy, not_le_of_gt hi, ↓reduceIte] using
      (cpPartialCalib_swap_eq_of_le S dc dt i j y hs).symm
  · exact (cpPartialTest_swap_eq_of_le S dc dt i j hs).symm

/-- First stopping-time identity for `c_{n+j} < y` (`appendix.tex:1248-1288, 1338-1377`). -/
theorem cpSwapThreshold_eq_zero_zero_of_le (S : 𝒳 → ℝ → ℝ)
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : (dt j).2 < y)
    (hi : (dc i).2 ≤ (dc i).1.2)
    (hmin : min (cpAdjThreshold S τ dc dt j 0 0) (cpSwapThreshold S τ dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    cpSwapThreshold S τ dc dt i j y = cpAdjThreshold S τ dc dt j 0 0 := by
  refine (eq_of_isAdaptedStopThreshold_of_min_le_coe hτ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hmin).symm
  · simpa only [not_le_of_gt hy, hi, ↓reduceIte] using
      (cpPartialCalib_swap_eq_of_le S dc dt i j y hs).symm
  · exact (cpPartialTest_swap_eq_of_le S dc dt i j hs).symm

/-- Second stopping-time identity for `c_{n+j} < y` (`appendix.tex:1289-1330, 1379-1418`). -/
theorem cpSwapThreshold_eq_zero_one_of_gt (S : 𝒳 → ℝ → ℝ)
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (i : Fin n) (j : Fin m) {y : ℝ} (hy : (dt j).2 < y)
    (hi : (dc i).1.2 < (dc i).2)
    (hmin : min (cpAdjThreshold S τ dc dt j 0 1) (cpSwapThreshold S τ dc dt i j y) ≤
      (S (dc i).1.1 (dc i).1.2 : WithTop ℝ)) :
    cpSwapThreshold S τ dc dt i j y = cpAdjThreshold S τ dc dt j 0 1 := by
  refine (eq_of_isAdaptedStopThreshold_of_min_le_coe hτ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    hmin).symm
  · simpa only [not_le_of_gt hy, not_le_of_gt hi, ↓reduceIte] using
      (cpPartialCalib_swap_eq_of_le S dc dt i j y hs).symm
  · exact (cpPartialTest_swap_eq_of_le S dc dt i j hs).symm

/-- Closed-form two-regime reference set `\widehat{\mathcal{R}}_{n+j}^{\mathrm{cp}, k}`
(`\label{eq:conf_pval_ref}`, `implementation.tex:274-279`). -/
noncomputable def cpGeneralRefSet (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (k : ℕ) :
    Finset (Fin n) :=
  @Finset.filter (Fin n)
      (fun i ↦ (dc i).2 ≤ (dc i).1.2 ∧
        cpAdjThreshold S τ dc dt j k 0 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ cpAdjThreshold S τ dc dt j k 0 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ ∪
    @Finset.filter (Fin n)
      (fun i ↦ (dc i).1.2 < (dc i).2 ∧
        cpAdjThreshold S τ dc dt j k 1 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ cpAdjThreshold S τ dc dt j k 1 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖)
      (Classical.decPred _) Finset.univ

theorem mem_cpGeneralRefSet_iff (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (j : Fin m) (k : ℕ) (i : Fin n) :
    i ∈ cpGeneralRefSet S τ 𝔖 dc dt j k ↔
      ((dc i).2 ≤ (dc i).1.2 ∧
        cpAdjThreshold S τ dc dt j k 0 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ cpAdjThreshold S τ dc dt j k 0 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖) ∨
      ((dc i).1.2 < (dc i).2 ∧
        cpAdjThreshold S τ dc dt j k 1 ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) ∧
        (@Finset.filter (Fin m)
          (fun ℓ ↦ cpAdjThreshold S τ dc dt j k 1 ≤
            (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
          (Classical.decPred _) Finset.univ) ∈ 𝔖) := by
  simp only [cpGeneralRefSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma refSet_cpStopSelection_eq_of_cases (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (y : ℝ) (k : ℕ)
    (hle : ∀ i : Fin n, (dc i).2 ≤ (dc i).1.2 →
      min (cpAdjThreshold S τ dc dt j k 0) (cpSwapThreshold S τ dc dt i j y) ≤
        (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) →
      cpSwapThreshold S τ dc dt i j y = cpAdjThreshold S τ dc dt j k 0)
    (hgt : ∀ i : Fin n, (dc i).1.2 < (dc i).2 →
      min (cpAdjThreshold S τ dc dt j k 1) (cpSwapThreshold S τ dc dt i j y) ≤
        (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) →
      cpSwapThreshold S τ dc dt i j y = cpAdjThreshold S τ dc dt j k 1) :
    refSet (cpStopSelection S τ) 𝔖 dc dt j y = cpGeneralRefSet S τ 𝔖 dc dt j k := by
  ext i
  rw [mem_refSet_iff, swapSelection_cpStopSelection_eq, mem_cpGeneralRefSet_iff]
  have hj_mem :
      j ∈ @Finset.filter (Fin m)
        (fun ℓ ↦ cpSwapThreshold S τ dc dt i j y ≤
          (S (swapTest dc dt i j ℓ).1 (swapTest dc dt i j ℓ).2 : WithTop ℝ))
        (Classical.decPred _) Finset.univ ↔
        cpSwapThreshold S τ dc dt i j y ≤ (S (dc i).1.1 (dc i).1.2 : WithTop ℝ) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapTest_self]
  rw [hj_mem]
  rcases le_or_gt (dc i).2 (dc i).1.2 with hi | hi
  · have hni : ¬((dc i).1.2 < (dc i).2) := not_lt_of_ge hi
    refine ⟨fun ⟨hsw, hS⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (hle i hi (min_le_of_right_le hsw)) ▸ Or.inl ⟨hi, hsw, hS⟩
    · rcases h with ⟨_, hth, hS⟩ | ⟨hlt, _⟩
      · exact (hle i hi (min_le_of_left_le hth)).symm ▸ ⟨hth, hS⟩
      · exact False.elim (hni hlt)
  · have hni : ¬((dc i).2 ≤ (dc i).1.2) := not_le_of_gt hi
    refine ⟨fun ⟨hsw, hS⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (hgt i hi (min_le_of_right_le hsw)) ▸ Or.inr ⟨hi, hsw, hS⟩
    · rcases h with ⟨hle', _⟩ | ⟨_, hth, hS⟩
      · exact False.elim (hni hle')
      · exact (hgt i hi (min_le_of_left_le hth)).symm ▸ ⟨hth, hS⟩

/-- **Proposition 4**, regime `y ≤ c_{n+j}` (`\label{prop:general_conf_pval}`,
`implementation.tex:272-279`, `appendix.tex:1030-1238`): unconditionally for all `dc, dt, j, y`,
`\widehat{\mathcal{R}}_{n+j}(y) = \widehat{\mathcal{R}}_{n+j}^{\mathrm{cp}, 1}` when
`y ≤ c_{n+j}`. -/
theorem refSet_cpStopSelection_of_le (S : 𝒳 → ℝ → ℝ)
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {y : ℝ} (hy : y ≤ (dt j).2) :
    refSet (cpStopSelection S τ) 𝔖 dc dt j y = cpGeneralRefSet S τ 𝔖 dc dt j 1 :=
  refSet_cpStopSelection_eq_of_cases S τ 𝔖 dc dt j y 1
    (fun i hi hmin ↦ cpSwapThreshold_eq_one_zero_of_le S hτ dc dt i j hy hi hmin)
    (fun i hi hmin ↦ cpSwapThreshold_eq_one_one_of_gt S hτ dc dt i j hy hi hmin)

/-- **Proposition 4**, regime `c_{n+j} < y` (`\label{prop:general_conf_pval}`,
`implementation.tex:272-279`, `appendix.tex:1240-1421`): unconditionally for all `dc, dt, j, y`,
`\widehat{\mathcal{R}}_{n+j}(y) = \widehat{\mathcal{R}}_{n+j}^{\mathrm{cp}, 0}` when
`c_{n+j} < y`. -/
theorem refSet_cpStopSelection_of_gt (S : 𝒳 → ℝ → ℝ)
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) {y : ℝ} (hy : (dt j).2 < y) :
    refSet (cpStopSelection S τ) 𝔖 dc dt j y = cpGeneralRefSet S τ 𝔖 dc dt j 0 :=
  refSet_cpStopSelection_eq_of_cases S τ 𝔖 dc dt j y 0
    (fun i hi hmin ↦ cpSwapThreshold_eq_zero_zero_of_le S hτ dc dt i j hy hi hmin)
    (fun i hi hmin ↦ cpSwapThreshold_eq_zero_one_of_gt S hτ dc dt i j hy hi hmin)

/-- **Proposition 4** (`\label{prop:general_conf_pval}`, `implementation.tex:264-290`,
`appendix.tex:1016-1421`): for any adapted stopping threshold `τ` and all `dc, dt, j, y`,
`\widehat{\mathcal{R}}_{n+j}(y)` equals `\widehat{\mathcal{R}}_{n+j}^{\mathrm{cp}, 0}` when
`c_{n+j} < y` and `\widehat{\mathcal{R}}_{n+j}^{\mathrm{cp}, 1}` when `y ≤ c_{n+j}`. -/
theorem refSet_cpStopSelection_eq (S : 𝒳 → ℝ → ℝ)
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (y : ℝ) :
    refSet (cpStopSelection S τ) 𝔖 dc dt j y =
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (cpGeneralRefSet S τ 𝔖 dc dt j 0) (cpGeneralRefSet S τ 𝔖 dc dt j 1) := by
  classical
  have hite :
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (cpGeneralRefSet S τ 𝔖 dc dt j 0) (cpGeneralRefSet S τ 𝔖 dc dt j 1) =
      if (dt j).2 < y then cpGeneralRefSet S τ 𝔖 dc dt j 0
      else cpGeneralRefSet S τ 𝔖 dc dt j 1 := by congr!
  rw [hite]
  split_ifs with hy
  · exact refSet_cpStopSelection_of_gt S hτ 𝔖 dc dt j hy
  · exact refSet_cpStopSelection_of_le S hτ 𝔖 dc dt j (le_of_not_gt hy)

/-- Corollary of Proposition 4 when `1{τ(A, B) ≤ t} = f_t({A_s}_{s ≤ t}, {B_s}_{s ≤ t})` is
witnessed directly by a family of adapted functionals `f` (`implementation.tex:266-289`). -/
theorem refSet_cpStopSelection_eq_of_func (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    (f : (t : ℝ) → (Set.Iic t → ℕ) → (Set.Iic t → ℕ) → Prop)
    (hf : ∀ (A B : ℝ → ℕ) (t : ℝ),
      τ A B ≤ (t : WithTop ℝ) ↔ f t (fun s ↦ A s.1) (fun s ↦ B s.1))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (y : ℝ) :
    refSet (cpStopSelection S τ) 𝔖 dc dt j y =
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (cpGeneralRefSet S τ 𝔖 dc dt j 0) (cpGeneralRefSet S τ 𝔖 dc dt j 1) :=
  refSet_cpStopSelection_eq S ((isAdaptedStopThreshold_iff_exists_func τ).mpr ⟨f, hf⟩)
    𝔖 dc dt j y

/-- Tractable two-regime JOMI prediction set `\widehat{C}_{\alpha, n+j}`
(`\label{alg:pval_fix}`, `implementation.tex:291-336`). -/
def cpGeneralPredictionSet (V S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (α : ℝ) (j : Fin m) : Set ℝ :=
  {y : ℝ | (dt j).2 < y ∧
      (V (dt j).1 y : EReal) ≤
        augmentedQuantile (1 - α) (cpGeneralRefSet S τ 𝔖 dc dt j 0)
          (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)} ∪
    {y : ℝ | y ≤ (dt j).2 ∧
      (V (dt j).1 y : EReal) ≤
        augmentedQuantile (1 - α) (cpGeneralRefSet S τ 𝔖 dc dt j 1)
          (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)}

theorem mem_cpGeneralPredictionSet_iff (V S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (α : ℝ) (j : Fin m) (y : ℝ) :
    y ∈ cpGeneralPredictionSet V S τ 𝔖 dc dt α j ↔
      ((dt j).2 < y ∧
        (V (dt j).1 y : EReal) ≤
          augmentedQuantile (1 - α) (cpGeneralRefSet S τ 𝔖 dc dt j 0)
            (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)) ∨
      (y ≤ (dt j).2 ∧
        (V (dt j).1 y : EReal) ≤
          augmentedQuantile (1 - α) (cpGeneralRefSet S τ 𝔖 dc dt j 1)
            (fun i : Fin n ↦ V (dc i).1.1 (dc i).2)) :=
  Iff.rfl

/-- Exact equivalence between `jomiPredictionSet` and Algorithm 2's closed-form two-regime
prediction set `cpGeneralPredictionSet` (`\label{alg:pval_fix}`, `implementation.tex:291-336`). -/
theorem jomiPredictionSet_cpStopSelection_eq (V S : 𝒳 → ℝ → ℝ)
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (α : ℝ) (j : Fin m) :
    jomiPredictionSet (fun xc : 𝒳 × ℝ ↦ V xc.1) (cpStopSelection S τ) 𝔖 dc dt α j =
      cpGeneralPredictionSet V S τ 𝔖 dc dt α j := by
  ext y
  rw [mem_jomiPredictionSet_iff, mem_cpGeneralPredictionSet_iff]
  rcases lt_or_ge (dt j).2 y with hy | hy
  · rw [refSet_cpStopSelection_of_gt S hτ 𝔖 dc dt j hy]
    have hny : ¬(y ≤ (dt j).2) := not_le_of_gt hy
    simp only [hy, hny, true_and, false_and, or_false]
  · rw [refSet_cpStopSelection_of_le S hτ 𝔖 dc dt j hy]
    have hny : ¬((dt j).2 < y) := not_lt_of_ge hy
    simp only [hy, hny, true_and, false_and, false_or]

/-- Finite-sample strong selection-conditional coverage for Algorithm 2 (`\label{alg:pval_fix}`,
`implementation.tex:291-336`) under conditional exchangeability when `τ` is adapted and yields a
measurable selection rule. -/
theorem cpGeneralPredictionSet_hasStrongSelectionCoverage {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ : Measure Ω} [IsFiniteMeasure μ]
    {V S : 𝒳 → ℝ → ℝ} (hMeasV : Measurable (Function.uncurry V))
    {τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ} (hτ : IsAdaptedStopThreshold τ)
    (hMeasS : Measurable (Function.uncurry (cpStopSelection (n := n) (m := m) S τ)))
    (𝔖 : Set (Finset (Fin m)))
    {Zcalib : Fin n → Ω → (𝒳 × ℝ) × ℝ} {Ztest : Fin m → Ω → (𝒳 × ℝ) × ℝ}
    (hMeasC : ∀ i, Measurable (Zcalib i)) (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    HasStrongSelectionCoverage μ
      (fun ω ↦ cpStopSelection S τ (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1))
      (fun ℓ ω ↦ (Ztest ℓ ω).2)
      (fun ℓ ω ↦ cpGeneralPredictionSet V S τ 𝔖 (fun i ↦ Zcalib i ω)
        (fun r ↦ (Ztest r ω).1) α ℓ) α j 𝔖 := by
  have hMeasV' : Measurable (Function.uncurry fun (xc : 𝒳 × ℝ) (y : ℝ) ↦ V xc.1 y) :=
    hMeasV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hCov := jomi_hasStrongSelectionCoverage hMeasV'
    (isCalibPermInvariant_cpStopSelection S τ) hMeasS 𝔖 hMeasC hMeasT j hExch hα₀ hα₁
  simpa only [jomiPredictionSet_cpStopSelection_eq V S hτ] using hCov

end Proposition4AndAlgorithm2

/-! ### Fixed-grid instantiations (fixed threshold and Benjamini--Hochberg) -/

section FixedGridInstantiation

variable {𝒳 : Type*} {n m : ℕ}

/-- Any threshold defined as `finiteThresholdInf T₀ (fun t ↦ P t (A t) (B t))` on a fixed finite
grid `T₀ : Finset ℝ` is an adapted stopping threshold. -/
theorem isAdaptedStopThreshold_finiteThresholdInf (T₀ : Finset ℝ)
    (P : ℝ → ℕ → ℕ → Prop) :
    IsAdaptedStopThreshold (fun A B ↦ finiteThresholdInf T₀ (fun t ↦ P t (A t) (B t))) := by
  intro t A₁ B₁ A₂ B₂ hA hB
  constructor <;> intro hle <;>
    obtain ⟨t₀, ht₀, hPt₀, ht₀t, _⟩ := exists_mem_le_of_finiteThresholdInf_le_coe hle
  · refine (finiteThresholdInf_le_coe_of_mem ht₀ ?_).trans (WithTop.coe_le_coe.mpr ht₀t)
    rwa [← hA t₀ ht₀t, ← hB t₀ ht₀t]
  · refine (finiteThresholdInf_le_coe_of_mem ht₀ ?_).trans (WithTop.coe_le_coe.mpr ht₀t)
    rwa [hA t₀ ht₀t, hB t₀ ht₀t]

/-- Fixed-threshold stopping functional on a fixed grid `T₀ : Finset ℝ`
(`implementation.tex:221, 248-249`). -/
noncomputable def fixedGridStopThreshold (T₀ : Finset ℝ) (n : ℕ) (q : ℝ)
    (A _B : ℝ → ℕ) : WithTop ℝ :=
  finiteThresholdInf T₀ (fun t ↦ (A t : ℝ) ≤ q * ((n : ℝ) + 1))

theorem fixedGridStopThreshold_def (T₀ : Finset ℝ) (n : ℕ) (q : ℝ)
    (A B : ℝ → ℕ) :
    fixedGridStopThreshold T₀ n q A B =
      finiteThresholdInf T₀ (fun t ↦ (A t : ℝ) ≤ q * ((n : ℝ) + 1)) := by rfl

/-- `fixedGridStopThreshold` satisfies `IsAdaptedStopThreshold`. -/
theorem isAdaptedStopThreshold_fixedGridStopThreshold (T₀ : Finset ℝ) (n : ℕ) (q : ℝ) :
    IsAdaptedStopThreshold (fixedGridStopThreshold T₀ n q) :=
  isAdaptedStopThreshold_finiteThresholdInf T₀ (fun _ a _ ↦ (a : ℝ) ≤ q * ((n : ℝ) + 1))

/-- Proposition 4 instantiated at `fixedGridStopThreshold`. -/
theorem refSet_fixedGridStopThreshold_eq (T₀ : Finset ℝ) (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (y : ℝ) :
    refSet (cpStopSelection S (fixedGridStopThreshold T₀ n q)) 𝔖 dc dt j y =
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (cpGeneralRefSet S (fixedGridStopThreshold T₀ n q) 𝔖 dc dt j 0)
        (cpGeneralRefSet S (fixedGridStopThreshold T₀ n q) 𝔖 dc dt j 1) :=
  refSet_cpStopSelection_eq S (isAdaptedStopThreshold_fixedGridStopThreshold T₀ n q)
    𝔖 dc dt j y

/-- When `T₀` contains all test selection scores, `cpStopSelection` with
`fixedGridStopThreshold T₀ n q` coincides with `fixedPValSelection S q`. -/
theorem cpStopSelection_fixedGridStopThreshold_eq (T₀ : Finset ℝ) (S : 𝒳 → ℝ → ℝ)
    (q : ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (hT₀ : ∀ ℓ : Fin m, S (dt ℓ).1 (dt ℓ).2 ∈ T₀) :
    cpStopSelection S (fixedGridStopThreshold T₀ n q) dc dt = fixedPValSelection S q dc dt := by
  ext j
  rw [mem_cpStopSelection_iff, mem_fixedPValSelection_iff, fixedGridStopThreshold_def,
    conformalPValue_def]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos, finiteThresholdInf_le_coe_iff_of_upward _ (hT₀ j)]
  · simp only [cpPartialCalib_def, Nat.cast_add, Nat.cast_one]
  · intro t₁ t₂ ht hP
    have hle : (cpPartialCalib S dc t₂ : ℝ) ≤ (cpPartialCalib S dc t₁ : ℝ) := by
      exact_mod_cast antitone_cpPartialCalib S dc ht
    exact hle.trans hP

private lemma cpGeneralRefSet_eq_of_swapSelection (T₀ : Finset ℝ) (S : 𝒳 → ℝ → ℝ)
    (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
    {S' : (Fin n → (𝒳 × ℝ) × ℝ) → (Fin m → 𝒳 × ℝ) → Finset (Fin m)}
    (hSelEq : ∀ (dc' : Fin n → (𝒳 × ℝ) × ℝ) (dt' : Fin m → 𝒳 × ℝ),
      (∀ ℓ : Fin m, S (dt' ℓ).1 (dt' ℓ).2 ∈ T₀) →
      cpStopSelection S τ dc' dt' = S' dc' dt')
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (hPool : pvalScorePool S dc dt ⊆ T₀) (j : Fin m) (y : ℝ) :
    refSet (cpStopSelection S τ) 𝔖 dc dt j y = refSet S' 𝔖 dc dt j y := by
  have hswap (i : Fin n) :
      swapSelection (cpStopSelection S τ) dc dt i j y = swapSelection S' dc dt i j y := by
    rw [swapSelection_def, swapSelection_def]
    refine hSelEq _ _ fun ℓ ↦ hPool ?_
    rw [← pvalScorePool_swap S dc dt i j y]
    exact test_mem_pvalScorePool S _ _ ℓ
  ext i
  simp only [mem_refSet_iff, hswap i]

/-- When `pvalScorePool S dc dt ⊆ T₀`, the reference set of `fixedGridStopThreshold T₀ n q`
coincides with `fixedPValRefSet`. -/
theorem cpGeneralRefSet_fixedGridStopThreshold_eq (T₀ : Finset ℝ) (S : 𝒳 → ℝ → ℝ)
    (q : ℝ) (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (hPool : pvalScorePool S dc dt ⊆ T₀)
    (j : Fin m) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    cpGeneralRefSet S (fixedGridStopThreshold T₀ n q) 𝔖 dc dt j k =
      fixedPValRefSet S q 𝔖 dc dt j k := by
  have href := cpGeneralRefSet_eq_of_swapSelection T₀ S (fixedGridStopThreshold T₀ n q)
    (cpStopSelection_fixedGridStopThreshold_eq T₀ S q) 𝔖 dc dt hPool j
  rcases hk with rfl | rfl
  · rw [← refSet_cpStopSelection_of_gt S (isAdaptedStopThreshold_fixedGridStopThreshold T₀ n q)
        𝔖 dc dt j (lt_add_one (dt j).2), href,
      refSet_fixedPValSelection_of_gt S q 𝔖 dc dt j (lt_add_one (dt j).2)]
  · rw [← refSet_cpStopSelection_of_le S (isAdaptedStopThreshold_fixedGridStopThreshold T₀ n q)
        𝔖 dc dt j le_rfl, href,
      refSet_fixedPValSelection_of_le S q 𝔖 dc dt j le_rfl]

/-- When `pvalScorePool S dc dt ⊆ T₀`, the prediction set of `fixedGridStopThreshold T₀ n q`
coincides with `fixedPValPredictionSet`. -/
theorem cpGeneralPredictionSet_fixedGridStopThreshold_eq (T₀ : Finset ℝ)
    (V S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (hPool : pvalScorePool S dc dt ⊆ T₀) (α : ℝ) (j : Fin m) :
    cpGeneralPredictionSet V S (fixedGridStopThreshold T₀ n q) 𝔖 dc dt α j =
      fixedPValPredictionSet V S q 𝔖 dc dt α j := by
  ext y
  rw [mem_cpGeneralPredictionSet_iff, mem_fixedPValPredictionSet_iff,
    cpGeneralRefSet_fixedGridStopThreshold_eq T₀ S q 𝔖 dc dt hPool j (Or.inl rfl),
    cpGeneralRefSet_fixedGridStopThreshold_eq T₀ S q 𝔖 dc dt hPool j (Or.inr rfl)]

/-- Benjamini--Hochberg stopping functional on a fixed grid `T₀ : Finset ℝ`
(`implementation.tex:227-230, 248-249`, `appendix.tex:2616-2617`). -/
noncomputable def bhGridStopThreshold (T₀ : Finset ℝ) (n m : ℕ) (q : ℝ)
    (A B : ℝ → ℕ) : WithTop ℝ :=
  finiteThresholdInf T₀ (fun t ↦
    (A t : ℝ) / max (B t : ℝ) 1 * ((m : ℝ) / ((n : ℝ) + 1)) ≤ q)

theorem bhGridStopThreshold_def (T₀ : Finset ℝ) (n m : ℕ) (q : ℝ)
    (A B : ℝ → ℕ) :
    bhGridStopThreshold T₀ n m q A B =
      finiteThresholdInf T₀ (fun t ↦
        (A t : ℝ) / max (B t : ℝ) 1 * ((m : ℝ) / ((n : ℝ) + 1)) ≤ q) := by rfl

/-- `bhGridStopThreshold` satisfies `IsAdaptedStopThreshold`. -/
theorem isAdaptedStopThreshold_bhGridStopThreshold (T₀ : Finset ℝ) (n m : ℕ) (q : ℝ) :
    IsAdaptedStopThreshold (bhGridStopThreshold T₀ n m q) :=
  isAdaptedStopThreshold_finiteThresholdInf T₀
    (fun _ a b ↦ (a : ℝ) / max (b : ℝ) 1 * ((m : ℝ) / ((n : ℝ) + 1)) ≤ q)

/-- Proposition 4 instantiated at `bhGridStopThreshold`. -/
theorem refSet_bhGridStopThreshold_eq (T₀ : Finset ℝ) (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) (y : ℝ) :
    refSet (cpStopSelection S (bhGridStopThreshold T₀ n m q)) 𝔖 dc dt j y =
      @ite (Finset (Fin n)) ((dt j).2 < y) (Classical.propDecidable _)
        (cpGeneralRefSet S (bhGridStopThreshold T₀ n m q) 𝔖 dc dt j 0)
        (cpGeneralRefSet S (bhGridStopThreshold T₀ n m q) 𝔖 dc dt j 1) :=
  refSet_cpStopSelection_eq S (isAdaptedStopThreshold_bhGridStopThreshold T₀ n m q)
    𝔖 dc dt j y

private noncomputable def gridTestAbove (S : 𝒳 → ℝ → ℝ) (dt : Fin m → 𝒳 × ℝ) (t : ℝ) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ t ≤ S (dt j).1 (dt j).2) (Classical.decPred _) Finset.univ

private lemma card_gridTestAbove_le_bhCount (S : 𝒳 → ℝ → ℝ) (q : ℝ)
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (hm : 0 < m) {t : ℝ}
    (hJ : (gridTestAbove S dt t).Nonempty)
    (hcond : (cpPartialCalib S dc t : ℝ) / max (cpPartialTest S dt t : ℝ) 1 *
      ((m : ℝ) / ((n : ℝ) + 1)) ≤ q) :
    #(gridTestAbove S dt t) ≤ Statistics.bhCount q (conformalPValue S dc dt) := by
  classical
  have hk₁ : (1 : ℝ) ≤ (#(gridTestAbove S dt t) : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hJ
  have hk_pos : (0 : ℝ) < (#(gridTestAbove S dt t) : ℝ) := lt_of_lt_of_le zero_lt_one hk₁
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hB : cpPartialTest S dt t = #(gridTestAbove S dt t) := rfl
  have hcond' : (cpPartialCalib S dc t : ℝ) / ((n : ℝ) + 1) ≤
      Statistics.bhThreshold (Fin m) q #(gridTestAbove S dt t) := by
    rw [hB, max_eq_left hk₁] at hcond
    rw [Statistics.bhThreshold_def, Fintype.card_fin, le_div_iff₀ hm_pos]
    calc (cpPartialCalib S dc t : ℝ) / ((n : ℝ) + 1) * (m : ℝ)
        = (cpPartialCalib S dc t : ℝ) / (#(gridTestAbove S dt t) : ℝ) *
            ((m : ℝ) / ((n : ℝ) + 1)) * (#(gridTestAbove S dt t) : ℝ) := by
          field_simp [hk_pos.ne']
      _ ≤ q * (#(gridTestAbove S dt t) : ℝ) :=
          mul_le_mul_of_nonneg_right hcond hk_pos.le
  rw [Statistics.bhCount_def]
  refine Statistics.le_stepUpCount_of_le_card_filter _ _ (Finset.one_le_card.mpr hJ)
    (Finset.card_le_univ _) (Finset.card_le_card fun j hj ↦ ?_)
  have htj : t ≤ S (dt j).1 (dt j).2 := by
    simp only [gridTestAbove, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hj
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ j, ?_⟩
  have hle : (cpPartialCalib S dc (S (dt j).1 (dt j).2) : ℝ) / ((n : ℝ) + 1) ≤
      (cpPartialCalib S dc t : ℝ) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (antitone_cpPartialCalib S dc htj)) (by positivity)
  have hp : conformalPValue S dc dt j =
      (cpPartialCalib S dc (S (dt j).1 (dt j).2) : ℝ) / ((n : ℝ) + 1) := by
    simp only [conformalPValue_def, cpPartialCalib_def, Nat.cast_add, Nat.cast_one]
  exact hp ▸ hle.trans hcond'

/-- When `T₀` contains all test selection scores, `cpStopSelection` with
`bhGridStopThreshold T₀ n m q` coincides with `bhPValSelection S q`. -/
theorem cpStopSelection_bhGridStopThreshold_eq (T₀ : Finset ℝ) (S : 𝒳 → ℝ → ℝ)
    (q : ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (hT₀ : ∀ ℓ : Fin m, S (dt ℓ).1 (dt ℓ).2 ∈ T₀) :
    cpStopSelection S (bhGridStopThreshold T₀ n m q) dc dt = bhPValSelection S q dc dt := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext j; exact Fin.elim0 j
  set kStar := Statistics.bhCount q (conformalPValue S dc dt)
  rcases Nat.eq_zero_or_pos kStar with hk0 | hk_pos
  · have hemptyR : bhPValSelection S q dc dt = ∅ := by
      rw [bhPValSelection_def, Statistics.bhRejectionSet_def, Statistics.stepUpSet_eq_empty_iff,
        ← Statistics.bhCount_def]
      exact hk0
    rw [hemptyR, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [mem_cpStopSelection_iff, bhGridStopThreshold_def] at hj
    obtain ⟨t₀, _, hPt₀, ht₀j, _⟩ := exists_mem_le_of_finiteThresholdInf_le_coe hj
    have hj_mem : j ∈ gridTestAbove S dt t₀ := by
      simp only [gridTestAbove, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht₀j
    have hcard_le := card_gridTestAbove_le_bhCount S q dc dt hm ⟨j, hj_mem⟩ hPt₀
    have hcard_pos : 1 ≤ #(gridTestAbove S dt t₀) := Finset.one_le_card.mpr ⟨j, hj_mem⟩
    have hle : 1 ≤ 0 := hk0 ▸ (hcard_pos.trans hcard_le : 1 ≤ kStar)
    exact Nat.not_succ_le_zero 0 hle
  · have hq_pos : 0 < q := by
      have hle_filt := Statistics.stepUpCount_le_card_filter_of_pos
        (Statistics.bhThreshold (Fin m) q) (conformalPValue S dc dt)
        (by rwa [← Statistics.bhCount_def])
      rw [← Statistics.bhCount_def] at hle_filt
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk_pos hle_filt)
      rw [Finset.mem_filter] at hj₀
      have hτ_pos : 0 < Statistics.bhThreshold (Fin m) q kStar :=
        lt_of_lt_of_le (conformalPValue_pos S dc dt j₀) hj₀.2
      rw [Statistics.bhThreshold_def, Fintype.card_fin,
        div_pos_iff_of_pos_right (Nat.cast_pos.mpr hm)] at hτ_pos
      exact pos_of_mul_pos_left hτ_pos (Nat.cast_nonneg kStar)
    set B := bhPValSelection S q dc dt with hB_def
    have hcard_B : #B = kStar := by
      rw [hB_def, bhPValSelection_def, Statistics.card_bhRejectionSet hq_pos.le]
    have hB_ne : B.Nonempty := Finset.card_pos.mp (hcard_B ▸ hk_pos)
    let imgB := B.image fun j ↦ S (dt j).1 (dt j).2
    set sStar : ℝ := imgB.min' (hB_ne.image _) with hsStar_def
    obtain ⟨jStar, hjStarB, hjStarEq⟩ : ∃ jStar ∈ B, S (dt jStar).1 (dt jStar).2 = sStar := by
      rw [hsStar_def]; exact Finset.mem_image.mp (Finset.min'_mem imgB (hB_ne.image _))
    have hJ_sStar : gridTestAbove S dt sStar = B := by
      ext j
      simp only [gridTestAbove, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        rw [hB_def, mem_bhPValSelection_iff]
        have hp_jStar := ((mem_bhPValSelection_iff S q dc dt jStar).mp (hB_def ▸ hjStarB)).2
        refine ⟨hk_pos, ?_⟩
        have hle_p : conformalPValue S dc dt j ≤ conformalPValue S dc dt jStar := by
          simp only [conformalPValue_def]
          exact div_le_div_of_nonneg_right (by
            exact_mod_cast antitone_cpPartialCalib S dc (hjStarEq.symm ▸ hle)) (by positivity)
        exact hle_p.trans hp_jStar
      · intro hjB
        rw [hsStar_def]; exact Finset.min'_le imgB _ (Finset.mem_image_of_mem _ hjB)
    have hcond_sStar :
        (cpPartialCalib S dc sStar : ℝ) / max (cpPartialTest S dt sStar : ℝ) 1 *
          ((m : ℝ) / ((n : ℝ) + 1)) ≤ q := by
      have hk₁ : (1 : ℝ) ≤ (cpPartialTest S dt sStar : ℝ) := by
        change (1 : ℝ) ≤ (#(gridTestAbove S dt sStar) : ℝ)
        rw [hJ_sStar]; exact_mod_cast Finset.one_le_card.mpr hB_ne
      have hcard_eq : (cpPartialTest S dt sStar : ℝ) = (kStar : ℝ) := by
        change (#(gridTestAbove S dt sStar) : ℝ) = (kStar : ℝ)
        rw [hJ_sStar, hcard_B]
      rw [max_eq_left hk₁, hcard_eq]
      have hp_jStar := ((mem_bhPValSelection_iff S q dc dt jStar).mp (hB_def ▸ hjStarB)).2
      rw [Statistics.bhThreshold_def, Fintype.card_fin,
        le_div_iff₀ (Nat.cast_pos.mpr hm)] at hp_jStar
      have hk_posR : (0 : ℝ) < (kStar : ℝ) := Nat.cast_pos.mpr hk_pos
      rw [show (cpPartialCalib S dc sStar : ℝ) / (kStar : ℝ) * ((m : ℝ) / ((n : ℝ) + 1)) =
          conformalPValue S dc dt jStar * (m : ℝ) / (kStar : ℝ) by
        rw [← hjStarEq, conformalPValue_def, cpPartialCalib_def]; push_cast; ring]
      exact (div_le_iff₀ hk_posR).mpr hp_jStar
    have hstop_le_sStar :
        bhGridStopThreshold T₀ n m q (cpPartialCalib S dc) (cpPartialTest S dt) ≤
          (sStar : WithTop ℝ) := by
      rw [bhGridStopThreshold_def, ← hjStarEq]
      exact finiteThresholdInf_le_coe_of_mem (hT₀ jStar) (hjStarEq ▸ hcond_sStar)
    rw [bhGridStopThreshold_def] at hstop_le_sStar
    obtain ⟨t₀, _, hPt₀, ht₀_le_sStar, ht₀_eq⟩ :=
      exists_mem_le_of_finiteThresholdInf_le_coe hstop_le_sStar
    have hLHS : cpStopSelection S (bhGridStopThreshold T₀ n m q) dc dt = gridTestAbove S dt t₀ := by
      ext j
      simp only [mem_cpStopSelection_iff, bhGridStopThreshold_def, ← ht₀_eq, WithTop.coe_le_coe,
        gridTestAbove, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hLHS]
    have hsub : B ⊆ gridTestAbove S dt t₀ := by
      rw [← hJ_sStar]
      intro j hj
      simp only [gridTestAbove, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ht₀_le_sStar.trans hj
    have hcard_t₀ : #(gridTestAbove S dt t₀) ≤ #B :=
      (card_gridTestAbove_le_bhCount S q dc dt hm (hB_ne.mono hsub) hPt₀).trans_eq hcard_B.symm
    exact (Finset.eq_of_subset_of_card_le hsub hcard_t₀).symm

/-- When `pvalScorePool S dc dt ⊆ T₀`, the reference set of `bhGridStopThreshold T₀ n m q`
coincides with `bhPValRefSet`. -/
theorem cpGeneralRefSet_bhGridStopThreshold_eq (T₀ : Finset ℝ) (S : 𝒳 → ℝ → ℝ)
    (q : ℝ) (𝔖 : Set (Finset (Fin m))) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (hPool : pvalScorePool S dc dt ⊆ T₀)
    (j : Fin m) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    cpGeneralRefSet S (bhGridStopThreshold T₀ n m q) 𝔖 dc dt j k =
      bhPValRefSet S q 𝔖 dc dt j k := by
  have href := cpGeneralRefSet_eq_of_swapSelection T₀ S (bhGridStopThreshold T₀ n m q)
    (cpStopSelection_bhGridStopThreshold_eq T₀ S q) 𝔖 dc dt hPool j
  rcases hk with rfl | rfl
  · rw [← refSet_cpStopSelection_of_gt S (isAdaptedStopThreshold_bhGridStopThreshold T₀ n m q)
        𝔖 dc dt j (lt_add_one (dt j).2), href,
      refSet_bhPValSelection_of_gt S q 𝔖 dc dt j (lt_add_one (dt j).2)]
  · rw [← refSet_cpStopSelection_of_le S (isAdaptedStopThreshold_bhGridStopThreshold T₀ n m q)
        𝔖 dc dt j le_rfl, href,
      refSet_bhPValSelection_of_le S q 𝔖 dc dt j le_rfl]

/-- When `pvalScorePool S dc dt ⊆ T₀`, the prediction set of `bhGridStopThreshold T₀ n m q`
coincides with `bhPValPredictionSet`. -/
theorem cpGeneralPredictionSet_bhGridStopThreshold_eq (T₀ : Finset ℝ)
    (V S : 𝒳 → ℝ → ℝ) (q : ℝ) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ)
    (hPool : pvalScorePool S dc dt ⊆ T₀) (α : ℝ) (j : Fin m) :
    cpGeneralPredictionSet V S (bhGridStopThreshold T₀ n m q) 𝔖 dc dt α j =
      bhPValPredictionSet V S q 𝔖 dc dt α j := by
  ext y
  rw [mem_cpGeneralPredictionSet_iff, mem_bhPValPredictionSet_iff,
    cpGeneralRefSet_bhGridStopThreshold_eq T₀ S q 𝔖 dc dt hPool j (Or.inl rfl),
    cpGeneralRefSet_bhGridStopThreshold_eq T₀ S q 𝔖 dc dt hPool j (Or.inr rfl)]

end FixedGridInstantiation

/-! ### Non-degenerate joint-hypothesis witness -/

section Witness

/-- Non-degenerate joint-hypothesis witness (`n = 2, m = 2`) with `S(x, ·)` antitone, all four
selection scores pairwise distinct, nonempty selection, and distinct nonempty reference sets across
the two outcome regimes `y > c_{n+j}` and `y ≤ c_{n+j}`. -/
theorem exists_cpStopSelection_nontrivial_witness :
    ∃ (S : ℝ → ℝ → ℝ) (τ : (ℝ → ℕ) → (ℝ → ℕ) → WithTop ℝ)
      (𝔖 : Set (Finset (Fin 2))) (dc : Fin 2 → (ℝ × ℝ) × ℝ) (dt : Fin 2 → ℝ × ℝ),
      (∀ x : ℝ, Antitone (S x)) ∧
      IsAdaptedStopThreshold τ ∧
      Function.Injective (Sum.elim (fun i ↦ S (dc i).1.1 (dc i).1.2)
        (fun ℓ ↦ S (dt ℓ).1 (dt ℓ).2)) ∧
      (0 : Fin 2) ∈ cpStopSelection S τ dc dt ∧
      cpStopSelection S τ dc dt ∈ 𝔖 ∧
      (cpGeneralRefSet S τ 𝔖 dc dt 0 0).Nonempty ∧
      (cpGeneralRefSet S τ 𝔖 dc dt 0 1).Nonempty ∧
      cpGeneralRefSet S τ 𝔖 dc dt 0 0 ≠ cpGeneralRefSet S τ 𝔖 dc dt 0 1 := by
  classical
  let S : ℝ → ℝ → ℝ := fun x c ↦ x - c
  let T₀ : Finset ℝ := {1, 2, 3, 4}
  let τ := fixedGridStopThreshold T₀ 2 (1 / 2)
  let dc : Fin 2 → (ℝ × ℝ) × ℝ := ![((1, 0), -1), ((3, 0), 2)]
  let dt : Fin 2 → ℝ × ℝ := ![(2, 0), (4, 0)]
  have hS_anti : ∀ x : ℝ, Antitone (S x) := fun x _ _ h ↦ sub_le_sub_left h x
  have hInj : Function.Injective (Sum.elim (fun i ↦ S (dc i).1.1 (dc i).1.2)
      (fun ℓ ↦ S (dt ℓ).1 (dt ℓ).2)) := by
    rintro (a | a) (b | b) h
    · fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [S, dc] at h)
    · fin_cases a <;> fin_cases b <;> norm_num [S, dc, dt] at h
    · fin_cases a <;> fin_cases b <;> norm_num [S, dc, dt] at h
    · fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [S, dt] at h)
  have hT₀ : ∀ ℓ : Fin 2, S (dt ℓ).1 (dt ℓ).2 ∈ T₀ := by
    intro ℓ
    fin_cases ℓ <;> simp only [S, dt, T₀, Finset.mem_insert, Finset.mem_singleton] <;> norm_num
  have hsel : (0 : Fin 2) ∈ cpStopSelection S τ dc dt := by
    rw [cpStopSelection_fixedGridStopThreshold_eq T₀ S (1 / 2) dc dt hT₀,
      mem_fixedPValSelection_iff, conformalPValue_def]
    have hcard : #(@Finset.filter (Fin 2)
        (fun i ↦ S (dt 0).1 (dt 0).2 ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [@Finset.mem_filter (Fin 2) _ (Classical.decPred _) Finset.univ i] at hi
      fin_cases i <;> norm_num [S, dc, dt] at hi
    rw [hcard]; norm_num
  have hτ_le : ∀ (A B : ℝ → ℕ) (t : ℝ), t ∈ T₀ → (A t : ℝ) ≤ 1 / 2 * ((2 : ℝ) + 1) →
      τ A B ≤ (t : WithTop ℝ) := fun A B t ht hP ↦
    finiteThresholdInf_le_coe_of_mem ht hP
  have hcard1 : #(@Finset.filter (Fin 2)
      (fun i ↦ (1 : ℝ) ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) = 1 := by
    rw [show @Finset.filter (Fin 2)
        (fun i ↦ (1 : ℝ) ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ = {0} by
      ext i
      rw [@Finset.mem_filter (Fin 2) _ (Classical.decPred _) Finset.univ i,
        Finset.mem_singleton]
      fin_cases i
      · simp only [Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num [S, dc]⟩
      · simp only [Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by norm_num [dc] at h, fun h ↦ absurd h (by decide)⟩]
    rfl
  have h0_mem : (0 : Fin 2) ∈ cpGeneralRefSet S τ Set.univ dc dt 0 0 := by
    rw [mem_cpGeneralRefSet_iff]
    refine Or.inl ⟨by norm_num [dc], ?_, Set.mem_univ _⟩
    rw [cpAdjThreshold_def]
    refine (hτ_le _ _ 1 (by
        simp only [T₀, Finset.mem_insert, Finset.mem_singleton, true_or]) ?_).trans
      (WithTop.coe_le_coe.mpr (by norm_num [S, dc]))
    rw [cpAdjPartialCalib_def, hcard1]; norm_num
  have h1_mem_1 : (1 : Fin 2) ∈ cpGeneralRefSet S τ Set.univ dc dt 0 1 := by
    rw [mem_cpGeneralRefSet_iff]
    refine Or.inr ⟨by norm_num [dc], ?_, Set.mem_univ _⟩
    rw [cpAdjThreshold_def]
    refine (hτ_le _ _ 3 (by
        simp only [T₀, Finset.mem_insert, Finset.mem_singleton]; norm_num) ?_).trans
      (WithTop.coe_le_coe.mpr (by norm_num [S, dc]))
    have hcard : #(@Finset.filter (Fin 2)
        (fun i ↦ (3 : ℝ) ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [@Finset.mem_filter (Fin 2) _ (Classical.decPred _) Finset.univ i] at hi
      fin_cases i <;> norm_num [S, dc] at hi
    have h3not : ¬((3 : ℝ) ≤ S (dt 0).1 (dt 0).2) := by norm_num [S, dt]
    rw [cpAdjPartialCalib_def, hcard, ite_eq_right_iff.mpr fun h ↦ False.elim (h3not h)]
    norm_num
  have h0_not_mem_1 : (0 : Fin 2) ∉ cpGeneralRefSet S τ Set.univ dc dt 0 1 := by
    rw [mem_cpGeneralRefSet_iff]
    rintro (⟨_, hth, _⟩ | ⟨hlt, _⟩)
    · rw [cpAdjThreshold_def] at hth
      dsimp only [τ] at hth
      rw [fixedGridStopThreshold_def] at hth
      obtain ⟨t₀, ht₀, hPt₀, ht₀1, _⟩ := exists_mem_le_of_finiteThresholdInf_le_coe hth
      have ht₀_eq : t₀ = 1 := by
        have hS0 : S (dc 0).1.1 (dc 0).1.2 = 1 := by norm_num [S, dc]
        have ht₀_le : t₀ ≤ 1 := hS0 ▸ ht₀1
        simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at ht₀
        rcases ht₀ with rfl | rfl | rfl | rfl
        · rfl
        all_goals linarith [ht₀_le]
      subst ht₀_eq
      have h1le2 : (1 : ℝ) ≤ S (dt 0).1 (dt 0).2 := by norm_num [S, dt]
      rw [cpAdjPartialCalib_def, hcard1, ite_eq_left_iff.mpr fun h ↦ False.elim (h h1le2)]
        at hPt₀
      norm_num at hPt₀
    · norm_num [dc] at hlt
  have hneq : cpGeneralRefSet S τ Set.univ dc dt 0 0 ≠ cpGeneralRefSet S τ Set.univ dc dt 0 1 :=
    fun heq ↦ h0_not_mem_1 (heq ▸ h0_mem)
  exact ⟨S, τ, Set.univ, dc, dt, hS_anti,
    isAdaptedStopThreshold_fixedGridStopThreshold T₀ 2 (1 / 2), hInj, hsel, Set.mem_univ _,
    ⟨0, h0_mem⟩, ⟨1, h1_mem_1⟩, hneq⟩

end Witness

end Papers.arxiv_2403_03868
