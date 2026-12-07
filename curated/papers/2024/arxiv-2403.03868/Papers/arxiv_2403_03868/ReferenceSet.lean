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

public import Papers.arxiv_2403_03868.EmpiricalQuantile
public import TauCeti.Probability.Exchangeability.Family

/-!
# JOMI Reference Sets, Mondrian Reduction, and Conditional Exchangeability

Formalization of the core constructions of Section 3 (`general.tex`), Appendix A.2
(`appendix.tex:104-160`), and shared selection primitives of Section 4 (`implementation.tex`) of
Jin and Ren, *Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage*
(`arXiv:2403.03868v3`), under standard Lean axioms:

1. **Swap operations, reference sets, and JOMI prediction sets**:
   - Calibration-permutation invariance `IsCalibPermInvariant`, swapped datasets `swapCalib` and
     `swapTest` (`general.tex:100-119`), swapped selection `swapSelection`,
     reference set `refSet`, vanilla split conformal prediction set
     `scpPredictionSet`, deterministic JOMI prediction set
     `jomiPredictionSet`, and randomized JOMI prediction set
     `jomiRandPredictionSet`.
2. **Connection to Mondrian Conformal Prediction** (`\label{app:MCP}`, `appendix.tex:104-160`):
   - `mcpRefSet` and `mcpPredictionSet`, proving that for `m = 1` and a
     permutation-equivariant binary classifier whose test label depends on the test covariate and
     calibration pairs, the JOMI reference set and prediction set coincide with MCP.
3. **Conditional exchangeability and conformal p-value primitives**:
   - Conditional exchangeability `IsCondExchangeableAt` (`general.tex:249-250`) with a bridge from
     `TauCeti.Probability.ExchangeableFamily`.
   - Conformal p-values `conformalPValue` and calibration-permutation
     invariance `conformalPValue_comp_perm`.

## Main declarations

- `Papers.arxiv_2403_03868.IsCalibPermInvariant`
- `Papers.arxiv_2403_03868.scpPredictionSet`
- `Papers.arxiv_2403_03868.swapCalib`
- `Papers.arxiv_2403_03868.swapTest`
- `Papers.arxiv_2403_03868.swapSelection`
- `Papers.arxiv_2403_03868.refSet`
- `Papers.arxiv_2403_03868.jomiPredictionSet`
- `Papers.arxiv_2403_03868.jomiRandStat`
- `Papers.arxiv_2403_03868.jomiRandPredictionSet`
- `Papers.arxiv_2403_03868.mcpRefSet`
- `Papers.arxiv_2403_03868.mcpPredictionSet`
- `Papers.arxiv_2403_03868.refSet_eq_mcpRefSet`
- `Papers.arxiv_2403_03868.jomiPredictionSet_eq_mcpPredictionSet`
- `Papers.arxiv_2403_03868.IsCondExchangeableAt`
- `Papers.arxiv_2403_03868.conformalPValue`

## Source correspondence

- `\label{eq:vanilla_conformal}` (`general.tex:29-32`): `scpPredictionSet`.
- `\label{fig:swap}` (`general.tex:100-190`): `swapCalib`, `swapTest`, `swapSelection`.
- `\label{eq:def_hat_Rj}` (`general.tex:201-204`): `refSet`.
- `\label{eq:PI_cond}` (`general.tex:213-216`): `jomiPredictionSet`.
- `\label{eq:PI_cond_rand}` (`general.tex:223-230`): `jomiRandStat`, `jomiRandPredictionSet`.
- `\label{app:MCP}`, `\label{eq:mcp_ref_set}` (`appendix.tex:104-160`): `mcpRefSet`,
  `mcpPredictionSet`, `refSet_eq_mcpRefSet`, `jomiPredictionSet_eq_mcpPredictionSet`.
- `general.tex:248-250`: `IsCalibPermInvariant`, `IsCondExchangeableAt`.
- `\label{eq:iid_conf_pval}` (`implementation.tex:200-207`): `conformalPValue`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2403_03868

/-! ### Swap operations, reference sets, and JOMI prediction sets -/

section JOMIConstructions

variable {𝒳 𝒴 : Type*} {n m : ℕ}

/-- **Calibration-permutation invariance** (`general.tex:299`): a selection rule
`S(D_calib, D_test)` is invariant to permutations of `D_calib`. -/
@[expose] def IsCalibPermInvariant (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳),
    S (dc ∘ σ) dt = S dc dt

theorem isCalibPermInvariant_def (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) :
    IsCalibPermInvariant S =
      (∀ (σ : Equiv.Perm (Fin n)) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳),
        S (dc ∘ σ) dt = S dc dt) := rfl

@[simp, grind =]
theorem isCalibPermInvariant_iff (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) :
    IsCalibPermInvariant S ↔
      ∀ (σ : Equiv.Perm (Fin n)) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳),
        S (dc ∘ σ) dt = S dc dt := Iff.rfl

/-- **Split conformal prediction set** (`\label{eq:vanilla_conformal}`, `general.tex:28-31`):
`Ĉ_{α,n+j}^{SCP} = {y ∈ 𝒴 : V(X_{n+j}, y) ≤ Quantile(1 - α; {V_i}_{i=1}^n ∪ {+∞})}`. -/
@[expose] def scpPredictionSet (V : 𝒳 → 𝒴 → ℝ) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) : Set 𝒴 :=
  {y : 𝒴 | (V (dt j) y : EReal) ≤
    augmentedQuantile (1 - α) Finset.univ (fun i : Fin n ↦ V (dc i).1 (dc i).2)}

theorem scpPredictionSet_def (V : 𝒳 → 𝒴 → ℝ) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) :
    scpPredictionSet V dc dt α j =
      {y : 𝒴 | (V (dt j) y : EReal) ≤
        augmentedQuantile (1 - α) Finset.univ (fun i : Fin n ↦ V (dc i).1 (dc i).2)} := rfl

@[simp, grind =]
theorem mem_scpPredictionSet_iff (V : 𝒳 → 𝒴 → ℝ) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) (y : 𝒴) :
    y ∈ scpPredictionSet V dc dt α j ↔
      (V (dt j) y : EReal) ≤
        augmentedQuantile (1 - α) Finset.univ (fun i : Fin n ↦ V (dc i).1 (dc i).2) := Iff.rfl

/-- **Swapped calibration dataset** `D_calib^{swap(i,j)}(y)` (`general.tex:102, 107-111`):
replaces calibration unit `i` with `(X_{n+j}, y)` while keeping all other
calibration units unchanged. -/
@[expose] def swapCalib (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m)
    (y : 𝒴) : Fin n → 𝒳 × 𝒴 :=
  Function.update dc i (dt j, y)

theorem swapCalib_def (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m)
    (y : 𝒴) :
    swapCalib dc dt i j y = Function.update dc i (dt j, y) := rfl

@[simp, grind =]
theorem swapCalib_self (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m)
    (y : 𝒴) :
    swapCalib dc dt i j y i = (dt j, y) := by
  simp [swapCalib_def]

theorem swapCalib_of_ne (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) {i k : Fin n} (j : Fin m)
    (y : 𝒴) (hk : k ≠ i) :
    swapCalib dc dt i j y k = dc k := by
  simp [swapCalib_def, hk]

/-- **Swapped test covariates** `D_test^{swap(i,j)}` (`general.tex:103, 113-117`): replaces test
covariate `j` with `X_i` while keeping all other test covariates
unchanged. -/
@[expose] def swapTest (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) :
    Fin m → 𝒳 :=
  Function.update dt j (dc i).1

theorem swapTest_def (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) :
    swapTest dc dt i j = Function.update dt j (dc i).1 := rfl

@[simp, grind =]
theorem swapTest_self (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) :
    swapTest dc dt i j j = (dc i).1 := by
  simp [swapTest_def]

theorem swapTest_of_ne (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) {j ℓ : Fin m}
    (hℓ : ℓ ≠ j) :
    swapTest dc dt i j ℓ = dt ℓ := by
  simp [swapTest_def, hℓ]

/-- **Swapped selection set** `Ŝ^{swap(i,j)}(y) = S(D_calib^{swap(i,j)}(y), D_test^{swap(i,j)})`
(`general.tex:193-196`). -/
@[expose] def swapSelection (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) (y : 𝒴) : Finset (Fin m) :=
  S (swapCalib dc dt i j y) (swapTest dc dt i j)

theorem swapSelection_def (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n) (j : Fin m) (y : 𝒴) :
    swapSelection S dc dt i j y = S (swapCalib dc dt i j y) (swapTest dc dt i j) := rfl

/-- **JOMI reference set** `R̂_{n+j}(y)` (`\label{eq:def_hat_Rj}`, `general.tex:199-202`): the set
of calibration indices `i ∈ [n]` such that after swapping unit `i` with test unit `n + j` at
hypothesized outcome `y`, test unit `j` is selected and the swapped selection set belongs to the
taxonomy `𝔖`. -/
@[expose] noncomputable def refSet (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (j : Fin m) (y : 𝒴) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun i ↦ j ∈ swapSelection S dc dt i j y ∧ swapSelection S dc dt i j y ∈ 𝔖)
    (Classical.decPred _) Finset.univ

theorem refSet_def (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (j : Fin m) (y : 𝒴) :
    refSet S 𝔖 dc dt j y =
      @Finset.filter (Fin n)
        (fun i ↦ j ∈ swapSelection S dc dt i j y ∧ swapSelection S dc dt i j y ∈ 𝔖)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_refSet_iff (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (j : Fin m) (y : 𝒴) (i : Fin n) :
    i ∈ refSet S 𝔖 dc dt j y ↔
      j ∈ swapSelection S dc dt i j y ∧ swapSelection S dc dt i j y ∈ 𝔖 := by
  simp [refSet_def]

/-- **Deterministic JOMI prediction set** `Ĉ_{α,n+j}` (`\label{eq:PI_cond}`,
`general.tex:211-214`):
`{y ∈ 𝒴 : V(X_{n+j}, y) ≤ Quantile(1 - α; {V_i}_{i ∈ R̂_{n+j}(y)} ∪ {+∞})}`. -/
@[expose] def jomiPredictionSet (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) : Set 𝒴 :=
  {y : 𝒴 | (V (dt j) y : EReal) ≤
    augmentedQuantile (1 - α) (refSet S 𝔖 dc dt j y) (fun i : Fin n ↦ V (dc i).1 (dc i).2)}

theorem jomiPredictionSet_def (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) :
    jomiPredictionSet V S 𝔖 dc dt α j =
      {y : 𝒴 | (V (dt j) y : EReal) ≤
        augmentedQuantile (1 - α) (refSet S 𝔖 dc dt j y)
          (fun i : Fin n ↦ V (dc i).1 (dc i).2)} := rfl

@[simp, grind =]
theorem mem_jomiPredictionSet_iff (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) (y : 𝒴) :
    y ∈ jomiPredictionSet V S 𝔖 dc dt α j ↔
      (V (dt j) y : EReal) ≤
        augmentedQuantile (1 - α) (refSet S 𝔖 dc dt j y)
          (fun i : Fin n ↦ V (dc i).1 (dc i).2) := Iff.rfl

/-- Rank characterization of membership in `jomiPredictionSet` when `α ∈ [0, 1)`. -/
theorem mem_jomiPredictionSet_iff_lt_mul (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : Fin m) (y : 𝒴) :
    y ∈ jomiPredictionSet V S 𝔖 dc dt α j ↔
      ((by classical exact
        #((refSet S 𝔖 dc dt j y).filter fun i ↦ V (dc i).1 (dc i).2 < V (dt j) y) : ℕ) : ℝ) <
        (1 - α) * ((#(refSet S 𝔖 dc dt j y) + 1 : ℕ) : ℝ) := by
  rw [mem_jomiPredictionSet_iff]
  exact coe_le_augmentedQuantile_iff (q := 1 - α) (by linarith) (by linarith)
    (refSet S 𝔖 dc dt j y) (fun i : Fin n ↦ V (dc i).1 (dc i).2) (V (dt j) y)

/-- **Randomized JOMI tie-breaking statistic** (`\label{eq:PI_cond_rand}`, `general.tex:221-228`):
normalized strict-exceedance count plus `u`-weighted tie count over `refSet`. -/
@[expose] noncomputable def jomiRandStat (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (j : Fin m) (u : ℝ) (y : 𝒴) : ℝ :=
  (((#(@Finset.filter (Fin n) (fun i ↦ V (dt j) y < V (dc i).1 (dc i).2)
      (Classical.decPred _) (refSet S 𝔖 dc dt j y)) : ℝ) +
    u * (1 + (#(@Finset.filter (Fin n) (fun i ↦ V (dt j) y = V (dc i).1 (dc i).2)
      (Classical.decPred _) (refSet S 𝔖 dc dt j y)) : ℝ))) /
    (1 + (#(refSet S 𝔖 dc dt j y) : ℝ)))

theorem jomiRandStat_def (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (j : Fin m) (u : ℝ) (y : 𝒴) :
    jomiRandStat V S 𝔖 dc dt j u y =
      (((#(@Finset.filter (Fin n) (fun i ↦ V (dt j) y < V (dc i).1 (dc i).2)
          (Classical.decPred _) (refSet S 𝔖 dc dt j y)) : ℝ) +
        u * (1 + (#(@Finset.filter (Fin n) (fun i ↦ V (dt j) y = V (dc i).1 (dc i).2)
          (Classical.decPred _) (refSet S 𝔖 dc dt j y)) : ℝ))) /
        (1 + (#(refSet S 𝔖 dc dt j y) : ℝ))) := rfl

/-- **Randomized JOMI prediction set** `Ĉ_{α,n+j}^{rand}` (`\label{eq:PI_cond_rand}`,
`general.tex:221-228`). -/
@[expose] def jomiRandPredictionSet (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) (u : ℝ) : Set 𝒴 :=
  {y : 𝒴 | jomiRandStat V S 𝔖 dc dt j u y ≤ 1 - α}

theorem jomiRandPredictionSet_def (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) (u : ℝ) :
    jomiRandPredictionSet V S 𝔖 dc dt α j u =
      {y : 𝒴 | jomiRandStat V S 𝔖 dc dt j u y ≤ 1 - α} := rfl

@[simp, grind =]
theorem mem_jomiRandPredictionSet_iff (V : 𝒳 → 𝒴 → ℝ)
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (dt : Fin m → 𝒳)
    (α : ℝ) (j : Fin m) (u : ℝ) (y : 𝒴) :
    y ∈ jomiRandPredictionSet V S 𝔖 dc dt α j u ↔
      jomiRandStat V S 𝔖 dc dt j u y ≤ 1 - α := Iff.rfl

end JOMIConstructions

/-! ### Appendix A.2: Reduction to Mondrian Conformal Prediction (`appendix.tex:104-160`) -/

section MondrianReduction

variable {𝒳 𝒴 : Type*} {n : ℕ}

/-- **Mondrian Conformal Prediction reference set** `\tilde{\mathcal{R}}(y)`
(`\label{eq:mcp_ref_set}`, `appendix.tex:128-131`) for `m = 1` test unit and target category
`k`. -/
@[expose] noncomputable def mcpRefSet {Κ : Type*}
    (K : (Fin (n + 1) → 𝒳 × 𝒴) → Fin (n + 1) → Κ)
    (k : Κ) (dc : Fin n → 𝒳 × 𝒴) (xTest : 𝒳) (y : 𝒴) : Finset (Fin n) :=
  @Finset.filter (Fin n)
    (fun i ↦ K (Fin.snoc dc (xTest, y)) (Fin.castSucc i) = k)
    (Classical.decPred _) Finset.univ

theorem mcpRefSet_def {Κ : Type*} (K : (Fin (n + 1) → 𝒳 × 𝒴) → Fin (n + 1) → Κ)
    (k : Κ) (dc : Fin n → 𝒳 × 𝒴) (xTest : 𝒳) (y : 𝒴) :
    mcpRefSet K k dc xTest y =
      @Finset.filter (Fin n)
        (fun i ↦ K (Fin.snoc dc (xTest, y)) (Fin.castSucc i) = k)
        (Classical.decPred _) Finset.univ := rfl

/-- **Mondrian Conformal Prediction set** `Ĉ_{α,n+1}^{MCP}` (`appendix.tex:133-136`). -/
@[expose] def mcpPredictionSet {Κ : Type*} (V : 𝒳 → 𝒴 → ℝ)
    (K : (Fin (n + 1) → 𝒳 × 𝒴) → Fin (n + 1) → Κ) (k : Κ)
    (dc : Fin n → 𝒳 × 𝒴) (xTest : 𝒳) (α : ℝ) : Set 𝒴 :=
  {y : 𝒴 | (V xTest y : EReal) ≤
    augmentedQuantile (1 - α) (mcpRefSet K k dc xTest y)
      (fun i : Fin n ↦ V (dc i).1 (dc i).2)}

theorem mcpPredictionSet_def {Κ : Type*} (V : 𝒳 → 𝒴 → ℝ)
    (K : (Fin (n + 1) → 𝒳 × 𝒴) → Fin (n + 1) → Κ) (k : Κ)
    (dc : Fin n → 𝒳 × 𝒴) (xTest : 𝒳) (α : ℝ) :
    mcpPredictionSet V K k dc xTest α =
      {y : 𝒴 | (V xTest y : EReal) ≤
        augmentedQuantile (1 - α) (mcpRefSet K k dc xTest y)
          (fun i : Fin n ↦ V (dc i).1 (dc i).2)} := rfl

/-- **Appendix A.2** (`\label{app:MCP}`, `appendix.tex:138-150`): when `m = 1` and `K` is a binary
classifier equivariant under all permutations of `Fin (n + 1)` whose test label `K(d, (x, y))_{n+1}`
is determined by `(d, x)` via the selection rule `S(d, x) = {0}` iff the test unit receives label
`true`, the JOMI reference set `refSet S Set.univ dc dt 0 y` coincides identically with
`mcpRefSet K true dc (dt 0) y`. -/
theorem refSet_eq_mcpRefSet
    (K : (Fin (n + 1) → 𝒳 × 𝒴) → Fin (n + 1) → Bool)
    (hEquiv : ∀ (π : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → 𝒳 × 𝒴) (idx : Fin (n + 1)),
      K (z ∘ π) idx = K z (π idx))
    (S : (Fin n → 𝒳 × 𝒴) → (Fin 1 → 𝒳) → Finset (Fin 1))
    (hSel : ∀ (dc : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴),
      (0 : Fin 1) ∈ S dc (fun _ ↦ x) ↔ K (Fin.snoc dc (x, y)) (Fin.last n) = true)
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin 1 → 𝒳) (y : 𝒴) :
    refSet S Set.univ dc dt 0 y = mcpRefSet K true dc (dt 0) y := by
  ext i
  simp only [mem_refSet_iff, Set.mem_univ, and_true, swapSelection_def, mcpRefSet_def,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hdt : swapTest dc dt i 0 = fun _ : Fin 1 ↦ (dc i).1 := by
    ext ℓ
    rw [Subsingleton.elim ℓ 0, swapTest_self]
  rw [hdt, hSel (swapCalib dc dt i 0 y) (dc i).1 (dc i).2]
  let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.castSucc i) (Fin.last n)
  have hsnoc : Fin.snoc (swapCalib dc dt i 0 y) (dc i) = Fin.snoc dc (dt 0, y) ∘ π := by
    funext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [π]
    · by_cases hji : j = i
      · subst hji
        simp [π]
      · have hne1 : Fin.castSucc j ≠ Fin.castSucc i := Fin.castSucc_injective n |>.ne hji
        have hne2 : Fin.castSucc j ≠ Fin.last n := Fin.castSucc_ne_last j
        simp [π, Equiv.swap_apply_of_ne_of_ne hne1 hne2, swapCalib_of_ne dc dt 0 y hji]
  rw [hsnoc, hEquiv π _ (Fin.last n)]
  simp [π]

/-- Under the conditions of Appendix A.2, the JOMI prediction set coincides with
the Mondrian Conformal Prediction set. -/
theorem jomiPredictionSet_eq_mcpPredictionSet (V : 𝒳 → 𝒴 → ℝ)
    (K : (Fin (n + 1) → 𝒳 × 𝒴) → Fin (n + 1) → Bool)
    (hEquiv : ∀ (π : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → 𝒳 × 𝒴) (idx : Fin (n + 1)),
      K (z ∘ π) idx = K z (π idx))
    (S : (Fin n → 𝒳 × 𝒴) → (Fin 1 → 𝒳) → Finset (Fin 1))
    (hSel : ∀ (dc : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴),
      (0 : Fin 1) ∈ S dc (fun _ ↦ x) ↔ K (Fin.snoc dc (x, y)) (Fin.last n) = true)
    (dc : Fin n → 𝒳 × 𝒴) (dt : Fin 1 → 𝒳) (α : ℝ) :
    jomiPredictionSet V S Set.univ dc dt α 0 = mcpPredictionSet V K true dc (dt 0) α := by
  ext y
  simp [jomiPredictionSet_def, mcpPredictionSet_def, refSet_eq_mcpRefSet K hEquiv S hSel dc dt y]

end MondrianReduction

/-! ### Conditional exchangeability and shared Section 4.2 conformal p-value primitives -/

section SharedPrimitives

variable {Ω 𝒳 𝒴 : Type*} {n m : ℕ}

/-- Augmented calibration-plus-test tuple `(Z_1, ..., Z_n, Z_{n+j}) : Fin (n + 1) → 𝒳 × 𝒴`
(`intro.tex:365-366`, `appendix.tex:282-286`). -/
@[expose] def augmentedTuple (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m) :
    Fin (n + 1) → 𝒳 × 𝒴 :=
  Fin.snoc dc (zt j)

theorem augmentedTuple_def (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m) :
    augmentedTuple dc zt j = Fin.snoc dc (zt j) := rfl

@[simp]
theorem augmentedTuple_castSucc (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m)
    (i : Fin n) :
    augmentedTuple dc zt j (Fin.castSucc i) = dc i := by
  simp [augmentedTuple_def]

@[simp]
theorem augmentedTuple_last (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m) :
    augmentedTuple dc zt j (Fin.last n) = zt j := by
  simp [augmentedTuple_def]

/-- Remaining test covariates `D_j^c = {X_{n+ℓ}}_{ℓ ∈ [m] \ {j}}` (`intro.tex:367-368`,
`appendix.tex:283`). -/
@[expose] def otherTestCovariates (zt : Fin m → 𝒳 × 𝒴) (j : Fin m) :
    {ℓ : Fin m // ℓ ≠ j} → 𝒳 :=
  fun ℓ ↦ (zt ℓ.1).1

theorem otherTestCovariates_def (zt : Fin m → 𝒳 × 𝒴) (j : Fin m) :
    otherTestCovariates zt j = fun ℓ : {ℓ : Fin m // ℓ ≠ j} ↦ (zt ℓ.1).1 := rfl

/-- **Conditional exchangeability** of `{Z_1, ..., Z_n, Z_{n+j}}` given
`{X_{n+ℓ}}_{ℓ ∈ [m] \ {j}}` (`general.tex:300-301`): every permutation `σ` of `Fin (n + 1)`
preserves the joint law of `(Z_1, ..., Z_n, Z_{n+j})` together with `D_j^c` under `μ`. -/
@[expose] def IsCondExchangeableAt [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Ω) (Zcalib : Fin n → Ω → 𝒳 × 𝒴) (Ztest : Fin m → Ω → 𝒳 × 𝒴)
    (j : Fin m) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n + 1)),
    μ.map (fun ω ↦
      (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ σ,
        otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) =
    μ.map (fun ω ↦
      (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j,
        otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j))

theorem isCondExchangeableAt_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Ω) (Zcalib : Fin n → Ω → 𝒳 × 𝒴) (Ztest : Fin m → Ω → 𝒳 × 𝒴)
    (j : Fin m) :
    IsCondExchangeableAt μ Zcalib Ztest j =
      (∀ σ : Equiv.Perm (Fin (n + 1)),
        μ.map (fun ω ↦
          (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ σ,
            otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) =
        μ.map (fun ω ↦
          (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j,
            otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j))) := rfl

@[simp, grind =]
theorem isCondExchangeableAt_iff [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Ω) (Zcalib : Fin n → Ω → 𝒳 × 𝒴) (Ztest : Fin m → Ω → 𝒳 × 𝒴)
    (j : Fin m) :
    IsCondExchangeableAt μ Zcalib Ztest j ↔
      ∀ σ : Equiv.Perm (Fin (n + 1)),
        μ.map (fun ω ↦
          (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ σ,
            otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) =
        μ.map (fun ω ↦
          (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j,
            otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) := Iff.rfl

/-- Full exchangeability (`TauCeti.Probability.ExchangeableFamily`) of the joint calibration and
test sample `Fin n ⊕ Fin m → Ω → 𝒳 × 𝒴` implies `IsCondExchangeableAt` for every test unit
`j : Fin m`. -/
theorem IsCondExchangeableAt.of_exchangeableFamily [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴}
    (hMeasC : ∀ i : Fin n, AEMeasurable (Zcalib i) μ)
    (hMeasT : ∀ ℓ : Fin m, AEMeasurable (Ztest ℓ) μ)
    (hExch : TauCeti.Probability.ExchangeableFamily μ (Sum.elim Zcalib Ztest))
    (j : Fin m) :
    IsCondExchangeableAt μ Zcalib Ztest j := by
  intro σ
  let κ := Fin (n + 1) ⊕ {ℓ : Fin m // ℓ ≠ j}
  let e : κ → Fin n ⊕ Fin m := fun x ↦
    match x with
    | Sum.inl k => Fin.lastCases (Sum.inr j) (fun i ↦ Sum.inl i) k
    | Sum.inr ℓ => Sum.inr ℓ.1
  have he : Function.Injective e := by
    rintro (k₁ | ℓ₁) (k₂ | ℓ₂) h
    · revert h
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) k₁ <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) k₂
      · intro _
        rfl
      · intro h'
        simp only [e, Fin.lastCases_last, Fin.lastCases_castSucc] at h'
        exact nomatch h'
      · intro h'
        simp only [e, Fin.lastCases_last, Fin.lastCases_castSucc] at h'
        exact nomatch h'
      · intro h'
        simp only [e, Fin.lastCases_castSucc, Sum.inl.injEq] at h'
        exact congrArg Sum.inl (congrArg Fin.castSucc h')
    · revert h
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) k₁
      · intro h'
        simp only [e, Fin.lastCases_last, Sum.inr.injEq] at h'
        exact False.elim (ℓ₂.2 h'.symm)
      · intro h'
        simp only [e, Fin.lastCases_castSucc] at h'
        exact nomatch h'
    · revert h
      refine Fin.lastCases ?_ (fun i₂ ↦ ?_) k₂
      · intro h'
        simp only [e, Fin.lastCases_last, Sum.inr.injEq] at h'
        exact False.elim (ℓ₁.2 h')
      · intro h'
        simp only [e, Fin.lastCases_castSucc] at h'
        exact nomatch h'
    · simp only [e, Sum.inr.injEq] at h
      exact congrArg Sum.inr (Subtype.ext h)
  let eσ : κ → Fin n ⊕ Fin m := e ∘ Equiv.sumCongr σ (Equiv.refl _)
  have heσ : Function.Injective eσ :=
    he.comp (Equiv.sumCongr σ (Equiv.refl _)).injective
  have hMeasAll : ∀ idx : Fin n ⊕ Fin m, AEMeasurable (Sum.elim Zcalib Ztest idx) μ := by
    rintro (i | ℓ)
    · exact hMeasC i
    · exact hMeasT ℓ
  have hmap := hExch.map_eq_of_injective hMeasAll heσ he
  let proj : (κ → 𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳) :=
    fun f ↦ (fun k ↦ f (Sum.inl k), fun ℓ ↦ (f (Sum.inr ℓ)).1)
  have hproj : Measurable proj := by
    refine Measurable.prodMk ?_ ?_
    · exact Measurable.of_eval fun k ↦ measurable_pi_apply (Sum.inl k)
    · exact Measurable.of_eval fun ℓ ↦ measurable_fst.comp (measurable_pi_apply (Sum.inr ℓ))
  have hL :
      (μ.map (fun ω (x : κ) ↦ Sum.elim Zcalib Ztest (eσ x) ω)).map proj =
        μ.map (fun ω ↦
          (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ σ,
            otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      (AEMeasurable.of_eval fun x ↦ hMeasAll (eσ x))]
    refine congrArg μ.map (funext fun ω ↦ Prod.ext (funext fun k ↦ ?_) rfl)
    simp only [Function.comp_apply, proj, eσ, Equiv.sumCongr_apply, Sum.map_inl, e]
    exact Fin.lastCases (by simp) (fun i ↦ by simp) (σ k)
  have hR :
      (μ.map (fun ω (x : κ) ↦ Sum.elim Zcalib Ztest (e x) ω)).map proj =
        μ.map (fun ω ↦
          (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j,
            otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      (AEMeasurable.of_eval fun x ↦ hMeasAll (e x))]
    refine congrArg μ.map (funext fun ω ↦ Prod.ext (funext fun k ↦ ?_) rfl)
    simp only [Function.comp_apply, proj, e]
    exact Fin.lastCases (by simp) (fun i ↦ by simp) k
  rw [← hL, ← hR, hmap]

/-- **Conformal p-value** `p_j` (`\label{eq:iid_conf_pval}`, `implementation.tex:200-207`) for
testing `H_{j,0} : Y_{n+j} ≤ c_{n+j}` with selection score function `S : 𝒳 → ℝ → ℝ`, calibration
tuples `((X_i, c_i), Y_i)`, and test covariate-threshold pairs `(X_{n+j}, c_{n+j})`:
`p_j = (1 + ∑_{i ∈ [n]} 1{Ŝ_i ≥ Ŝ_{n+j}, Y_i ≤ c_i}) / (n + 1)` where `Ŝ_k = S(X_k, c_k)`. -/
@[expose] noncomputable def conformalPValue (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) : ℝ :=
  (1 + (#(@Finset.filter (Fin n)
      (fun i ↦ S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
      (Classical.decPred _) Finset.univ) : ℝ)) /
    ((n : ℝ) + 1)

theorem conformalPValue_def (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    conformalPValue S dc dt j =
      (1 + (#(@Finset.filter (Fin n)
          (fun i ↦ S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) : ℝ)) /
        ((n : ℝ) + 1) := rfl

/-- Every conformal p-value `p_j` is strictly positive (`p_j ≥ 1 / (n + 1) > 0`). -/
theorem conformalPValue_pos (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    0 < conformalPValue S dc dt j := by
  rw [conformalPValue_def]
  positivity

/-- Every conformal p-value `p_j` is bounded above by `1`. -/
theorem conformalPValue_le_one (S : 𝒳 → ℝ → ℝ) (dc : Fin n → (𝒳 × ℝ) × ℝ)
    (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    conformalPValue S dc dt j ≤ 1 := by
  rw [conformalPValue_def, div_le_one (by positivity)]
  have hle :
      (#(@Finset.filter (Fin n)
        (fun i ↦ S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
        (Classical.decPred _) Finset.univ) : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  linarith

/-- `conformalPValue` is invariant under permutations of the calibration dataset `dc`. -/
theorem conformalPValue_comp_perm (S : 𝒳 → ℝ → ℝ) (σ : Equiv.Perm (Fin n))
    (dc : Fin n → (𝒳 × ℝ) × ℝ) (dt : Fin m → 𝒳 × ℝ) (j : Fin m) :
    conformalPValue S (dc ∘ σ) dt j = conformalPValue S dc dt j := by
  rw [conformalPValue_def, conformalPValue_def]
  have hcard :
      #(@Finset.filter (Fin n)
          (fun i ↦ S (dt j).1 (dt j).2 ≤ S ((dc ∘ σ) i).1.1 ((dc ∘ σ) i).1.2 ∧
            ((dc ∘ σ) i).2 ≤ ((dc ∘ σ) i).1.2)
          (Classical.decPred _) Finset.univ) =
        #(@Finset.filter (Fin n)
          (fun i ↦ S (dt j).1 (dt j).2 ≤ S (dc i).1.1 (dc i).1.2 ∧ (dc i).2 ≤ (dc i).1.2)
          (Classical.decPred _) Finset.univ) := by
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨σ.symm k, by simp [hk], σ.apply_symm_apply k⟩
  rw [hcard]

end SharedPrimitives

end Papers.arxiv_2403_03868
