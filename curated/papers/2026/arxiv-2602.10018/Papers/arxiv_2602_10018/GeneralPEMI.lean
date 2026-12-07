module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2602_10018.PEMICore

/-!
# Online Selective Conformal Prediction: Warm-Up, PEMI Procedure, JOMI Reduction, and Validity

Formalizes Assumption 1 (`intro.tex`), full and asymmetric permutation conformal prediction
(`method.tex` §2.1), PEMI selection-rule lifting and repaired JOMI reduction (§2.2, Remark
`\label{rm:connection_jomi}`), and Theorem `\label{thm: general scc}` (finite-sample SCC on
`prefixLaw` and `μ` for full-group and Monte Carlo PEMI).

## Main declarations

- `ExchangeableDataProcess`, `IsDatasetSymmetricScore`, `fcpPValue`, `fcpPredictionSet`,
  `permPValue`, `permPredictionSet`, `permPValue_eq_fcpPValue_of_symmetric`,
  `permPredictionSet_coverage`, `fcpPredictionSet_coverage`
- `liftSelectionRule`, `IsTrainingSymmetric`, `jomiRefSet`, `jomiPredictionSet`,
  `pemiRefFull_eq_jomi_repaired`, `pemiPValueFull_eq_jomi`, `pemiDetSetFull_eq_jomi`
- `pemi_perm_exchangeable`, `thm_general_scc_full_det`, `thm_general_scc_full_rand`,
  `thm_general_scc_mc_det`, `thm_general_scc_mc_rand` (and `*_prefixLaw` versions)

## Source correspondence

- `intro.tex:23-25`: Assumption 1 (`ExchangeableDataProcess`).
- `method.tex:7-52`: FCP and permutation FCP.
- `method.tex:56-130`: lifting and JOMI.
- `method.tex:138-148`, `appendix.tex:112-318`: `thm_general_scc_*`.

## Formalization Notes

In Remark `\label{rm:connection_jomi}` (`method.tex:129`, `arXiv:2602.10018v1`), the fiber
condition is written `\pi(i) = t` instead of `\pi(t) = i` (slot `t` of `\mathcal{D}_{\pi,t}^y`
holds `X_{\pi(t)}`), and equality with JOMI holds on `S_t = 1` (`liftSelectionRule S z = true`),
putting `\pi_0` in the `i = t` fiber.
-/

public section
noncomputable section

namespace Papers.arxiv_2602_10018

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal ProbabilityTheory

/-! ### Assumption 1 and permutation-fiber helpers -/

section Assumption1
variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Exchangeability assumption on an online stream `Z : ℕ → Ω → 𝒳 × 𝒴` (`intro.tex:23-25`). -/
def ExchangeableDataProcess (μ : Measure Ω) (Z : ℕ → Ω → 𝒳 × 𝒴) : Prop := Exchangeable μ Z
theorem exchangeableDataProcess_def (μ : Measure Ω) (Z : ℕ → Ω → 𝒳 × 𝒴) :
    ExchangeableDataProcess μ Z = Exchangeable μ Z := by rfl
@[simp, grind =] theorem exchangeableDataProcess_iff {μ : Measure Ω} {Z : ℕ → Ω → 𝒳 × 𝒴} :
    ExchangeableDataProcess μ Z ↔ Exchangeable μ Z := by rfl
theorem ExchangeableDataProcess.exchangeableAt {μ : Measure Ω} {Z : ℕ → Ω → 𝒳 × 𝒴}
    (h : ExchangeableDataProcess μ Z) (t : ℕ) : ExchangeableAt μ Z t := h t
end Assumption1

section PermLastFiber
private lemma isProbabilityMeasure_prefixLaw_succ {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {Z : ℕ → Ω → α} (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) :
    IsProbabilityMeasure (prefixLaw μ Z (n + 1)) := by
  rw [← map_obsPrefix_eq_prefixLaw]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_obsPrefix hZ).aemeasurable).2
    inferInstance

private def decomposeFinLast (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
  (Equiv.mulRight (Equiv.swap 0 (Fin.last n))).trans Equiv.Perm.decomposeFin

private lemma card_perm_filter_apply_last_eq (n : ℕ) (i : Fin (n + 1)) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦ π (Fin.last n) = i).card =
      Nat.factorial n := by
  have hsymm : ∀ j σ, (decomposeFinLast n).symm (j, σ) (Fin.last n) = j := by
    simp [decomposeFinLast]
  have hfst : ∀ π, (decomposeFinLast n π).1 = π (Fin.last n) := fun π ↦ by
    conv_rhs => rw [← (decomposeFinLast n).symm_apply_apply π]
    exact (hsymm _ _).symm
  rw [← show (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]]
  exact Finset.card_bij (fun π _ ↦ (decomposeFinLast n π).2) (fun _ _ ↦ Finset.mem_univ _)
    (fun π₁ h₁ π₂ h₂ hs ↦ (decomposeFinLast n).injective (Prod.ext
      (((hfst π₁).trans (Finset.mem_filter.1 h₁).2).trans
        ((hfst π₂).trans (Finset.mem_filter.1 h₂).2).symm) hs))
    fun σ _ ↦ ⟨(decomposeFinLast n).symm (i, σ), by simp [hsymm], by simp⟩

private lemma card_biUnion_perm_apply_last {n : ℕ} (S : Finset (Fin (n + 1))) :
    (S.biUnion fun k : Fin (n + 1) ↦
      Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦ π (Fin.last n) = k).card =
      S.card * Nat.factorial n := by
  rw [Finset.card_biUnion fun _ _ _ _ hk ↦ Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦
    hk (h₁.symm.trans h₂)]; simp [card_perm_filter_apply_last_eq]

private lemma card_insert_last_map_castSucc {n : ℕ} (B : Finset (Fin n)) :
    (insert (Fin.last n) (B.map Fin.castSuccEmb)).card = 1 + B.card := by
  rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map, add_comm]

private lemma exists_perm_castSucc_of_apply_last_eq {n : ℕ}
    {π : Equiv.Perm (Fin (n + 1))} {i : Fin (n + 1)} (hπ : π (Fin.last n) = i) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ j : Fin n, π j.castSucc = Equiv.swap i (Fin.last n) (σ j).castSucc := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n) * π
  have hτ_last : τ (Fin.last n) = Fin.last n := by simp [τ, hπ]
  have hτ_lt : ∀ j : Fin n, (τ j.castSucc).val < n := fun j ↦
    Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (τ j.castSucc).isLt) fun hval ↦
      Fin.castSucc_ne_last j (τ.injective ((Fin.ext hval).trans hτ_last.symm))
  let f : Fin n → Fin n := fun j ↦ ⟨(τ j.castSucc).val, hτ_lt j⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.castSucc_injective n (τ.injective (Fin.ext (congrArg (fun k : Fin n ↦ k.val) h)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj), fun j ↦ ?_⟩
  rw [show (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj) j).castSucc =
    τ j.castSucc from Fin.ext rfl]; simp [τ]
end PermLastFiber

/-! ### Section 2.1 Warm-up: Full Conformal Prediction as a Permutation Test -/

section WarmUpDefs
variable {𝒳 𝒴 : Type*}

/-- Dataset symmetry of a conformity score `V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ`. -/
def IsDatasetSymmetricScore (n : ℕ) (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) : Prop :=
  ∀ (z : 𝒳 × 𝒴) (d : Fin (n + 1) → 𝒳 × 𝒴) (π : Equiv.Perm (Fin (n + 1))),
    V z (fun j ↦ d (π j)) = V z d
theorem isDatasetSymmetricScore_def (n : ℕ) (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) :
    IsDatasetSymmetricScore n V = ∀ z d (π : Equiv.Perm (Fin (n + 1))),
      V z (fun j ↦ d (π j)) = V z d := by rfl
@[simp, grind =] theorem isDatasetSymmetricScore_iff {n : ℕ}
    {V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} :
    IsDatasetSymmetricScore n V ↔ ∀ z d (π : Equiv.Perm (Fin (n + 1))),
      V z (fun j ↦ d (π j)) = V z d := by rfl

variable {n : ℕ}

/-- Full conformal prediction (FCP) $p$-value (`method.tex:18`). -/
def fcpPValue (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) : ℝ := by
  classical let d := replaceAt (Fin.last n) z y
  exact ((1 + (Finset.univ.filter fun i : Fin n ↦
    V (d (Fin.last n)) d ≤ V (d i.castSucc) d).card : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
theorem fcpPValue_def (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) : fcpPValue V z y = (by
      classical let d := replaceAt (Fin.last n) z y
      exact ((1 + (Finset.univ.filter fun i : Fin n ↦
        V (d (Fin.last n)) d ≤ V (d i.castSucc) d).card : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by rfl

/-- Full conformal prediction set `{y : 𝒴 | α < fcpPValue V z y}`. -/
def fcpPredictionSet (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) : Set 𝒴 := {y : 𝒴 | α < fcpPValue V z y}
theorem fcpPredictionSet_def (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) :
    fcpPredictionSet V z α = {y : 𝒴 | α < fcpPValue V z y} := by rfl
@[simp] theorem mem_fcpPredictionSet_iff (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) (y : 𝒴) :
    y ∈ fcpPredictionSet V z α ↔ α < fcpPValue V z y := by rfl

/-- Permutation FCP $p$-value for an order-sensitive conformity score `V` (`eq:fcp_perm_asym`). -/
def permPValue (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) : ℝ := by
  classical let d := replaceAt (Fin.last n) z y
  exact ((Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦
    V (d (Fin.last n)) d ≤ V (pemiPermute (Fin.last n) z y π (Fin.last n))
      (pemiPermute (Fin.last n) z y π)).card : ℝ) / (Nat.factorial (n + 1) : ℝ)
theorem permPValue_def (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) : permPValue V z y = (by
      classical let d := replaceAt (Fin.last n) z y
      exact ((Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦
        V (d (Fin.last n)) d ≤ V (pemiPermute (Fin.last n) z y π (Fin.last n))
          (pemiPermute (Fin.last n) z y π)).card : ℝ) / (Nat.factorial (n + 1) : ℝ)) := by rfl

/-- Permutation FCP prediction set `{y : 𝒴 | α < permPValue V z y}` (`eq:fcp_perm_asym`). -/
def permPredictionSet (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) : Set 𝒴 := {y : 𝒴 | α < permPValue V z y}
theorem permPredictionSet_def (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) :
    permPredictionSet V z α = {y : 𝒴 | α < permPValue V z y} := by rfl
@[simp] theorem mem_permPredictionSet_iff (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) (y : 𝒴) :
    y ∈ permPredictionSet V z α ↔ α < permPValue V z y := by rfl

/-- **Equivalence of permutation FCP and standard FCP for symmetric conformity scores**
(`method.tex:33-36`, via `(n + 1)! = (n + 1) * n!` fiber cardinality). -/
theorem permPValue_eq_fcpPValue_of_symmetric {V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ}
    (hV : IsDatasetSymmetricScore n V) (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) :
    permPValue V z y = fcpPValue V z y := by
  classical rw [permPValue_def, fcpPValue_def]; dsimp only; set d := replaceAt (Fin.last n) z y
  simp_rw [show ∀ π : Equiv.Perm (Fin (n + 1)),
      V (pemiPermute (Fin.last n) z y π (Fin.last n)) (pemiPermute (Fin.last n) z y π) =
        V (d (π (Fin.last n))) d from fun π ↦ by
    simpa [pemiPermute_def, d] using hV (d (π (Fin.last n))) d π]
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ V (d (Fin.last n)) d ≤ V (d i) d
  rw [show (Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦
        V (d (Fin.last n)) d ≤ V (d (π (Fin.last n))) d) =
      S.biUnion fun i ↦ Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦ π (Fin.last n) = i
    by ext π; simp [S], card_biUnion_perm_apply_last,
    show S = insert (Fin.last n) ((Finset.univ.filter fun i : Fin n ↦
        V (d (Fin.last n)) d ≤ V (d i.castSucc) d).map Fin.castSuccEmb) by
      ext i; exact Fin.lastCases (by simp [S]) (fun j ↦ by simp [S, Fin.castSucc_ne_last]) i,
    card_insert_last_map_castSucc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))

theorem permPredictionSet_eq_fcpPredictionSet_of_symmetric
    {V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : IsDatasetSymmetricScore n V)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) : permPredictionSet V z α = fcpPredictionSet V z α := by
  ext y; simp [permPValue_eq_fcpPValue_of_symmetric hV]

/-- At `(z (Fin.last n)).2`, `permPValue` equals `randomizationPValue` of `d ↦ V (d_last) d`. -/
theorem permPValue_true_label_eq_randomizationPValue
    (V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴) :
    permPValue V z (z (Fin.last n)).2 = randomizationPValue (DomMulAct (Equiv.Perm (Fin (n + 1))))
      (fun d : Fin (n + 1) → 𝒳 × 𝒴 ↦ V (d (Fin.last n)) d) z := by
  classical rw [permPValue_def, randomizationPValue_def, orbitGeCount_def]; dsimp only
  rw [replaceAt_snd_at, Fintype.card_congr DomMulAct.mk.symm, Fintype.card_perm, Fintype.card_fin]
  congr 2; exact Finset.card_equiv DomMulAct.mk fun π ↦ by simp [DomMulAct.smul_apply]
end WarmUpDefs

section WarmUpCoverage
variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {Z : ℕ → Ω → 𝒳 × 𝒴}

/-- **Marginal finite-sample coverage of asymmetric permutation FCP** (`method.tex:45-49`). -/
theorem permPredictionSet_coverage (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ}
    (hV : Measurable (Function.uncurry V)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ μ.real {ω : Ω | (Z n ω).2 ∈ permPredictionSet V (obsPrefix Z n ω) α} := by
  let T : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ := fun d ↦ V (d (Fin.last n)) d
  have hp : Measurable (fun d : Fin (n + 1) → 𝒳 × 𝒴 ↦ (d (Fin.last n), d)) :=
    (measurable_pi_apply (Fin.last n)).prodMk measurable_id
  have hT : Measurable T := hV.comp hp; let G := DomMulAct (Equiv.Perm (Fin (n + 1)))
  have hE : MeasurableSet {d : Fin (n + 1) → 𝒳 × 𝒴 | α < randomizationPValue G T d} :=
    measurableSet_lt measurable_const (measurable_randomizationPValue G hT)
  have : IsProbabilityMeasure (prefixLaw μ Z (n + 1)) := isProbabilityMeasure_prefixLaw_succ hZ
  have hle := measureReal_permutation_prefixLaw_le hexch (fun i ↦ (hZ i).aemeasurable) hT hα
  rw [show {ω : Ω | (Z n ω).2 ∈ permPredictionSet V (obsPrefix Z n ω) α} =
      obsPrefix Z n ⁻¹' {d | α < randomizationPValue G T d} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_permPredictionSet_iff]
    rw [show (Z n ω).2 = (obsPrefix Z n ω (Fin.last n)).2 by simp,
      permPValue_true_label_eq_randomizationPValue],
    Measure.real, ← Measure.map_apply (measurable_obsPrefix hZ) hE,
    map_obsPrefix_eq_prefixLaw, ← Measure.real,
    show {d : Fin (n + 1) → 𝒳 × 𝒴 | α < randomizationPValue G T d} =
      {d | randomizationPValue G T d ≤ α}ᶜ by ext d; simp [not_le],
    probReal_compl_eq_one_sub
      (measurableSet_le (measurable_randomizationPValue G hT) measurable_const)]; linarith

/-- **Marginal finite-sample coverage of symmetric FCP** (`method.tex:18-37`). -/
theorem fcpPredictionSet_coverage (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {V : (𝒳 × 𝒴) → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ}
    (hV_sym : IsDatasetSymmetricScore n V) (hV_meas : Measurable (Function.uncurry V))
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ μ.real {ω : Ω | (Z n ω).2 ∈ fcpPredictionSet V (obsPrefix Z n ω) α} := by
  simp_rw [← permPredictionSet_eq_fcpPredictionSet_of_symmetric hV_sym]
  exact permPredictionSet_coverage hexch hZ hV_meas hα
end WarmUpCoverage

/-! ### Section 2.2: Selection-Rule Lifting and Remark 1 (Connection to JOMI) -/

section ProcedureAndJOMI
section Algebraic
variable {𝒳 𝒴 : Type*} {n : ℕ}

/-- Lift `S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool` to `(Fin (n + 1) → 𝒳 × 𝒴) → Bool` (label-free). -/
def liftSelectionRule (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool) (z : Fin (n + 1) → 𝒳 × 𝒴) : Bool :=
  S (fun i : Fin n ↦ z i.castSucc) (z (Fin.last n)).1
theorem liftSelectionRule_def (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool) (z : Fin (n + 1) → 𝒳 × 𝒴) :
    liftSelectionRule S z = S (fun i : Fin n ↦ z i.castSucc) (z (Fin.last n)).1 := by rfl
@[simp] theorem liftSelectionRule_replaceAt_last (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) :
    liftSelectionRule S (replaceAt (Fin.last n) z y) = liftSelectionRule S z := by
  rw [liftSelectionRule_def, liftSelectionRule_def,
    show (fun i : Fin n ↦ replaceAt (Fin.last n) z y i.castSucc) = fun i ↦ z i.castSucc from
      funext fun i ↦ replaceAt_of_ne (Fin.last n) z y (Fin.castSucc_ne_last i), replaceAt_fst]

/-- `liftSelectionRule S (pemiPermute (Fin.last n) z y π)` matches `eq:permuted_data_t`. -/
theorem liftSelectionRule_pemiPermute_eq (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) (π : Equiv.Perm (Fin (n + 1))) :
    liftSelectionRule S (pemiPermute (Fin.last n) z y π) =
      S (fun i : Fin n ↦ replaceAt (Fin.last n) z y (π i.castSucc)) (z (π (Fin.last n))).1 := by
  simp [liftSelectionRule_def]

/-- Permutation invariance of `S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool` in its `n` calibration slots. -/
def IsTrainingSymmetric (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool) : Prop :=
  ∀ (d : Fin n → 𝒳 × 𝒴) (x : 𝒳) (σ : Equiv.Perm (Fin n)), S (fun i ↦ d (σ i)) x = S d x
theorem isTrainingSymmetric_def (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool) :
    IsTrainingSymmetric S = ∀ d x (σ : Equiv.Perm (Fin n)), S (d ∘ σ) x = S d x := by rfl
@[simp, grind =] theorem isTrainingSymmetric_iff {S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool} :
    IsTrainingSymmetric S ↔ ∀ d x (σ : Equiv.Perm (Fin n)), S (d ∘ σ) x = S d x := by rfl

/-- JOMI calibration reference set `\hat{R}_{\mathrm{JOMI}}(y) ⊆ Fin n`. -/
def jomiRefSet (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool) (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun i : Fin n ↦
    liftSelectionRule S (pemiPermute (Fin.last n) z y (Equiv.swap i.castSucc (Fin.last n))) = true
@[simp] theorem mem_jomiRefSet_iff (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) (i : Fin n) :
    i ∈ jomiRefSet S z y ↔ liftSelectionRule S
      (pemiPermute (Fin.last n) z y (Equiv.swap i.castSucc (Fin.last n))) = true := by
  classical simp [jomiRefSet]

/-- Explicit coordinate description of the swap test in `jomiRefSet`. -/
theorem mem_jomiRefSet_iff_update (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) (i : Fin n) :
    i ∈ jomiRefSet S z y ↔
      S (Function.update (fun j : Fin n ↦ z j.castSucc) i ((z (Fin.last n)).1, y))
        (z i.castSucc).1 = true := by
  rw [mem_jomiRefSet_iff, liftSelectionRule_pemiPermute_eq, Equiv.swap_apply_right,
    show (fun j : Fin n ↦
        replaceAt (Fin.last n) z y (Equiv.swap i.castSucc (Fin.last n) j.castSucc)) =
      Function.update (fun j : Fin n ↦ z j.castSucc) i ((z (Fin.last n)).1, y) from
    funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · have hne := (Fin.castSucc_injective n).ne hji
        rw [Function.update_of_ne hji, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last j),
          replaceAt_of_ne _ _ _ (Fin.castSucc_ne_last j)]]

/-- JOMI prediction set via `conformalQuantile` over `jomiRefSet S z y` (`method.tex:129`). -/
def jomiPredictionSet (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool) (v : 𝒳 × 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) : Set 𝒴 :=
  {y : 𝒴 | let B := jomiRefSet S z y
    ((v ((z (Fin.last n)).1, y) : ℝ) : EReal) ≤
      conformalQuantile ((Nat.ceil ((1 - α) * ((B.card + 1 : ℕ) : ℝ)) : ℝ≥0∞) / (B.card : ℝ≥0∞))
        (fun i : B ↦ v (z i.1.castSucc))}
theorem jomiPredictionSet_def (S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool) (v : 𝒳 × 𝒴 → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (α : ℝ) :
    jomiPredictionSet S v z α = {y : 𝒴 | let B := jomiRefSet S z y
      ((v ((z (Fin.last n)).1, y) : ℝ) : EReal) ≤
        conformalQuantile ((Nat.ceil ((1 - α) * ((B.card + 1 : ℕ) : ℝ)) : ℝ≥0∞) / (B.card : ℝ≥0∞))
          (fun i : B ↦ v (z i.1.castSucc))} := by rfl

private lemma liftSelectionRule_pemiPermute_eq_swap_of_apply_last
    {S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool} (hS : IsTrainingSymmetric S)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) {π : Equiv.Perm (Fin (n + 1))} {i : Fin (n + 1)}
    (hπ : π (Fin.last n) = i) :
    liftSelectionRule S (pemiPermute (Fin.last n) z y π) =
      liftSelectionRule S (pemiPermute (Fin.last n) z y (Equiv.swap i (Fin.last n))) := by
  obtain ⟨σ, hσ⟩ := exists_perm_castSucc_of_apply_last_eq hπ
  rw [liftSelectionRule_pemiPermute_eq, liftSelectionRule_pemiPermute_eq, hπ,
    Equiv.swap_apply_right]
  let d : Fin n → 𝒳 × 𝒴 :=
    fun k ↦ replaceAt (Fin.last n) z y (Equiv.swap i (Fin.last n) k.castSucc)
  rw [show (fun j : Fin n ↦ replaceAt (Fin.last n) z y (π j.castSucc)) =
      fun j ↦ d (σ j) from funext fun j ↦ by dsimp [d]; rw [hσ j]]
  exact hS d (z i).1 σ

/-- **Repaired Remark 1 reference-set decomposition (`rm:connection_jomi`)**: for training-
symmetric `S` on `hz : liftSelectionRule S z = true`, `pemiRefFull` decomposes into `n!`-fibers
`{π | π (Fin.last n) = k}` for `k ∈ {Fin.last n} ∪ jomiRefSet S z y` (repairing `π i = t`). -/
theorem pemiRefFull_eq_jomi_repaired {S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : IsTrainingSymmetric S) {z : Fin (n + 1) → 𝒳 × 𝒴} (hz : liftSelectionRule S z = true)
    (y : 𝒴) :
    pemiRefFull (liftSelectionRule S) (Fin.last n) z y =
      (insert (Fin.last n) ((jomiRefSet S z y).map Fin.castSuccEmb)).biUnion
        (fun k : Fin (n + 1) ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦ π (Fin.last n) = k) := by
  ext π; rw [mem_pemiRefFull_iff, Finset.mem_biUnion]; constructor
  · intro hmem
    have hsel : liftSelectionRule S (pemiPermute (Fin.last n) z y π) = true := by
      rcases hmem with rfl | hsel; exacts [by simpa using hz, hsel]
    refine ⟨π (Fin.last n), ?_, by simp⟩
    have hmem_k : ∀ k : Fin (n + 1), π (Fin.last n) = k →
        k ∈ insert (Fin.last n) ((jomiRefSet S z y).map Fin.castSuccEmb) :=
      Fin.lastCases (fun _ ↦ by simp) fun i hik ↦ by
        simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
          Fin.castSuccEmb_apply]
        exact ⟨i, (mem_jomiRefSet_iff S z y i).2
          ((liftSelectionRule_pemiPermute_eq_swap_of_apply_last hS z y hik).symm.trans hsel), rfl⟩
    exact hmem_k (π (Fin.last n)) rfl
  · rintro ⟨k, hk, hπk⟩; right
    rw [liftSelectionRule_pemiPermute_eq_swap_of_apply_last hS z y (Finset.mem_filter.1 hπk).2]
    rcases Finset.mem_insert.1 hk with rfl | hk'
    · rw [Equiv.swap_self, show Equiv.refl (Fin (n + 1)) = 1 from rfl, pemiPermute_one,
        liftSelectionRule_replaceAt_last]; exact hz
    · rcases Finset.mem_map.1 hk' with ⟨i, hi, rfl⟩; exact (mem_jomiRefSet_iff S z y i).1 hi

/-- **PEMI-to-JOMI $p$-value reduction (`rm:connection_jomi`)** under `IsTrainingSymmetric S`,
`hz : liftSelectionRule S z = true`, and `V d = v (d (Fin.last n))`. -/
theorem pemiPValueFull_eq_jomi {S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool} (hS : IsTrainingSymmetric S)
    (v : 𝒳 × 𝒴 → ℝ) {z : Fin (n + 1) → 𝒳 × 𝒴} (hz : liftSelectionRule S z = true) (y : 𝒴) :
    pemiPValueFull (liftSelectionRule S) (fun d ↦ v (d (Fin.last n))) (Fin.last n) z y =
      (by classical let B := jomiRefSet S z y
          exact ((1 + (B.filter fun i ↦
            v ((z (Fin.last n)).1, y) ≤ v (z i.castSucc)).card : ℕ) : ℝ) /
              ((1 + B.card : ℕ) : ℝ)) := by
  classical rw [pemiPValueFull_def]; dsimp only; set B := jomiRefSet S z y
  have hR_eq := pemiRefFull_eq_jomi_repaired hS hz y
  let K_ge : Finset (Fin (n + 1)) := insert (Fin.last n)
    ((B.filter fun i ↦ v ((z (Fin.last n)).1, y) ≤ v (z i.castSucc)).map Fin.castSuccEmb)
  have hfilter_eq : ((pemiRefFull (liftSelectionRule S) (Fin.last n) z y).filter fun π ↦
        v (pemiPermute (Fin.last n) z y 1 (Fin.last n)) ≤
          v (pemiPermute (Fin.last n) z y π (Fin.last n))) =
      K_ge.biUnion (fun k ↦ Finset.univ.filter fun π : Equiv.Perm (Fin (n + 1)) ↦
        π (Fin.last n) = k) := by
    ext π; rw [Finset.mem_filter, hR_eq, Finset.mem_biUnion, Finset.mem_biUnion,
      pemiPermute_one, replaceAt_self, pemiPermute_apply]; constructor
    · rintro ⟨⟨k, hkK, hπk⟩, hle⟩; have hπ := (Finset.mem_filter.1 hπk).2; refine ⟨k, ?_, hπk⟩
      rcases Finset.mem_insert.1 hkK with rfl | hkB
      · simp [K_ge]
      · rcases Finset.mem_map.1 hkB with ⟨i, hiB, rfl⟩
        rw [hπ, Fin.castSuccEmb_apply, replaceAt_of_ne _ _ _ (Fin.castSucc_ne_last i)] at hle
        exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, Finset.mem_filter.2 ⟨hiB, hle⟩, rfl⟩)
    · rintro ⟨k, hk_ge, hπk⟩; have hπ := (Finset.mem_filter.1 hπk).2
      rcases Finset.mem_insert.1 hk_ge with rfl | hkB
      · exact ⟨⟨Fin.last n, Finset.mem_insert_self _ _, hπk⟩, by rw [hπ, replaceAt_self]⟩
      · rcases Finset.mem_map.1 hkB with ⟨i, hi_flt, rfl⟩
        rcases Finset.mem_filter.1 hi_flt with ⟨hiB, hle⟩
        refine ⟨⟨i.castSucc, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hiB), hπk⟩, ?_⟩
        rwa [hπ, Fin.castSuccEmb_apply, replaceAt_of_ne _ _ _ (Fin.castSucc_ne_last i)]
  rw [hfilter_eq, hR_eq, card_biUnion_perm_apply_last, card_biUnion_perm_apply_last,
    card_insert_last_map_castSucc, card_insert_last_map_castSucc, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))

/-- **Equivalence of full-group PEMI and JOMI prediction sets (`rm:connection_jomi`)** for
`α ∈ [0, 1)` on `hz : liftSelectionRule S z = true`. -/
theorem pemiDetSetFull_eq_jomi {S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool} (hS : IsTrainingSymmetric S)
    (v : 𝒳 × 𝒴 → ℝ) {z : Fin (n + 1) → 𝒳 × 𝒴} (hz : liftSelectionRule S z = true)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    pemiDetSetFull (liftSelectionRule S) (fun d ↦ v (d (Fin.last n))) (Fin.last n) z α =
      jomiPredictionSet S v z α := by
  classical ext y; rw [mem_pemiDetSetFull_iff, pemiPValueFull_eq_jomi hS v hz y,
    jomiPredictionSet_def]; simp only [Set.mem_ofPred_eq]
  set B := jomiRefSet S z y; let rCard : ℕ := B.card + 1
  have hq := le_conformalQuantile_div_iff (fun i : B ↦ v (z i.1.castSucc)) hα0 hα1
    (Nat.le_add_left 1 B.card) (by rw [Fintype.card_coe]; exact Nat.le_succ B.card)
    (v ((z (Fin.last n)).1, y))
  rw [show (Fintype.card B : ℝ≥0∞) = (B.card : ℝ≥0∞) by rw [Fintype.card_coe]] at hq
  rw [hq, show (Fintype.card B : ℝ) = (B.card : ℝ) by rw [Fintype.card_coe]]
  have hflt : (Finset.univ.filter fun i : B ↦
        v ((z (Fin.last n)).1, y) ≤ v (z i.1.castSucc)).card =
      (B.filter fun i : Fin n ↦ v ((z (Fin.last n)).1, y) ≤ v (z i.castSucc)).card :=
    Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_filter.2 ⟨i.2, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.1 hj).1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩, rfl⟩)
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (1 + B.card : ℕ)), hflt,
    show (rCard : ℝ) = ((1 + B.card : ℕ) : ℝ) by dsimp [rCard]; push_cast; ring]
  push_cast; constructor <;> intro h <;> linarith
end Algebraic

/-- Measurability of `liftSelectionRule S` from joint measurability of `Function.uncurry S`. -/
theorem measurable_liftSelectionRule {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n : ℕ} {S : (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool} (hS : Measurable (Function.uncurry S)) :
    Measurable (liftSelectionRule S) :=
  hS.comp ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc).prodMk
    (measurable_fst.comp (measurable_pi_apply (Fin.last n))))
end ProcedureAndJOMI

/-! ### Section 2.3 & Appendix B.1: Theorem 1 (Finite-Sample Selection-Conditional Coverage) -/

section GeneralSCCHelpers
/-- Permutation exchangeability specialization for `Equiv.Perm (Fin (n + 1))` (Lemma 1,
`\label{lemma: perm exchangeability}` in `appendix.tex:192-200`). -/
theorem pemi_perm_exchangeable (n M : ℕ) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    ExchangeableAt (uniformGroupDraws (G := Equiv.Perm (Fin (n + 1))) M)
      (fun i g ↦ if h : i < M + 1 then leftMulTuple g ⟨i, h⟩ else 1) (M + 1) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  exact lemma_perm_exchangeable M

private lemma cond_real_preimage_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {S E : Set β}
    (hS : MeasurableSet S) (hE : MeasurableSet E) :
    (μ[|f ⁻¹' S]).real (f ⁻¹' E) = ((μ.map f)[|S]).real E := by
  rw [Measure.real_def, Measure.real_def, ProbabilityTheory.cond_apply (hS.preimage hf),
    ProbabilityTheory.cond_apply hS, ← Set.preimage_inter, ← Measure.map_apply hf hS,
    ← Measure.map_apply hf (hS.inter hE)]

private lemma prefixLaw_sel_ne_zero {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {n : ℕ} {Z : ℕ → Ω → α} (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {sel : (Fin (n + 1) → α) → Bool} (hsel : Measurable sel)
    (hpos : μ {ω : Ω | sel (obsPrefix Z n ω) = true} ≠ 0) :
    prefixLaw μ Z (n + 1) {z | sel z = true} ≠ 0 := by
  have hS : MeasurableSet {z : Fin (n + 1) → α | sel z = true} :=
    hsel (measurableSet_singleton true)
  rwa [← map_obsPrefix_eq_prefixLaw, Measure.map_apply (measurable_obsPrefix hZ) hS]

private lemma prod_fst_sel_ne_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [IsProbabilityMeasure ν] {sel : α → Bool}
    (hpos : μ {a | sel a = true} ≠ 0) : (μ.prod ν) {p : α × β | sel p.1 = true} ≠ 0 := by
  rwa [show {p : α × β | sel p.1 = true} = {a | sel a = true} ×ˢ Set.univ by ext ⟨a, b⟩; simp,
    Measure.prod_prod, measure_univ, mul_one]

private lemma isProbabilityMeasure_pi_uniformOn_perm (n M : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin (n + 1)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (n + 1)))] :
    IsProbabilityMeasure
      (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))) :=
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  Measure.pi.instIsProbabilityMeasure _

private lemma map_pi_uniformOn_domMulAct (n M : ℕ) [MeasurableSpace (Equiv.Perm (Fin (n + 1)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (n + 1)))]
    [MeasurableSpace (DomMulAct (Equiv.Perm (Fin (n + 1))))]
    [MeasurableSingletonClass (DomMulAct (Equiv.Perm (Fin (n + 1))))] :
    (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))).map
        (Equiv.piCongrRight fun _ : Fin M ↦
          (DomMulAct.mk : Equiv.Perm (Fin (n + 1)) ≃ DomMulAct (Equiv.Perm (Fin (n + 1))))) =
      Measure.pi fun _ : Fin M ↦
        uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin (n + 1))))) := by
  rw [pi_uniformOn_univ_eq M, pi_uniformOn_univ_eq M]
  exact (Equiv.piCongrRight fun _ : Fin M ↦
    (DomMulAct.mk : Equiv.Perm (Fin (n + 1)) ≃ _)).map_uniformOn_univ

private lemma cond_prod_map_eq {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂] (μ₁ : Measure α₁) (μ₂ : Measure β₁) [SigmaFinite μ₂]
    {f : α₁ → α₂} (hf : Measurable f) {g : β₁ → β₂} (hg : Measurable g)
    {sel : α₂ → Bool} (hsel : Measurable sel) {E : Set (α₂ × β₂)} (hE : MeasurableSet E) :
    ((μ₁.prod μ₂)[|{p : α₁ × β₁ | sel (f p.1) = true}]).real (Prod.map f g ⁻¹' E) =
      (((μ₁.map f).prod (μ₂.map g))[|{p | sel p.1 = true}]).real E := by
  have hS : MeasurableSet {p : α₂ × β₂ | sel p.1 = true} :=
    (hsel.comp measurable_fst) (measurableSet_singleton true)
  have hEq := cond_real_preimage_eq_map (μ₁.prod μ₂) (hf.prodMap hg) hS hE
  rw [← Measure.map_prod_map μ₁ μ₂ hf hg] at hEq
  rwa [show {p : α₁ × β₁ | sel (f p.1) = true} = Prod.map f g ⁻¹' {p | sel p.1 = true} from rfl]

private lemma cond_prod_obsPrefix_eq {Ω 𝒳 𝒴 β : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [MeasurableSpace β] (μ : Measure Ω) (ν : Measure β) [SigmaFinite ν]
    {n : ℕ} {Z : ℕ → Ω → 𝒳 × 𝒴} (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool} (hsel : Measurable sel)
    (C : (Fin (n + 1) → 𝒳 × 𝒴) → β → Set 𝒴)
    (hE : MeasurableSet {p : (Fin (n + 1) → 𝒳 × 𝒴) × β | (p.1 (Fin.last n)).2 ∈ C p.1 p.2}) :
    ((μ.prod ν)[|{p : Ω × β | sel (obsPrefix Z n p.1) = true}]).real
        {p : Ω × β | (Z n p.1).2 ∈ C (obsPrefix Z n p.1) p.2} =
      (((prefixLaw μ Z (n + 1)).prod ν)[|{p | sel p.1 = true}]).real
        {p | (p.1 (Fin.last n)).2 ∈ C p.1 p.2} := by
  rw [show {p : Ω × β | (Z n p.1).2 ∈ C (obsPrefix Z n p.1) p.2} =
      Prod.map (obsPrefix Z n) id ⁻¹' {p | (p.1 (Fin.last n)).2 ∈ C p.1 p.2} by
      ext ⟨ω, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply, id_eq,
        obsPrefix_apply, Fin.val_last],
    cond_prod_map_eq μ ν (measurable_obsPrefix hZ) measurable_id hsel hE,
    map_obsPrefix_eq_prefixLaw, Measure.map_id]
end GeneralSCCHelpers

section FullGroupSCC
variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {Z : ℕ → Ω → 𝒳 × 𝒴}

/-- **Theorem 1(a) on `prefixLaw` (deterministic full-group PEMI)**: under `(n + 1)`-
exchangeability of `Z`, full-group PEMI achieves selection-conditional coverage `≥ 1 - α`. -/
theorem thm_general_scc_full_det_prefixLaw (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool}
    (hsel : Measurable sel) {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) {α : ℝ}
    (hα : 0 ≤ α) (hpos : prefixLaw μ Z (n + 1) {z | sel z = true} ≠ 0) :
    1 - α ≤ ((prefixLaw μ Z (n + 1))[|{z | sel z = true}]).real
      {z | (z (Fin.last n)).2 ∈ pemiDetSetFull sel V (Fin.last n) z α} := by
  let P := prefixLaw μ Z (n + 1); let G := DomMulAct (Equiv.Perm (Fin (n + 1)))
  have : IsProbabilityMeasure P := isProbabilityMeasure_prefixLaw_succ hZ
  have : IsProbabilityMeasure (P[|{z | sel z = true}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos
  have hle := cond_measureReal_selOrbitPValue_le G
    (isGroupInvariantLaw_domMulAct_prefixLaw hexch (fun i ↦ (hZ i).aemeasurable)) hsel hV hα hpos
  rw [show {z | (z (Fin.last n)).2 ∈ pemiDetSetFull sel V (Fin.last n) z α} =
      {z | selOrbitPValue G sel V z ≤ α}ᶜ by ext z; simp [Set.mem_ofPred_eq, G, not_le],
    probReal_compl_eq_one_sub
      (measurableSet_le (measurable_selOrbitPValue G hsel hV) measurable_const)]; linarith

/-- **Theorem 1(b) on `prefixLaw` (randomized full-group PEMI)**: under `(n + 1)`-exchangeability
of `Z` and `α ∈ [0, 1]`, randomized full-group PEMI achieves exact SCC `1 - α`. -/
theorem thm_general_scc_full_rand_prefixLaw (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool}
    (hsel : Measurable sel) {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hpos : prefixLaw μ Z (n + 1) {z | sel z = true} ≠ 0) :
    (((prefixLaw μ Z (n + 1)).prod (uniformMeasure 0 1))[|{p | sel p.1 = true}]).real
      {p | (p.1 (Fin.last n)).2 ∈ pemiRandSetFull sel V (Fin.last n) p.1 p.2 α} = 1 - α := by
  let P := prefixLaw μ Z (n + 1); let U := uniformMeasure 0 1
  let G := DomMulAct (Equiv.Perm (Fin (n + 1)))
  have : IsProbabilityMeasure P := isProbabilityMeasure_prefixLaw_succ hZ
  have : IsProbabilityMeasure (P[|{z | sel z = true}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpos
  have hcond_eq : (P.prod U)[|{p : (Fin (n + 1) → 𝒳 × 𝒴) × ℝ | sel p.1 = true}] =
      (P[|{z | sel z = true}]).prod U := by
    rw [show {p : (Fin (n + 1) → 𝒳 × 𝒴) × ℝ | sel p.1 = true} =
      {z | sel z = true} ×ˢ Set.univ by ext ⟨z, u⟩; simp,
      ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
      Measure.prod_prod, measure_univ, mul_one]
    conv_rhs => rw [← Measure.restrict_univ (μ := U)]; rw [Measure.prod_restrict]
  rw [hcond_eq, show {p : (Fin (n + 1) → 𝒳 × 𝒴) × ℝ |
        (p.1 (Fin.last n)).2 ∈ pemiRandSetFull sel V (Fin.last n) p.1 p.2 α} =
      {p | selOrbitRandPValue G sel V p.1 p.2 ≤ α}ᶜ by
    ext ⟨z, u⟩; simp [Set.mem_ofPred_eq, G, not_le],
    probReal_compl_eq_one_sub
      (measurableSet_le (measurable_selOrbitRandPValue G hsel hV) measurable_const),
    cond_measureReal_prod_selOrbitRandPValue_eq G
      (isGroupInvariantLaw_domMulAct_prefixLaw hexch (fun i ↦ (hZ i).aemeasurable))
      hsel hV hα0 hα1 hpos]

/-- **Theorem 1(a) on `μ` (deterministic full-group PEMI)**. -/
theorem thm_general_scc_full_det (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool}
    (hsel : Measurable sel) {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    {α : ℝ} (hα : 0 ≤ α) (hpos : μ {ω : Ω | sel (obsPrefix Z n ω) = true} ≠ 0) :
    1 - α ≤ (μ[|{ω : Ω | sel (obsPrefix Z n ω) = true}]).real
      {ω : Ω | (Z n ω).2 ∈ pemiDetSetFull sel V (Fin.last n) (obsPrefix Z n ω) α} := by
  have hS : MeasurableSet {z : Fin (n + 1) → 𝒳 × 𝒴 | sel z = true} :=
    hsel (measurableSet_singleton true)
  have hE : MeasurableSet {z | (z (Fin.last n)).2 ∈ pemiDetSetFull sel V (Fin.last n) z α} := by
    simp_rw [mem_pemiDetSetFull_true_label]
    exact measurableSet_lt measurable_const (measurable_selOrbitPValue _ hsel hV)
  rw [show {ω : Ω | sel (obsPrefix Z n ω) = true} = obsPrefix Z n ⁻¹' {z | sel z = true} from rfl,
    show {ω : Ω | (Z n ω).2 ∈ pemiDetSetFull sel V (Fin.last n) (obsPrefix Z n ω) α} =
      obsPrefix Z n ⁻¹' {z | (z (Fin.last n)).2 ∈ pemiDetSetFull sel V (Fin.last n) z α} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, obsPrefix_apply, Fin.val_last],
    cond_real_preimage_eq_map μ (measurable_obsPrefix hZ) hS hE, map_obsPrefix_eq_prefixLaw]
  exact thm_general_scc_full_det_prefixLaw hexch hZ hsel hV hα
    (prefixLaw_sel_ne_zero hZ hsel hpos)

/-- **Theorem 1(b) on `μ` (randomized full-group PEMI)**. -/
theorem thm_general_scc_full_rand (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool}
    (hsel : Measurable sel) {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hpos : μ {ω : Ω | sel (obsPrefix Z n ω) = true} ≠ 0) :
    ((μ.prod (uniformMeasure 0 1))[|{p : Ω × ℝ | sel (obsPrefix Z n p.1) = true}]).real
      {p : Ω × ℝ | (Z n p.1).2 ∈ pemiRandSetFull sel V (Fin.last n) (obsPrefix Z n p.1) p.2 α} =
        1 - α := by
  have hE : MeasurableSet {p : (Fin (n + 1) → 𝒳 × 𝒴) × ℝ |
      (p.1 (Fin.last n)).2 ∈ pemiRandSetFull sel V (Fin.last n) p.1 p.2 α} := by
    simp_rw [mem_pemiRandSetFull_true_label]
    exact measurableSet_lt measurable_const (measurable_selOrbitRandPValue _ hsel hV)
  rw [cond_prod_obsPrefix_eq μ (uniformMeasure 0 1) hZ hsel
    (fun z u ↦ pemiRandSetFull sel V (Fin.last n) z u α) hE]
  exact thm_general_scc_full_rand_prefixLaw hexch hZ hsel hV hα0 hα1
    (prefixLaw_sel_ne_zero hZ hsel hpos)
end FullGroupSCC

section MonteCarloSCC
variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n M : ℕ} {Z : ℕ → Ω → 𝒳 × 𝒴}

/-- **Theorem 1(c) on `prefixLaw` (deterministic Monte Carlo PEMI)**: for any `M : ℕ` i.i.d.
uniform permutations in `Equiv.Perm (Fin (n + 1))`, Monte Carlo PEMI achieves SCC `≥ 1 - α`. -/
theorem thm_general_scc_mc_det_prefixLaw (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool}
    (hsel : Measurable sel) {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) {α : ℝ}
    (hα : 0 ≤ α) (hpos : prefixLaw μ Z (n + 1) {z | sel z = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    1 - α ≤ (((prefixLaw μ Z (n + 1)).prod (Measure.pi fun _ : Fin M ↦
        uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))))[|{p | sel p.1 = true}]).real
      {p | (p.1 (Fin.last n)).2 ∈ pemiDetSetMC sel V (Fin.last n) p.1 p.2 α} := by
  intro _
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  let P := prefixLaw μ Z (n + 1); let G := DomMulAct (Equiv.Perm (Fin (n + 1)))
  let _ : MeasurableSpace G := ⊤; have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  have : IsProbabilityMeasure P := isProbabilityMeasure_prefixLaw_succ hZ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_pi_uniformOn_perm n M
  let φ : (Fin M → Equiv.Perm (Fin (n + 1))) ≃ (Fin M → G) :=
    Equiv.piCongrRight fun _ ↦ DomMulAct.mk
  have : IsProbabilityMeasure ((P.prod Q)[|{p | sel p.1 = true}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (prod_fst_sel_ne_zero Q hpos)
  have hE : MeasurableSet {p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → G) |
      selMCPValue sel V p.1 p.2 ≤ α} :=
    measurableSet_le (measurable_selMCPValue hsel hV) measurable_const
  have hle : ((P.prod Q)[|{p | sel p.1 = true}]).real
      (Prod.map id φ ⁻¹' {p | selMCPValue sel V p.1 p.2 ≤ α}) ≤ α := by
    rw [show {p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) | sel p.1 = true} =
        {p | sel (id p.1) = true} from rfl,
      cond_prod_map_eq P Q measurable_id (measurable_of_countable φ) hsel hE, Measure.map_id,
      map_pi_uniformOn_domMulAct n M]
    exact cond_measureReal_prod_selMCPValue_le
      (isGroupInvariantLaw_domMulAct_prefixLaw hexch (fun i ↦ (hZ i).aemeasurable))
      hsel hV hα hpos
  have hset : {p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) |
      (p.1 (Fin.last n)).2 ∈ pemiDetSetMC sel V (Fin.last n) p.1 p.2 α} =
      (Prod.map id φ ⁻¹' {p | selMCPValue sel V p.1 p.2 ≤ α})ᶜ := by
    ext ⟨z, πs⟩; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage,
      mem_pemiDetSetMC_true_label, not_le]; rfl
  rw [hset, probReal_compl_eq_one_sub
    (hE.preimage (measurable_id.prodMap (measurable_of_countable φ)))]; linarith

/-- **Theorem 1(d) on `prefixLaw` (randomized Monte Carlo PEMI)**: for any `M : ℕ` i.i.d. uniform
permutations and `α ∈ [0, 1]`, randomized Monte Carlo PEMI achieves exact SCC `1 - α`. -/
theorem thm_general_scc_mc_rand_prefixLaw (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool}
    (hsel : Measurable sel) {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hpos : prefixLaw μ Z (n + 1) {z | sel z = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    ((((prefixLaw μ Z (n + 1)).prod (Measure.pi fun _ : Fin M ↦
        uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1)))))).prod
        (uniformMeasure 0 1))[|{q | sel q.1.1 = true}]).real
      {q | (q.1.1 (Fin.last n)).2 ∈ pemiRandSetMC sel V (Fin.last n) q.1.1 q.1.2 q.2 α} =
        1 - α := by
  intro _
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  let P := prefixLaw μ Z (n + 1); let U := uniformMeasure 0 1
  let G := DomMulAct (Equiv.Perm (Fin (n + 1)))
  let _ : MeasurableSpace G := ⊤; have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  have : IsProbabilityMeasure P := isProbabilityMeasure_prefixLaw_succ hZ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_pi_uniformOn_perm n M
  let φ : (Fin M → Equiv.Perm (Fin (n + 1))) ≃ (Fin M → G) :=
    Equiv.piCongrRight fun _ ↦ DomMulAct.mk
  have : IsProbabilityMeasure (((P.prod Q).prod U)[|{q | sel q.1.1 = true}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure
      (prod_fst_sel_ne_zero U (prod_fst_sel_ne_zero Q hpos))
  have hE : MeasurableSet {q : ((Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → G)) × ℝ |
      selMCRandPValue sel V q.1.1 q.1.2 q.2 ≤ α} :=
    measurableSet_le (measurable_selMCRandPValue hsel hV) measurable_const
  have hset : {q : ((Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1)))) × ℝ |
      (q.1.1 (Fin.last n)).2 ∈ pemiRandSetMC sel V (Fin.last n) q.1.1 q.1.2 q.2 α} =
      (Prod.map (Prod.map id φ) id ⁻¹' {q | selMCRandPValue sel V q.1.1 q.1.2 q.2 ≤ α})ᶜ := by
    ext ⟨⟨z, πs⟩, u⟩; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage,
      mem_pemiRandSetMC_true_label, not_le]; rfl
  rw [hset, probReal_compl_eq_one_sub (hE.preimage
      ((measurable_id.prodMap (measurable_of_countable φ)).prodMap measurable_id)),
    show {q : ((Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1)))) × ℝ |
      sel q.1.1 = true} = {q | (sel ∘ Prod.fst) (Prod.map id φ q.1) = true} from rfl,
    cond_prod_map_eq (P.prod Q) U (measurable_id.prodMap (measurable_of_countable φ))
      measurable_id (hsel.comp measurable_fst) hE,
    ← Measure.map_prod_map P Q measurable_id (measurable_of_countable φ), Measure.map_id,
    Measure.map_id, map_pi_uniformOn_domMulAct n M]
  exact congrArg (1 - ·) (cond_measureReal_prod_selMCRandPValue_eq
    (isGroupInvariantLaw_domMulAct_prefixLaw hexch (fun i ↦ (hZ i).aemeasurable))
    hsel hV hα0 hα1 hpos)

/-- **Theorem 1(c) on `μ` (deterministic Monte Carlo PEMI)**. -/
theorem thm_general_scc_mc_det (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool}
    (hsel : Measurable sel) {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    {α : ℝ} (hα : 0 ≤ α) (hpos : μ {ω : Ω | sel (obsPrefix Z n ω) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    1 - α ≤ ((μ.prod (Measure.pi fun _ : Fin M ↦
        uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))))[|
        {p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) | sel (obsPrefix Z n p.1) = true}]).real
      {p : Ω × (Fin M → Equiv.Perm (Fin (n + 1))) |
        (Z n p.1).2 ∈ pemiDetSetMC sel V (Fin.last n) (obsPrefix Z n p.1) p.2 α} := by
  intro _
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  have : IsProbabilityMeasure Q := isProbabilityMeasure_pi_uniformOn_perm n M
  let G := DomMulAct (Equiv.Perm (Fin (n + 1)))
  let _ : MeasurableSpace G := ⊤; have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  let φ : (Fin M → Equiv.Perm (Fin (n + 1))) → (Fin M → G) := fun πs m ↦ DomMulAct.mk (πs m)
  have hE : MeasurableSet {p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) |
      (p.1 (Fin.last n)).2 ∈ pemiDetSetMC sel V (Fin.last n) p.1 p.2 α} := by
    simp_rw [mem_pemiDetSetMC_true_label]
    exact (measurableSet_lt measurable_const (measurable_selMCPValue hsel hV)).preimage
      (measurable_id.prodMap (measurable_of_countable φ))
  rw [cond_prod_obsPrefix_eq μ Q hZ hsel (fun z πs ↦ pemiDetSetMC sel V (Fin.last n) z πs α) hE]
  exact thm_general_scc_mc_det_prefixLaw hexch hZ hsel hV hα (prefixLaw_sel_ne_zero hZ hsel hpos)

/-- **Theorem 1(d) on `μ` (randomized Monte Carlo PEMI)**. -/
theorem thm_general_scc_mc_rand (hexch : ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val)) {sel : (Fin (n + 1) → 𝒳 × 𝒴) → Bool}
    (hsel : Measurable sel) {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hpos : μ {ω : Ω | sel (obsPrefix Z n ω) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    (((μ.prod (Measure.pi fun _ : Fin M ↦
        uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1)))))).prod (uniformMeasure 0 1))[|
        {q : (Ω × (Fin M → Equiv.Perm (Fin (n + 1)))) × ℝ |
          sel (obsPrefix Z n q.1.1) = true}]).real
      {q : (Ω × (Fin M → Equiv.Perm (Fin (n + 1)))) × ℝ |
        (Z n q.1.1).2 ∈ pemiRandSetMC sel V (Fin.last n) (obsPrefix Z n q.1.1) q.1.2 q.2 α} =
        1 - α := by
  intro _
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  set Q := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  let U := uniformMeasure 0 1; let G := DomMulAct (Equiv.Perm (Fin (n + 1)))
  let _ : MeasurableSpace G := ⊤; have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure Q := isProbabilityMeasure_pi_uniformOn_perm n M
  let φ : (Fin M → Equiv.Perm (Fin (n + 1))) → (Fin M → G) := fun πs m ↦ DomMulAct.mk (πs m)
  have hE : MeasurableSet {q : ((Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1)))) × ℝ |
      (q.1.1 (Fin.last n)).2 ∈ pemiRandSetMC sel V (Fin.last n) q.1.1 q.1.2 q.2 α} := by
    simp_rw [mem_pemiRandSetMC_true_label]
    exact (measurableSet_lt measurable_const (measurable_selMCRandPValue hsel hV)).preimage
      ((measurable_id.prodMap (measurable_of_countable φ)).prodMap measurable_id)
  rw [show {q : (Ω × (Fin M → Equiv.Perm (Fin (n + 1)))) × ℝ | sel (obsPrefix Z n q.1.1) = true} =
      {q | (sel ∘ Prod.fst) (Prod.map (obsPrefix Z n) id q.1) = true} from rfl,
    show {q : (Ω × (Fin M → Equiv.Perm (Fin (n + 1)))) × ℝ |
        (Z n q.1.1).2 ∈ pemiRandSetMC sel V (Fin.last n) (obsPrefix Z n q.1.1) q.1.2 q.2 α} =
      Prod.map (Prod.map (obsPrefix Z n) id) id ⁻¹'
        {q | (q.1.1 (Fin.last n)).2 ∈ pemiRandSetMC sel V (Fin.last n) q.1.1 q.1.2 q.2 α} by
      ext ⟨⟨ω, πs⟩, u⟩; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply, id_eq,
        obsPrefix_apply, Fin.val_last],
    cond_prod_map_eq (μ.prod Q) U ((measurable_obsPrefix hZ).prodMap measurable_id)
      measurable_id (hsel.comp measurable_fst) hE,
    ← Measure.map_prod_map μ Q (measurable_obsPrefix hZ) measurable_id,
    map_obsPrefix_eq_prefixLaw, Measure.map_id, Measure.map_id]
  exact thm_general_scc_mc_rand_prefixLaw hexch hZ hsel hV hα0 hα1
    (prefixLaw_sel_ne_zero hZ hsel hpos)
end MonteCarloSCC

end Papers.arxiv_2602_10018
