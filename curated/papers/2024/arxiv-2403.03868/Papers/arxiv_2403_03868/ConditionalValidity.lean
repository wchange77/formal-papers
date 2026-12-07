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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_03868.ReferenceSet
public import Papers.arxiv_2403_03868.SelectiveCoverage
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases

/-!
# Selection-Conditional Validity of Deterministic and Randomized JOMI

Formalization of Section 3.3 (`general.tex:241-318`) and Appendix D.4 (`appendix.tex:754-1014`)
of Jin and Ren, *Confidence on the Focal: Conformal Prediction with Selection-Conditional
Coverage* (`arXiv:2403.03868v3`), under standard Lean axioms.

- **Main declarations**: `assembleTestCov`, `leaveOutCalib`, `tildeRefSet`,
  `mem_tildeRefSet_comp_perm_iff`, `last_mem_tildeRefSet_iff`, `castSucc_mem_tildeRefSet_iff`,
  `card_tildeRefSet_eq_card_refSet_add_one`, `sum_uniform_tieBreak_measureReal_eq_min`,
  `jomi_hasStrongSelectionCoverage`, `jomi_cond_coverage_ge`, `jomi_hasWeakSelectionCoverage`,
  `scp_marginal_coverage_ge`, `jomi_cond_coverage_le`, `scp_marginal_coverage_le`,
  `exists_jomi_cond_coverage_gt_unconditional_bound`, `jomiRand_cond_coverage_eq`,
  `jomiRand_cond_coverage_eq_of_indep_family`.
- **Source correspondence**: `\label{eq:equiv_ref}` and `\label{eq:representation}`
  (`appendix.tex:813-857`) via `tildeRefSet`; `\label{thm:PI_cond_set}`(a)
  (`general.tex:246-265`, `appendix.tex:769-946`) via `jomi_hasStrongSelectionCoverage`,
  `jomi_cond_coverage_ge`, and `jomi_cond_coverage_le`; `\label{thm:PI_cond_set}`(b)
  (`general.tex:266-273`, `appendix.tex:948-1014`) via `jomiRand_cond_coverage_eq`.
- **Formalization note**: In Theorem 1(a) (`\label{eq:def_cond_cov_set_upper}`,
  `general.tex:261-265`), the upper bound prints unconditioned `1 - \alpha + \mathbb{E}[1 / (1 +
  |\hat{R}|)]`, whereas `appendix.tex:936-945` conditions on `\{j \in \hat{\mathcal{S}},
  \hat{\mathcal{S}} \in \mathfrak{S}\}`; see `jomi_cond_coverage_le`,
  `exists_jomi_cond_coverage_gt_unconditional_bound`, and `Papers/arxiv_2403_03868/README.md`.
-/
public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Finset
namespace Papers.arxiv_2403_03868
section SymmetricReferenceSet
variable {𝒳 𝒴 : Type*} {n m : ℕ}
/-- Assemble full test covariates `D_test^k` from `x` at index `j` and `djc` off `j`. -/
@[expose] def assembleTestCov {j : Fin m} (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳) (x : 𝒳) : Fin m → 𝒳 :=
  fun ℓ ↦ if h : ℓ = j then x else djc ⟨ℓ, h⟩
theorem assembleTestCov_def {j : Fin m} (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳) (x : 𝒳) :
    assembleTestCov djc x = fun ℓ ↦ if h : ℓ = j then x else djc ⟨ℓ, h⟩ := rfl
@[simp, grind =] theorem assembleTestCov_self {j : Fin m} (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳)
    (x : 𝒳) : assembleTestCov djc x j = x := by simp [assembleTestCov_def]
theorem assembleTestCov_of_ne {j ℓ : Fin m} (hℓ : ℓ ≠ j) (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳)
    (x : 𝒳) : assembleTestCov djc x ℓ = djc ⟨ℓ, hℓ⟩ := by simp [assembleTestCov_def, hℓ]
/-- Leave-one-out calibration tuple `[D_calib^k]` swapping `k` to `Fin.last n` (`Fin n`). -/
@[expose] def leaveOutCalib (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1)) : Fin n → 𝒳 × 𝒴 :=
  fun i ↦ z (Equiv.swap k (Fin.last n) (Fin.castSucc i))
theorem leaveOutCalib_def (z : Fin (n + 1) → 𝒳 × 𝒴) (k : Fin (n + 1)) :
    leaveOutCalib z k = fun i ↦ z (Equiv.swap k (Fin.last n) (Fin.castSucc i)) := rfl
/-- Symmetric augmented reference set `\tilde{R} ⊆ Fin (n + 1)` (`appendix.tex:788-790`). -/
@[expose] noncomputable def tildeRefSet (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (z : Fin (n + 1) → 𝒳 × 𝒴) {j : Fin m}
    (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳) : Finset (Fin (n + 1)) :=
  @Finset.filter (Fin (n + 1)) (fun k ↦ j ∈ S (leaveOutCalib z k) (assembleTestCov djc (z k).1) ∧
    S (leaveOutCalib z k) (assembleTestCov djc (z k).1) ∈ 𝔖) (Classical.decPred _) Finset.univ
theorem tildeRefSet_def (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (z : Fin (n + 1) → 𝒳 × 𝒴) {j : Fin m}
    (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳) : tildeRefSet S 𝔖 z djc = @Finset.filter (Fin (n + 1))
      (fun k ↦ j ∈ S (leaveOutCalib z k) (assembleTestCov djc (z k).1) ∧ S (leaveOutCalib z k)
        (assembleTestCov djc (z k).1) ∈ 𝔖) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_tildeRefSet_iff (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (z : Fin (n + 1) → 𝒳 × 𝒴) {j : Fin m}
    (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳) (k : Fin (n + 1)) : k ∈ tildeRefSet S 𝔖 z djc ↔ j ∈ S
      (leaveOutCalib z k) (assembleTestCov djc (z k).1) ∧ S (leaveOutCalib z k)
      (assembleTestCov djc (z k).1) ∈ 𝔖 := by simp [tildeRefSet_def]
/-- Permutation equivariance of `tildeRefSet` (`appendix.tex:813-857`). -/
theorem mem_tildeRefSet_comp_perm_iff {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)}
    (hPerm : IsCalibPermInvariant S) (𝔖 : Set (Finset (Fin m))) (z : Fin (n + 1) → 𝒳 × 𝒴)
    {j : Fin m} (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳) (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) : k ∈ tildeRefSet S 𝔖 (z ∘ σ) djc ↔ σ k ∈ tildeRefSet S 𝔖 z djc := by
  simp only [mem_tildeRefSet_iff, Function.comp_apply]
  let π := (Equiv.swap k (Fin.last n)).trans (σ.trans (Equiv.swap (σ k) (Fin.last n)))
  have hlast : π (Fin.last n) = Fin.last n := by simp [π]
  let τ : Equiv.Perm (Fin n) := ⟨fun i ↦ (π (Fin.castSucc i)).castPred fun h ↦
      Fin.castSucc_ne_last i (π.injective (h.trans hlast.symm)),
    fun i ↦ (π.symm (Fin.castSucc i)).castPred fun h ↦ Fin.castSucc_ne_last i
      ((by rw [← h, π.apply_symm_apply] : π (Fin.last n) = Fin.castSucc i).symm.trans hlast),
    fun i ↦ Fin.castSucc_injective n (by simp), fun i ↦ Fin.castSucc_injective n (by simp)⟩
  rw [show leaveOutCalib (z ∘ σ) k = leaveOutCalib z (σ k) ∘ τ by
    funext i; have hτ : Fin.castSucc (τ i) = π (Fin.castSucc i) := by simp [τ]
    simp only [leaveOutCalib_def, Function.comp_apply, hτ, π, Equiv.trans_apply]; simp, hPerm τ]
private def tildeRefSet_comp_perm_equiv {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)}
    (hPerm : IsCalibPermInvariant S) (𝔖 : Set (Finset (Fin m))) (z : Fin (n + 1) → 𝒳 × 𝒴)
    {j : Fin m} (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳) (σ : Equiv.Perm (Fin (n + 1))) :
    tildeRefSet S 𝔖 (z ∘ σ) djc ≃ tildeRefSet S 𝔖 z djc :=
  ⟨fun r ↦ ⟨σ r.1, (mem_tildeRefSet_comp_perm_iff hPerm 𝔖 z djc σ r.1).mp r.2⟩, fun r ↦
    ⟨σ.symm r.1, (mem_tildeRefSet_comp_perm_iff hPerm 𝔖 z djc σ _).mpr (by simp)⟩,
    fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
private theorem card_tildeRefSet_comp_perm {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)}
    (hPerm : IsCalibPermInvariant S) (𝔖 : Set (Finset (Fin m))) (z : Fin (n + 1) → 𝒳 × 𝒴)
    {j : Fin m} (djc : {ℓ : Fin m // ℓ ≠ j} → 𝒳) (σ : Equiv.Perm (Fin (n + 1))) :
    #(tildeRefSet S 𝔖 (z ∘ σ) djc) = #(tildeRefSet S 𝔖 z djc) := by
  simpa using Fintype.card_congr (tildeRefSet_comp_perm_equiv hPerm 𝔖 z djc σ)
/-- `Fin.last n ∈ tildeRefSet` iff `j ∈ Ŝ ∧ Ŝ ∈ 𝔖` (`appendix.tex:814-820`). -/
theorem last_mem_tildeRefSet_iff (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m) :
    Fin.last n ∈ tildeRefSet S 𝔖 (augmentedTuple dc zt j) (otherTestCovariates zt j) ↔
      j ∈ S dc (fun ℓ ↦ (zt ℓ).1) ∧ S dc (fun ℓ ↦ (zt ℓ).1) ∈ 𝔖 := by
  simp only [mem_tildeRefSet_iff, show leaveOutCalib (augmentedTuple dc zt j) (Fin.last n) = dc
      by funext i; simp [leaveOutCalib_def], show assembleTestCov (otherTestCovariates zt j)
      (augmentedTuple dc zt j (Fin.last n)).1 = fun ℓ ↦ (zt ℓ).1 by
      funext ℓ; by_cases hℓ : ℓ = j <;> simp [assembleTestCov_def, otherTestCovariates_def, hℓ]]
/-- `Fin.castSucc i ∈ tildeRefSet` characterizes `i ∈ refSet` (`appendix.tex:822-830`). -/
theorem castSucc_mem_tildeRefSet_iff (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m) (i : Fin n) :
    Fin.castSucc i ∈ tildeRefSet S 𝔖 (augmentedTuple dc zt j) (otherTestCovariates zt j) ↔
      i ∈ refSet S 𝔖 dc (fun ℓ ↦ (zt ℓ).1) j (zt j).2 := by
  have hL : leaveOutCalib (augmentedTuple dc zt j) (Fin.castSucc i) =
      swapCalib dc (fun ℓ ↦ (zt ℓ).1) i j (zt j).2 := by
    funext r; by_cases hri : r = i
    · subst hri; simp [leaveOutCalib_def]
    · simp [leaveOutCalib_def, swapCalib_of_ne _ _ _ _ hri, Equiv.swap_apply_of_ne_of_ne
        ((Fin.castSucc_injective n).ne hri) (Fin.castSucc_ne_last r)]
  have hT : assembleTestCov (otherTestCovariates zt j)
      (augmentedTuple dc zt j (Fin.castSucc i)).1 = swapTest dc (fun ℓ ↦ (zt ℓ).1) i j := by
    funext ℓ; by_cases hℓ : ℓ = j
    · subst hℓ; simp
    · simp [assembleTestCov_of_ne hℓ, otherTestCovariates_def, swapTest_of_ne _ _ _ hℓ]
  simp only [mem_tildeRefSet_iff, mem_refSet_iff, swapSelection_def, hL, hT]
private theorem tildeRefSet_erase_last_eq_map (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (𝔖 : Set (Finset (Fin m))) (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m) :
    (tildeRefSet S 𝔖 (augmentedTuple dc zt j) (otherTestCovariates zt j)).erase (Fin.last n) =
      (refSet S 𝔖 dc (fun ℓ ↦ (zt ℓ).1) j (zt j).2).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ :=
  Finset.ext fun k ↦ Fin.lastCases (by simp) (fun i ↦ by
    simpa [Fin.castSucc_ne_last] using castSucc_mem_tildeRefSet_iff S 𝔖 dc zt j i) k
private theorem card_tildeRefSet_filter_of_last
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m)
    (hlast : Fin.last n ∈ tildeRefSet S 𝔖 (augmentedTuple dc zt j) (otherTestCovariates zt j))
    (P : 𝒳 × 𝒴 → Prop) [DecidablePred P] :
    #((tildeRefSet S 𝔖 (augmentedTuple dc zt j) (otherTestCovariates zt j)).filter fun r ↦
      P (augmentedTuple dc zt j r)) = (if P (zt j) then 1 else 0) +
        #((refSet S 𝔖 dc (fun ℓ ↦ (zt ℓ).1) j (zt j).2).filter fun i ↦ P (dc i)) := by
  rw [← Finset.insert_erase hlast, Finset.filter_insert, tildeRefSet_erase_last_eq_map,
    Finset.filter_map, augmentedTuple_last]; split_ifs <;> simp [Fin.castSucc_ne_last, add_comm]
/-- When `Fin.last n ∈ tildeRefSet`, its cardinality equals `#(refSet ...) + 1`. -/
theorem card_tildeRefSet_eq_card_refSet_add_one
    (S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)) (𝔖 : Set (Finset (Fin m)))
    (dc : Fin n → 𝒳 × 𝒴) (zt : Fin m → 𝒳 × 𝒴) (j : Fin m)
    (hlast : Fin.last n ∈ tildeRefSet S 𝔖 (augmentedTuple dc zt j) (otherTestCovariates zt j)) :
    #(tildeRefSet S 𝔖 (augmentedTuple dc zt j) (otherTestCovariates zt j)) =
      #(refSet S 𝔖 dc (fun ℓ ↦ (zt ℓ).1) j (zt j).2) + 1 := by
  simpa [add_comm] using card_tildeRefSet_filter_of_last S 𝔖 dc zt j hlast fun _ ↦ True
end SymmetricReferenceSet

/-- **Uniform tie-breaking identity** (`appendix.tex:992-1000`, Vovk et al. 2005 Prop. 2.4):
summing the uniform tie-breaking probabilities over `k ∈ R` yields `min (#R : ℝ) x`. -/
theorem sum_uniform_tieBreak_measureReal_eq_min {κ : Type*} (R : Finset κ) (v : κ → ℝ) {x : ℝ}
    (hx : 0 ≤ x) : (∑ k ∈ R, (TauCeti.Probability.uniformMeasure 0 1).real
      {u : ℝ | ((by classical exact #(R.filter fun r ↦ v k < v r) : ℕ) : ℝ) +
        u * ((by classical exact #(R.filter fun r ↦ v k = v r) : ℕ) : ℝ) ≤ x}) =
      min (#R : ℝ) x := by
  classical
  let ν := TauCeti.Probability.uniformMeasure 0 1
  have hlin {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) : ν.real {u | u * b ≤ y} = min 1 (y / b) := by
    let c := y / b; have hc0 : 0 ≤ c := div_nonneg hy hb.le
    rw [show {u | u * b ≤ y} = Iic c by ext u; exact (le_div_iff₀ hb).symm,
      measureReal_def, TauCeti.Probability.uniformMeasure_apply]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]; by_cases hc1 : c ≤ 1
    · rw [Iic_inter_Ioc_of_le hc1, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hc0,
        min_eq_right hc1]
    · push Not at hc1; rw [inter_eq_right.mpr fun _ h ↦ le_trans (mem_Ioc.mp h).2 hc1.le,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, min_eq_left hc1.le]
  let p (T : Finset κ) (k : κ) (y : ℝ) :=
    ν.real {u | (#(T.filter (v k < v ·)) : ℝ) + u * (#(T.filter (v k = v ·)) : ℝ) ≤ y}
  suffices hmain : ∀ (m : ℕ) (R : Finset κ), #R = m → ∀ {x : ℝ}, 0 ≤ x →
      ∑ k ∈ R, p R k x = min (#R : ℝ) x by convert hmain (#R) R rfl hx
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
  intro R hm x hx; rcases R.eq_empty_or_nonempty with rfl | hR; · simp [min_eq_left hx]
  let s := R.sup' hR v; let B := R.filter (v · = s); let R' := R.filter (v · < s)
  have hBR' : B ∪ R' = R := Finset.ext fun r ↦ by
    simp only [B, R', Finset.mem_union, Finset.mem_filter]; exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩)
      <;> exact h, fun hr ↦ (lt_or_eq_of_le (Finset.le_sup' v hr)).elim (Or.inr ⟨hr, ·⟩)
      (Or.inl ⟨hr, ·⟩)⟩
  have hDisj : Disjoint B R' := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hcardR : #B + #R' = #R := by rw [← Finset.card_union_of_disjoint hDisj, hBR']
  obtain ⟨kMax, hkMaxR, hkMaxEq⟩ := Finset.exists_mem_eq_sup' hR v
  have hBpos : 0 < #B := Finset.card_pos.mpr ⟨kMax, Finset.mem_filter.mpr ⟨hkMaxR, hkMaxEq.symm⟩⟩
  have hBposR : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBpos
  rw [show ∑ k ∈ R, p R k x = (∑ k ∈ B, p R k x) + ∑ k ∈ R', p R k x by
      rw [← Finset.sum_union hDisj, hBR'],
    show ∑ k ∈ B, p R k x = min (#B : ℝ) x by
      rw [Finset.sum_congr rfl fun k hk ↦ show p R k x = min 1 (x / (#B : ℝ)) by
          have hvk : v k = s := (Finset.mem_filter.mp hk).2
          have hgt0 : R.filter (v k < v ·) = ∅ := Finset.filter_eq_empty_iff.mpr
            fun r hr ↦ by linarith [Finset.le_sup' v hr]
          simpa only [p, hgt0, show R.filter (v k = v ·) = B by ext; simp [B, hvk, eq_comm],
            Finset.card_empty, Nat.cast_zero, zero_add] using hlin hBposR hx,
        Finset.sum_const, nsmul_eq_mul, mul_min_of_nonneg _ _ hBposR.le, mul_one,
        mul_div_cancel₀ _ hBposR.ne']]
  by_cases hxB : x ≤ (#B : ℝ)
  · rw [Finset.sum_eq_zero fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkR, hvk⟩
        have hB_le : (#B : ℝ) ≤ (#(R.filter (v k < v ·)) : ℝ) := Nat.cast_le.mpr
          (Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,
            by linarith [(Finset.mem_filter.mp hr).2]⟩)
        have heq_pos : (0 : ℝ) < (#(R.filter (v k = v ·)) : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hkR, rfl⟩⟩)
        have hnull : ν {u | (#(R.filter (v k < v ·)) : ℝ) + u * (#(R.filter (v k = v ·)) : ℝ)
            ≤ x} = 0 := by
          rw [measure_mono_null _ (ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure)]
          intro u (hu : _ ≤ x) hIoc; linarith [mul_pos hIoc.1 heq_pos]
        simp [p, measureReal_def, hnull], add_zero, min_eq_right hxB,
      min_eq_right (hxB.trans (Nat.cast_le.mpr (by omega)))]
  · push Not at hxB
    rw [Finset.sum_congr rfl fun k hk ↦ show p R k x = p R' k (x - (#B : ℝ)) by
        have hvk : v k < s := (Finset.mem_filter.mp hk).2
        have hgtU : R.filter (v k < v ·) = B ∪ R'.filter (v k < v ·) := Finset.ext fun r ↦ by
          simp only [B, R', Finset.mem_filter, Finset.mem_union]
          exact ⟨fun ⟨hr, hlt⟩ ↦ (lt_or_eq_of_le (Finset.le_sup' v hr)).elim (fun h ↦
            Or.inr ⟨⟨hr, h⟩, hlt⟩) (fun h ↦ Or.inl ⟨hr, h⟩), by rintro (⟨hr, _⟩ | ⟨⟨hr, _⟩, _⟩)
            <;> exact ⟨hr, by linarith⟩⟩
        have heqEq : R.filter (v k = v ·) = R'.filter (v k = v ·) := Finset.ext fun r ↦ by
          simp only [R', Finset.mem_filter]; exact ⟨fun ⟨hr, he⟩ ↦ ⟨⟨hr, by linarith⟩, he⟩,
            fun ⟨⟨hr, _⟩, he⟩ ↦ ⟨hr, he⟩⟩
        dsimp only [p]; rw [hgtU, Finset.card_union_of_disjoint
          (hDisj.mono_right (Finset.filter_subset _ R')), Nat.cast_add, heqEq]
        congr 1; ext u; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith,
      ih (#R') (by omega) R' rfl (sub_nonneg.mpr hxB.le), min_eq_left hxB.le,
      show (#R : ℝ) = (#B : ℝ) + (#R' : ℝ) by exact_mod_cast hcardR.symm, add_min]
    congr 1; ring

section ConditionalValidityProofs
variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n m : ℕ}
private abbrev SelFn (n m : ℕ) (𝒳 𝒴 : Type*) := (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)
private abbrev AugSpace (𝒳 𝒴 : Type*) (n m : ℕ) (j : Fin m) :=
  (Fin (n + 1) → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳)
private def toAug (j : Fin m) (p : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) : AugSpace 𝒳 𝒴 n m j :=
  (augmentedTuple p.1 p.2 j, otherTestCovariates p.2 j)
private def augSample (Zcalib : Fin n → Ω → 𝒳 × 𝒴) (Ztest : Fin m → Ω → 𝒳 × 𝒴) (j : Fin m)
    (ω : Ω) : AugSpace 𝒳 𝒴 n m j := toAug j (fun i ↦ Zcalib i ω, fun ℓ ↦ Ztest ℓ ω)
private def permAct {j : Fin m} (σ : Equiv.Perm (Fin (n + 1))) (w : AugSpace 𝒳 𝒴 n m j) :
    AugSpace 𝒳 𝒴 n m j := (w.1 ∘ σ, w.2)
private theorem integrable_integral_finset_sum {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
  have ⟨hsi, hseq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
  have ha' := hf a (Finset.mem_insert_self a s)
  simp_rw [Finset.sum_insert ha]; exact ⟨ha'.add hsi, by rw [integral_add ha' hsi, hseq]⟩
private theorem measurable_toAug (j : Fin m) : Measurable (toAug (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n) j) :=
  Measurable.prodMk (Measurable.of_eval fun k ↦ Fin.lastCases
    (by simp only [augmentedTuple_last]; exact (measurable_pi_apply j).comp measurable_snd)
    (fun i ↦ by
      simp only [augmentedTuple_castSucc]
      exact (measurable_pi_apply (i : Fin n)).comp measurable_fst) k)
    (Measurable.of_eval fun ℓ ↦ measurable_fst.comp ((measurable_pi_apply ℓ.1).comp measurable_snd))
private theorem measurable_augSample {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴}
    (hC : ∀ i, Measurable (Zcalib i)) (hT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m) :
    Measurable (augSample Zcalib Ztest j) :=
  (measurable_toAug j).comp (Measurable.prodMk (Measurable.of_eval hC) (Measurable.of_eval hT))
private theorem measurable_permAct {j : Fin m} (σ : Equiv.Perm (Fin (n + 1))) :
    Measurable (permAct (𝒳 := 𝒳) (𝒴 := 𝒴) (j := j) σ) :=
  Measurable.prodMk
    (Measurable.of_eval fun k ↦ (measurable_pi_apply (σ k)).comp measurable_fst) measurable_snd
private theorem measurable_card_filter {α β : Type*} [MeasurableSpace α] (T : Finset β)
    {P : β → α → Prop} [∀ b, DecidablePred (P b)] (hP : ∀ b ∈ T, MeasurableSet {a | P b a}) :
    Measurable (fun a ↦ (#(T.filter fun b ↦ P b a) : ℝ)) := by
  rw [show (fun a ↦ (#(T.filter fun b ↦ P b a) : ℝ)) = fun a ↦ ∑ b ∈ T, if P b a then (1 : ℝ)
    else 0 by ext; simp [Finset.sum_boole]]
  exact Finset.measurable_sum T fun b hb ↦ Measurable.ite (hP b hb) measurable_const
    measurable_const
private theorem measurableSet_finset_case {α β : Type*} [MeasurableSpace α] [Countable β]
    [DiscreteMeasurableSpace (Finset β)] {R : α → Finset β} (hR : Measurable R)
    {P : Finset β → α → Prop} (hP : ∀ T : Finset β, MeasurableSet {a | P T a}) :
    MeasurableSet {a | P (R a) a} := by
  rw [show {a | P (R a) a} = ⋃ T : Finset β, (R ⁻¹' {T}) ∩ {a | P T a} by
    ext a; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨R a, rfl, h⟩, fun ⟨T, hT, h⟩ ↦ hT ▸ h⟩]
  exact MeasurableSet.iUnion fun T ↦ (hR MeasurableSet.of_discrete).inter (hP T)
private theorem measurable_sel {S : SelFn n m 𝒳 𝒴} (hS : Measurable (Function.uncurry S))
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hC : ∀ i, Measurable (Zcalib i))
    (hT : ∀ ℓ, Measurable (Ztest ℓ)) : Measurable (fun ω ↦ S (Zcalib · ω) fun ℓ ↦ (Ztest ℓ ω).1) :=
  hS.comp (Measurable.prodMk (Measurable.of_eval hC)
    (Measurable.of_eval fun ℓ ↦ measurable_fst.comp (hT ℓ)))
private theorem measurable_tildeRefSet {S : SelFn n m 𝒳 𝒴} (hS : Measurable (Function.uncurry S))
    (𝔖 : Set (Finset (Fin m))) (j : Fin m) :
    Measurable (fun w : AugSpace 𝒳 𝒴 n m j ↦ tildeRefSet S 𝔖 w.1 w.2) := by
  rw [measurable_finset_iff]; intro k
  have hk : Measurable fun w : AugSpace 𝒳 𝒴 n m j ↦
      (leaveOutCalib w.1 k, assembleTestCov w.2 (w.1 k).1) :=
    Measurable.prodMk (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst)
      (Measurable.of_eval fun ℓ ↦ by
        dsimp only [assembleTestCov]; by_cases hℓ : ℓ = j
        · subst hℓ; simp only [↓reduceDIte]
          exact measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst)
        · simp only [hℓ, ↓reduceDIte]
          exact (measurable_pi_apply (⟨ℓ, hℓ⟩ : {ℓ : Fin m // ℓ ≠ j})).comp measurable_snd)
  exact (show MeasurableSet {w : AugSpace 𝒳 𝒴 n m j | k ∈ tildeRefSet S 𝔖 w.1 w.2} by
    rw [show {w : AugSpace 𝒳 𝒴 n m j | k ∈ tildeRefSet S 𝔖 w.1 w.2} = (fun w ↦ S (leaveOutCalib
      w.1 k) (assembleTestCov w.2 (w.1 k).1)) ⁻¹' {A | j ∈ A ∧ A ∈ 𝔖} by ext; simp
      [mem_tildeRefSet_iff]]; exact (hS.comp hk) MeasurableSet.of_discrete).mem
private def augCovEvent (V : 𝒳 → 𝒴 → ℝ) (S : SelFn n m 𝒳 𝒴) (𝔖 : Set (Finset (Fin m)))
    (α : ℝ) (j : Fin m) : Set (AugSpace 𝒳 𝒴 n m j) :=
  {w | Fin.last n ∈ tildeRefSet S 𝔖 w.1 w.2 ∧
    (V (w.1 (Fin.last n)).1 (w.1 (Fin.last n)).2 : EReal) ≤ empiricalQuantileEReal (1 - α)
      (fun r : tildeRefSet S 𝔖 w.1 w.2 ↦ (V (w.1 r.1).1 (w.1 r.1).2 : EReal))}
private theorem measurableSet_augCovEvent {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {S : SelFn n m 𝒳 𝒴} (hS : Measurable (Function.uncurry S)) (𝔖 : Set (Finset (Fin m)))
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : Fin m) :
    MeasurableSet (augCovEvent V S 𝔖 α j) := by
  classical
  refine measurableSet_finset_case (measurable_tildeRefSet hS 𝔖 j)
    (P := fun T (w : AugSpace 𝒳 𝒴 n m j) ↦ Fin.last n ∈ T ∧
      (V (w.1 (Fin.last n)).1 (w.1 (Fin.last n)).2 : EReal) ≤ empiricalQuantileEReal (1 - α)
        (fun r : T ↦ (V (w.1 r.1).1 (w.1 r.1).2 : EReal))) fun T ↦ ?_
  by_cases hlast : Fin.last n ∈ T
  · have : Nonempty T := ⟨⟨Fin.last n, hlast⟩⟩
    have hSc (k : Fin (n + 1)) : Measurable fun w : AugSpace 𝒳 𝒴 n m j ↦ V (w.1 k).1 (w.1 k).2 :=
      hV.comp ((measurable_pi_apply k).comp measurable_fst)
    rw [show {w : AugSpace 𝒳 𝒴 n m j | Fin.last n ∈ T ∧ (V (w.1 (Fin.last n)).1
        (w.1 (Fin.last n)).2 : EReal) ≤ empiricalQuantileEReal (1 - α)
          (fun r : T ↦ (V (w.1 r.1).1 (w.1 r.1).2 : EReal))} = {w | ((#(Finset.univ.filter fun
        r : T ↦ (V (w.1 r.1).1 (w.1 r.1).2 : EReal) < (V (w.1 (Fin.last n)).1
        (w.1 (Fin.last n)).2 : EReal)) : ℕ) : ℝ) < (1 - α) * (Fintype.card T : ℝ)} by
      ext w; simp only [mem_ofPred_eq, hlast, true_and]; exact le_empiricalQuantileEReal_iff
        (q := 1 - α) (by linarith) (by linarith) _ _]
    exact measurableSet_lt (measurable_card_filter (Finset.univ : Finset T) fun r _ ↦ by
      simpa only [EReal.coe_lt_coe_iff] using measurableSet_lt (hSc r.1) (hSc (Fin.last n)))
      measurable_const
  · simpa only [hlast, false_and, ofPred_false] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set (AugSpace 𝒳 𝒴 n m j)))
omit [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
private theorem preimage_augCovEvent_eq (V : 𝒳 → 𝒴 → ℝ) (S : SelFn n m 𝒳 𝒴)
    (𝔖 : Set (Finset (Fin m))) (Zcalib : Fin n → Ω → 𝒳 × 𝒴) (Ztest : Fin m → Ω → 𝒳 × 𝒴)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (j : Fin m) : augSample Zcalib Ztest j ⁻¹' augCovEvent V
      S 𝔖 α j = selectionTaxonomyEvent (fun ω ↦ S (Zcalib · ω) fun ℓ ↦ (Ztest ℓ ω).1) j 𝔖 ∩
      coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiPredictionSet V S 𝔖 (Zcalib · ω)
        (fun r ↦ (Ztest r ω).1) α ℓ) j := by
  classical
  have hqMap (R : Finset (Fin n)) (w : Fin (n + 1) → ℝ) :
      augmentedQuantile (1 - α) (R.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) w =
        augmentedQuantile (1 - α) R (w ∘ Fin.castSucc) := by
    rw [augmentedQuantile_def, augmentedQuantile_def, ← empiricalQuantileEReal_comp_equiv
      (Equiv.optionCongr (Finset.equivMap ⟨Fin.castSucc, Fin.castSucc_injective n⟩ R))]
    congr 1; ext (_ | _) <;> rfl
  ext ω; simp only [mem_preimage, augCovEvent, mem_ofPred_eq, augSample, toAug, mem_inter_iff,
    mem_selectionTaxonomyEvent_iff, mem_coverageEvent_iff, mem_jomiPredictionSet_iff]
  let wScore (k : Fin (n + 1)) := V (augmentedTuple (Zcalib · ω) (Ztest · ω) j k).1
    (augmentedTuple (Zcalib · ω) (Ztest · ω) j k).2
  refine ⟨fun ⟨hlast, hq⟩ ↦ ⟨(last_mem_tildeRefSet_iff S 𝔖 _ _ j).mp hlast, ?_⟩,
    fun ⟨hsel, hcov⟩ ↦ ?_⟩
  · have hq' := (coe_le_augmentedQuantile_erase_iff (q := 1 - α) (by linarith) (by linarith)
      hlast wScore).mpr hq
    rw [tildeRefSet_erase_last_eq_map, hqMap] at hq'; simpa [wScore, Function.comp_def] using hq'
  · have hlast := (last_mem_tildeRefSet_iff S 𝔖 _ _ j).mpr hsel; refine ⟨hlast,
      (coe_le_augmentedQuantile_erase_iff (q := 1 - α) (by linarith) (by linarith) hlast wScore).mp
        ?_⟩; rw [tildeRefSet_erase_last_eq_map, hqMap]; simpa [wScore, Function.comp_def] using hcov
omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
private theorem card_augCov_perm_eq {V : 𝒳 → 𝒴 → ℝ} {S : SelFn n m 𝒳 𝒴}
    (hPerm : IsCalibPermInvariant S) (𝔖 : Set (Finset (Fin m))) (α : ℝ) (j : Fin m)
    [DecidablePred (· ∈ augCovEvent V S 𝔖 α j)] (w : AugSpace 𝒳 𝒴 n m j) :
    (∑ k : Fin (n + 1), if permAct (Equiv.swap k (Fin.last n)) w ∈ augCovEvent V S 𝔖 α j then
      (1 : ℝ) else 0) = ((by classical exact #(Finset.univ.filter fun r : tildeRefSet S 𝔖 w.1 w.2
        ↦ (V (w.1 r.1).1 (w.1 r.1).2 : EReal) ≤ empiricalQuantileEReal (1 - α) (fun s :
        tildeRefSet S 𝔖 w.1 w.2 ↦ (V (w.1 s.1).1 (w.1 s.1).2 : EReal))) : ℕ) : ℝ) := by
  classical
  have hiff (k : Fin (n + 1)) : permAct (Equiv.swap k (Fin.last n)) w ∈ augCovEvent V S 𝔖 α j ↔
      k ∈ tildeRefSet S 𝔖 w.1 w.2 ∧ (V (w.1 k).1 (w.1 k).2 : EReal) ≤ empiricalQuantileEReal
        (1 - α) (fun r : tildeRefSet S 𝔖 w.1 w.2 ↦ (V (w.1 r.1).1 (w.1 r.1).2 : EReal)) := by
    let σ := Equiv.swap k (Fin.last n); simp only [augCovEvent, mem_ofPred_eq, permAct,
      Function.comp_apply, Equiv.swap_apply_right, mem_tildeRefSet_comp_perm_iff hPerm]
    refine and_congr_right fun _ ↦ ?_
    rw [← empiricalQuantileEReal_comp_equiv (tildeRefSet_comp_perm_equiv hPerm 𝔖 w.1 w.2 σ)]; rfl
  rw [Finset.sum_boole]; norm_cast; exact Finset.card_bij (fun k hk ↦ (⟨k, (hiff k).mp
    (Finset.mem_filter.mp hk).2 |>.1⟩ : tildeRefSet S 𝔖 w.1 w.2)) (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hiff k).mp (Finset.mem_filter.mp hk).2 |>.2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun r hr ↦ ⟨r.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ r.1, (hiff r.1).mpr ⟨r.2, (Finset.mem_filter.mp hr).2⟩⟩, Subtype.ext rfl⟩
private theorem sum_symmetrize_integral {μ : Measure Ω} [IsFiniteMeasure μ]
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴} {j : Fin m}
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j) (hC : ∀ i, Measurable (Zcalib i))
    (hT : ∀ ℓ, Measurable (Ztest ℓ)) {g : AugSpace 𝒳 𝒴 n m j → ℝ} (hg : Measurable g)
    (hgBd : ∃ C : ℝ, ∀ w, ‖g w‖ ≤ C) : Integrable (fun ω ↦ ∑ k : Fin (n + 1),
      g (permAct (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω))) μ ∧ ((n : ℝ) + 1) *
      ∫ ω, g (augSample Zcalib Ztest j ω) ∂μ = ∫ ω, (∑ k : Fin (n + 1),
      g (permAct (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω))) ∂μ := by
  have hAug := measurable_augSample hC hT j; obtain ⟨C, hCBd⟩ := hgBd
  have hIntS := integrable_integral_finset_sum (μ := μ) Finset.univ
    (fun k ω ↦ g (permAct (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω))) fun k _ ↦
      Integrable.of_bound ((hg.comp (measurable_permAct _)).comp hAug).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun _ ↦ hCBd _)
  refine ⟨hIntS.1, ?_⟩
  have hterm (k : Fin (n + 1)) : ∫ ω, g (augSample Zcalib Ztest j ω) ∂μ =
      ∫ ω, g (permAct (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω)) ∂μ := by
    have hmap : (μ.map (augSample Zcalib Ztest j)).map (permAct (Equiv.swap k (Fin.last n))) =
        μ.map (augSample Zcalib Ztest j) := by
      rw [Measure.map_map (measurable_permAct _) hAug]; exact hExch _
    have hcomp : Measurable fun w ↦ g (permAct (Equiv.swap k (Fin.last n)) w) :=
      hg.comp (measurable_permAct _)
    rw [← integral_map hAug.aemeasurable hg.aestronglyMeasurable, ← hmap,
      integral_map (measurable_permAct _).aemeasurable hg.aestronglyMeasurable,
      integral_map hAug.aemeasurable hcomp.aestronglyMeasurable]
  rw [show ((n : ℝ) + 1) * ∫ ω, g (augSample Zcalib Ztest j ω) ∂μ = ∑ k : Fin (n + 1),
      ∫ ω, g (permAct (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω)) ∂μ by
        simp [← hterm], hIntS.2]
private theorem sum_symmetrize_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴} {j : Fin m}
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j) (hC : ∀ i, Measurable (Zcalib i))
    (hT : ∀ ℓ, Measurable (Ztest ℓ)) {A : Set (AugSpace 𝒳 𝒴 n m j)} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] : Integrable (fun ω ↦ ∑ k : Fin (n + 1), if permAct
      (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω) ∈ A then (1 : ℝ) else 0) μ ∧
      ((n : ℝ) + 1) * μ.real (augSample Zcalib Ztest j ⁻¹' A) = ∫ ω, (∑ k : Fin (n + 1),
      if permAct (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω) ∈ A then (1 : ℝ) else 0)
      ∂μ := by
  obtain ⟨hint, hsym⟩ := sum_symmetrize_integral hExch hC hT ((measurable_const
    (a := (1 : ℝ))).indicator hA) ⟨1, fun w ↦ by by_cases hw : w ∈ A <;> simp [hw]⟩
  have hfn (ω : Ω) : (∑ k : Fin (n + 1), A.indicator (fun _ ↦ (1 : ℝ)) (permAct
      (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω))) = ∑ k : Fin (n + 1), if permAct
      (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω) ∈ A then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      by_cases h : permAct (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω) ∈ A <;> simp [h]
  simp_rw [hfn] at hint hsym
  rw [show (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (augSample Zcalib Ztest j ω)) =
      (augSample Zcalib Ztest j ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) by
    ext ω; by_cases h : augSample Zcalib Ztest j ω ∈ A <;> simp [h],
    integral_indicator_const 1 (measurable_augSample hC hT j hA), smul_eq_mul, mul_one] at hsym
  exact ⟨hint, hsym⟩
private theorem sum_symmetrize_selectionEvent {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : SelFn n m 𝒳 𝒴} (hPerm : IsCalibPermInvariant S) (hS : Measurable (Function.uncurry S))
    (𝔖 : Set (Finset (Fin m))) {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴}
    {j : Fin m} (hExch : IsCondExchangeableAt μ Zcalib Ztest j) (hC : ∀ i, Measurable (Zcalib i))
    (hT : ∀ ℓ, Measurable (Ztest ℓ)) : Integrable (fun ω ↦ (#(tildeRefSet S 𝔖
      (augSample Zcalib Ztest j ω).1 (augSample Zcalib Ztest j ω).2) : ℝ)) μ ∧
    ((n : ℝ) + 1) * μ.real (selectionTaxonomyEvent (fun ω ↦ S (Zcalib · ω) fun ℓ ↦
      (Ztest ℓ ω).1) j 𝔖) = ∫ ω, (#(tildeRefSet S 𝔖 (augSample Zcalib Ztest j ω).1
        (augSample Zcalib Ztest j ω).2) : ℝ) ∂μ := by
  classical
  let Asel : Set (AugSpace 𝒳 𝒴 n m j) := {w | Fin.last n ∈ tildeRefSet S 𝔖 w.1 w.2}
  have hAsel : MeasurableSet Asel := (measurable_tildeRefSet hS 𝔖 j)
    (t := {T : Finset (Fin (n + 1)) | Fin.last n ∈ T}) MeasurableSet.of_discrete
  obtain ⟨hint, hsym⟩ := sum_symmetrize_measureReal hExch hC hT hAsel
  have hfn (ω : Ω) : (∑ k : Fin (n + 1), if permAct (Equiv.swap k (Fin.last n))
      (augSample Zcalib Ztest j ω) ∈ Asel then (1 : ℝ) else 0) = (#(tildeRefSet S 𝔖
        (augSample Zcalib Ztest j ω).1 (augSample Zcalib Ztest j ω).2) : ℝ) := by
    have hmem (k : Fin (n + 1)) : permAct (Equiv.swap k (Fin.last n)) (augSample Zcalib Ztest j ω)
        ∈ Asel ↔ k ∈ tildeRefSet S 𝔖 (augSample Zcalib Ztest j ω).1
          (augSample Zcalib Ztest j ω).2 := by
      simpa only [Asel, permAct, mem_ofPred_eq, Equiv.swap_apply_right] using
        mem_tildeRefSet_comp_perm_iff hPerm 𝔖 (augSample Zcalib Ztest j ω).1
          (augSample Zcalib Ztest j ω).2 (Equiv.swap k (Fin.last n)) (Fin.last n)
    simp only [Finset.sum_boole, hmem]; norm_cast; congr 1; ext k; simp
  simp_rw [hfn] at hint hsym; rw [← show selectionTaxonomyEvent (fun ω ↦ S (Zcalib · ω) fun ℓ ↦
    (Ztest ℓ ω).1) j 𝔖 = augSample Zcalib Ztest j ⁻¹' Asel by
    ext; exact (last_mem_tildeRefSet_iff S 𝔖 _ _ j).symm] at hsym; exact ⟨hint, hsym⟩
private theorem cond_measureReal_eq_div {μ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) (C : Set Ω) :
    (μ[|E]).real C = μ.real (E ∩ C) / μ.real E := by
  simp [measureReal_def, cond_apply hE, ENNReal.toReal_inv, div_eq_inv_mul]

/-- **Theorem 1(a), strong selection-conditional coverage** (`\label{thm:PI_cond_set}`,
`general.tex:246-259`, proof in `appendix.tex:754-935`). -/
theorem jomi_hasStrongSelectionCoverage {μ : Measure Ω} [IsFiniteMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V))
    {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)} (hPerm : IsCalibPermInvariant S)
    (hMeasS : Measurable (Function.uncurry S)) (𝔖 : Set (Finset (Fin m)))
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC : ∀ i, Measurable (Zcalib i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    HasStrongSelectionCoverage μ (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1))
      (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiPredictionSet V S 𝔖 (fun i ↦ Zcalib i ω)
        (fun r ↦ (Ztest r ω).1) α ℓ) α j 𝔖 := by
  classical
  rw [hasStrongSelectionCoverage_iff_mul_le (measurable_sel hMeasS hMeasC hMeasT)]
  obtain ⟨hintCov, hSymC⟩ := sum_symmetrize_measureReal hExch hMeasC hMeasT
    (measurableSet_augCovEvent hMeasV hMeasS 𝔖 hα₀ hα₁ j)
  rw [preimage_augCovEvent_eq V S 𝔖 Zcalib Ztest hα₀ hα₁ j] at hSymC
  obtain ⟨hintSel, hSymS⟩ := sum_symmetrize_selectionEvent hPerm hMeasS 𝔖 hExch hMeasC hMeasT
  have hle := integral_mono (hintSel.const_mul (1 - α)) hintCov fun ω ↦ by
    let w := augSample Zcalib Ztest j ω; let R := tildeRefSet S 𝔖 w.1 w.2
    rw [card_augCov_perm_eq hPerm]; rcases R.eq_empty_or_nonempty with hR | hR; · simp [w, R, hR]
    have : Nonempty R := ⟨⟨hR.choose, hR.choose_spec⟩⟩
    simpa [Fintype.card_coe] using card_le_empiricalQuantileEReal_ge (q := 1 - α)
      (by linarith) (by linarith) (fun s : R ↦ (V (w.1 s.1).1 (w.1 s.1).2 : EReal))
  rw [integral_const_mul, ← hSymS, ← hSymC] at hle
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  nlinarith

/-- Direct conditional probability form of Theorem 1(a) lower bound (`general.tex:254-257`). -/
theorem jomi_cond_coverage_ge {μ : Measure Ω} [IsFiniteMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V))
    {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)} (hPerm : IsCalibPermInvariant S)
    (hMeasS : Measurable (Function.uncurry S)) (𝔖 : Set (Finset (Fin m)))
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC : ∀ i, Measurable (Zcalib i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hSel0 : μ (selectionTaxonomyEvent
      (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖) ≠ 0) :
    1 - α ≤ (μ[|selectionTaxonomyEvent
        (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖]).real
        (coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiPredictionSet V S 𝔖
          (fun i ↦ Zcalib i ω) (fun r ↦ (Ztest r ω).1) α ℓ) j) :=
  jomi_hasStrongSelectionCoverage hMeasV hPerm hMeasS 𝔖 hMeasC hMeasT j hExch hα₀ hα₁ hSel0

/-- Weak selection-conditional coverage of deterministic JOMI (`𝔖 = Set.univ`). -/
theorem jomi_hasWeakSelectionCoverage {μ : Measure Ω} [IsFiniteMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V))
    {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)} (hPerm : IsCalibPermInvariant S)
    (hMeasS : Measurable (Function.uncurry S)) {Zcalib : Fin n → Ω → 𝒳 × 𝒴}
    {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC : ∀ i, Measurable (Zcalib i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    HasWeakSelectionCoverage μ (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1))
      (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiPredictionSet V S Set.univ (fun i ↦ Zcalib i ω)
        (fun r ↦ (Ztest r ω).1) α ℓ) α j :=
  (hasStrongSelectionCoverage_univ_iff _ _ _ _ _ _).mp
    (jomi_hasStrongSelectionCoverage hMeasV hPerm hMeasS Set.univ hMeasC hMeasT j hExch hα₀ hα₁)
omit [MeasurableSpace Ω] in
private theorem scp_selectionEvent_eq {j : Fin m} :
    selectionTaxonomyEvent (fun _ : Ω ↦ (Finset.univ : Finset (Fin m))) j Set.univ = Set.univ :=
  ext fun _ ↦ by simp [selectionTaxonomyEvent_def]
omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
private theorem scp_refSet_eq {dc : Fin n → 𝒳 × 𝒴} {dt : Fin m → 𝒳} {j : Fin m} {y : 𝒴} :
    refSet (fun _ _ ↦ Finset.univ) Set.univ dc dt j y = Finset.univ :=
  Finset.ext fun _ ↦ by simp [refSet_def, swapSelection_def]

/-- Split conformal prediction marginal coverage lower bound (`general.tex:34-36`). -/
theorem scp_marginal_coverage_ge {μ : Measure Ω} [IsProbabilityMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V)) {Zcalib : Fin n → Ω → 𝒳 × 𝒴}
    {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC : ∀ i, Measurable (Zcalib i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) : 1 - α ≤ μ.real {ω | (Ztest j ω).2 ∈
      scpPredictionSet V (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1) α j} := by
  have hCov := jomi_cond_coverage_ge (V := V) (S := fun _ _ ↦ Finset.univ) hMeasV
    (fun _ _ _ ↦ rfl) measurable_const Set.univ hMeasC hMeasT j hExch hα₀ hα₁
    (by rw [scp_selectionEvent_eq]; simp)
  rw [scp_selectionEvent_eq, cond_univ] at hCov
  simpa [coverageEvent_def, jomiPredictionSet_def, scpPredictionSet_def, scp_refSet_eq] using hCov

/-- **Theorem 1(a), repaired selection-conditional upper bound under no ties**
(`general.tex:261-265`, `appendix.tex:936-945`). -/
theorem jomi_cond_coverage_le {μ : Measure Ω} [IsFiniteMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V))
    {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)} (hPerm : IsCalibPermInvariant S)
    (hMeasS : Measurable (Function.uncurry S)) (𝔖 : Set (Finset (Fin m)))
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC : ∀ i, Measurable (Zcalib i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hNoTies : ∀ᵐ ω ∂μ, Function.Injective (fun k : Fin (n + 1) ↦
      V (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j k).1
        (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j k).2))
    (hSel0 : μ (selectionTaxonomyEvent
      (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖) ≠ 0) :
    (μ[|selectionTaxonomyEvent (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖]).real
      (coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiPredictionSet V S 𝔖
        (fun i ↦ Zcalib i ω) (fun r ↦ (Ztest r ω).1) α ℓ) j) ≤
    1 - α + ∫ ω, (1 / (1 + (#(refSet S 𝔖 (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1) j
      (Ztest j ω).2) : ℝ))) ∂(μ[|selectionTaxonomyEvent
        (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖]) := by
  classical
  let E := selectionTaxonomyEvent (fun ω ↦ S (Zcalib · ω) fun ℓ ↦ (Ztest ℓ ω).1) j 𝔖
  have hMeasE : MeasurableSet E := measurableSet_selectionTaxonomyEvent
    (measurable_sel hMeasS hMeasC hMeasT) j 𝔖
  obtain ⟨hintCov, hSymC⟩ := sum_symmetrize_measureReal hExch hMeasC hMeasT
    (measurableSet_augCovEvent hMeasV hMeasS 𝔖 hα₀ hα₁ j)
  rw [preimage_augCovEvent_eq V S 𝔖 Zcalib Ztest hα₀ hα₁ j] at hSymC
  obtain ⟨hintC, hSymS⟩ := sum_symmetrize_selectionEvent hPerm hMeasS 𝔖 hExch hMeasC hMeasT
  let NE : Set Ω := {ω | (tildeRefSet S 𝔖 (augSample Zcalib Ztest j ω).1
    (augSample Zcalib Ztest j ω).2).Nonempty}
  have hNEM : MeasurableSet NE := ((measurable_tildeRefSet hMeasS 𝔖 j).comp
    (measurable_augSample hMeasC hMeasT j)) (t := {T : Finset (Fin (n + 1)) | T.Nonempty})
    MeasurableSet.of_discrete
  have hint_le := integral_mono_ae hintCov
    ((hintC.const_mul (1 - α)).add ((integrable_const (1 : ℝ)).indicator hNEM)) (by
      filter_upwards [hNoTies] with ω hinj
      let w := augSample Zcalib Ztest j ω; let R := tildeRefSet S 𝔖 w.1 w.2
      rw [card_augCov_perm_eq hPerm]; rcases R.eq_empty_or_nonempty with hR | hR
      · dsimp only [R, w, Pi.add_apply] at hR ⊢; rw [hR]
        simp [indicator_of_notMem (show ω ∉ NE by simp [NE, hR])]
      · have : Nonempty R := ⟨⟨hR.choose, hR.choose_spec⟩⟩; have hmem : ω ∈ NE := hR
        have hbd := card_le_empiricalQuantileEReal_le_add_one (w := fun s : R ↦
          (V (w.1 s.1).1 (w.1 s.1).2 : EReal)) (q := 1 - α) (by linarith) (by linarith)
          fun _ _ h ↦ Subtype.ext (hinj (EReal.coe_injective h))
        rw [Fintype.card_coe] at hbd; simpa [NE, w, R, indicator_of_mem hmem] using hbd)
  rw [Pi.add_def, integral_add (hintC.const_mul (1 - α)) ((integrable_const _).indicator hNEM),
    integral_const_mul, ← hSymS, integral_indicator_const 1 hNEM, smul_eq_mul, mul_one,
    ← hSymC] at hint_le
  let g (w : AugSpace 𝒳 𝒴 n m j) : ℝ :=
    if Fin.last n ∈ tildeRefSet S 𝔖 w.1 w.2 then 1 / (#(tildeRefSet S 𝔖 w.1 w.2) : ℝ) else 0
  have hgM : Measurable g := (Measurable.of_discrete (f := fun T : Finset (Fin (n + 1)) ↦
    if Fin.last n ∈ T then 1 / (#T : ℝ) else 0)).comp (measurable_tildeRefSet hMeasS 𝔖 j)
  have hSymG := (sum_symmetrize_integral hExch hMeasC hMeasT hgM ⟨1, fun w ↦ by
    dsimp only [g]; split_ifs with h
    · rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨_, h⟩)) (by positivity)
    · simp⟩).2
  let f (ω : Ω) :=
    1 / (1 + (#(refSet S 𝔖 (Zcalib · ω) (fun ℓ ↦ (Ztest ℓ ω).1) j (Ztest j ω).2) : ℝ))
  have hNE_eq : μ.real NE = ((n : ℝ) + 1) * ∫ ω in E, f ω ∂μ := by
    rw [show ∫ ω in E, f ω ∂μ = ∫ ω, g (augSample Zcalib Ztest j ω) ∂μ by
        rw [← integral_indicator hMeasE]; congr 1; ext ω; dsimp only [g, augSample, toAug]
        have hiff := last_mem_tildeRefSet_iff S 𝔖 (Zcalib · ω) (Ztest · ω) j
        by_cases hE : ω ∈ E
        · have hlast := hiff.mpr hE; rw [indicator_of_mem hE]
          simp [hlast, card_tildeRefSet_eq_card_refSet_add_one S 𝔖 _ _ j hlast, f, add_comm]
        · rw [indicator_of_notMem hE]; simp [mt hiff.mp hE],
      hSymG, show (fun ω ↦ ∑ k : Fin (n + 1), g (permAct (Equiv.swap k (Fin.last n))
        (augSample Zcalib Ztest j ω))) = NE.indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; let w := augSample Zcalib Ztest j ω; let R := tildeRefSet S 𝔖 w.1 w.2
      have hterm (k : Fin (n + 1)) :
          g (permAct (Equiv.swap k (Fin.last n)) w) = if k ∈ R then 1 / (#R : ℝ) else 0 := by
        have hiff : Fin.last n ∈ tildeRefSet S 𝔖 (w.1 ∘ Equiv.swap k (Fin.last n)) w.2 ↔ k ∈ R
            := by simpa only [R, Equiv.swap_apply_right] using
          mem_tildeRefSet_comp_perm_iff hPerm 𝔖 w.1 w.2 (Equiv.swap k (Fin.last n)) (Fin.last n)
        dsimp only [g, permAct]; by_cases hk : k ∈ R
        · simp [hk, hiff.mpr hk, card_tildeRefSet_comp_perm hPerm 𝔖 w.1 w.2]; rfl
        · simp [hk, mt hiff.mp hk]
      dsimp only [w] at hterm; simp_rw [hterm]; rcases R.eq_empty_or_nonempty with hR | hR
      · simp [NE, w, R, hR]
      · rw [indicator_of_mem hR, ← Finset.sum_filter, show Finset.univ.filter (· ∈ R) = R by
          ext; simp, Finset.sum_const, nsmul_eq_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hR))],
      integral_indicator_const 1 hNEM, smul_eq_mul, mul_one]
  rw [hNE_eq] at hint_le; have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hEp : 0 < μ.real E := ENNReal.toReal_pos hSel0 (measure_ne_top μ E)
  rw [cond_measureReal_eq_div hMeasE, div_le_iff₀ hEp, show (1 - α + ∫ ω, f ω ∂(μ[|E])) *
    μ.real E = (1 - α) * μ.real E + ∫ ω in E, f ω ∂μ by
      rw [add_mul, show (∫ ω, f ω ∂(μ[|E])) * μ.real E = ∫ ω in E, f ω ∂μ by
        rw [show μ[|E] = (μ E)⁻¹ • μ.restrict E from rfl, integral_smul_measure, ENNReal.toReal_inv,
          ← measureReal_def, smul_eq_mul, mul_comm (μ.real E)⁻¹, mul_assoc,
          inv_mul_cancel₀ hEp.ne', mul_one]]]
  nlinarith

/-- Split conformal prediction marginal coverage upper bound (`general.tex:34-36`). -/
theorem scp_marginal_coverage_le {μ : Measure Ω} [IsProbabilityMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V)) {Zcalib : Fin n → Ω → 𝒳 × 𝒴}
    {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC : ∀ i, Measurable (Zcalib i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hNoTies : ∀ᵐ ω ∂μ, Function.Injective (fun k : Fin (n + 1) ↦
      V (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j k).1
        (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) j k).2)) :
    μ.real {ω | (Ztest j ω).2 ∈ scpPredictionSet V (fun i ↦ Zcalib i ω)
      (fun ℓ ↦ (Ztest ℓ ω).1) α j} ≤ 1 - α + 1 / ((n : ℝ) + 1) := by
  have hCov := jomi_cond_coverage_le (V := V) (S := fun _ _ ↦ Finset.univ) hMeasV
    (fun _ _ _ ↦ rfl) measurable_const Set.univ hMeasC hMeasT j hExch hα₀ hα₁ hNoTies
    (by rw [scp_selectionEvent_eq]; simp)
  rw [scp_selectionEvent_eq, cond_univ] at hCov; simp only [coverageEvent_def,
    jomiPredictionSet_def, scp_refSet_eq, Finset.card_univ, Fintype.card_fin, integral_const,
    show μ.real Set.univ = 1 by simp [measureReal_def], one_smul] at hCov
  simpa [add_comm, scpPredictionSet_def] using hCov

/-- **Counterexample to the printed unconditioned expectation in Theorem 1(a)**
(`general.tex:261-265`): `(X_1, Y_1), (X_2, Y_2) ~ Unif(0, 1)` (`Y = X`), `V(x, y) = y`,
`Ŝ(X_1, X_2) = {0}` iff `X_1 < X_2`, `𝔖 = {univ}`, `α = 4/5`. -/
theorem exists_jomi_cond_coverage_gt_unconditional_bound :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Zcalib : Fin 1 → Ω → ℝ × ℝ) (Ztest : Fin 1 → Ω → ℝ × ℝ) (V : ℝ → ℝ → ℝ)
      (S : (Fin 1 → ℝ × ℝ) → (Fin 1 → ℝ) → Finset (Fin 1)) (𝔖 : Set (Finset (Fin 1))) (α : ℝ),
      0 ≤ α ∧ α < 1 ∧ IsCalibPermInvariant S ∧ IsCondExchangeableAt μ Zcalib Ztest 0 ∧
      (∀ i, Measurable (Zcalib i)) ∧ (∀ ℓ, Measurable (Ztest ℓ)) ∧
      Measurable (Function.uncurry V) ∧ Measurable (Function.uncurry S) ∧
      (∀ᵐ ω ∂μ, Function.Injective (fun k : Fin 2 ↦
        V (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) 0 k).1
          (augmentedTuple (fun i ↦ Zcalib i ω) (fun ℓ ↦ Ztest ℓ ω) 0 k).2)) ∧
      μ (selectionTaxonomyEvent
        (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) 0 𝔖) ≠ 0 ∧
      1 - α + ∫ ω, (1 / (1 + (#(refSet S 𝔖 (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1) 0
          (Ztest 0 ω).2) : ℝ))) ∂μ <
        (μ[|selectionTaxonomyEvent
          (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) 0 𝔖]).real
          (coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiPredictionSet V S 𝔖
            (fun i ↦ Zcalib i ω) (fun r ↦ (Ztest r ω).1) α ℓ) 0) := by
  classical
  let ν := TauCeti.Probability.uniformMeasure 0 1; let μ := ν.prod ν
  let Zc : Fin 1 → ℝ × ℝ → ℝ × ℝ := fun _ ω ↦ (ω.1, ω.1)
  let Zt : Fin 1 → ℝ × ℝ → ℝ × ℝ := fun _ ω ↦ (ω.2, ω.2)
  let S : SelFn 1 1 ℝ ℝ := fun dc dt ↦ if (dc 0).1 < dt 0 then {0} else ∅
  let A : Set (ℝ × ℝ) := {ω | ω.1 < ω.2}; let B : Set (ℝ × ℝ) := {ω | ω.2 < ω.1}
  let D : Set (ℝ × ℝ) := {ω | ω.1 = ω.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hB : MeasurableSet B := measurableSet_lt measurable_snd measurable_fst
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hD0 : μ D = 0 := (Measure.measure_prod_null hD).mpr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [show Prod.mk x ⁻¹' D = {x} by ext; simp [D, eq_comm],
      TauCeti.Probability.uniformMeasure_apply]
    simp [measure_mono_null inter_subset_left Real.volume_singleton])
  have hAB : μ.real B = μ.real A := by
    rw [measureReal_def, measureReal_def, show B = Prod.swap ⁻¹' A by ext; simp [A, B],
      ← Measure.map_apply measurable_swap hA, Measure.prod_swap]
  have hA_half : μ.real A = 1 / 2 := by
    have h1 : μ.real Set.univ = 1 := by simp [measureReal_def]
    rw [show (Set.univ : Set (ℝ × ℝ)) = A ∪ (B ∪ D) by
        ext ω; simp only [A, B, D, mem_univ, mem_union, mem_ofPred_eq, true_iff]
        exact (lt_trichotomy ω.1 ω.2).elim Or.inl
          fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl),
      measureReal_union (disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [A, B, D, mem_union, mem_ofPred_eq] at h1 h2; rcases h2 with h2 | h2 <;> linarith)
        (hB.union hD),
      measureReal_union (disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [B, D, mem_ofPred_eq] at h1 h2; linarith) hD,
      hAB, show μ.real D = 0 by simp [measureReal_def, hD0]] at h1; linarith
  have hsel : selectionTaxonomyEvent (fun ω ↦ S (Zc · ω) fun ℓ ↦ (Zt ℓ ω).1) 0 Set.univ = A := by
    ext ω; by_cases h : ω.1 < ω.2 <;> simp [selectionTaxonomyEvent_def, S, Zc, Zt, A, h]
  refine ⟨ℝ × ℝ, inferInstance, μ, inferInstance, Zc, Zt, fun _ y ↦ y, S, Set.univ, (4 / 5 : ℝ),
    by norm_num, by norm_num, fun σ _ _ ↦ by rw [Subsingleton.elim σ (Equiv.refl _)]; rfl, ?_,
    fun _ ↦ measurable_fst.prodMk measurable_fst, fun _ ↦ measurable_snd.prodMk measurable_snd,
    measurable_snd, Measurable.ite (measurableSet_lt (measurable_fst.comp
      ((measurable_pi_apply 0).comp measurable_fst)) ((measurable_pi_apply 0).comp measurable_snd))
      measurable_const measurable_const, ?_, (by
        rw [hsel]; intro h0; have : μ.real A = 0 := by simp [measureReal_def, h0]
        linarith), ?_⟩
  · intro σ; rcases (by fin_cases σ <;> decide : σ = Equiv.refl (Fin 2) ∨ σ = Equiv.swap 0 1)
      with rfl | rfl; · rfl
    have hcomp : augSample Zc Zt 0 ∘ Prod.swap = fun ω : ℝ × ℝ ↦ (augmentedTuple (Zc · ω)
        (Zt · ω) 0 ∘ Equiv.swap 0 1, otherTestCovariates (Zt · ω) 0) := funext fun ω ↦ Prod.ext
      (funext fun k ↦ by fin_cases k <;> simp [augSample, toAug, augmentedTuple_def, Zc, Zt,
        Fin.snoc]) (funext fun ℓ ↦ False.elim (ℓ.2 (Subsingleton.elim _ _)))
    change Measure.map _ μ = Measure.map (augSample Zc Zt 0) μ; rw [← hcomp, ← Measure.map_map
      (measurable_augSample (by fun_prop) (by fun_prop) 0) measurable_swap, Measure.prod_swap]
  · filter_upwards [compl_mem_ae_iff.mpr hD0] with ω hne k₁ k₂ h
    fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact False.elim (hne (by
      simpa [D, Zc, Zt, augmentedTuple_def, Fin.snoc, eq_comm] using h))
  · have href (ω : ℝ × ℝ) : refSet S Set.univ (Zc · ω) (fun ℓ ↦ (Zt ℓ ω).1) 0 (Zt 0 ω).2 =
        if ω.2 < ω.1 then {0} else ∅ := by
      by_cases h : ω.2 < ω.1 <;> (ext i; fin_cases i; simp [refSet_def, swapSelection_def,
        swapCalib_def, S, Zc, Zt, h])
    rw [hsel, cond_measureReal_eq_div hA, show A ∩ coverageEvent (fun ℓ ω ↦ (Zt ℓ ω).2)
        (fun ℓ ω ↦ jomiPredictionSet (fun _ y ↦ y) S Set.univ (Zc · ω) (fun r ↦ (Zt r ω).1)
          (4 / 5) ℓ) 0 = A by
        ext ω; simp only [A, mem_inter_iff, mem_ofPred_eq, mem_coverageEvent_iff,
          mem_jomiPredictionSet_iff, and_iff_left_iff_imp, href]
        intro hlt; split_ifs with h; · linarith
        exact coe_le_augmentedQuantile_empty (by norm_num) (by norm_num) _ _, hA_half]
    simp_rw [href]
    simp_rw [show ∀ ω : ℝ × ℝ, (1 / (1 + (#(if ω.2 < ω.1 then ({0} : Finset (Fin 1)) else ∅) :
        ℝ))) = 1 - (1 / 2 : ℝ) * B.indicator (fun _ ↦ (1 : ℝ)) ω from fun ω ↦ by
      by_cases h : ω.2 < ω.1 <;> simp [B, h]; norm_num]
    rw [integral_sub (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hB
      |>.const_mul (1 / 2 : ℝ)), integral_const, integral_const_mul, integral_indicator_const 1 hB,
      smul_eq_mul, mul_one, hAB, hA_half, show μ.real Set.univ = 1 by simp [measureReal_def],
      smul_eq_mul]; norm_num

/-- **Theorem 1(b), exact randomized selection-conditional validity** (`general.tex:266-273`,
proof in `appendix.tex:948-1014`). -/
theorem jomiRand_cond_coverage_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V))
    {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)} (hPerm : IsCalibPermInvariant S)
    (hMeasS : Measurable (Function.uncurry S)) (𝔖 : Set (Finset (Fin m)))
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC : ∀ i, Measurable (Zcalib i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {Uj : Ω → ℝ}
    (hLawU : HasLaw Uj (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hIndep : IndepFun (fun ω ↦ (fun i ↦ Zcalib i ω, fun ℓ ↦ Ztest ℓ ω)) Uj μ)
    (hSel0 : μ (selectionTaxonomyEvent
      (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖) ≠ 0) :
    (μ[|selectionTaxonomyEvent (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖]).real
      (coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiRandPredictionSet V S 𝔖
        (fun i ↦ Zcalib i ω) (fun r ↦ (Ztest r ω).1) α ℓ (Uj ω)) j) = 1 - α := by
  classical
  let E := selectionTaxonomyEvent (fun ω ↦ S (Zcalib · ω) fun ℓ ↦ (Ztest ℓ ω).1) j 𝔖
  let C := coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiRandPredictionSet V S 𝔖
    (Zcalib · ω) (fun r ↦ (Ztest r ω).1) α ℓ (Uj ω)) j
  have hMeasE : MeasurableSet E := measurableSet_selectionTaxonomyEvent
    (measurable_sel hMeasS hMeasC hMeasT) j 𝔖
  have hAug := measurable_augSample hMeasC hMeasT j
  let W := augSample Zcalib Ztest j; let ν := TauCeti.Probability.uniformMeasure 0 1
  have hProdLaw : HasLaw (fun ω ↦ (W ω, Uj ω)) ((μ.map W).prod ν) μ :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hAug.aemeasurable) hLawU).mp
      (hIndep.comp (measurable_toAug j) measurable_id)
  let sc (z : 𝒳 × 𝒴) := V z.1 z.2; let Rof (w : AugSpace 𝒳 𝒴 n m j) := tildeRefSet S 𝔖 w.1 w.2
  let G : Set (AugSpace 𝒳 𝒴 n m j × ℝ) := {p | Fin.last n ∈ Rof p.1 ∧
    (#((Rof p.1).filter fun r ↦ sc (p.1.1 (Fin.last n)) < sc (p.1.1 r)) : ℝ) +
      p.2 * (#((Rof p.1).filter fun r ↦ sc (p.1.1 (Fin.last n)) = sc (p.1.1 r)) : ℝ) ≤
      (1 - α) * (#(Rof p.1) : ℝ)}
  have hMeasG : MeasurableSet G := by
    refine measurableSet_finset_case ((measurable_tildeRefSet hMeasS 𝔖 j).comp measurable_fst)
      (P := fun T (p : AugSpace 𝒳 𝒴 n m j × ℝ) ↦ Fin.last n ∈ T ∧
        (#(T.filter fun r ↦ sc (p.1.1 (Fin.last n)) < sc (p.1.1 r)) : ℝ) +
          p.2 * (#(T.filter fun r ↦ sc (p.1.1 (Fin.last n)) = sc (p.1.1 r)) : ℝ) ≤
          (1 - α) * (#T : ℝ)) fun T ↦ ?_
    by_cases hlast : Fin.last n ∈ T
    · have hSc (k : Fin (n + 1)) : Measurable fun p : AugSpace 𝒳 𝒴 n m j × ℝ ↦ sc (p.1.1 k) :=
        hMeasV.comp ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))
      simpa only [hlast, true_and, Pi.add_apply, Pi.mul_apply] using measurableSet_le
        ((measurable_card_filter T fun r _ ↦ measurableSet_lt (hSc (Fin.last n)) (hSc r)).add
          (measurable_snd.mul (measurable_card_filter T fun r _ ↦
            measurableSet_eq_fun (hSc (Fin.last n)) (hSc r))))
        (measurable_const (a := (1 - α) * #T))
    · simpa only [hlast, false_and, ofPred_false] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set (AugSpace 𝒳 𝒴 n m j × ℝ)))
  have hpreG : (fun ω ↦ (W ω, Uj ω)) ⁻¹' G = E ∩ C := by
    ext ω; simp only [Set.mem_preimage, G, Rof, sc, mem_ofPred_eq, W, augSample, toAug,
      mem_inter_iff, E, C, mem_selectionTaxonomyEvent_iff, mem_coverageEvent_iff,
      mem_jomiRandPredictionSet_iff, augmentedTuple_last]
    let dc := (Zcalib · ω); let zt := (Ztest · ω); let atup := augmentedTuple dc zt j
    let R := refSet S 𝔖 dc (fun ℓ ↦ (zt ℓ).1) j (zt j).2
    let Rplus := tildeRefSet S 𝔖 atup (otherTestCovariates zt j)
    have hiff_last := last_mem_tildeRefSet_iff S 𝔖 dc zt j
    have hstat (hlast : Fin.last n ∈ Rplus) : jomiRandStat V S 𝔖 dc (fun ℓ ↦ (zt ℓ).1) j
        (Uj ω) (zt j).2 ≤ 1 - α ↔ (#(Rplus.filter fun r ↦ V (zt j).1 (zt j).2 < V (atup r).1
        (atup r).2) : ℝ) + Uj ω * (#(Rplus.filter fun r ↦ V (zt j).1 (zt j).2 = V (atup r).1
        (atup r).2) : ℝ) ≤ (1 - α) * (#Rplus : ℝ) := by
      have hgt := card_tildeRefSet_filter_of_last S 𝔖 dc zt j hlast
        fun z ↦ V (zt j).1 (zt j).2 < V z.1 z.2
      have heq := card_tildeRefSet_filter_of_last S 𝔖 dc zt j hlast
        fun z ↦ V (zt j).1 (zt j).2 = V z.1 z.2
      simp only [lt_irrefl, ↓reduceIte, zero_add] at hgt; simp only [↓reduceIte] at heq
      rw [jomiRandStat_def, div_le_iff₀ (by positivity)]
      change ((#(R.filter fun i ↦ V (zt j).1 (zt j).2 < V (dc i).1 (dc i).2) : ℝ) + Uj ω * (1 +
          (#(R.filter fun i ↦ V (zt j).1 (zt j).2 = V (dc i).1 (dc i).2) : ℝ))) ≤
          (1 - α) * (1 + (#R : ℝ)) ↔ _
      rw [show #(Rplus.filter fun r ↦ V (zt j).1 (zt j).2 < V (atup r).1 (atup r).2) = _ from hgt,
        show #(Rplus.filter fun r ↦ V (zt j).1 (zt j).2 = V (atup r).1 (atup r).2) = _ from heq,
        card_tildeRefSet_eq_card_refSet_add_one S 𝔖 dc zt j hlast]
      dsimp only [R]; push_cast; ring_nf
    exact ⟨fun ⟨hlast, hle⟩ ↦ ⟨hiff_last.mp hlast, (hstat hlast).mpr hle⟩,
      fun ⟨hsel, hcov⟩ ↦ ⟨hiff_last.mpr hsel, (hstat (hiff_last.mpr hsel)).mp hcov⟩⟩
  let f (w : AugSpace 𝒳 𝒴 n m j) : ℝ := ν.real (Prod.mk w ⁻¹' G)
  have hfM : Measurable f := (measurable_measure_prodMk_left_finite hMeasG).ennreal_toReal
  have hProd_eq : ((μ.map W).prod ν).real G = ∫ w, f w ∂(μ.map W) := by
    rw [Measure.real, Measure.prod_apply hMeasG, ← integral_toReal (measurable_measure_prodMk_left
      hMeasG).aemeasurable (Filter.Eventually.of_forall fun _ ↦ measure_lt_top ν _)]; rfl
  have hSymF := (sum_symmetrize_integral hExch hMeasC hMeasT hfM ⟨1, fun w ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩).2
  have hSwapF (w : AugSpace 𝒳 𝒴 n m j) (k : Fin (n + 1)) (P : ℝ → ℝ → Prop) :
      #((Rof (permAct (Equiv.swap k (Fin.last n)) w)).filter fun r ↦ P (sc ((permAct
        (Equiv.swap k (Fin.last n)) w).1 (Fin.last n))) (sc ((permAct (Equiv.swap k (Fin.last n))
        w).1 r))) = #((Rof w).filter fun r ↦ P (sc (w.1 k)) (sc (w.1 r))) := by
    let σ := Equiv.swap k (Fin.last n); refine Finset.card_bij (fun r _ ↦ σ r)
      (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h) fun r hr ↦ ?_
    · rcases Finset.mem_filter.mp hr with ⟨hr1, hr2⟩; simp only [permAct, Function.comp_apply,
        Equiv.swap_apply_right] at hr2
      exact Finset.mem_filter.mpr
        ⟨(mem_tildeRefSet_comp_perm_iff hPerm 𝔖 w.1 w.2 σ r).mp hr1, hr2⟩
    · rcases Finset.mem_filter.mp hr with ⟨hr1, hr2⟩; have hss : σ (σ r) = r := by simp [σ]
      refine ⟨σ r, Finset.mem_filter.mpr ⟨(mem_tildeRefSet_comp_perm_iff hPerm 𝔖 w.1 w.2 σ
        (σ r)).mpr (by rwa [hss]), ?_⟩, hss⟩; simp only [permAct, Function.comp_apply,
          Equiv.swap_apply_right]; change P (sc (w.1 k)) (sc (w.1 (σ (σ r)))); rwa [hss]
  have hSymF_rhs : (∫ ω, (∑ k : Fin (n + 1), f (permAct (Equiv.swap k (Fin.last n)) (W ω))) ∂μ) =
      (1 - α) * ∫ ω, (#(Rof (W ω)) : ℝ) ∂μ := by
    rw [show (fun ω ↦ ∑ k : Fin (n + 1), f (permAct (Equiv.swap k (Fin.last n)) (W ω))) =
        fun ω ↦ (1 - α) * (#(Rof (W ω)) : ℝ) by
      ext ω; let w := W ω; let R := Rof w
      have hterm (k : Fin (n + 1)) : f (permAct (Equiv.swap k (Fin.last n)) w) =
          if k ∈ R then ν.real {u : ℝ | (#(R.filter fun r ↦ sc (w.1 k) < sc (w.1 r)) : ℝ) +
            u * (#(R.filter fun r ↦ sc (w.1 k) = sc (w.1 r)) : ℝ) ≤ (1 - α) * (#R : ℝ)}
          else 0 := by
        let σ := Equiv.swap k (Fin.last n)
        have hlast_iff : Fin.last n ∈ Rof (permAct σ w) ↔ k ∈ R := by
          have h := mem_tildeRefSet_comp_perm_iff hPerm 𝔖 w.1 w.2 σ (Fin.last n)
          simpa only [Rof, permAct, σ, Equiv.swap_apply_right] using h
        by_cases hk : k ∈ R
        · simp only [hk, ↓reduceIte]; dsimp only [f]; congr 1; ext u
          change (permAct σ w, u) ∈ G ↔ _
          simp only [G, mem_ofPred_eq, hlast_iff.mpr hk, true_and]
          rw [show #(Rof (permAct σ w)) = #R from card_tildeRefSet_comp_perm hPerm 𝔖 w.1 w.2 σ,
            hSwapF w k (· < ·), hSwapF w k (· = ·)]
        · simp only [hk, ↓reduceIte]; dsimp only [f]; rw [show Prod.mk (permAct σ w) ⁻¹' G = ∅ by
            ext u; change (permAct σ w, u) ∈ G ↔ False; simp only [G, mem_ofPred_eq, iff_false,
              not_and]; exact fun h1 ↦ False.elim (hk (hlast_iff.mp h1)), measureReal_empty]
      dsimp only [w] at hterm; simp_rw [hterm]
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ R) = R by ext; simp,
        sum_uniform_tieBreak_measureReal_eq_min R (fun r ↦ sc (w.1 r))
          (mul_nonneg (sub_nonneg.mpr hα₁) (Nat.cast_nonneg _)),
        min_eq_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self 1 hα₀))]]
    exact integral_const_mul _ _
  have hEq : ((n : ℝ) + 1) * μ.real (E ∩ C) = (1 - α) * (((n : ℝ) + 1) * μ.real E) := by
    rw [show μ.real (E ∩ C) = ∫ w, f w ∂(μ.map W) by
        rw [← hpreG]; exact (hProdLaw.measureReal_eq hMeasG).trans hProd_eq,
      integral_map hAug.aemeasurable hfM.aestronglyMeasurable, hSymF, hSymF_rhs,
      (sum_symmetrize_selectionEvent hPerm hMeasS 𝔖 hExch hMeasC hMeasT).2]
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hEp : 0 < μ.real E := ENNReal.toReal_pos hSel0 (measure_ne_top μ E)
  rw [cond_measureReal_eq_div hMeasE, show μ.real (E ∩ C) = (1 - α) * μ.real E by nlinarith,
    mul_div_cancel_right₀ _ hEp.ne']

/-- Corollary of Theorem 1(b) for a jointly independent family `U : Fin m → Ω → ℝ`
(`general.tex:221-230, 266-273`). -/
theorem jomiRand_cond_coverage_eq_of_indep_family {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : 𝒳 → 𝒴 → ℝ} (hMeasV : Measurable (Function.uncurry V))
    {S : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)} (hPerm : IsCalibPermInvariant S)
    (hMeasS : Measurable (Function.uncurry S)) (𝔖 : Set (Finset (Fin m)))
    {Zcalib : Fin n → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC : ∀ i, Measurable (Zcalib i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib Ztest j)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {U : Fin m → Ω → ℝ}
    (hLawU : HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hIndep : IndepFun (fun ω ↦ (fun i ↦ Zcalib i ω, fun ℓ ↦ Ztest ℓ ω)) (fun ω ℓ ↦ U ℓ ω) μ)
    (hSel0 : μ (selectionTaxonomyEvent
      (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖) ≠ 0) :
    (μ[|selectionTaxonomyEvent (fun ω ↦ S (fun i ↦ Zcalib i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) j 𝔖]).real
      (coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ jomiRandPredictionSet V S 𝔖
        (fun i ↦ Zcalib i ω) (fun r ↦ (Ztest r ω).1) α ℓ (U ℓ ω)) j) = 1 - α :=
  jomiRand_cond_coverage_eq hMeasV hPerm hMeasS 𝔖 hMeasC hMeasT j hExch hα₀ hα₁ hLawU
    (hIndep.comp measurable_id (measurable_pi_apply j)) hSel0
end ConditionalValidityProofs
end Papers.arxiv_2403_03868
