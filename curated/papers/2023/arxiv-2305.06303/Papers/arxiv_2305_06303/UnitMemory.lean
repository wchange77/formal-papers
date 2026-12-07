module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Nikhil Krishnan, Myna Vajha, Vinayak
   Ramkumar, P. Vijay Kumar, "Explicit Information-Debt-Optimal Streaming Codes With Small
   Memory", arXiv:2305.06303 (v1), https://arxiv.org/abs/2305.06303. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06303.UnitMemoryLemma
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Construction A: Theorem 1 Refutation, Exact Dichotomy, and Positive-Exponent Repair

This module formalizes Theorem 1 (Section III.B) of M. Nikhil Krishnan, Myna Vajha,
Vinayak Ramkumar, and P. Vijay Kumar, *Explicit Information-Debt-Optimal Streaming Codes With Small
Memory* (`arXiv:2305.06303v1`), together with the concrete and general refutations of the
unconditional unit-memory claim (`constrACode`) and the unconditional `constrAPosCode` repair.

## Main declarations

* `Papers.arxiv_2305_06303.errataWindowR`, `Papers.arxiv_2305_06303.errataFullPattern`,
  `Papers.arxiv_2305_06303.not_hasDominantPerm_errataWindowR`,
  `Papers.arxiv_2305_06303.not_isConstrainedDominantSubmatrix_errataWindowR_zero`,
  `Papers.arxiv_2305_06303.det_Gdec_constrACode_errataWindowR`,
  `Papers.arxiv_2305_06303.not_isIDOSCode_constrACode_four_two`: concrete `(4, 2, 1, 2)`
  refutations of `constrACode`.
* `Papers.arxiv_2305_06303.not_isIDOSCode_constrACode_of_parameters`,
  `Papers.arxiv_2305_06303.not_isIDOSCode_constrACode_thmConstrA`,
  `Papers.arxiv_2305_06303.exists_isPrimitiveElement_galoisField_two_37_and_not_isIDOSCode`:
  general refutation across all parameters satisfying `2 ≤ k` and `k ≤ (τ - 1) * (n - k)`.
* `Papers.arxiv_2305_06303.hasDominantPerm_unitMemMdec_constrAPos`,
  `Papers.arxiv_2305_06303.isIDOSCode_constrAPosCode`,
  `Papers.arxiv_2305_06303.exists_isIDOSCode_constrAPosCode_galoisField`,
  `Papers.arxiv_2305_06303.exists_isIDOSCode_constrAPosCode_four_two_galoisField_49`: repaired
  unconditional unit-memory `i`DOS theorem for `constrAPosCode` and concrete ground witness.
* `Papers.arxiv_2305_06303.hasDominantPerm_unitMemMdec_constrA`,
  `Papers.arxiv_2305_06303.isIDOSCode_constrACode_of_gt_delay_slack`,
  `Papers.arxiv_2305_06303.isIDOSCode_constrACode_of_k_le_one`,
  `Papers.arxiv_2305_06303.isIDOSCode_constrACode_of_tau_le_one`,
  `Papers.arxiv_2305_06303.isIDOSCode_constrACode_of_tau_eq_zero`,
  `Papers.arxiv_2305_06303.isIDOSCode_constrACode_iff_of_primitiveElement`: exact `i`DOS
  dichotomy `k ≤ 1 ∨ (τ - 1) * (n - k) < k` for `constrACode` when `d > (n - 1) k^2 (τ + 1)`.
* `Papers.arxiv_2305_06303.isUnitMemWorstCaseWindow_four_two_profiles`,
  `Papers.arxiv_2305_06303.unitMemWindowNonCollision_four_two_iff`,
  `Papers.arxiv_2305_06303.det_Gdec_constrACode_four_two_ne_zero_of_sound_profile`:
  complete Section III.A classification of `(4, 2, 1, 2)` worst-case windows, proving
  `UnitMemWindowNonCollision`, `HasDominantPerm`, and `Gdec.det ≠ 0` (for `d > 36`) on all six
  sound profiles `(2)`, `(0, 4)`, `(1, 3)`, `(0, 2, 4)`, `(0, 3, 3)`, and `(1, 2, 3)`.
-/

public section

namespace Papers.arxiv_2305_06303

open Matrix BigOperators

/-! ## Concrete `(4, 2, 1, 2)` Counterexample to Construction A -/

/-- The $\ell = 3$ worst-case window $\mathcal{R}_0 = \{0\}, \mathcal{R}_1 = \{3\}, \mathcal{R}_2
= \{0, 1, 2, 3\}$ for $(n = 4, k = 2, m = 1, \tau = 2)$ with counts $(1, 1, 4)$ (Fig. 6(c)). -/
def errataWindowR : Fin 3 → Finset (Fin 4) :=
  ![({0} : Finset (Fin 4)), {3}, {0, 1, 2, 3}]

/-- `errataWindowR` satisfies the unit-memory worst-case window conditions for
`(n = 4, k = 2, τ = 2, ℓ = 3)`. -/
theorem isUnitMemWorstCaseWindow_errataWindowR :
    IsUnitMemWorstCaseWindow 4 2 2 3 errataWindowR := by
  rw [isUnitMemWorstCaseWindow_iff, isWorstCaseWindow_def]
  refine ⟨⟨by decide, by decide⟩, by decide, ?_⟩
  intro ℓ' h1 h2
  interval_cases ℓ' <;> decide

/-- A full `(4, 2, 1, 2)`-acceptable symbol erasure pattern whose first zero-debt window
`[1 : 3]` realizes `errataWindowR`. -/
def errataFullPattern : ErasurePattern 4
  | 0 => ∅
  | 1 => {0}
  | 2 => {3}
  | 3 => {0, 1, 2, 3}
  | _ + 4 => {0, 1}

theorem errataFullPattern_window (t : Fin 3) :
    errataFullPattern (0 + (t.val + 1)) = errataWindowR t := by
  fin_cases t <;> rfl

private theorem infoDebt_errataFullPattern :
    infoDebt 2 errataFullPattern 0 = 0 ∧
    infoDebt 2 errataFullPattern 1 = 1 ∧
    infoDebt 2 errataFullPattern 2 = 2 ∧
    ∀ d : ℕ, infoDebt 2 errataFullPattern (d + 3) = 0 := by
  have h0 : infoDebt 2 errataFullPattern 0 = 0 := infoDebt_zero 2 errataFullPattern
  have h1 : infoDebt 2 errataFullPattern 1 = 1 := by rw [infoDebt_succ, h0]; decide
  have h2 : infoDebt 2 errataFullPattern 2 = 2 := by rw [infoDebt_succ, h1]; decide
  refine ⟨h0, h1, h2, fun d ↦ ?_⟩
  induction d with
  | zero => rw [infoDebt_succ, h2]; decide
  | succ d ih =>
    rw [Nat.add_right_comm d 1 3, infoDebt_succ, ih]
    have hpat : errataFullPattern (d + 4) = {0, 1} := rfl
    change (0 + 2) - (errataFullPattern (d + 4)).card = 0
    rw [hpat]
    rfl

/-- `errataFullPattern` is a `(4, 2, 1, 2)`-acceptable erasure pattern. -/
theorem isAcceptablePattern_errataFullPattern :
    IsAcceptablePattern 4 2 1 2 errataFullPattern := by
  rw [isAcceptablePattern_def]
  rcases infoDebt_errataFullPattern with ⟨h0, h1, h2, h3⟩
  refine ⟨fun t ht ↦ ?_, fun t ht0 ↦ ?_⟩
  · match t with
    | 1 => rw [h1]; omega
    | 2 => rw [h2]
    | d + 3 => rw [h3 d]; omega
  · match t with
    | 0 => exact ⟨3, by omega, by omega, h3 0⟩
    | 1 => rw [h1] at ht0; contradiction
    | 2 => rw [h2] at ht0; contradiction
    | d + 3 => exact ⟨1, by omega, by omega, h3 (d + 1)⟩

/-- `[1 : 3]` (`θ = 0, ℓ = 3`) is a minimal zero-debt window of `errataFullPattern`. -/
theorem isZeroDebtWindow_errataFullPattern :
    IsZeroDebtWindow 2 errataFullPattern 0 3 := by
  rw [isZeroDebtWindow_def]
  rcases infoDebt_errataFullPattern with ⟨h0, h1, h2, h3⟩
  refine ⟨by omega, h0, fun ℓ' hlo hhi ↦ ?_, h3 0⟩
  interval_cases ℓ'
  · rw [Nat.zero_add, h1]; omega
  · rw [Nat.zero_add, h2]; omega

/-- In `unitMemMdec (constrAM0 4 2) (constrAM1 4 2) errataWindowR _`, column `0` and column `1`
are identical. -/
theorem unitMemMdec_errataWindowR_col_zero_eq_col_one (row : Fin (3 * 2)) :
    unitMemMdec (constrAM0 4 2) (constrAM1 4 2) errataWindowR
        isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq row 0 =
      unitMemMdec (constrAM0 4 2) (constrAM1 4 2) errataWindowR
        isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq row 1 := by
  have hsum := isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq
  have hmem := windowRow_snd_mem errataWindowR hsum row
  have hc0 : windowCol (0 : Fin (3 * 2)) = (0, 0) :=
    windowCol_finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))
  have hc1 : windowCol (1 : Fin (3 * 2)) = (0, 1) :=
    windowCol_finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))
  simp only [unitMemMdec_apply, hc0, hc1]
  rcases hrow : windowRow errataWindowR hsum row with ⟨r, i⟩
  rw [hrow] at hmem
  dsimp at hmem ⊢
  fin_cases r <;> dsimp only at hmem ⊢
  · have hi : i = 0 := by simpa [errataWindowR] using hmem
    subst hi
    simp [unitMemCheckM_prod_apply, constrAM0_apply]
  · have hi : i = 3 := by simpa [errataWindowR] using hmem
    subst hi
    simp [unitMemCheckM_prod_apply, constrAM1_apply]
  · simp [unitMemCheckM_prod_apply]

/-- The decoding exponent matrix `M_dec` for `errataWindowR` under Construction A does not possess
a dominant permutation. -/
theorem not_hasDominantPerm_errataWindowR :
    ¬ HasDominantPerm (unitMemMdec (constrAM0 4 2) (constrAM1 4 2) errataWindowR
      isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq) := by
  intro hdom
  rw [hasDominantPerm_iff] at hdom
  rcases hdom with ⟨σ, hσ⟩
  let M := unitMemMdec (constrAM0 4 2) (constrAM1 4 2) errataWindowR
    isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq
  let τ : Equiv.Perm (Fin (3 * 2)) := (Equiv.swap (0 : Fin (3 * 2)) (1 : Fin (3 * 2))).trans σ
  have hne : τ ≠ σ := by
    intro heq
    have h0 := congrFun (congrArg DFunLike.coe heq) (0 : Fin (3 * 2))
    simp only [τ, Equiv.trans_apply, Equiv.swap_apply_left] at h0
    have hinj := σ.injective h0
    revert hinj
    decide
  have hsum_eq : permSum M τ = permSum M σ := by
    rw [permSum_def, permSum_def]
    calc ∑ c : Fin (3 * 2), M (τ c) c
        = ∑ c : Fin (3 * 2),
            M (σ (Equiv.swap (0 : Fin (3 * 2)) 1 c)) (Equiv.swap (0 : Fin (3 * 2)) 1 c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp [τ]
          by_cases hc0 : c = 0
          · subst hc0
            rw [Equiv.swap_apply_left]
            exact unitMemMdec_errataWindowR_col_zero_eq_col_one _
          · by_cases hc1 : c = 1
            · subst hc1
              rw [Equiv.swap_apply_right]
              exact (unitMemMdec_errataWindowR_col_zero_eq_col_one _).symm
            · rw [Equiv.swap_apply_of_ne_of_ne hc0 hc1]
      _ = ∑ c : Fin (3 * 2), M (σ c) c :=
          Equiv.sum_comp (Equiv.swap (0 : Fin (3 * 2)) 1) (fun c ↦ M (σ c) c)
  exact lt_irrefl _ (hsum_eq ▸ hσ.lt_of_ne hne)

/-- On `errataWindowR`, thick column `t = 0` of `unitMemMdec` for Construction A does not have a
constrained dominant submatrix relative to `unitMemAdmissible`. -/
theorem not_isConstrainedDominantSubmatrix_errataWindowR_zero :
    ¬ IsConstrainedDominantSubmatrix
        (colSubmatrix
          (unitMemMdec (constrAM0 4 2) (constrAM1 4 2) errataWindowR
            isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq)
          (thickCol 3 2 0) (card_thickCol 3 2 0))
        (unitMemAdmissible errataWindowR
          isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq 0)
        (thickCol 3 2 0) (card_thickCol 3 2 0) := by
  intro hcon
  have hdom := hcon.hasDominantPerm
  rw [hasDominantPerm_iff] at hdom
  rcases hdom with ⟨σ, hσ⟩
  let B := rowSubmatrix
    (colSubmatrix
      (unitMemMdec (constrAM0 4 2) (constrAM1 4 2) errataWindowR
        isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq)
      (thickCol 3 2 0) (card_thickCol 3 2 0))
    (thickCol 3 2 0) (card_thickCol 3 2 0)
  have hcol_eq : ∀ i : Fin 2, B i 0 = B i 1 := by
    intro i
    have h0 : (thickCol 3 2 0).orderEmbOfFin (card_thickCol 3 2 0) 0 = (0 : Fin 6) := by
      rw [thickCol_orderEmbOfFin]; ext; rw [thickColEmb_val]; rfl
    have h1 : (thickCol 3 2 0).orderEmbOfFin (card_thickCol 3 2 0) 1 = (1 : Fin 6) := by
      rw [thickCol_orderEmbOfFin]; ext; rw [thickColEmb_val]; rfl
    dsimp only [B]
    rw [rowSubmatrix_apply, rowSubmatrix_apply, colSubmatrix_apply, colSubmatrix_apply, h0, h1]
    exact unitMemMdec_errataWindowR_col_zero_eq_col_one _
  let τ : Equiv.Perm (Fin 2) := (Equiv.swap (0 : Fin 2) 1).trans σ
  have hne : τ ≠ σ := by
    intro heq
    have h0 := congrFun (congrArg DFunLike.coe heq) (0 : Fin 2)
    simp only [τ, Equiv.trans_apply, Equiv.swap_apply_left] at h0
    have hinj := σ.injective h0
    revert hinj
    decide
  have hsum : permSum B τ = permSum B σ := by
    rw [permSum_def, permSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
    have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
    simp only [τ, Equiv.trans_apply, hs0, hs1]
    rw [← hcol_eq (σ 0), hcol_eq (σ 1), add_comm (B (σ 1) 1)]
  exact lt_irrefl _ (hsum ▸ hσ.lt_of_ne hne)

/-- For every commutative ring `F` and every `α : F`, the window decoding matrix `G_dec` of
`constrACode α 4 2` on `errataWindowR` has determinant `0`. -/
theorem det_Gdec_constrACode_errataWindowR {F : Type*} [CommRing F] (α : F) :
    (Gdec (constrACode α 4 2) errataWindowR
      isUnitMemWorstCaseWindow_errataWindowR.sum_card_eq).det = 0 := by
  rw [← expMatrix_unitMemMdec_constrA]
  refine Matrix.det_zero_of_column_eq (i := (0 : Fin 6)) (j := (1 : Fin 6)) (by decide) ?_
  intro row
  simp only [expMatrix_apply, unitMemMdec_errataWindowR_col_zero_eq_col_one row]

/-- For every nontrivial ring `F` and every `α : F`, `constrACode α 4 2` is not a
`(4, 2, 1, 2)` `i`DOS code. -/
theorem not_isIDOSCode_constrACode_four_two {F : Type*} [Ring F] [Nontrivial F] (α : F) :
    ¬ IsIDOSCode (constrACode α 4 2) 2 := by
  intro hidos
  rw [isIDOSCode_def] at hidos
  let s₁ : ℕ → Fin 2 → F := 0
  let s₂ : ℕ → Fin 2 → F := fun t ↦ if t = 1 then ![(1 : F), -1] else 0
  have hpast : ∀ t : ℕ, 1 ≤ t → t ≤ 0 → s₁ t = s₂ t := fun _ ht1 ht2 ↦ by omega
  have hrec : ∀ t : ℕ, 1 ≤ t → t ≤ 3 → ∀ j ∈ errataFullPattern (0 + t),
      (constrACode α 4 2).encode s₁ (0 + t) j =
        (constrACode α 4 2).encode s₂ (0 + t) j := by
    intro t ht1 ht2 j hj
    rw [Nat.zero_add] at hj ⊢
    rw [ConvCode.encode_zero_stream, Pi.zero_apply]
    interval_cases t
    · have hj0 : j = 0 := by simpa [errataFullPattern] using hj
      subst hj0
      rw [ConvCode.encode_one]
      simp [s₂, mulVec, dotProduct, Fin.sum_univ_two, constrAM0_apply, expMatrix_apply]
    · have hj3 : j = 3 := by simpa [errataFullPattern] using hj
      subst hj3
      rw [ConvCode.encode_unitMem_of_two_le _ _ (by omega : 2 ≤ 2)]
      simp [s₂, mulVec, dotProduct, Fin.sum_univ_two, constrAM1_apply, expMatrix_apply]
    · rw [ConvCode.encode_unitMem_of_two_le _ _ (by omega : 2 ≤ 3)]
      simp [s₂]
  have h1 := hidos errataFullPattern isAcceptablePattern_errataFullPattern 0 3
    isZeroDebtWindow_errataFullPattern s₁ s₂ hpast hrec 1 (by omega) (by omega)
  exact zero_ne_one (congrFun h1 0)

/-! ## General Refutation of Construction A for `2 ≤ k` and `k ≤ (τ - 1)(n - k)` -/

/-- General collision erasure pattern for `2 ≤ k < n`: receives `{0}` at `t = 1` (selecting row
`0` of `M^{(0)}`), the top `k - 1` rows `{n - (k - 1), ..., n - 1}` at `t = 2` (including row
`n - 1` of `M^{(1)}`), and all `n` symbols at every subsequent slot `t ≥ 3`. -/
private def collisionPattern (n k : ℕ) (hn : 0 < n) : ErasurePattern n
  | 0 => ∅
  | 1 => {⟨0, hn⟩}
  | 2 => Finset.univ.filter fun i : Fin n ↦ n - (k - 1) ≤ i.val
  | _ + 3 => Finset.univ

private theorem card_collisionPattern_two {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hkn : k < n) :
    (collisionPattern n k hn 2).card = k - 1 := by
  have heq : collisionPattern n k hn 2 = Finset.univ.image
      (fun a : Fin (k - 1) ↦ (⟨n - (k - 1) + a.val, by omega⟩ : Fin n)) := by
    ext i
    simp only [collisionPattern, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨i.val - (n - (k - 1)), by omega⟩, Fin.ext ?_⟩
      change n - (k - 1) + (i.val - (n - (k - 1))) = i.val
      omega
    · rintro ⟨a, rfl⟩
      change n - (k - 1) ≤ n - (k - 1) + a.val
      omega
  rw [heq, Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega), Finset.card_fin]

private theorem infoDebt_collisionPattern {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hkn : k < n) :
    infoDebt k (collisionPattern n k hn) 0 = 0 ∧
    infoDebt k (collisionPattern n k hn) 1 = k - 1 ∧
    (∀ t : ℕ, 2 ≤ t → t < 2 + ((k - 1) / (n - k) + 1) →
      infoDebt k (collisionPattern n k hn) t = k - (t - 2) * (n - k)) ∧
    (∀ t : ℕ, 2 + ((k - 1) / (n - k) + 1) ≤ t →
      infoDebt k (collisionPattern n k hn) t = 0) := by
  let q := (k - 1) / (n - k) + 1
  let pat := collisionPattern n k hn
  have h0 : infoDebt k pat 0 = 0 := infoDebt_zero k pat
  have hc1 : (pat 1).card = 1 := by simp [pat, collisionPattern]
  have hc2 : (pat 2).card = k - 1 := card_collisionPattern_two hn hk hkn
  have hc3 : ∀ t : ℕ, (pat (t + 3)).card = n := fun t ↦ by simp [pat, collisionPattern]
  have h1 : infoDebt k pat 1 = k - 1 := by rw [infoDebt_succ, h0, hc1]; omega
  have h2 : infoDebt k pat 2 = k := by rw [infoDebt_succ, h1, hc2]; omega
  have hq_lo : (q - 1) * (n - k) ≤ k - 1 := by
    have hqsub : q - 1 = (k - 1) / (n - k) := Nat.add_sub_cancel _ 1
    rw [hqsub]
    exact Nat.div_mul_le_self (k - 1) (n - k)
  have hq_hi : k ≤ q * (n - k) := by
    have hlt := Nat.lt_div_mul_add (by omega : 0 < n - k) (a := k - 1)
    have hmul : q * (n - k) = (k - 1) / (n - k) * (n - k) + (n - k) := by
      dsimp [q]; rw [Nat.add_mul, Nat.one_mul]
    omega
  have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  have hmain : ∀ t : ℕ, 2 ≤ t →
      (t < 2 + q → infoDebt k pat t = k - (t - 2) * (n - k)) ∧
      (2 + q ≤ t → infoDebt k pat t = 0) := by
    intro t ht2
    induction t, ht2 using Nat.le_induction with
    | base =>
      refine ⟨fun _ ↦ by simpa using h2, fun hge ↦ by omega⟩
    | succ t ht2 ih =>
      have hcard_next : (pat (t + 1)).card = n := by
        have heq : t + 1 = (t - 2) + 3 := by omega
        rw [heq, hc3]
      rw [infoDebt_succ, hcard_next]
      constructor
      · intro hlt
        have hih := ih.1 (by omega)
        have htm1 : (t - 2 + 1) * (n - k) ≤ (q - 1) * (n - k) :=
          Nat.mul_le_mul_right (n - k) (by omega)
        have hmul_step : (t + 1 - 2) * (n - k) = (t - 2) * (n - k) + (n - k) := by
          have heq : t + 1 - 2 = t - 2 + 1 := by omega
          rw [heq, Nat.add_mul, Nat.one_mul]
        rw [hih, hmul_step]
        have hstep : (t - 2) * (n - k) + (n - k) ≤ k - 1 := by
          have hadd : (t - 2) * (n - k) + (n - k) = (t - 2 + 1) * (n - k) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        omega
      · intro hge
        by_cases hprev : 2 + q ≤ t
        · rw [ih.2 hprev]; omega
        · have hteq : t = 2 + (q - 1) := by omega
          have hih := ih.1 (by omega)
          have hmul_q : q * (n - k) = (q - 1) * (n - k) + (n - k) := by
            conv_lhs => rw [← Nat.sub_add_cancel hq1, Nat.add_mul, Nat.one_mul]
          rw [hih, hteq]
          have hsub : 2 + (q - 1) - 2 = q - 1 := by omega
          rw [hsub]
          have hdiff : k - (q - 1) * (n - k) ≤ n - k := by omega
          omega
  exact ⟨h0, h1, fun t ht1 ht2 ↦ (hmain t ht1).1 ht2, fun t ht ↦ (hmain t (by omega)).2 ht⟩

/-- Whenever `2 ≤ k` and `k ≤ (τ - 1) * (n - k)` over any field `F` and for any `α : F`,
`constrACode α n k` fails to be an `(n, k, 1, τ)` `i`DOS code. -/
theorem not_isIDOSCode_constrACode_of_parameters {F : Type*} [Field F] {n k τ : ℕ}
    (hk : 2 ≤ k) (hle : k ≤ (τ - 1) * (n - k)) (α : F) :
    ¬ IsIDOSCode (constrACode α n k) τ := by
  have hτ_gt : 0 < τ - 1 := by
    by_contra h0
    have h0' : τ - 1 = 0 := by omega
    rw [h0', Nat.zero_mul] at hle
    omega
  have hnk_pos : 0 < n - k := by
    by_contra h0
    have h0' : n - k = 0 := by omega
    rw [h0', Nat.mul_zero] at hle
    omega
  have hkn : k < n := by omega
  have hn : 0 < n := by omega
  let q := (k - 1) / (n - k) + 1
  let ℓ := 2 + q
  let pat := collisionPattern n k hn
  have hq_lt : (k - 1) / (n - k) < τ - 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hℓ_bounds : 3 ≤ ℓ ∧ ℓ ≤ τ + 1 :=
    ⟨Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) 2,
      le_trans (Nat.add_le_add_left hq_lt 2) (by omega)⟩
  rcases infoDebt_collisionPattern hn hk hkn with ⟨hI0, hI1, hI_mid, hI_zero⟩
  have hI_mid_pos : ∀ t : ℕ, 2 ≤ t → t < ℓ → 0 < infoDebt k pat t ∧ infoDebt k pat t ≤ k := by
    intro t ht2 htℓ
    rw [hI_mid t ht2 htℓ]
    have hmul_le : (t - 2) * (n - k) ≤ (k - 1) / (n - k) * (n - k) :=
      Nat.mul_le_mul_right (n - k) (by dsimp [ℓ, q] at htℓ; omega)
    have hdiv_le : (k - 1) / (n - k) * (n - k) ≤ k - 1 := Nat.div_mul_le_self (k - 1) (n - k)
    omega
  have hacc : IsAcceptablePattern n k 1 τ pat := by
    rw [isAcceptablePattern_def]
    refine ⟨fun t ht ↦ ?_, fun t ht0 ↦ ?_⟩
    · by_cases ht1 : t = 1
      · rw [ht1, hI1]; omega
      · by_cases htℓ : t < ℓ
        · have := (hI_mid_pos t (by omega) htℓ).2; omega
        · rw [hI_zero t (by omega)]; omega
    · by_cases ht0' : t = 0
      · subst ht0'; exact ⟨ℓ, by omega, hℓ_bounds.2, by rw [Nat.zero_add]; exact hI_zero ℓ le_rfl⟩
      · by_cases ht1 : t = 1
        · rw [ht1, hI1] at ht0; omega
        · by_cases htℓ : t < ℓ
          · have := (hI_mid_pos t (by omega) htℓ).1; omega
          · exact ⟨1, by omega, by omega, hI_zero (t + 1) (by omega)⟩
  have hwin : IsZeroDebtWindow k pat 0 ℓ := by
    rw [isZeroDebtWindow_def]
    refine ⟨by omega, hI0, fun ℓ' hlo hhi ↦ ?_, by simpa using hI_zero ℓ le_rfl⟩
    rw [Nat.zero_add]
    by_cases h1 : ℓ' = 1
    · rw [h1, hI1]; omega
    · exact (hI_mid_pos ℓ' (by omega) hhi).1
  let L : (Fin k → F) →ₗ[F] (Fin (1 + (k - 2)) → F) :=
    { toFun := fun v idx ↦
        if idx.val = 0 then ∑ j : Fin k, v j
        else ((constrACode α n k).G 1).mulVec v ⟨n - (k - 1) + (idx.val - 1), by omega⟩
      map_add' := fun u v ↦ by
        ext idx
        change (if idx.val = 0 then ∑ j : Fin k, (u + v) j
            else ((constrACode α n k).G 1).mulVec (u + v)
              ⟨n - (k - 1) + (idx.val - 1), by omega⟩) =
          (if idx.val = 0 then ∑ j : Fin k, u j
            else ((constrACode α n k).G 1).mulVec u
              ⟨n - (k - 1) + (idx.val - 1), by omega⟩) +
          (if idx.val = 0 then ∑ j : Fin k, v j
            else ((constrACode α n k).G 1).mulVec v
              ⟨n - (k - 1) + (idx.val - 1), by omega⟩)
        by_cases h0 : idx.val = 0
        · simp [h0, Finset.sum_add_distrib]
        · simp [h0, mulVec_add]
      map_smul' := fun c u ↦ by
        ext idx
        change (if idx.val = 0 then ∑ j : Fin k, (c • u) j
            else ((constrACode α n k).G 1).mulVec (c • u)
              ⟨n - (k - 1) + (idx.val - 1), by omega⟩) =
          c • (if idx.val = 0 then ∑ j : Fin k, u j
            else ((constrACode α n k).G 1).mulVec u
              ⟨n - (k - 1) + (idx.val - 1), by omega⟩)
        by_cases h0 : idx.val = 0
        · simp [h0, Finset.mul_sum]
        · simp [h0, mulVec_smul] }
  have hrank := L.finrank_range_add_finrank_ker
  have hfin_dom : Module.finrank F (Fin k → F) = k := Module.finrank_fin_fun F
  have hfin_cod : Module.finrank F (Fin (1 + (k - 2)) → F) = 1 + (k - 2) :=
    Module.finrank_fin_fun F
  have hle_range : Module.finrank F (LinearMap.range L) ≤ 1 + (k - 2) :=
    (Submodule.finrank_le (LinearMap.range L)).trans_eq hfin_cod
  have hker_pos : 0 < Module.finrank F (LinearMap.ker L) := by omega
  rcases Module.finrank_pos_iff_exists_ne_zero.mp hker_pos with ⟨v, hv0⟩
  have hv_ne : (v : Fin k → F) ≠ 0 := Submodule.coe_eq_zero.not.mpr hv0
  have hv_ker : L (v : Fin k → F) = 0 := LinearMap.mem_ker.mp v.2
  have hv_sum : ∑ j : Fin k, (v : Fin k → F) j = 0 := by
    have h0 := congrFun hv_ker ⟨0, by omega⟩
    simpa [L] using h0
  intro hidos
  rw [isIDOSCode_def] at hidos
  let s₁ : ℕ → Fin k → F := 0
  let s₂ : ℕ → Fin k → F := fun t ↦ if t = 1 then (v : Fin k → F) else 0
  have hpast : ∀ t : ℕ, 1 ≤ t → t ≤ 0 → s₁ t = s₂ t := fun _ ht1 ht2 ↦ by omega
  have hrec : ∀ t : ℕ, 1 ≤ t → t ≤ ℓ → ∀ i ∈ pat (0 + t),
      (constrACode α n k).encode s₁ (0 + t) i = (constrACode α n k).encode s₂ (0 + t) i := by
    intro t ht1 htℓ i hi
    rw [Nat.zero_add] at hi ⊢
    rw [ConvCode.encode_zero_stream, Pi.zero_apply]
    symm
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have hi0 : i = ⟨0, hn⟩ := by simpa [pat, collisionPattern] using hi
      subst hi0
      rw [ConvCode.encode_one]
      simp only [s₂, ↓reduceIte, constrACode_G_zero, mulVec, dotProduct, expMatrix_apply,
        constrAM0_apply, Nat.zero_mul, Nat.cast_zero, expEntry_zero, one_mul]
      exact hv_sum
    · have ht2 : 2 ≤ t := by omega
      rw [ConvCode.encode_unitMem_of_two_le _ _ ht2]
      by_cases ht_eq2 : t = 2
      · subst ht_eq2
        have hlo : n - (k - 1) ≤ i.val := by simpa [pat, collisionPattern] using hi
        have hs₂2 : s₂ 2 = 0 := by simp [s₂]
        have hs₂1 : s₂ 1 = (v : Fin k → F) := by simp [s₂]
        rw [Pi.add_apply, hs₂2, mulVec_zero, Pi.zero_apply, add_zero, hs₂1]
        by_cases hilast : i.val = n - 1
        · have hm1 : ∀ j : Fin k, expMatrix α (constrAM1 n k) i j = 1 := fun j ↦ by
            rw [expMatrix_apply, constrAM1_apply, hilast, Nat.sub_self, Nat.zero_mul,
              Nat.cast_zero, expEntry_zero]
          simp only [constrACode_G_one, mulVec, dotProduct, hm1, one_mul]
          exact hv_sum
        · let idx : Fin (1 + (k - 2)) := ⟨i.val - (n - (k - 1)) + 1, by omega⟩
          have hidx_ne : idx.val ≠ 0 := by dsimp [idx]; omega
          have hi_eq : (⟨n - (k - 1) + (idx.val - 1), by omega⟩ : Fin n) = i := by
            ext; dsimp [idx]; omega
          have hL := congrFun hv_ker idx
          dsimp [L] at hL
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hidx_ne, hi_eq] at hL
          exact hL
      · have hs₂t : s₂ t = 0 := by simp [s₂, ht_eq1]
        have hs₂p : s₂ (t - 1) = 0 := by simp [s₂, show t - 1 ≠ 1 by omega]
        rw [hs₂t, hs₂p, mulVec_zero, mulVec_zero, add_zero, Pi.zero_apply]
  have h1 := hidos pat hacc 0 ℓ hwin s₁ s₂ hpast hrec 1 (by omega) (by omega)
  exact hv_ne (by simpa [s₁, s₂] using h1.symm)

/-- Full-hypothesis refutation of Theorem 1 (Section III.B): under all standing
and local hypotheses (`IsPrimitiveElement F d α` and `(n - 1) * k ^ 2 * (τ + 1) < d`),
`constrACode α n k` is not an `(n, k, 1, τ)` `i`DOS code whenever `2 ≤ k` and
`k ≤ (τ - 1) * (n - k)`. -/
theorem not_isIDOSCode_constrACode_thmConstrA {F E : Type*} [_hF : Field F] [Fintype F]
    [Field E] [Fintype E] [_hAlg : Algebra F E] {n k τ d : ℕ} {α : E}
    (_hα : IsPrimitiveElement F d α) (_hd : (n - 1) * k ^ 2 * (τ + 1) < d)
    (hk : 2 ≤ k) (hle : k ≤ (τ - 1) * (n - k)) :
    ¬ IsIDOSCode (constrACode α n k) τ :=
  not_isIDOSCode_constrACode_of_parameters hk hle α

/-- Concrete `GaloisField 2 37` non-vacuity witness for the refutation of Construction A on
the Section III.A parameters `(n = 4, k = 2, m = 1, τ = 2)`: all standing and degree-bound
hypotheses of Theorem 1 hold (`37 > 36 = (4 - 1) * 2^2 * (2 + 1)`), yet `constrACode α 4 2` is not
a `(4, 2, 1, 2)` `i`DOS code. -/
theorem exists_isPrimitiveElement_galoisField_two_37_and_not_isIDOSCode :
    ∃ α : GaloisField 2 37,
      let _ : Fintype (GaloisField 2 37) := Fintype.ofFinite (GaloisField 2 37)
      IsPrimitiveElement (ZMod 2) 37 α ∧
        (4 - 1) * 2 ^ 2 * (2 + 1) < 37 ∧
        ¬ IsIDOSCode (constrACode α 4 2) 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 37) := Fintype.ofFinite (GaloisField 2 37)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 37) = 37 :=
    GaloisField.finrank 2 (by omega : (37 : ℕ) ≠ 0)
  rcases exists_isPrimitiveElement (ZMod 2) (GaloisField 2 37) hfin with ⟨α, hα⟩
  exact ⟨α, hα, by decide, not_isIDOSCode_constrACode_four_two α⟩

/-! ## Unconditional `i`DOS Optimality of Repaired `constrAPosCode` -/

private theorem dominantSum_unitMemMdec_le {n k τ ℓ Bmax : ℕ}
    (M0 M1 : Matrix (Fin n) (Fin k) (WithBot ℕ))
    (h0 : ∀ i : Fin n, ∀ j : Fin k, (M0 i j).unbotD 0 ≤ Bmax * k)
    (h1 : ∀ i : Fin n, ∀ j : Fin k, (M1 i j).unbotD 0 ≤ Bmax * k)
    {R : Fin ℓ → Finset (Fin n)} (hw : IsUnitMemWorstCaseWindow n k τ ℓ R)
    (hdom : HasDominantPerm (unitMemMdec M0 M1 R hw.sum_card_eq)) :
    dominantSum (unitMemMdec M0 M1 R hw.sum_card_eq) ≤ Bmax * k ^ 2 * (τ + 1) := by
  rw [hasDominantPerm_iff] at hdom
  rcases hdom with ⟨σ, hσ⟩
  rw [hσ.dominantSum_eq_sum]
  have hentry : ∀ col : Fin (ℓ * k),
      (unitMemMdec M0 M1 R hw.sum_card_eq (σ col) col).unbotD 0 ≤ Bmax * k := by
    intro col
    simp only [unitMemMdec_apply, unitMemCheckM_prod_apply]
    split_ifs
    · exact h0 _ _
    · exact h1 _ _
    · simp
  calc ∑ col : Fin (ℓ * k), (unitMemMdec M0 M1 R hw.sum_card_eq (σ col) col).unbotD 0
      ≤ ∑ _col : Fin (ℓ * k), Bmax * k := Finset.sum_le_sum fun col _ ↦ hentry col
    _ = (ℓ * k) * (Bmax * k) := by simp
    _ = Bmax * k ^ 2 * ℓ := by ring
    _ ≤ Bmax * k ^ 2 * (τ + 1) := Nat.mul_le_mul_left _ hw.length_bounds.2

/-- Exponent matrix dominance for `constrAPosM0` and `constrAPosM1`: for any unit-memory
worst-case window `hw`, `unitMemMdec (constrAPosM0 n k) (constrAPosM1 n k) R hw.sum_card_eq`
possesses a dominant permutation with `dominantSum ≤ n * k ^ 2 * (τ + 1)`. -/
theorem hasDominantPerm_unitMemMdec_constrAPos {n k τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) :
    HasDominantPerm (unitMemMdec (constrAPosM0 n k) (constrAPosM1 n k) R hw.sum_card_eq) ∧
      dominantSum (unitMemMdec (constrAPosM0 n k) (constrAPosM1 n k) R hw.sum_card_eq) ≤
        n * k ^ 2 * (τ + 1) := by
  rcases hasDominantPerm_of_thickCol_constrained_decomposition
      (unitMemMdec (constrAPosM0 n k) (constrAPosM1 n k) R hw.sum_card_eq) (thickCol ℓ k)
      (unitMemAdmissible R hw.sum_card_eq) (card_thickCol ℓ k)
      (fun _ _ h ↦ thickCol_disjoint ℓ k h)
      (image_mem_unitMemAdmissible_of_permSum_ne_bot (constrAPosM0 n k) (constrAPosM1 n k) hw)
      (isConstrainedDominantSubmatrix_unitMem_constrAPos hw) with ⟨σ, hσ, _, _⟩
  refine ⟨hσ.hasDominantPerm, dominantSum_unitMemMdec_le (constrAPosM0 n k) (constrAPosM1 n k)
    (fun i j ↦ ?_) (fun i j ↦ ?_) hw hσ.hasDominantPerm⟩
  · simp only [constrAPosM0_apply]
    change (i.val + 1) * (j.val + 1) ≤ n * k
    exact Nat.mul_le_mul i.isLt j.isLt
  · simp only [constrAPosM1_apply]
    change (n - i.val) * (k - j.val) ≤ n * k
    exact Nat.mul_le_mul (Nat.sub_le n i.val) (Nat.sub_le k j.val)

/-- Unconditional `i`DOS optimality of the 1-shifted positive-row-exponent repair `constrAPosCode`:
whenever `α` is a primitive element of a degree-`d` finite field extension `E / F` with
`d > n * k ^ 2 * (τ + 1)`, `constrAPosCode α n k` is an `(n, k, 1, τ)` `i`DOS code. -/
theorem isIDOSCode_constrAPosCode {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k τ d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hd : n * k ^ 2 * (τ + 1) < d) :
    IsIDOSCode (constrAPosCode α n k) τ := by
  refine isIDOSCode_of_Gdec_det_ne_zero (constrAPosCode α n k) fun ℓ R hw ↦ ?_
  have hw' : IsUnitMemWorstCaseWindow n k τ ℓ R := (isUnitMemWorstCaseWindow_iff n k τ ℓ R).mpr hw
  rcases hasDominantPerm_unitMemMdec_constrAPos hw' with ⟨hdom, hsum_le⟩
  rw [← expMatrix_unitMemMdec_constrAPos]
  exact det_expMatrix_ne_zero_of_hasDominantPerm hα hdom (lt_of_le_of_lt hsum_le hd)

theorem exists_isPrimitiveElement_and_isIDOSCode_constrAPosCode (F E : Type*) [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k τ d : ℕ}
    (hfin : Module.finrank F E = d) (hd : n * k ^ 2 * (τ + 1) < d) :
    ∃ α : E, IsPrimitiveElement F d α ∧ IsIDOSCode (constrAPosCode α n k) τ := by
  rcases exists_isPrimitiveElement F E hfin with ⟨α, hα⟩
  exact ⟨α, hα, isIDOSCode_constrAPosCode hα hd⟩

/-- Over `GaloisField 2 d` with `n * k ^ 2 * (τ + 1) < d`, there exists a primitive element
`α` such that `constrAPosCode α n k` is unconditionally an `(n, k, 1, τ)` `i`DOS code. -/
theorem exists_isIDOSCode_constrAPosCode_galoisField {n k τ d : ℕ}
    (hd : n * k ^ 2 * (τ + 1) < d) :
    ∃ α : GaloisField 2 d,
      let _ : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
      IsPrimitiveElement (ZMod 2) d α ∧ IsIDOSCode (constrAPosCode α n k) τ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 d) = d :=
    GaloisField.finrank 2 (by omega : d ≠ 0)
  rcases exists_isPrimitiveElement (ZMod 2) (GaloisField 2 d) hfin with ⟨α, hα⟩
  exact ⟨α, hα, isIDOSCode_constrAPosCode hα hd⟩

/-- Concrete `GaloisField 2 49` ground witness for `isIDOSCode_constrAPosCode` on the
Section III.A parameters `(n = 4, k = 2, m = 1, τ = 2)` (`4 * 2^2 * (2 + 1) = 48 < 49`). -/
theorem exists_isIDOSCode_constrAPosCode_four_two_galoisField_49 :
    ∃ α : GaloisField 2 49,
      let _ : Fintype (GaloisField 2 49) := Fintype.ofFinite (GaloisField 2 49)
      IsPrimitiveElement (ZMod 2) 49 α ∧ IsIDOSCode (constrAPosCode α 4 2) 2 :=
  exists_isIDOSCode_constrAPosCode_galoisField (by decide)

/-! ## Sharp Positive Regime and Exact Dichotomy for `constrACode` -/

/-- Exponent matrix dominance for `constrAM0` and `constrAM1` under `UnitMemWindowNonCollision`:
`unitMemMdec (constrAM0 n k) (constrAM1 n k) R hw.sum_card_eq` possesses a dominant permutation
with `dominantSum ≤ (n - 1) * k ^ 2 * (τ + 1)`. -/
theorem hasDominantPerm_unitMemMdec_constrA {n k τ ℓ : ℕ} {R : Fin ℓ → Finset (Fin n)}
    (hw : IsUnitMemWorstCaseWindow n k τ ℓ R) (hnc : UnitMemWindowNonCollision hw) :
    HasDominantPerm (unitMemMdec (constrAM0 n k) (constrAM1 n k) R hw.sum_card_eq) ∧
      dominantSum (unitMemMdec (constrAM0 n k) (constrAM1 n k) R hw.sum_card_eq) ≤
        (n - 1) * k ^ 2 * (τ + 1) := by
  rcases hasDominantPerm_of_thickCol_constrained_decomposition
      (unitMemMdec (constrAM0 n k) (constrAM1 n k) R hw.sum_card_eq) (thickCol ℓ k)
      (unitMemAdmissible R hw.sum_card_eq) (card_thickCol ℓ k)
      (fun _ _ h ↦ thickCol_disjoint ℓ k h)
      (image_mem_unitMemAdmissible_of_permSum_ne_bot (constrAM0 n k) (constrAM1 n k) hw)
      (isConstrainedDominantSubmatrix_unitMem_constrA hw hnc) with ⟨σ, hσ, _, _⟩
  refine ⟨hσ.hasDominantPerm, dominantSum_unitMemMdec_le (constrAM0 n k) (constrAM1 n k)
    (fun i j ↦ ?_) (fun i j ↦ ?_) hw hσ.hasDominantPerm⟩
  · simp only [constrAM0_apply]
    change i.val * (j.val + 1) ≤ (n - 1) * k
    have hi : i.val ≤ n - 1 := by have := i.isLt; omega
    exact Nat.mul_le_mul hi j.isLt
  · simp only [constrAM1_apply]
    change (n - 1 - i.val) * (k - j.val) ≤ (n - 1) * k
    exact Nat.mul_le_mul (Nat.sub_le (n - 1) i.val) (Nat.sub_le k j.val)

/-- Concrete `(4, 2, 1, 2)` worst-case window `![{0}, {0}, Finset.univ]` satisfying
`UnitMemWindowNonCollision`. -/
def nonCollidingWindowR : Fin 3 → Finset (Fin 4) :=
  ![({0} : Finset (Fin 4)), {0}, Finset.univ]

theorem isUnitMemWorstCaseWindow_nonCollidingWindowR :
    IsUnitMemWorstCaseWindow 4 2 2 3 nonCollidingWindowR := by
  rw [isUnitMemWorstCaseWindow_iff, isWorstCaseWindow_def]
  refine ⟨⟨by decide, by decide⟩, by decide, ?_⟩
  intro ℓ' h1 h2
  interval_cases ℓ' <;> decide

/-- Non-vacuity witness showing `UnitMemWindowNonCollision` holds non-trivially on
`nonCollidingWindowR`. -/
theorem unitMemWindowNonCollision_nonCollidingWindowR :
    UnitMemWindowNonCollision isUnitMemWorstCaseWindow_nonCollidingWindowR := by
  rw [unitMemWindowNonCollision_iff]
  intro t
  rintro ⟨hr0, hrk, h0, h1⟩
  have hr_eq : ∀ s : Fin 3, redCount 2 nonCollidingWindowR (3 - 1 - s.val) =
      if s.val = 0 then 1 else if s.val = 1 then 0 else 2 := by
    intro s
    fin_cases s <;> (rw [redCount_def]; decide)
  rw [hr_eq t] at hr0 hrk
  have ht0 : t = 0 := by
    fin_cases t
    · rfl
    · exact absurd hr0 (by simp)
    · exact absurd hrk (by simp)
  subst ht0
  have hrow1 : windowRow nonCollidingWindowR
      isUnitMemWorstCaseWindow_nonCollidingWindowR.sum_card_eq
      (thickColEmb 3 2 0 ⟨2 - 1, Nat.sub_lt (Nat.lt_trans hr0 hrk) Nat.one_pos⟩) =
      (1, 0) := by
    have hidx : thickColEmb 3 2 0 ⟨2 - 1, Nat.sub_lt (Nat.lt_trans hr0 hrk) Nat.one_pos⟩ =
        (1 : Fin (3 * 2)) := by
      ext
      rw [thickColEmb_val]
      rfl
    rw [hidx]
    have hmem := windowRow_snd_mem nonCollidingWindowR
      isUnitMemWorstCaseWindow_nonCollidingWindowR.sum_card_eq (1 : Fin (3 * 2))
    have hfst : (windowRow nonCollidingWindowR
        isUnitMemWorstCaseWindow_nonCollidingWindowR.sum_card_eq (1 : Fin (3 * 2))).1 = 1 := by
      have h1_eq : (1 : Fin (3 * 2)).val = 1 := rfl
      have hlt : (windowRow nonCollidingWindowR
          isUnitMemWorstCaseWindow_nonCollidingWindowR.sum_card_eq
            (1 : Fin (3 * 2))).1.val < 2 := by
        rw [windowRow_fst_lt_iff]
        rw [h1_eq]
        decide
      have hge : ¬((windowRow nonCollidingWindowR
          isUnitMemWorstCaseWindow_nonCollidingWindowR.sum_card_eq
            (1 : Fin (3 * 2))).1.val < 1) := by
        rw [windowRow_fst_lt_iff, h1_eq]
        decide
      ext
      omega
    rcases hpair : windowRow nonCollidingWindowR
        isUnitMemWorstCaseWindow_nonCollidingWindowR.sum_card_eq (1 : Fin (3 * 2)) with ⟨r, i⟩
    rw [hpair] at hmem hfst
    dsimp at hfst
    subst hfst
    have hi0 : i = 0 := by simpa [nonCollidingWindowR] using hmem
    subst hi0
    rfl
  rw [hrow1] at h1
  change (0 : ℕ) = 4 - 1 at h1
  omega

/-- Sharp unconditional positive theorem for Construction A (`constrACode`): whenever
`k ≤ 1 ∨ (τ - 1) * (n - k) < k` and `d > (n - 1) * k ^ 2 * (τ + 1)`, `constrACode α n k` is
an `(n, k, 1, τ)` `i`DOS code. -/
theorem isIDOSCode_constrACode_of_gt_delay_slack {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k τ d : ℕ}
    (hk : k ≤ 1 ∨ (τ - 1) * (n - k) < k) {α : E} (hα : IsPrimitiveElement F d α)
    (hd : (n - 1) * k ^ 2 * (τ + 1) < d) :
    IsIDOSCode (constrACode α n k) τ := by
  refine isIDOSCode_of_Gdec_det_ne_zero (constrACode α n k) fun ℓ R hw ↦ ?_
  have hw' : IsUnitMemWorstCaseWindow n k τ ℓ R := (isUnitMemWorstCaseWindow_iff n k τ ℓ R).mpr hw
  rcases hasDominantPerm_unitMemMdec_constrA hw'
      (unitMemWindowNonCollision_of_gt_delay_slack hk hw') with ⟨hdom, hsum_le⟩
  rw [← expMatrix_unitMemMdec_constrA]
  exact det_expMatrix_ne_zero_of_hasDominantPerm hα hdom (lt_of_le_of_lt hsum_le hd)

theorem isIDOSCode_constrACode_of_k_le_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k τ d : ℕ} (hk : k ≤ 1) {α : E}
    (hα : IsPrimitiveElement F d α) (hd : (n - 1) * k ^ 2 * (τ + 1) < d) :
    IsIDOSCode (constrACode α n k) τ :=
  isIDOSCode_constrACode_of_gt_delay_slack (Or.inl hk) hα hd

theorem isIDOSCode_constrACode_of_tau_le_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k τ d : ℕ} (hτ : τ ≤ 1) {α : E}
    (hα : IsPrimitiveElement F d α) (hd : (n - 1) * k ^ 2 * (τ + 1) < d) :
    IsIDOSCode (constrACode α n k) τ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact isIDOSCode_constrACode_of_k_le_one (by omega) hα hd
  · refine isIDOSCode_constrACode_of_gt_delay_slack (Or.inr ?_) hα hd
    have h0 : τ - 1 = 0 := by omega
    rw [h0, Nat.zero_mul]
    exact hk0

theorem isIDOSCode_constrACode_of_tau_eq_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hd : (n - 1) * k ^ 2 * (0 + 1) < d) :
    IsIDOSCode (constrACode α n k) 0 :=
  isIDOSCode_constrACode_of_tau_le_one (Nat.zero_le 1) hα hd

/-- Exact `i`DOS dichotomy for Construction A under `d > (n - 1) * k ^ 2 * (τ + 1)`:
`constrACode α n k` is an `(n, k, 1, τ)` `i`DOS code if and only if
`k ≤ 1 ∨ (τ - 1) * (n - k) < k`. -/
theorem isIDOSCode_constrACode_iff_of_primitiveElement {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [Algebra F E] {n k τ d : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hd : (n - 1) * k ^ 2 * (τ + 1) < d) :
    IsIDOSCode (constrACode α n k) τ ↔ k ≤ 1 ∨ (τ - 1) * (n - k) < k := by
  refine ⟨fun hidos ↦ ?_, fun hcond ↦ isIDOSCode_constrACode_of_gt_delay_slack hcond hα hd⟩
  by_contra hnot
  push Not at hnot
  exact not_isIDOSCode_constrACode_thmConstrA hα hd hnot.1 hnot.2 hidos

/-! ## Section III.A: Complete Classification of `(4, 2, 1, 2)` Windows -/

/-- Complete classification of Section III.A `(n = 4, k = 2, m = 1, τ = 2)` worst-case window
cardinality profiles (`iDOS_explicit_arXiv.tex:448–483`):
- `ℓ = 1`: `(2)`;
- `ℓ = 2`: `(0, 4)` or `(1, 3)`;
- `ℓ = 3`: `(0, 2, 4)`, `(0, 3, 3)`, `(1, 2, 3)`, or `(1, 1, 4)` (the sole profile admitting the
  all-zero row collision of `errataWindowR`). -/
theorem isUnitMemWorstCaseWindow_four_two_profiles {ℓ : ℕ} {R : Fin ℓ → Finset (Fin 4)}
    (hw : IsUnitMemWorstCaseWindow 4 2 2 ℓ R) :
    (ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) ∧
      (∀ h1 : ℓ = 1, (R ⟨0, by omega⟩).card = 2) ∧
      (∀ h2 : ℓ = 2,
        ((R ⟨0, by omega⟩).card = 0 ∧ (R ⟨1, by omega⟩).card = 4) ∨
        ((R ⟨0, by omega⟩).card = 1 ∧ (R ⟨1, by omega⟩).card = 3)) ∧
      (∀ h3 : ℓ = 3,
        ((R ⟨0, by omega⟩).card = 0 ∧ (R ⟨1, by omega⟩).card = 2 ∧
          (R ⟨2, by omega⟩).card = 4) ∨
        ((R ⟨0, by omega⟩).card = 0 ∧ (R ⟨1, by omega⟩).card = 3 ∧
          (R ⟨2, by omega⟩).card = 3) ∨
        ((R ⟨0, by omega⟩).card = 1 ∧ (R ⟨1, by omega⟩).card = 2 ∧
          (R ⟨2, by omega⟩).card = 3) ∨
        ((R ⟨0, by omega⟩).card = 1 ∧ (R ⟨1, by omega⟩).card = 1 ∧
          (R ⟨2, by omega⟩).card = 4)) := by
  have hlen : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by
    have := hw.length_bounds
    omega
  refine ⟨hlen, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hsum := hw.sum_card_eq
    rw [← Equiv.sum_comp (finCongr h1).symm (fun t ↦ (R t).card), Fin.sum_univ_one] at hsum
    have h0 : (finCongr h1).symm (0 : Fin 1) = ⟨0, by omega⟩ := rfl
    rw [h0] at hsum
    omega
  · have hsum := hw.sum_card_eq
    rw [← Equiv.sum_comp (finCongr h2).symm (fun t ↦ (R t).card), Fin.sum_univ_two] at hsum
    have hp1 := hw.prefix_bounds 1 (by omega) (by omega)
    rw [← Equiv.sum_comp (finCongr h2).symm
        (fun t ↦ if t.val < 1 then (R t).card else 0), Fin.sum_univ_two] at hp1
    have hc1 : (R ⟨1, by omega⟩).card ≤ 4 := by
      simpa [Fintype.card_fin] using (R ⟨1, by omega⟩).card_le_univ
    have h0 : (finCongr h2).symm (0 : Fin 2) = ⟨0, by omega⟩ := rfl
    have h1' : (finCongr h2).symm (1 : Fin 2) = ⟨1, by omega⟩ := rfl
    simp only [h0, h1', Fin.val_mk, Nat.lt_irrefl, ↓reduceIte, Nat.zero_lt_one,
      add_zero] at hsum hp1
    omega
  · have hsum := hw.sum_card_eq
    rw [← Equiv.sum_comp (finCongr h3).symm (fun t ↦ (R t).card), Fin.sum_univ_three] at hsum
    have hp1 := hw.prefix_bounds 1 (by omega) (by omega)
    rw [← Equiv.sum_comp (finCongr h3).symm
        (fun t ↦ if t.val < 1 then (R t).card else 0), Fin.sum_univ_three] at hp1
    have hp2 := hw.prefix_bounds 2 (by omega) (by omega)
    rw [← Equiv.sum_comp (finCongr h3).symm
        (fun t ↦ if t.val < 2 then (R t).card else 0), Fin.sum_univ_three] at hp2
    have hc2 : (R ⟨2, by omega⟩).card ≤ 4 := by
      simpa [Fintype.card_fin] using (R ⟨2, by omega⟩).card_le_univ
    have h0 : (finCongr h3).symm (0 : Fin 3) = ⟨0, by omega⟩ := rfl
    have h1' : (finCongr h3).symm (1 : Fin 3) = ⟨1, by omega⟩ := rfl
    have h2' : (finCongr h3).symm (2 : Fin 3) = ⟨2, by omega⟩ := rfl
    simp only [h0, h1', h2', Fin.val_mk, Nat.lt_irrefl, ↓reduceIte, Nat.zero_lt_one,
      add_zero, show ¬(2 < 1) by omega, show (0 < 2) by omega, show (1 < 2) by omega]
      at hsum hp1 hp2
    omega

/-- Exact non-collision characterization for Section III.A `(4, 2, 1, 2)` worst-case windows:
`UnitMemWindowNonCollision hw` holds if and only if `R` does not realize the length-`3`
boundary collision `R 0 = {0}` and `R 1 = {3}` (namely `errataWindowR`). -/
theorem unitMemWindowNonCollision_four_two_iff {ℓ : ℕ} {R : Fin ℓ → Finset (Fin 4)}
    (hw : IsUnitMemWorstCaseWindow 4 2 2 ℓ R) :
    UnitMemWindowNonCollision hw ↔
      ¬ ∃ h3 : ℓ = 3, R ⟨0, by omega⟩ = {0} ∧ R ⟨1, by omega⟩ = {3} := by
  constructor
  · rintro hnc ⟨rfl, hr0, hr1⟩
    rw [unitMemWindowNonCollision_iff] at hnc
    have hr0' : R 0 = {0} := hr0
    have hr1' : R 1 = {3} := hr1
    have hr_red : redCount 2 R (3 - 1 - (0 : Fin 3).val) = 1 := by
      have hoff := (rowOffset_succ_eq_add_redCount hw (0 : Fin 3)).2
      have hoff1 : rowOffset R 1 = (R 0).card := by
        have h := rowOffset_succ R (m := 0) hw.length_bounds.1
        simpa [rowOffset_zero] using h
      change (0 : ℕ) * 2 + redCount 2 R (3 - 1 - (0 : Fin 3).val) = rowOffset R 1 at hoff
      rw [hoff1, hr0', Finset.card_singleton] at hoff
      omega
    have hr0_pos : 0 < redCount 2 R (3 - 1 - (0 : Fin 3).val) := by omega
    have hrk_lt : redCount 2 R (3 - 1 - (0 : Fin 3).val) < 2 := by omega
    refine hnc (0 : Fin 3) ⟨hr0_pos, hrk_lt, ?_, ?_⟩
    · have hsum := hw.sum_card_eq
      let row0 : Fin (3 * 2) := thickColEmb 3 2 0 ⟨0, Nat.lt_trans hr0_pos hrk_lt⟩
      have hrow0_val : row0.val = 0 := by
        dsimp [row0]; rw [thickColEmb_val]; rfl
      have hslot0 : (windowRow R hsum row0).1 = (0 : Fin 3) := by
        rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
        change rowOffset R 0 ≤ row0.val ∧ row0.val < rowOffset R 0 + (R 0).card
        rw [rowOffset_zero, hrow0_val, hr0', Finset.card_singleton]
        omega
      have hmem := windowRow_snd_mem R hsum row0
      rw [hslot0, hr0', Finset.mem_singleton] at hmem
      exact congrArg Fin.val hmem
    · have hsum := hw.sum_card_eq
      let row1 : Fin (3 * 2) :=
        thickColEmb 3 2 0 ⟨2 - 1, Nat.sub_lt (Nat.lt_trans hr0_pos hrk_lt) Nat.one_pos⟩
      have hrow1_val : row1.val = 1 := by
        dsimp [row1]; rw [thickColEmb_val]; rfl
      have hoff1 : rowOffset R 1 = 1 := by
        have h := rowOffset_succ R (m := 0) hw.length_bounds.1
        rw [rowOffset_zero, zero_add] at h
        have h0 : (⟨0, hw.length_bounds.1⟩ : Fin 3) = 0 := rfl
        rw [h0, hr0', Finset.card_singleton] at h
        exact h
      have hslot1 : (windowRow R hsum row1).1 = (1 : Fin 3) := by
        rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
        change rowOffset R 1 ≤ row1.val ∧ row1.val < rowOffset R 1 + (R 1).card
        rw [hoff1, hrow1_val, hr1', Finset.card_singleton]
        omega
      have hmem := windowRow_snd_mem R hsum row1
      rw [hslot1, hr1', Finset.mem_singleton] at hmem
      exact congrArg Fin.val hmem
  · intro hne
    rw [unitMemWindowNonCollision_iff]
    rintro t ⟨hr0, hrk, hrow0, hrow1⟩
    have ht_lt : t.val + 1 < ℓ := by
      by_contra hge
      have hμ0 : ℓ - 1 - t.val = 0 := by omega
      have hrk' : redCount 2 R 0 < 2 := by rw [← hμ0]; exact hrk
      rw [redCount_zero] at hrk'
      exact Nat.lt_irrefl 2 hrk'
    have hoff_t := rowOffset_succ_eq_add_redCount hw t
    have hsum := hw.sum_card_eq
    let rowFirst : Fin (ℓ * 2) := thickColEmb ℓ 2 t ⟨0, Nat.lt_trans hr0 hrk⟩
    let rowLast : Fin (ℓ * 2) :=
      thickColEmb ℓ 2 t ⟨2 - 1, Nat.sub_lt (Nat.lt_trans hr0 hrk) Nat.one_pos⟩
    have hrowFirst_val : rowFirst.val = t.val * 2 := by
      dsimp [rowFirst]; rw [thickColEmb_val]; simp
    have hrowLast_val : rowLast.val = t.val * 2 + 1 := by
      dsimp [rowLast]; rw [thickColEmb_val]; rfl
    have ht0 : t.val = 0 := by
      by_contra hne0
      have hpref_lt : rowOffset R t.val < t.val * 2 := by
        rw [rowOffset_def]
        exact (hw.prefix_bounds t.val (by omega) t.isLt).2
      let rowPrev : Fin (ℓ * 2) := ⟨rowOffset R t.val, by
        have := rowFirst.isLt
        omega⟩
      have hslot_prev : (windowRow R hsum rowPrev).1 = t := by
        rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
        have hsucc := rowOffset_succ R t.isLt
        have ht_eq : (⟨t.val, t.isLt⟩ : Fin ℓ) = t := Fin.ext rfl
        rw [ht_eq] at hsucc
        change rowOffset R t.val ≤ rowOffset R t.val ∧
          rowOffset R t.val < rowOffset R t.val + (R t).card
        omega
      have hslot_first : (windowRow R hsum rowFirst).1 = t := by
        rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
        have hsucc := rowOffset_succ R t.isLt
        have ht_eq : (⟨t.val, t.isLt⟩ : Fin ℓ) = t := Fin.ext rfl
        rw [ht_eq] at hsucc
        omega
      have hsnd_lt := windowRow_snd_lt_of_lt R hsum (hslot_prev.trans hslot_first.symm)
        (show rowPrev < rowFirst from by change rowOffset R t.val < rowFirst.val; omega)
      change (windowRow R hsum rowFirst).2.val = 0 at hrow0
      omega
    have h1lt : 1 < ℓ := by omega
    have hoff1 : rowOffset R 1 = (R ⟨0, hw.length_bounds.1⟩).card := by
      have h := rowOffset_succ R hw.length_bounds.1
      simpa [rowOffset_zero] using h
    have hoff2 : rowOffset R 2 =
        (R ⟨0, hw.length_bounds.1⟩).card + (R ⟨1, h1lt⟩).card := by
      have h := rowOffset_succ R h1lt
      rw [hoff1] at h
      exact h
    have hrc_eq1 : redCount 2 R (ℓ - 1 - 0) = 1 := by
      have h0' : ℓ - 1 - t.val = ℓ - 1 - 0 := by omega
      rw [← h0']
      omega
    have hcard0 : (R ⟨0, hw.length_bounds.1⟩).card = 1 := by
      have h2 := hoff_t.2
      rw [ht0, Nat.zero_mul, Nat.zero_add, Nat.zero_add, hoff1] at h2
      omega
    have hle_off2 : 2 ≤ rowOffset R 2 := by
      rw [hoff2]
      exact hw.le_card_add_card_succ h1lt
    have hrowLast_val0 : rowLast.val = 1 := by
      rw [hrowLast_val, ht0, Nat.zero_mul, Nat.zero_add]
    have hslot_last : (windowRow R hsum rowLast).1 = ⟨1, h1lt⟩ := by
      rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
      have h := rowOffset_succ R h1lt
      change rowOffset R 2 = rowOffset R 1 + (R ⟨1, h1lt⟩).card at h
      change rowOffset R 1 ≤ rowLast.val ∧ rowLast.val < rowOffset R 1 + (R ⟨1, h1lt⟩).card
      omega
    have hoff2_eq : rowOffset R 2 = 2 := by
      by_contra hne_off2
      have hlt_off2 : 2 < rowOffset R 2 := by omega
      have h2_lt_len : 2 < ℓ * 2 := by omega
      let rowNext : Fin (ℓ * 2) := ⟨2, h2_lt_len⟩
      have hslot_next : (windowRow R hsum rowNext).1 = ⟨1, h1lt⟩ := by
        rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
        have h := rowOffset_succ R h1lt
        change rowOffset R 1 ≤ 2 ∧ 2 < rowOffset R 1 + (R ⟨1, h1lt⟩).card
        omega
      have hsnd_lt := windowRow_snd_lt_of_lt R hsum (hslot_last.trans hslot_next.symm)
        (show rowLast < rowNext from by change rowLast.val < 2; omega)
      have hlt_4 : (windowRow R hsum rowNext).2.val < 4 :=
        (windowRow R hsum rowNext).2.isLt
      change (windowRow R hsum rowLast).2.val = 3 at hrow1
      omega
    have hcard1 : (R ⟨1, h1lt⟩).card = 1 := by omega
    have hℓ3 : ℓ = 3 := by
      rcases (isUnitMemWorstCaseWindow_four_two_profiles hw).1 with rfl | rfl | rfl
      · omega
      · have h2 := (isUnitMemWorstCaseWindow_four_two_profiles hw).2.2.1 rfl
        omega
      · rfl
    have h0eq : (⟨0, hw.length_bounds.1⟩ : Fin ℓ) = ⟨0, by omega⟩ := rfl
    have h1eq : (⟨1, h1lt⟩ : Fin ℓ) = ⟨1, by omega⟩ := rfl
    have hslot_first0 : (windowRow R hsum rowFirst).1 = ⟨0, hw.length_bounds.1⟩ := by
      rw [← mem_rowBlock_iff, mem_rowBlock_iff_val]
      rw [rowOffset_zero, hrowFirst_val, ht0, Nat.zero_mul, Nat.zero_add, hcard0]
      omega
    have hmem0 : (0 : Fin 4) ∈ R ⟨0, hw.length_bounds.1⟩ := by
      have hm := windowRow_snd_mem R hsum rowFirst
      rw [hslot_first0] at hm
      have hval : (windowRow R hsum rowFirst).2 = 0 := Fin.ext (by exact hrow0)
      simpa [hval] using hm
    have hr0_eq : R ⟨0, by omega⟩ = {0} := by
      rw [← h0eq]
      rcases Finset.card_eq_one.mp hcard0 with ⟨x, hx⟩
      rw [hx] at hmem0 ⊢
      rw [Finset.mem_singleton] at hmem0
      rw [← hmem0]
    have hmem1 : (3 : Fin 4) ∈ R ⟨1, h1lt⟩ := by
      have hm := windowRow_snd_mem R hsum rowLast
      rw [hslot_last] at hm
      have hval : (windowRow R hsum rowLast).2 = 3 := Fin.ext (by exact hrow1)
      simpa [hval] using hm
    have hr1_eq : R ⟨1, by omega⟩ = {3} := by
      rw [← h1eq]
      rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
      rw [hx] at hmem1 ⊢
      rw [Finset.mem_singleton] at hmem1
      rw [← hmem1]
    exact hne ⟨hℓ3, hr0_eq, hr1_eq⟩

/-- For every `(4, 2, 1, 2)` worst-case window other than the colliding case
`ℓ = 3 ∧ R 0 = {0} ∧ R 1 = {3}`, Construction A's decoding matrix `unitMemMdec` has a dominant
permutation with `dominantSum ≤ 36`, and `Gdec` is invertible whenever `d > 36`. -/
theorem hasDominantPerm_and_det_Gdec_constrACode_four_two_of_ne {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [Algebra F E] {d ℓ : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hd : 36 < d) {R : Fin ℓ → Finset (Fin 4)}
    (hw : IsUnitMemWorstCaseWindow 4 2 2 ℓ R)
    (hne : ¬ ∃ h3 : ℓ = 3, R ⟨0, by omega⟩ = {0} ∧ R ⟨1, by omega⟩ = {3}) :
    UnitMemWindowNonCollision hw ∧
      HasDominantPerm (unitMemMdec (constrAM0 4 2) (constrAM1 4 2) R hw.sum_card_eq) ∧
      dominantSum (unitMemMdec (constrAM0 4 2) (constrAM1 4 2) R hw.sum_card_eq) ≤ 36 ∧
      (Gdec (constrACode α 4 2) R hw.sum_card_eq).det ≠ 0 := by
  have hnc := (unitMemWindowNonCollision_four_two_iff hw).mpr hne
  rcases hasDominantPerm_unitMemMdec_constrA hw hnc with ⟨hdom, hsum⟩
  have hsum36 :
      dominantSum (unitMemMdec (constrAM0 4 2) (constrAM1 4 2) R hw.sum_card_eq) ≤ 36 := by
    omega
  refine ⟨hnc, hdom, hsum36, ?_⟩
  rw [← expMatrix_unitMemMdec_constrA]
  exact det_expMatrix_ne_zero_of_hasDominantPerm hα hdom (lt_of_le_of_lt hsum36 hd)

/-- Unconditional Section III.A non-singularity across all six sound `(4, 2, 1, 2)` erasure-count
profiles (`iDOS_explicit_arXiv.tex:448–483`, Figs. 5–6 `(a), (b), (d)`): `(2)` for `ℓ = 1`,
`(0, 4)` and `(1, 3)` for `ℓ = 2`, and `(0, 2, 4)`, `(0, 3, 3)`, `(1, 2, 3)` for `ℓ = 3`. For any
worst-case window with one of these cardinality profiles and any primitive element `α` of degree
`d > 36`, `M_dec` has a dominant permutation of sum `≤ 36` and `G_dec` is invertible. -/
theorem det_Gdec_constrACode_four_two_ne_zero_of_sound_profile {F E : Type*} [Field F]
    [Fintype F] [Field E] [Fintype E] [Algebra F E] {d ℓ : ℕ} {α : E}
    (hα : IsPrimitiveElement F d α) (hd : 36 < d) {R : Fin ℓ → Finset (Fin 4)}
    (hw : IsUnitMemWorstCaseWindow 4 2 2 ℓ R)
    (hprof :
      (∃ h1 : ℓ = 1, (R ⟨0, by omega⟩).card = 2) ∨
      (∃ h2 : ℓ = 2,
        ((R ⟨0, by omega⟩).card = 0 ∧ (R ⟨1, by omega⟩).card = 4) ∨
        ((R ⟨0, by omega⟩).card = 1 ∧ (R ⟨1, by omega⟩).card = 3)) ∨
      (∃ h3 : ℓ = 3,
        ((R ⟨0, by omega⟩).card = 0 ∧ (R ⟨1, by omega⟩).card = 2 ∧
          (R ⟨2, by omega⟩).card = 4) ∨
        ((R ⟨0, by omega⟩).card = 0 ∧ (R ⟨1, by omega⟩).card = 3 ∧
          (R ⟨2, by omega⟩).card = 3) ∨
        ((R ⟨0, by omega⟩).card = 1 ∧ (R ⟨1, by omega⟩).card = 2 ∧
          (R ⟨2, by omega⟩).card = 3))) :
    UnitMemWindowNonCollision hw ∧
      HasDominantPerm (unitMemMdec (constrAM0 4 2) (constrAM1 4 2) R hw.sum_card_eq) ∧
      dominantSum (unitMemMdec (constrAM0 4 2) (constrAM1 4 2) R hw.sum_card_eq) ≤ 36 ∧
      (Gdec (constrACode α 4 2) R hw.sum_card_eq).det ≠ 0 := by
  refine hasDominantPerm_and_det_Gdec_constrACode_four_two_of_ne hα hd hw ?_
  rintro ⟨rfl, hr0, hr1⟩
  have hc0 : (R ⟨0, by omega⟩).card = 1 := by rw [hr0]; decide
  have hc1 : (R ⟨1, by omega⟩).card = 1 := by rw [hr1]; decide
  rcases hprof with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hcards⟩
  · omega
  · omega
  · have hc0' : (R 0).card = 1 := hc0
    have hc1' : (R 1).card = 1 := hc1
    rcases hcards with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact absurd h0 (by change (R 0).card ≠ 0; omega)
    · exact absurd h0 (by change (R 0).card ≠ 0; omega)
    · exact absurd h1 (by change (R 1).card ≠ 2; omega)

end Papers.arxiv_2305_06303
