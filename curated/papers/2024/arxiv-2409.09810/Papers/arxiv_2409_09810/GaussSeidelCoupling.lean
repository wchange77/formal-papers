module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09810.AcceptanceRate

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Gauss–Seidel `ℓ₂` Contraction and Coupled MLwG Block Laws

Finite-dimensional Gauss–Seidel `ℓ₂` contraction lemma under symmetric off-diagonal block
dominance, Lipschitz block-diagonal Hessian estimates, uniform-step coupling inequality, and
coupled list/cycle pushforward laws for synchronous-coupling MLwG.

## Main declarations

* `Papers.«arxiv-2409.09810».gaussSeidel_ell2_contraction`: sequential-list Gauss–Seidel `ℓ₂`
  contraction lemma.
* `Papers.«arxiv-2409.09810».coupledBlockLaw`, `Papers.«arxiv-2409.09810».coupledListLaw`,
  `Papers.«arxiv-2409.09810».coupledListLaw_nodup_gaussSeidel`: synchronous-coupling block
  and list pushforward laws and Gauss–Seidel expectation recurrence.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 4 (`\label{prop:conv}`, lines 484–496).

## Formalization notes

None.
-/

public section

open Filter Gradient InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

/-! ### Section 3: Finite-Dimensional Gauss–Seidel `ℓ₂` Contraction Lemma -/

section GaussSeidelContraction

private lemma schur_ell2_bound {ι : Type*} [Fintype ι] {K : ι → ι → ℝ} {R C : ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hR : ∀ i, ∑ j, K i j ≤ R) (hC : ∀ j, ∑ i, K i j ≤ C)
    (hR0 : 0 ≤ R) (f : ι → ℝ) :
    ∑ i, (∑ j, K i j * f j) ^ 2 ≤ R * C * ∑ j, (f j) ^ 2 := by
  have hrow : ∀ i, (∑ j, K i j * f j) ^ 2 ≤ R * ∑ j, K i j * (f j) ^ 2 := fun i ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun j ↦ Real.sqrt (K i j)) (fun j ↦ Real.sqrt (K i j) * f j)
    have h1 : ∑ j : ι, Real.sqrt (K i j) * (Real.sqrt (K i j) * f j) = ∑ j, K i j * f j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hK i j)]
    have h2 : ∑ j : ι, Real.sqrt (K i j) ^ 2 = ∑ j, K i j :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hK i j)
    have h3 : ∑ j : ι, (Real.sqrt (K i j) * f j) ^ 2 = ∑ j, K i j * (f j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hK i j)]
    rw [h1, h2, h3] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hR i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hK i j) (sq_nonneg _)))
  calc ∑ i, (∑ j, K i j * f j) ^ 2
      ≤ ∑ i, R * ∑ j, K i j * (f j) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = R * ∑ j, (∑ i, K i j) * (f j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg (R * ·) (Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm)
    _ ≤ R * ∑ j, C * (f j) ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)) hR0
    _ = R * C * ∑ j, (f j) ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- Sequential-list Gauss–Seidel `ℓ₂` contraction lemma under symmetric off-diagonal dominance. -/
theorem gaussSeidel_ell2_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) (_hl_nd : l.Nodup) (hl_all : ∀ i, i ∈ l)
    {a : ι → ℝ} {b : ι → ι → ℝ} {τ κ' M_tot M_off ρ : ℝ}
    (hb_sym : ∀ i j, b i j = b j i) (hb_nn : ∀ i j, 0 ≤ b i j)
    (ha_nn : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ M_tot)
    (hoff_le : ∀ i, ∑ k ∈ Finset.univ.erase i, b i k ≤ M_off)
    (hdom : ∀ i, ∑ k ∈ Finset.univ.erase i, b i k + κ' ≤ a i)
    (hκ' : 0 < κ') (hτ_pos : 0 < τ) (hτ_tot : τ * M_tot ≤ 1 / 2) (hτ_off : τ * M_off ≤ 1 / 2)
    (_hρ : 0 ≤ ρ) (hρ_le : ρ ≤ κ' - 4 * τ * M_off * M_tot)
    {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hstep : ∀ i,
      u i ≤ (1 - τ * a i) * v i +
        ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i), τ * b i k * u k +
        ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf i < l.idxOf k), τ * b i k * v k) :
    ∑ i, (u i) ^ 2 ≤ (1 - τ * ρ) ^ 2 * ∑ i, (v i) ^ 2 := by
  by_cases hne : IsEmpty ι
  · simp
  rw [not_isEmpty_iff] at hne
  have hMtot_nn : 0 ≤ M_tot := (ha_nn hne.some).trans (ha_le hne.some)
  have hMoff_nn : 0 ≤ M_off :=
    (Finset.sum_nonneg fun k _ ↦ hb_nn hne.some k).trans (hoff_le hne.some)
  have hidx_inj : ∀ {i k : ι}, l.idxOf i = l.idxOf k → i = k := fun {i k} heq ↦ by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hl_all i)),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hl_all k))]; congr 1
  have h1a : ∀ i, 0 ≤ 1 - τ * a i := fun i ↦ by
    linarith [(mul_le_mul_of_nonneg_left (ha_le i) hτ_pos.le).trans hτ_tot]
  have hκ'_le : τ * κ' ≤ 1 := by
    have h1 : κ' ≤ M_tot := by
      linarith [hdom hne.some, ha_le hne.some,
        Finset.sum_nonneg fun k (_ : k ∈ Finset.univ.erase hne.some) ↦ hb_nn hne.some k]
    linarith [mul_le_mul_of_nonneg_left h1 hτ_pos.le]
  let KL : ι → ι → ℝ := fun i k ↦ if l.idxOf k < l.idxOf i then τ * b i k else 0
  let KO : ι → ι → ℝ := fun i k ↦ if k ≠ i then τ * b i k else 0
  let KT : ι → ι → ℝ := fun i k ↦ if k = i then 1 - τ * a i else τ * b i k
  let d : ι → ℝ := fun i ↦ max 0 (u i - v i)
  have hKL_nn : ∀ i k, 0 ≤ KL i k := fun i k ↦ by
    dsimp only [KL]; split_ifs <;> [exact mul_nonneg hτ_pos.le (hb_nn i k); exact le_rfl]
  have hKO_nn : ∀ i k, 0 ≤ KO i k := fun i k ↦ by
    dsimp only [KO]; split_ifs <;> [exact mul_nonneg hτ_pos.le (hb_nn i k); exact le_rfl]
  have hKT_nn : ∀ i k, 0 ≤ KT i k := fun i k ↦ by
    dsimp only [KT]; split_ifs <;> [exact h1a i; exact mul_nonneg hτ_pos.le (hb_nn i k)]
  have hKO_sym : ∀ i k, KO i k = KO k i := fun i k ↦ by simp only [KO, ne_comm, hb_sym i k]
  have hKT_sym : ∀ i k, KT i k = KT k i := fun i k ↦ by
    dsimp only [KT]; by_cases h : k = i <;> [(subst h; simp); simp [h, Ne.symm h, hb_sym i k]]
  have hKT_row : ∀ i, ∑ k, KT i k ≤ 1 - τ * κ' := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : ∑ k ∈ Finset.univ.erase i, KT i k = τ * ∑ k ∈ Finset.univ.erase i, b i k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [KT, (Finset.mem_erase.mp hk).1]
    simp only [KT, ↓reduceIte, h1]; nlinarith [hdom i, hτ_pos]
  have hKO_row : ∀ i, ∑ k, KO i k ≤ τ * M_tot := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_congr rfl fun k hk ↦
        show KO i k = τ * b i k by simp [KO, (Finset.mem_erase.mp hk).1], ← Finset.mul_sum]
    simp only [KO, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hdom i, ha_le i]) hτ_pos.le
  have hKL_bd : ∀ {p : ι → Prop} [DecidablePred p] (i : ι),
      (∀ k, p k → k ≠ i) → (∑ k ∈ Finset.univ.filter p, τ * b i k) ≤ τ * M_off :=
    fun {p} _ i hne ↦ by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_erase.mpr ⟨hne k (Finset.mem_filter.mp hk).2, Finset.mem_univ k⟩)
        fun k _ _ ↦ hb_nn i k).trans (hoff_le i)) hτ_pos.le
  have hKL_row : ∀ i, ∑ k, KL i k ≤ τ * M_off := fun i ↦ by
    rw [show ∑ k, KL i k = ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i), τ * b i k
      by simp [KL, Finset.sum_filter]]
    exact hKL_bd i fun _ hk h ↦ lt_irrefl _ (h ▸ hk)
  have hKL_col : ∀ k, ∑ i, KL i k ≤ τ * M_off := fun k ↦ by
    rw [show ∑ i, KL i k = ∑ i ∈ Finset.univ.filter (fun i ↦ l.idxOf k < l.idxOf i), τ * b k i
      by simp_rw [KL, hb_sym _ k, Finset.sum_filter]]
    exact hKL_bd k fun _ hi h ↦ lt_irrefl _ (h ▸ hi)
  have hKT_eq : ∀ i, ∑ k, KT i k * v k = (1 - τ * a i) * v i + ∑ k, KO i k * v k := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ KO i k * v k) (Finset.mem_univ i)]
    simp only [KT, KO, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1])
  have hpart : ∀ i, ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i), τ * b i k * v k +
      ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf i < l.idxOf k), τ * b i k * v k =
      ∑ k, KO i k * v k := fun i ↦ by
    have hunion : Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i) ∪
        Finset.univ.filter (fun k ↦ l.idxOf i < l.idxOf k) = Finset.univ.erase i := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      refine ⟨by rintro (h | h) rfl <;> exact lt_irrefl _ h, fun hne_k ↦ ?_⟩
      rcases lt_trichotomy (l.idxOf k) (l.idxOf i) with h | h | h
      exacts [Or.inl h, absurd (hidx_inj h) hne_k, Or.inr h]
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), hunion,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ KO i k * v k) (Finset.mem_univ i)]
    simp only [KO, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  have hpt : ∀ i, u i ≤ (∑ k, KT i k * v k) + ∑ k, KL i k * d k := fun i ↦ by
    have hKL_ge : ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i), τ * b i k * (u k -
      v k) ≤
        ∑ k, KL i k * d k := by
      rw [show ∑ k, KL i k * d k = ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i),
        τ * b i k * d k by simp [KL, Finset.sum_filter]]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _)
        (mul_nonneg hτ_pos.le (hb_nn i k))
    have hsplit_u : ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i), τ * b i k * u k =
        (∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i), τ * b i k * v k) +
        ∑ k ∈ Finset.univ.filter (fun k ↦ l.idxOf k < l.idxOf i), τ * b i k * (u k - v k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hstep i, hpart i, hKT_eq i]
  let ue : EuclideanSpace ℝ ι := WithLp.toLp 2 u; let ve : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let de : EuclideanSpace ℝ ι := WithLp.toLp 2 d
  let Tv : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ∑ k, KT i k * v k
  let KOv : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ∑ k, KO i k * v k
  let KLd : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ∑ k, KL i k * d k
  have hnorm_le : ∀ {x y : EuclideanSpace ℝ ι}, (∀ i, 0 ≤ x.ofLp i) → (∀ i, x.ofLp i ≤ y.ofLp i) →
      ‖x‖ ≤ ‖y‖ := fun {x y} hx hxy ↦ (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (hx i) ((hx i).trans (hxy i))).mpr (hxy i)
  have hschur : ∀ {K : ι → ι → ℝ} {R C : ℝ}, (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j ≤ R) →
      (∀ j, ∑ i, K i j ≤ C) → 0 ≤ R → ∀ f : ι → ℝ,
      ‖(WithLp.toLp 2 fun i ↦ ∑ j, K i j * f j : EuclideanSpace ℝ ι)‖ ^ 2 ≤
        R * C * ‖(WithLp.toLp 2 f : EuclideanSpace ℝ ι)‖ ^ 2 := fun hK hR hC hR0 f ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact schur_ell2_bound hK hR hC hR0 f
  have hTv : ‖Tv‖ ≤ (1 - τ * κ') * ‖ve‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp <|
      (hschur hKT_nn hKT_row (fun k ↦ by simp_rw [hKT_sym _ k]; exact hKT_row k) (by linarith) v
        ).trans_eq (by rw [mul_pow]; ring)
  have hKOv : ‖KOv‖ ≤ (τ * M_tot) * ‖ve‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <|
      (hschur hKO_nn hKO_row (fun k ↦ by simp_rw [hKO_sym _ k]; exact hKO_row k) (by positivity) v
        ).trans_eq (by rw [mul_pow]; ring)
  have hKLd : ‖KLd‖ ≤ (τ * M_off) * ‖de‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <|
      (hschur hKL_nn hKL_row hKL_col (by positivity) d).trans_eq (by rw [mul_pow]; ring)
  have hde_le : ‖de‖ ≤ 2 * τ * M_tot * ‖ve‖ := by
    have hd_pt : ∀ i, d i ≤ KOv.ofLp i + KLd.ofLp i := fun i ↦ max_le
      (add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hKO_nn i k) (hv k))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hKL_nn i k) (le_max_left 0 _)))
      (by linarith [hpt i, hKT_eq i, mul_nonneg (mul_nonneg hτ_pos.le (ha_nn i)) (hv i)])
    have htri : ‖de‖ ≤ ‖KOv‖ + ‖KLd‖ :=
      (hnorm_le (fun i ↦ le_max_left 0 _) hd_pt).trans (norm_add_le KOv KLd)
    nlinarith [norm_nonneg de]
  have hue_le : ‖ue‖ ≤ (1 - τ * ρ) * ‖ve‖ := by
    have htri : ‖ue‖ ≤ ‖Tv‖ + ‖KLd‖ := (hnorm_le hu hpt).trans (norm_add_le Tv KLd)
    have hKL_bd : ‖KLd‖ ≤ 2 * τ ^ 2 * M_off * M_tot * ‖ve‖ :=
      hKLd.trans ((mul_le_mul_of_nonneg_left hde_le (by positivity)).trans_eq (by ring))
    have hcoef : 1 - τ * κ' + 2 * τ ^ 2 * M_off * M_tot ≤ 1 - τ * ρ := by
      have : 0 ≤ 2 * τ ^ 2 * M_off * M_tot := by positivity
      nlinarith [hρ_le, hτ_pos]
    exact (by linarith : ‖ue‖ ≤ (1 - τ * κ' + 2 * τ ^ 2 * M_off * M_tot) * ‖ve‖).trans
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg ve))
  have h1ρ : 0 ≤ 1 - τ * ρ := by
    have : 0 ≤ 4 * τ * M_off * M_tot := by positivity
    nlinarith [hκ'_le, hρ_le, hτ_pos]
  rw [show ∑ i, (u i) ^ 2 = ‖ue‖ ^ 2 from (EuclideanSpace.real_norm_sq_eq ue).symm,
    show (1 - τ * ρ) ^ 2 * ∑ i, (v i) ^ 2 = ((1 - τ * ρ) * ‖ve‖) ^ 2 by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq]]
  exact (sq_le_sq₀ (norm_nonneg ue) (mul_nonneg h1ρ (norm_nonneg ve))).mpr hue_le

end GaussSeidelContraction

/-! ### Section 2: Coupled Block Laws and One-Step Coupling Helpers -/

section CouplingHelpers

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h2 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ Finset.sum_insert ha),
      integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum' s h2),
      ih h2, Finset.sum_insert ha]

theorem norm_sub_le_of_hasDerivAt_inner {m : ℕ} {F F' : ℝ → GridSpace m} {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ t : ℝ, HasDerivAt F (F' t) t) (hF' : Continuous F')
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : GridSpace m, ‖v‖ = 1 → ⟪v, F' t⟫_ℝ ≤ C) :
    ‖F 1 - F 0‖ ≤ C := by
  by_cases h0 : F 1 - F 0 = 0
  · simpa [h0] using hC
  · let v : GridSpace m := ‖F 1 - F 0‖⁻¹ • (F 1 - F 0)
    have hpos : 0 < ‖F 1 - F 0‖ := norm_pos_iff.mpr h0
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ ⟪v, F t⟫_ℝ) (f' := fun t ↦ ⟪v, F' t⟫_ℝ)
      (fun t _ ↦ by simpa using (hasDerivAt_const t v).inner ℝ (hF t))
      ((continuous_const.inner hF').intervalIntegrable 0 1)
    rw [← inner_sub_right, show ⟪v, F 1 - F 0⟫_ℝ = ‖F 1 - F 0‖ by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]; field_simp [hpos.ne']] at hftc
    exact hftc ▸ (intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.inner hF').intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) fun t ht ↦ hb t ht v hv).trans_eq (by simp)

theorem opNorm_hessianBlock_smoothedPosteriorPotential_diag_sub_le {n m : ℕ} (hm : m ∣ n)
    (lam : ℝ) {δ ε C₃ : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hC₃ : 0 ≤ C₃)
    (hLip : ∀ {ε' : ℝ}, 0 < ε' → ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      ‖smoothNormHessianCLM ε' w₁ - smoothNormHessianCLM ε' w₂‖ ≤ (C₃ / ε') * ‖w₁ - w₂‖)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y u₁ u₂ : GridSpace n)
    (i : Fin (n / m) × Fin (n / m))
    {B : (Fin (n / m) × Fin (n / m)) → (Fin (n / m) × Fin (n / m)) → ℝ}
    (hB : ∀ k ∈ Finset.univ.erase i,
      4 * ((blockActivePixels hm i ∩ blockActivePixels hm k).card : ℝ) * δ / Real.sqrt ε ≤ B i k) :
    ‖hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) u₁ i i -
      hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) u₂ i i‖ ≤
      (8 * ((m : ℝ) + 2) ^ 2 * (C₃ * δ / ε)) * ‖imageBlock hm i (u₁ - u₂)‖ +
        (2 * C₃ / Real.sqrt ε) *
          ∑ k ∈ Finset.univ.erase i, B i k * ‖imageBlock hm k (u₁ - u₂)‖ := by
  classical
  let T := hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) u₁ i i -
    hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) u₂ i i
  let A_i := blockActivePixels hm i; let D : Fin (n / m) × Fin (n / m) → ℝ :=
    fun k ↦ ‖imageBlock hm k (u₁ - u₂)‖
  let C := (8 * ((m : ℝ) + 2) ^ 2 * (C₃ * δ / ε)) * D i +
    (2 * C₃ / Real.sqrt ε) * ∑ k ∈ Finset.univ.erase i, B i k * D k
  have hC_nn : 0 ≤ C := add_nonneg (by positivity) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (le_trans (by positivity) (hB k hk)) (norm_nonneg _)))
  have hbilin : ∀ v w : GridSpace m, |⟪v, T w⟫_ℝ| ≤ C * ‖v‖ * ‖w‖ := fun v w ↦ by
    have hinner : ⟪v, T w⟫_ℝ = δ * ∑ α ∈ A_i, ⟪pixelDiffVec α (embedImageBlock hm i v),
        (smoothNormHessianCLM ε (pixelDiffVec α u₁) - smoothNormHessianCLM ε (pixelDiffVec α u₂))
          (pixelDiffVec α (embedImageBlock hm i w))⟫_ℝ := by
      rw [show T = hessianBlock hm (smoothedTVPotential δ ε) u₁ i i -
          hessianBlock hm (smoothedTVPotential δ ε) u₂ i i by
        simp only [T, hessianBlock_smoothedPosteriorPotential_eq_add hm lam δ hε A y]; abel,
        sub_apply, inner_sub_right, inner_hessianBlock_smoothedTVPotential_diag_eq hm δ hε u₁ i v w,
        inner_hessianBlock_smoothedTVPotential_diag_eq hm δ hε u₂ i v w,
        ← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg (δ * ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [← inner_sub_right]; rfl)
    have hdiff_u : ∀ α : Fin n × Fin n, ‖pixelDiffVec α u₁ - pixelDiffVec α u₂‖ ≤
        2 * ∑ k : Fin (n / m) × Fin (n / m),
          if α ∈ blockActivePixels hm k then D k else 0 := fun α ↦ by
      rw [Finset.mul_sum, show pixelDiffVec α u₁ - pixelDiffVec α u₂ =
        ∑ k, pixelDiffCLM α (embedImageBlock hm k (imageBlock hm k (u₁ - u₂))) by
        rw [pixelDiffVec_def, pixelDiffVec_def, ← map_sub, ← map_sum,
          sum_embedImageBlock_imageBlock]]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      by_cases hk : α ∈ blockActivePixels hm k
      · simp only [hk, ↓reduceIte, ← pixelDiffVec_def, D]
        exact (norm_pixelDiffVec_le α _).trans_eq (by rw [norm_embedImageBlock])
      · simp [hk, pixelDiffCLM_embedImageBlock_eq_zero_of_notMem hm hk]
    have hterm : ∀ α ∈ A_i, |⟪pixelDiffVec α (embedImageBlock hm i v),
          (smoothNormHessianCLM ε (pixelDiffVec α u₁) - smoothNormHessianCLM ε (pixelDiffVec α u₂))
            (pixelDiffVec α (embedImageBlock hm i w))⟫_ℝ| ≤
        (8 * (C₃ / ε) * ‖v‖ * ‖w‖) *
          ∑ k, (if α ∈ blockActivePixels hm k then D k else 0) := fun α _ ↦ by
      have hvα : ‖pixelDiffVec α (embedImageBlock hm i v)‖ ≤ 2 * ‖v‖ :=
        (norm_pixelDiffVec_le α _).trans_eq (by rw [norm_embedImageBlock])
      have hwα : ‖pixelDiffVec α (embedImageBlock hm i w)‖ ≤ 2 * ‖w‖ :=
        (norm_pixelDiffVec_le α _).trans_eq (by rw [norm_embedImageBlock])
      have hD := (hLip hε (pixelDiffVec α u₁) (pixelDiffVec α u₂)).trans
        (mul_le_mul_of_nonneg_left (hdiff_u α) (by positivity))
      exact ((abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans
          (mul_le_mul hvα (mul_le_mul hD hwα (norm_nonneg _) (by positivity))
            (by positivity) (by positivity))).trans_eq (by ring)
    have hswap : ∑ α ∈ A_i, ∑ k, (if α ∈ blockActivePixels hm k then D k else 0) =
        (A_i.card : ℝ) * D i +
          ∑ k ∈ Finset.univ.erase i, ((A_i ∩ blockActivePixels hm k).card : ℝ) * D k := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      refine congrArg₂ (· + ·)
        (by rw [Finset.sum_congr rfl fun α hα ↦ ite_eq_left_iff.mpr fun h ↦ absurd hα h,
              Finset.sum_const, nsmul_eq_mul])
        (Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.sum_filter, show A_i.filter (fun α ↦ α ∈ blockActivePixels hm k) =
            A_i ∩ blockActivePixels hm k by ext α; simp, Finset.sum_const, nsmul_eq_mul])
    have hsum_le := ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_eq
      (by rw [← Finset.mul_sum, hswap])
    have hcard_le : (A_i.card : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by
      exact_mod_cast card_blockActivePixels_le hm i
    have hpart1 : δ * (8 * (C₃ / ε)) * ((A_i.card : ℝ) * D i) ≤
        (8 * ((m : ℝ) + 2) ^ 2 * (C₃ * δ / ε)) * D i :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le (by positivity))
        (norm_nonneg _) : (8 * (C₃ * δ / ε)) * (A_i.card : ℝ) * D i ≤
          (8 * (C₃ * δ / ε)) * ((m : ℝ) + 2) ^ 2 * D i)).trans_eq (by ring) |>
        (le_of_eq_of_le (by ring))
    have hpart2 : δ * (8 * (C₃ / ε)) * ∑ k ∈ Finset.univ.erase i,
        ((A_i ∩ blockActivePixels hm k).card : ℝ) * D k ≤
        (2 * C₃ / Real.sqrt ε) * ∑ k ∈ Finset.univ.erase i, B i k * D k := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [show δ * (8 * (C₃ / ε)) * (((A_i ∩ blockActivePixels hm k).card : ℝ) * D k) =
          (2 * C₃ / Real.sqrt ε) * (4 * ((A_i ∩ blockActivePixels hm k).card : ℝ) *
            δ / Real.sqrt ε * D k) by
        field_simp [hε.ne', (Real.sqrt_pos.mpr hε).ne']; rw [Real.sq_sqrt hε.le]; ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hB k hk) (norm_nonneg _)) (by positivity)
    rw [hinner, abs_mul, abs_of_nonneg hδ]
    have htot : δ * (8 * (C₃ / ε)) * ((A_i.card : ℝ) * D i +
        ∑ k ∈ Finset.univ.erase i, ((A_i ∩ blockActivePixels hm k).card : ℝ) * D k) ≤ C := by
      dsimp only [C]; linarith
    exact ((mul_le_mul_of_nonneg_left hsum_le hδ).trans_eq (by ring)).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htot (norm_nonneg v)) (norm_nonneg w)
  exact ContinuousLinearMap.opNorm_le_bound T hC_nn fun w ↦ by
    by_cases hw : T w = 0
    · rw [hw, norm_zero]; exact mul_nonneg hC_nn (norm_nonneg w)
    · have hle := hbilin (T w) w
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hle
      nlinarith [norm_pos_iff.mpr hw]

theorem integral_uniform_mlwgBlockStep_sub_le {n m : ℕ} (hm : m ∣ n)
    (V : GridSpace n → ℝ) (τ : ℝ) (i : Fin (n / m) × Fin (n / m))
    (x z : GridSpace n) (ξ : GridSpace m) :
    ∫ u : ℝ, ‖imageBlock hm i
        (mlwgBlockStep hm V τ i x (ξ, u) - mlwgBlockStep hm V τ i z (ξ, u))‖
      ∂TauCeti.Probability.uniformMeasure 0 1 ≤
      min (mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξ))
          (mlwgAcceptProb hm V τ i z (mlwgProposal hm V τ i z ξ)) *
        ‖mlwgProposal hm V τ i x ξ - mlwgProposal hm V τ i z ξ‖ +
      (1 - min (mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξ))
               (mlwgAcceptProb hm V τ i z (mlwgProposal hm V τ i z ξ))) *
        ‖imageBlock hm i (x - z)‖ +
      |mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξ) -
       mlwgAcceptProb hm V τ i z (mlwgProposal hm V τ i z ξ)| *
        (if mlwgAcceptProb hm V τ i z (mlwgProposal hm V τ i z ξ) ≤
            mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξ)
         then ‖mlwgProposal hm V τ i x ξ - imageBlock hm i x‖
         else ‖mlwgProposal hm V τ i z ξ - imageBlock hm i z‖) := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hcore : ∀ x' z' : GridSpace n,
      mlwgAcceptProb hm V τ i z' (mlwgProposal hm V τ i z' ξ) ≤
        mlwgAcceptProb hm V τ i x' (mlwgProposal hm V τ i x' ξ) →
      ∫ u : ℝ, ‖imageBlock hm i
          (mlwgBlockStep hm V τ i x' (ξ, u) - mlwgBlockStep hm V τ i z' (ξ, u))‖ ∂μ ≤
        mlwgAcceptProb hm V τ i z' (mlwgProposal hm V τ i z' ξ) *
          ‖mlwgProposal hm V τ i x' ξ - mlwgProposal hm V τ i z' ξ‖ +
        (1 - mlwgAcceptProb hm V τ i z' (mlwgProposal hm V τ i z' ξ)) *
          ‖imageBlock hm i (x' - z')‖ +
        (mlwgAcceptProb hm V τ i x' (mlwgProposal hm V τ i x' ξ) -
         mlwgAcceptProb hm V τ i z' (mlwgProposal hm V τ i z' ξ)) *
          ‖mlwgProposal hm V τ i x' ξ - imageBlock hm i x'‖ := fun x' z' hle ↦ by
    let wx := mlwgProposal hm V τ i x' ξ; let wz := mlwgProposal hm V τ i z' ξ
    let αx := mlwgAcceptProb hm V τ i x' wx; let αz := mlwgAcceptProb hm V τ i z' wz
    have hαz0 : 0 ≤ αz := mlwgAcceptProb_nonneg hm V τ i z' wz
    have hαx1 : αx ≤ 1 := mlwgAcceptProb_le_one hm V τ i x' wx
    let g : ℝ → ℝ := fun u ↦ ‖imageBlock hm i
      (mlwgBlockStep hm V τ i x' (ξ, u) - mlwgBlockStep hm V τ i z' (ξ, u))‖
    let h₁ := (Set.Iio αz).indicator (fun _ ↦ ‖wx - wz‖ - ‖imageBlock hm i (x' - z')‖)
    let h₂ := (Set.Ico αz αx).indicator (fun _ ↦ ‖wx - imageBlock hm i x'‖)
    have hge : g = fun u ↦ ‖(if u < αx then wx else imageBlock hm i x') -
        (if u < αz then wz else imageBlock hm i z')‖ := funext fun u ↦ by
      simp only [g, mlwgBlockStep_def, map_sub]; congr 1
      split_ifs <;> simp [wx, wz, imageBlock_updateImageBlock_same]
    have hg_int : Integrable g μ := Integrable.of_bound
      (by rw [hge]; exact ((Measurable.ite measurableSet_Iio measurable_const measurable_const).sub
        (Measurable.ite measurableSet_Iio measurable_const
          measurable_const)).norm.aestronglyMeasurable)
      ((‖wx‖ + ‖imageBlock hm i x'‖) + (‖wz‖ + ‖imageBlock hm i z'‖))
      (Eventually.of_forall fun u ↦ by
        rw [hge, Real.norm_of_nonneg (norm_nonneg _)]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;>
          linarith [norm_nonneg wx, norm_nonneg (imageBlock hm i x'), norm_nonneg wz,
            norm_nonneg (imageBlock hm i z')])
    have hpw : ∀ u : ℝ, g u ≤ ‖imageBlock hm i (x' - z')‖ + h₁ u + h₂ u := fun u ↦ by
      rw [congrFun hge u]; dsimp only [h₁, h₂]
      by_cases hu1 : u < αz
      · have hu2 : u < αx := hu1.trans_le hle
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu2 h, ite_eq_left_iff.mpr fun h ↦ absurd hu1 h,
          Set.indicator_of_mem (Set.mem_Iio.mpr hu1),
          Set.indicator_of_notMem (fun hx ↦ not_le_of_gt hu1 (Set.mem_Ico.mp hx).1)]; linarith
      · by_cases hu2 : u < αx
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu2 h, ite_eq_right_iff.mpr fun h ↦ absurd h hu1,
            Set.indicator_of_notMem (Set.mem_Iio.not.mpr hu1),
            Set.indicator_of_mem (Set.mem_Ico.mpr ⟨le_of_not_gt hu1, hu2⟩)]
          have htri : ‖wx - imageBlock hm i z'‖ ≤
              ‖imageBlock hm i (x' - z')‖ + ‖wx - imageBlock hm i x'‖ := by
            rw [map_sub, show wx - imageBlock hm i z' =
              (imageBlock hm i x' - imageBlock hm i z') + (wx - imageBlock hm i x') by abel]
            exact norm_add_le _ _
          linarith
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu2, ite_eq_right_iff.mpr fun h ↦ absurd h hu1,
            Set.indicator_of_notMem (Set.mem_Iio.not.mpr hu1),
            Set.indicator_of_notMem (fun hx ↦ hu2 (Set.mem_Ico.mp hx).2), ← map_sub]; linarith
    have hμ_Iio : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → μ.real (Set.Iio t) = t := fun {t} ht0 ht1 ↦ by
      rw [Measure.real, TauCeti.Probability.uniformMeasure_Iio zero_lt_one ht1]
      simp [ENNReal.toReal_ofReal ht0]
    have hμ_Ico : μ.real (Set.Ico αz αx) = αx - αz := by
      rw [Measure.real, show Set.Ico αz αx = Set.Iio αx \ Set.Iio αz by ext u; simp,
        measure_sdiff (Set.Iio_subset_Iio hle) measurableSet_Iio.nullMeasurableSet
          (measure_ne_top μ _), TauCeti.Probability.uniformMeasure_Iio zero_lt_one hαx1,
        TauCeti.Probability.uniformMeasure_Iio zero_lt_one (hle.trans hαx1)]
      simp only [sub_zero, div_one]
      rw [← ENNReal.ofReal_sub _ hαz0, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    have hi1 : Integrable (fun u ↦ ‖imageBlock hm i (x' - z')‖ + h₁ u) μ :=
      (integrable_const _).add ((integrable_const _).indicator measurableSet_Iio)
    refine (integral_mono hg_int (hi1.add ((integrable_const _).indicator measurableSet_Ico))
      hpw).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hi1 ((integrable_const _).indicator measurableSet_Ico),
      integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iio),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ measurableSet_Iio,
      smul_eq_mul, hμ_Iio hαz0 (hle.trans hαx1), integral_indicator_const _ measurableSet_Ico,
      smul_eq_mul, hμ_Ico]; ring
  rcases le_total (mlwgAcceptProb hm V τ i z (mlwgProposal hm V τ i z ξ))
      (mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξ)) with hle | hle
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle),
      ite_eq_left_iff.mpr fun h ↦ absurd hle h]; exact hcore x z hle
  · have hswap : (∫ u, ‖imageBlock hm i
        (mlwgBlockStep hm V τ i x (ξ, u) - mlwgBlockStep hm V τ i z (ξ, u))‖ ∂μ) =
      ∫ u, ‖imageBlock hm i
        (mlwgBlockStep hm V τ i z (ξ, u) - mlwgBlockStep hm V τ i x (ξ, u))‖ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [map_sub, map_sub,
        norm_sub_rev])
    rw [hswap, min_eq_left hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hc := hcore z x hle
    rw [norm_sub_rev (mlwgProposal hm V τ i z ξ), show ‖imageBlock hm i (z - x)‖ =
      ‖imageBlock hm i (x - z)‖ by rw [map_sub, norm_sub_rev, ← map_sub]] at hc
    by_cases heq : mlwgAcceptProb hm V τ i z (mlwgProposal hm V τ i z ξ) =
        mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξ)
    · simpa [heq] using hc
    · rwa [ite_eq_right_iff.mpr fun h ↦ absurd (le_antisymm h hle) heq]

/-- Blockwise Euclidean distance `‖imageBlock hm j (p.1 - p.2)‖` on a coupled pair `p`. -/
@[expose] noncomputable def blkD {n m : ℕ} (hm : m ∣ n) (j : Fin (n / m) × Fin (n / m))
    (p : GridSpace n × GridSpace n) : ℝ := ‖imageBlock hm j (p.1 - p.2)‖

theorem blkD_def {n m : ℕ} (hm : m ∣ n) (j : Fin (n / m) × Fin (n / m))
    (p : GridSpace n × GridSpace n) :
    blkD hm j p = ‖imageBlock hm j (p.1 - p.2)‖ := by rfl

theorem measurable_coupledPair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α × β → α} (hf : Measurable f) :
    Measurable fun q : (α × α) × β ↦ (f (q.1.1, q.2), f (q.1.2, q.2)) :=
  (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- Synchronous single-block coupled transition law pushing forward `γ × mlwgStepNoiseMeasure m`. -/
noncomputable def coupledBlockLaw {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (γ : Measure (GridSpace n × GridSpace n)) :
    Measure (GridSpace n × GridSpace n) :=
  (γ.prod (mlwgStepNoiseMeasure m)).map
    fun q ↦ (mlwgBlockStep hm V τ i q.1.1 q.2, mlwgBlockStep hm V τ i q.1.2 q.2)

/-- Synchronous block-list coupled transition law pushing forward `γ × mlwgNoiseStreamMeasure m`. -/
@[expose] noncomputable def coupledListLaw {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) (γ : Measure (GridSpace n × GridSpace n)) :
    Measure (GridSpace n × GridSpace n) :=
  (γ.prod (mlwgNoiseStreamMeasure m)).map
    fun q ↦ (mlwgListStep hm V τ blocks q.1.1 q.2, mlwgListStep hm V τ blocks q.1.2 q.2)

theorem coupledListLaw_def {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (blocks : List (Fin (n / m) × Fin (n / m))) (γ : Measure (GridSpace n × GridSpace n)) :
    coupledListLaw hm V τ blocks γ = (γ.prod (mlwgNoiseStreamMeasure m)).map
      fun q ↦ (mlwgListStep hm V τ blocks q.1.1 q.2, mlwgListStep hm V τ blocks q.1.2 q.2) :=
  rfl

private lemma map_head_tail_mlwgNoiseStreamMeasure' (m : ℕ) :
    (mlwgNoiseStreamMeasure m).map (fun st ↦ (st 0, fun s : ℕ ↦ st (s + 1))) =
      (mlwgStepNoiseMeasure m).prod (mlwgNoiseStreamMeasure m) := by
  let P : ℕ → Measure (GridSpace m × ℝ) := fun _ ↦ mlwgStepNoiseMeasure m
  have hind : IndepFun (fun st : ℕ → _ ↦ st 0) (fun st (s : ℕ) ↦ st (s + 1))
      (Measure.infinitePi P) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi P disjoint_compl_left).comp
      (measurable_pi_apply (⟨0, by simp⟩ : ↥(Set.range Nat.succ)ᶜ))
      (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (⟨s + 1, s, rfl⟩ : ↥(Set.range Nat.succ)))
  rw [mlwgNoiseStreamMeasure_def, hind.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (s + 1)).aemeasurable,
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

theorem coupledListLaw_nil {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (τ : ℝ)
    (γ : Measure (GridSpace n × GridSpace n)) : coupledListLaw hm V τ [] γ = γ := by
  rw [coupledListLaw, show (fun q : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ) ↦
    (mlwgListStep hm V τ [] q.1.1 q.2, mlwgListStep hm V τ [] q.1.2 q.2)) = Prod.fst from
      funext fun q ↦ by ext <;> simp [mlwgListStep_nil],
    Measure.map_fst_prod, measure_univ, one_smul]

theorem coupledListLaw_cons {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ)
    (i : Fin (n / m) × Fin (n / m)) (rest : List (Fin (n / m) × Fin (n / m)))
    (γ : Measure (GridSpace n × GridSpace n)) [IsProbabilityMeasure γ] :
    coupledListLaw hm V τ (i :: rest) γ =
      coupledListLaw hm V τ rest (coupledBlockLaw hm V τ i γ) := by
  have hf_blk := measurable_coupledPair (measurable_uncurry_mlwgBlockStep hm hV hGradV τ i)
  have hf_lst := measurable_coupledPair (measurable_uncurry_mlwgListStep hm hV hGradV τ rest)
  have hht : Measurable (fun st : ℕ → GridSpace m × ℝ ↦ (st 0, fun s : ℕ ↦ st (s + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (s + 1))
  have hassoc : Measurable (fun q : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ) ↦
      ((q.1, q.2 0), fun s : ℕ ↦ q.2 (s + 1))) :=
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply (s + 1)).comp measurable_snd)
  have hstep_map : (γ.prod (mlwgNoiseStreamMeasure m)).map
      (fun q : (GridSpace n × GridSpace n) × (ℕ → GridSpace m × ℝ) ↦
        ((q.1, q.2 0), fun s : ℕ ↦ q.2 (s + 1))) =
      (γ.prod (mlwgStepNoiseMeasure m)).prod (mlwgNoiseStreamMeasure m) := by
    have h1 := Measure.map_prod_map γ (mlwgNoiseStreamMeasure m) measurable_id hht
    rw [Measure.map_id, map_head_tail_mlwgNoiseStreamMeasure' m] at h1
    have h2 : (γ.prod ((mlwgStepNoiseMeasure m).prod (mlwgNoiseStreamMeasure m))).map
        (MeasurableEquiv.prodAssoc).symm =
        (γ.prod (mlwgStepNoiseMeasure m)).prod (mlwgNoiseStreamMeasure m) := by
      rw [← Measure.prodAssoc_prod, Measure.map_map (MeasurableEquiv.prodAssoc).symm.measurable
        MeasurableEquiv.prodAssoc.measurable]; simp
    rw [← h2, h1, Measure.map_map (MeasurableEquiv.prodAssoc).symm.measurable
      (measurable_id.prodMap hht)]; rfl
  have hmid : ((γ.prod (mlwgStepNoiseMeasure m)).prod (mlwgNoiseStreamMeasure m)).map
      (Prod.map (fun q ↦ (mlwgBlockStep hm V τ i q.1.1 q.2, mlwgBlockStep hm V τ i q.1.2 q.2))
        id) = (coupledBlockLaw hm V τ i γ).prod (mlwgNoiseStreamMeasure m) := by
    rw [← Measure.map_prod_map _ _ hf_blk measurable_id, Measure.map_id]; rfl
  rw [coupledListLaw, coupledListLaw, ← hmid, Measure.map_map hf_lst (hf_blk.prodMap measurable_id),
    ← hstep_map, Measure.map_map (hf_lst.comp (hf_blk.prodMap measurable_id)) hassoc]
  congr 1; ext q <;> simp [mlwgListStep_cons]

theorem coupledListLaw_append {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) (τ : ℝ)
    (l₁ l₂ : List (Fin (n / m) × Fin (n / m)))
    (γ : Measure (GridSpace n × GridSpace n)) [IsProbabilityMeasure γ] :
    coupledListLaw hm V τ (l₁ ++ l₂) γ = coupledListLaw hm V τ l₂ (coupledListLaw hm V τ l₁ γ) := by
  induction l₁ generalizing γ with
  | nil => simp [coupledListLaw_nil]
  | cons i rest ih =>
    have : IsProbabilityMeasure (coupledBlockLaw hm V τ i γ) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_coupledPair
        (measurable_uncurry_mlwgBlockStep hm hV hGradV τ i)).aemeasurable).mpr inferInstance
    rw [List.cons_append, coupledListLaw_cons hm hV hGradV τ i,
      coupledListLaw_cons hm hV hGradV τ i, ih]

theorem coupledBlockLaw_integrable_and_bound {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ}
    (i : Fin (n / m) × Fin (n / m)) (γ : Measure (GridSpace n × GridSpace n))
    [IsProbabilityMeasure γ]
    {a : Fin (n / m) × Fin (n / m) → ℝ}
    {b : Fin (n / m) × Fin (n / m) → Fin (n / m) × Fin (n / m) → ℝ}
    (hγ_int : ∀ j, Integrable (blkD hm j) γ)
    (hstep : ∀ x z : GridSpace n,
      Integrable (fun q : GridSpace m × ℝ ↦
        blkD hm i (mlwgBlockStep hm V τ i x q, mlwgBlockStep hm V τ i z q))
        (mlwgStepNoiseMeasure m) ∧
      ∫ q : GridSpace m × ℝ, blkD hm i (mlwgBlockStep hm V τ i x q, mlwgBlockStep hm V τ i z q)
        ∂mlwgStepNoiseMeasure m ≤ (1 - τ * a i) * ‖imageBlock hm i (x - z)‖ +
          ∑ k ∈ Finset.univ.erase i, τ * b i k * ‖imageBlock hm k (x - z)‖) :
    IsProbabilityMeasure (coupledBlockLaw hm V τ i γ) ∧
      (∀ j, Integrable (blkD hm j) (coupledBlockLaw hm V τ i γ)) ∧
      (∫ p, blkD hm i p ∂coupledBlockLaw hm V τ i γ ≤
        (1 - τ * a i) * (∫ p, blkD hm i p ∂γ) +
          ∑ k ∈ Finset.univ.erase i, τ * b i k * (∫ p, blkD hm k p ∂γ)) ∧
      (∀ j, j ≠ i → ∫ p, blkD hm j p ∂coupledBlockLaw hm V τ i γ = ∫ p, blkD hm j p ∂γ) := by
  let Φ : (GridSpace n × GridSpace n) × (GridSpace m × ℝ) → GridSpace n × GridSpace n :=
    fun q ↦ (mlwgBlockStep hm V τ i q.1.1 q.2, mlwgBlockStep hm V τ i q.1.2 q.2)
  have hΦ := measurable_coupledPair (measurable_uncurry_mlwgBlockStep hm hV hGradV τ i)
  have hprob : IsProbabilityMeasure (coupledBlockLaw hm V τ i γ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  have hnorm_meas : ∀ j, Measurable (blkD hm j) := fun j ↦
    ((imageBlock hm j).continuous.comp (continuous_fst.sub continuous_snd)).norm.measurable
  have hF_meas : Measurable (fun q ↦ blkD hm i (Φ q)) := (hnorm_meas i).comp hΦ
  have hG_int : Integrable (fun p ↦ (1 - τ * a i) * blkD hm i p +
      ∑ k ∈ Finset.univ.erase i, τ * b i k * blkD hm k p) γ :=
    ((hγ_int i).const_mul _).add (integrable_finset_sum' _ fun k _ ↦ (hγ_int k).const_mul _)
  have hinner_int : Integrable (fun p ↦ ∫ q, blkD hm i (Φ (p, q)) ∂mlwgStepNoiseMeasure m) γ :=
    hG_int.mono' (hF_meas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by rw [blkD_def]; exact norm_nonneg _)]
        exact (hstep p.1 p.2).2)
  have hF_prod_int : Integrable (fun q ↦ blkD hm i (Φ q)) (γ.prod (mlwgStepNoiseMeasure m)) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun p ↦ (hstep p.1 p.2).1, hinner_int.congr (Eventually.of_forall
      fun p ↦ integral_congr_ae (Eventually.of_forall fun _ ↦
        (Real.norm_of_nonneg (by dsimp only; rw [blkD_def]; exact norm_nonneg _)).symm))⟩
  have heq_ne_fn : ∀ {j}, j ≠ i → (fun q ↦ blkD hm j (Φ q)) = fun q ↦ blkD hm j q.1 :=
    fun hji ↦ funext fun q ↦ by
      simp only [blkD, Φ, map_sub, imageBlock_mlwgBlockStep_of_ne hm V τ hji]
  refine ⟨hprob, fun j ↦ ?_, ?_, fun j hji ↦ ?_⟩
  · rw [coupledBlockLaw, integrable_map_measure (f := Φ) (g := blkD hm j)
      (hnorm_meas j).aestronglyMeasurable hΦ.aemeasurable]
    by_cases hji : j = i
    · subst hji; exact hF_prod_int
    · exact ((hγ_int j).comp_fst (mlwgStepNoiseMeasure m)).congr
        (Eventually.of_forall fun q ↦ (congrFun (heq_ne_fn hji) q).symm)
  · rw [coupledBlockLaw, integral_map (φ := Φ) (f := blkD hm i)
        hΦ.aemeasurable (hnorm_meas i).aestronglyMeasurable,
      integral_prod (fun q ↦ blkD hm i (Φ q)) hF_prod_int]
    refine (integral_mono hinner_int hG_int fun p ↦ (hstep p.1 p.2).2).trans_eq ?_
    rw [integral_add ((hγ_int i).const_mul _)
        (integrable_finset_sum' _ fun k _ ↦ (hγ_int k).const_mul _),
      integral_const_mul, integral_finset_sum' _ fun k _ ↦ (hγ_int k).const_mul _]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _)
  · rw [coupledBlockLaw, integral_map (φ := Φ) (f := blkD hm j)
      hΦ.aemeasurable (hnorm_meas j).aestronglyMeasurable, heq_ne_fn hji,
      integral_prod _ ((hγ_int j).comp_fst (mlwgStepNoiseMeasure m))]
    simp_rw [integral_const, probReal_univ, one_smul]

theorem coupledListLaw_nodup_gaussSeidel {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : Measurable V) (hGradV : Measurable (∇ V)) {τ : ℝ}
    {a : Fin (n / m) × Fin (n / m) → ℝ}
    {b : Fin (n / m) × Fin (n / m) → Fin (n / m) × Fin (n / m) → ℝ}
    (hstep : ∀ i x z,
      Integrable (fun q : GridSpace m × ℝ ↦
        blkD hm i (mlwgBlockStep hm V τ i x q, mlwgBlockStep hm V τ i z q))
        (mlwgStepNoiseMeasure m) ∧
      ∫ q : GridSpace m × ℝ, blkD hm i (mlwgBlockStep hm V τ i x q, mlwgBlockStep hm V τ i z q)
        ∂mlwgStepNoiseMeasure m ≤ (1 - τ * a i) * ‖imageBlock hm i (x - z)‖ +
          ∑ k ∈ Finset.univ.erase i, τ * b i k * ‖imageBlock hm k (x - z)‖)
    (l : List (Fin (n / m) × Fin (n / m))) (hl : l.Nodup)
    (γ : Measure (GridSpace n × GridSpace n)) [IsProbabilityMeasure γ]
    (hγ_int : ∀ j, Integrable (blkD hm j) γ) :
    IsProbabilityMeasure (coupledListLaw hm V τ l γ) ∧
      (∀ j, Integrable (blkD hm j) (coupledListLaw hm V τ l γ)) ∧
      (∀ j, j ∉ l → ∫ p, blkD hm j p ∂coupledListLaw hm V τ l γ = ∫ p, blkD hm j p ∂γ) ∧
      (∀ l₁ i l₂, l = l₁ ++ i :: l₂ →
        ∫ p, blkD hm i p ∂coupledListLaw hm V τ l γ ≤
          (1 - τ * a i) * (∫ p, blkD hm i p ∂γ) +
            ∑ k ∈ Finset.univ.erase i, τ * b i k *
              if k ∈ l₁ then ∫ p, blkD hm k p ∂coupledListLaw hm V τ l γ
              else ∫ p, blkD hm k p ∂γ) := by
  induction l generalizing γ with
  | nil =>
    exact ⟨by rwa [coupledListLaw_nil], fun j ↦ by rw [coupledListLaw_nil]; exact hγ_int j,
      fun j _ ↦ by rw [coupledListLaw_nil], fun _ _ _ h ↦ by simp at h⟩
  | cons a₀ rest ih =>
    obtain ⟨ha₀_nmem, hrest_nd⟩ := List.nodup_cons.mp hl
    let γ₁ := coupledBlockLaw hm V τ a₀ γ
    obtain ⟨hprob₁, hint₁, hbd₁, heq₁⟩ :=
      coupledBlockLaw_integrable_and_bound hm hV hGradV a₀ γ hγ_int (hstep a₀)
    obtain ⟨hprob₂, hint₂, heq₂, hgs₂⟩ := ih hrest_nd γ₁ hint₁
    rw [coupledListLaw_cons hm hV hGradV τ a₀ rest γ]
    refine ⟨hprob₂, hint₂, fun j hj ↦ (heq₂ j fun h ↦ hj (List.mem_cons_of_mem a₀ h)).trans
      (heq₁ j fun h ↦ hj (h ▸ List.mem_cons_self)), fun l₁ i l₂ hsplit ↦ ?_⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsplit; obtain ⟨rfl, rfl⟩ := hsplit
      rw [heq₂ a₀ ha₀_nmem]; simpa using hbd₁
    | cons hd tl =>
      simp only [List.cons_append, List.cons.injEq] at hsplit; obtain ⟨rfl, hrest_eq⟩ := hsplit
      have hi_ne : i ≠ a₀ := fun h ↦ ha₀_nmem
        (hrest_eq ▸ h ▸ List.mem_append_right _ List.mem_cons_self)
      have hstep' := hgs₂ tl i l₂ hrest_eq; rw [heq₁ i hi_ne] at hstep'
      refine hstep'.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_))
      by_cases hka : k = a₀
      · subst hka
        have hnot_tl : k ∉ tl := fun h ↦ ha₀_nmem (hrest_eq ▸ List.mem_append_left _ h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_tl,
          ite_eq_left_iff.mpr fun h ↦ absurd List.mem_cons_self h, heq₂ k ha₀_nmem]
      · rw [heq₁ k hka]; by_cases hktl : k ∈ tl <;> simp [hka, hktl, γ₁]

theorem isSymmetric_hessianBlock_smoothedPosteriorPotential {n m : ℕ} (hm : m ∣ n)
    (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y u : GridSpace n) (i : Fin (n / m) × Fin (n / m)) :
    (hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) u i i :
      GridSpace m →ₗ[ℝ] GridSpace m).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.coe_coe, hessianBlock_apply, ← inner_embedImageBlock_left,
    ← inner_embedImageBlock_right]
  exact isSymmetric_fderiv_gradient
    ((contDiff_smoothedPosteriorPotential lam δ hε A y).of_le (by exact_mod_cast le_top)) u
    (embedImageBlock hm i v) (embedImageBlock hm i w)

end CouplingHelpers

end Papers.arxiv_2409_09810
