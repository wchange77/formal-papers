module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Vatedka, Venkat Chandar, Aslan
   Tchamkerten, "Local Decoding in Distributed Compression", arXiv:2204.07518 (v1),
   https://arxiv.org/abs/2204.07518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07518.MultiSource
public import Papers.arxiv_2204_07518.SlepianWolf

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Source Slepian–Wolf Block Coding Achievability (Section VI)

Formalization of $k$-source Slepian–Wolf joint typicality and random-binning block coding
achievability supporting Theorem 7 (, Section VI, lines 799–801) of
*Random Access in Distributed Source Coding* (`arXiv:2204.07518v1`):
- `MultiSourceBlockCode`, `MultiSourceBlockCode.blockErrorProb`, and `blockErrorProb_def`.
- Subset marginal projections and `multiJointTypicalSet`.
- Fiber cardinality bounds `card_multiJointTypicalSet_fiber_le` and typical-set complement tail
  exponent `exists_multiJointTypicalSet_compl_error_exponent`.
- Random-binning expectation bound `exists_multiSourceBlockCode_typical_bound` and the master
  exponential-error multi-source Slepian–Wolf block coding theorem
  `exists_multi_slepian_wolf_block_code_of_ge`.
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

section MultiSourceBlockCoding

/-- A distributed fixed-length block compression scheme for $k$ sources (joint block decoder). -/
structure MultiSourceBlockCode {k : ℕ} (𝒳 : Fin k → Type*) (n : ℕ) (kBits : Fin k → ℕ) where
  /-- Component encoders mapping each source block `Fin n → 𝒳 j` to `kBits j` bits. -/
  enc : ∀ j : Fin k, (Fin n → 𝒳 j) → (Fin (kBits j) → Bool)
  /-- Joint decoder reconstructing all $k$ source blocks simultaneously. -/
  dec : (∀ j : Fin k, Fin (kBits j) → Bool) → (Fin n → ∀ j : Fin k, 𝒳 j)

/-- Joint block decoding error probability $\Pr[\hat{X}^n \neq X^n]$ under i.i.d. draws from
`p`. -/
def MultiSourceBlockCode.blockErrorProb {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    {n : ℕ} {kBits : Fin k → ℕ} (C : MultiSourceBlockCode 𝒳 n kBits)
    (p : PMF (∀ j : Fin k, 𝒳 j)) : ℝ := by
  classical
  exact ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
    if C.dec (fun j ↦ C.enc j (fun i ↦ x i j)) ≠ x then
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal
    else 0

theorem MultiSourceBlockCode.blockErrorProb_def {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] {n : ℕ} {kBits : Fin k → ℕ}
    [DecidableEq (Fin n → ∀ j : Fin k, 𝒳 j)]
    (C : MultiSourceBlockCode 𝒳 n kBits) (p : PMF (∀ j : Fin k, 𝒳 j)) :
    C.blockErrorProb p = ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
      if C.dec (fun j ↦ C.enc j (fun i ↦ x i j)) ≠ x then
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal
      else 0 := by
  unfold blockErrorProb
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Restriction of a block `Fin n → ∀ j : Fin k, 𝒳 j` to the subset of sources `T`. -/
def restrictBlock {k : ℕ} {𝒳 : Fin k → Type*} {n : ℕ} (T : Finset (Fin k))
    (x : Fin n → ∀ j : Fin k, 𝒳 j) : Fin n → (∀ j : T, 𝒳 j.1) :=
  fun i j ↦ x i j.1

private lemma sum_pi_toReal_restrictBlock {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (n : ℕ) (T : Finset (Fin k))
    (P : (Fin n → (∀ j : T, 𝒳 j.1)) → Prop) [DecidablePred P] :
    (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
      if P (restrictBlock T x) then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) =
      ∑ u : Fin n → (∀ j : T, 𝒳 j.1),
        if P u then (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) u).toReal else 0 := by
  classical
  let π : (∀ j : Fin k, 𝒳 j) → (∀ j : T, 𝒳 j.1) := fun a j ↦ a j.1
  have hmap : ((PMF.pi (fun _ : Fin n ↦ p)).map (fun x i ↦ π (x i))) =
      PMF.pi (fun _ : Fin n ↦ marginalSubset p T) := map_coordTuple_pi p π
  let Q := PMF.pi (fun _ : Fin n ↦ p)
  have hsum : ∀ u : Fin n → (∀ j : T, 𝒳 j.1),
      ((Q.map (fun x i ↦ π (x i))) u).toReal =
        ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
          if u = (fun i ↦ π (x i)) then (Q x).toReal else 0 := fun u ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [Q.apply_ne_top x])]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hu : u = (fun i ↦ π (x i)) <;> simp [hu]
  calc
    (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
        if P (restrictBlock T x) then (Q x).toReal else 0)
      = ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
          ∑ u : Fin n → (∀ j : T, 𝒳 j.1),
            if P u then (if u = (fun i ↦ π (x i)) then (Q x).toReal else 0) else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single (restrictBlock T x)]
        · have heq : restrictBlock T x = fun i ↦ π (x i) := rfl
          simp only [heq, ↓reduceIte]
        · intro u _ hu
          have hne : u ≠ (fun i ↦ π (x i)) := hu
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ u : Fin n → (∀ j : T, 𝒳 j.1),
          if P u then ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
            if u = (fun i ↦ π (x i)) then (Q x).toReal else 0 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hP : P u <;> simp [hP]
    _ = ∑ u : Fin n → (∀ j : T, 𝒳 j.1),
          if P u then (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) u).toReal else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← hsum u, hmap]

private lemma sum_pi_fiber_eq_restrict {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (n : ℕ) (S : Finset (Fin k))
    (yRest : Fin n → (∀ j : (Sᶜ : Finset (Fin k)), 𝒳 j.1)) :
    (∑ xS : Fin n → (∀ j : S, 𝒳 j.1),
      (PMF.pi (fun _ : Fin n ↦ p)
        (fun i ↦ (splitSubsetEquiv 𝒳 S).symm (xS i, yRest i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ marginalSubset p Sᶜ) yRest).toReal := by
  classical
  let e : (Fin n → ∀ j : Fin k, 𝒳 j) ≃
      (Fin n → (∀ j : S, 𝒳 j.1)) × (Fin n → (∀ j : (Sᶜ : Finset (Fin k)), 𝒳 j.1)) :=
    (Equiv.piCongrRight fun _ : Fin n ↦ splitSubsetEquiv 𝒳 S).trans
      ⟨fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2), fun p i ↦ (p.1 i, p.2 i),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum := sum_pi_toReal_restrictBlock p n Sᶜ (fun w ↦ w = yRest)
  rw [Finset.sum_eq_single yRest (fun u _ hu ↦ by simp [hu]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    at hsum
  simp only [↓reduceIte] at hsum
  rw [← hsum, ← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single yRest]
  · refine Finset.sum_congr rfl fun xS _ ↦ ?_
    have hrest : restrictBlock Sᶜ (e.symm (xS, yRest)) = yRest := by
      ext i ⟨j, hj⟩
      dsimp [e, restrictBlock]
      simp [Finset.mem_compl.mp hj]
    rw [hrest]
    simp only [↓reduceIte]
    rfl
  · intro u _ hu
    refine Finset.sum_eq_zero fun xS _ ↦ ?_
    have hrest : restrictBlock Sᶜ (e.symm (xS, u)) = u := by
      ext i ⟨j, hj⟩
      dsimp [e, restrictBlock]
      simp [Finset.mem_compl.mp hj]
    simp [hrest, hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Jointly typical set $T_n(\delta)$ across all nonempty source subsets for multi-source
Slepian–Wolf random binning (Section VI). -/
def multiJointTypicalSet {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (n : ℕ) (δ : ℝ) : Finset (Fin n → ∀ j : Fin k, 𝒳 j) := by
  classical
  exact Finset.univ.filter fun x : Fin n → ∀ j : Fin k, 𝒳 j ↦
    (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Finset.univ + δ)) ≤
      (PMF.pi (fun _ : Fin n ↦ p) x).toReal ∧
    ∀ T : Finset (Fin k),
      (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) (restrictBlock T x)).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ))

private lemma card_multiJointTypicalSet_fiber_le {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] [∀ j, DecidableEq (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (n : ℕ) (δ : ℝ) (S : Finset (Fin k))
    (x₀ : Fin n → ∀ j : Fin k, 𝒳 j) :
    ((Finset.univ.filter (fun z : Fin n → ∀ j : Fin k, 𝒳 j ↦
      z ∈ multiJointTypicalSet p n δ ∧ ∀ j : Fin k, j ∉ S →
        (fun i ↦ z i j) = (fun i ↦ x₀ i j))).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * ((subsetEntropy p Finset.univ - subsetEntropy p Sᶜ) + 2 * δ)) := by
  classical
  let F := Finset.univ.filter fun z : Fin n → ∀ j : Fin k, 𝒳 j ↦
    z ∈ multiJointTypicalSet p n δ ∧
      ∀ j : Fin k, j ∉ S → (fun i ↦ z i j) = (fun i ↦ x₀ i j)
  change (F.card : ℝ) ≤
    (2 : ℝ) ^ ((n : ℝ) * ((subsetEntropy p Finset.univ - subsetEntropy p Sᶜ) + 2 * δ))
  rcases F.eq_empty_or_nonempty with hF0 | ⟨z₀, hz₀⟩
  · rw [hF0, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (by norm_num) _
  · have hz₀_spec := (Finset.mem_filter.mp hz₀).2
    have hrest_z₀ : restrictBlock Sᶜ z₀ = restrictBlock Sᶜ x₀ := by
      ext i ⟨j, hj⟩
      exact congrFun (hz₀_spec.2 j (Finset.mem_compl.mp hj)) i
    have hSc_le : (PMF.pi (fun _ : Fin n ↦ marginalSubset p Sᶜ)
        (restrictBlock Sᶜ x₀)).toReal ≤ (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Sᶜ - δ)) := by
      have hz₀_typ := hz₀_spec.1
      unfold multiJointTypicalSet at hz₀_typ
      rw [← hrest_z₀]
      exact (Finset.mem_filter.mp hz₀_typ).2.2 Sᶜ
    let F_S : Finset (Fin n → (∀ j : S, 𝒳 j.1)) := F.image (restrictBlock S)
    let fS : (Fin n → (∀ j : S, 𝒳 j.1)) → ℝ := fun xS ↦
      (PMF.pi (fun _ : Fin n ↦ p)
        (fun i ↦ (splitSubsetEquiv 𝒳 S).symm (xS i, restrictBlock Sᶜ x₀ i))).toReal
    have hinj : Set.InjOn (restrictBlock S) (F : Set (Fin n → ∀ j : Fin k, 𝒳 j)) :=
      fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      ext i j
      by_cases hj : j ∈ S
      · exact congrFun (congrFun hEq i) ⟨j, hj⟩
      · exact (congrFun ((Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2.2 j hj) i).trans
          (congrFun ((Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2.2 j hj) i).symm
    have hsub1 : ∀ z ∈ F, (PMF.pi (fun _ : Fin n ↦ p) z).toReal = fS (restrictBlock S z) :=
      fun z hz ↦ by
        have heq_z : (fun i ↦ (splitSubsetEquiv 𝒳 S).symm
            (restrictBlock S z i, restrictBlock Sᶜ x₀ i)) = z := by
          ext i j
          dsimp [restrictBlock]
          by_cases hj : j ∈ S
          · simp [hj]
          · rw [ite_eq_right]
            · exact (congrFun ((Finset.mem_filter.mp hz).2.2 j hj) i).symm
            · exact hj
        exact congrArg (fun u ↦ (PMF.pi (fun _ : Fin n ↦ p) u).toReal) heq_z.symm
    have hsum_F_eq : ∑ z ∈ F, (PMF.pi (fun _ : Fin n ↦ p) z).toReal = ∑ xS ∈ F_S, fS xS := by
      rw [Finset.sum_congr rfl hsub1]
      exact (Finset.sum_image (f := fS) hinj).symm
    have hsum_le : ∑ z ∈ F, (PMF.pi (fun _ : Fin n ↦ p) z).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Sᶜ - δ)) := by
      rw [hsum_F_eq]
      calc
        ∑ xS ∈ F_S, fS xS
          ≤ ∑ xS : Fin n → (∀ j : S, 𝒳 j.1), fS xS :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
        _ = (PMF.pi (fun _ : Fin n ↦ marginalSubset p Sᶜ) (restrictBlock Sᶜ x₀)).toReal :=
            sum_pi_fiber_eq_restrict p n S (restrictBlock Sᶜ x₀)
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Sᶜ - δ)) := hSc_le
    let thresh : ℝ := (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Finset.univ + δ))
    have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by norm_num) _
    have hcard_mul : (F.card : ℝ) * thresh ≤ (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Sᶜ - δ)) :=
      (by simp [nsmul_eq_mul] : (F.card : ℝ) * thresh = ∑ _z ∈ F, thresh).trans_le
        ((Finset.sum_le_sum fun z hz ↦ by
          have hz_typ := (Finset.mem_filter.mp hz).2.1
          unfold multiJointTypicalSet at hz_typ
          exact (Finset.mem_filter.mp hz_typ).2.1).trans hsum_le)
    have hinv : thresh⁻¹ = (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ + δ)) := by
      dsimp only [thresh]; rw [← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
    calc
      (F.card : ℝ) = ((F.card : ℝ) * thresh) * thresh⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hthresh_pos.ne', mul_one]
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Sᶜ - δ)) * thresh⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_mul (inv_nonneg.mpr hthresh_pos.le)
      _ = (2 : ℝ) ^ ((n : ℝ) * ((subsetEntropy p Finset.univ - subsetEntropy p Sᶜ) + 2 * δ)) := by
          rw [hinv, ← Real.rpow_add (by norm_num)]; congr 1; ring

private lemma exists_multiJointTypicalSet_compl_error_exponent {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] [∀ j, DecidableEq (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ,
      (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
        if x ∉ multiJointTypicalSet p n δ then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal
        else 0) ≤ ((2 ^ k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-E * (n : ℝ)) := by
  classical
  have hUniv := exists_two_sided_typical_error_exponent p hδ
  obtain ⟨E₀, hE₀_pos, _, hE₀⟩ := hUniv
  have hex_T : ∀ T : Finset (Fin k), ∃ E_T : ℝ, 0 < E_T ∧ ∀ n : ℕ,
      (∑ u : Fin n → (∀ j : T, 𝒳 j.1),
        if (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
            (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) u).toReal then
          (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) u).toReal else 0) ≤
        (2 : ℝ) ^ (-E_T * (n : ℝ)) := fun T ↦ by
    obtain ⟨E_T, hE_T_pos, _, hE_T⟩ :=
      exists_two_sided_typical_error_exponent (marginalSubset p T) hδ
    exact ⟨E_T, hE_T_pos, fun n ↦ (hE_T n).2⟩
  choose E_T hE_T_pos hE_T using hex_T
  have hUniv_ne : (Finset.univ : Finset (Finset (Fin k))).Nonempty := ⟨∅, Finset.mem_univ _⟩
  let E : ℝ := min E₀ (Finset.univ.inf' hUniv_ne E_T)
  have hE_pos : 0 < E := by
    refine lt_min hE₀_pos ?_
    rw [Finset.lt_inf'_iff]
    exact fun T _ ↦ hE_T_pos T
  have hE_le_E₀ : E ≤ E₀ := min_le_left _ _
  have hE_le_T : ∀ T : Finset (Fin k), E ≤ E_T T := fun T ↦
    (min_le_right _ _).trans (Finset.inf'_le E_T (Finset.mem_univ T))
  refine ⟨E, hE_pos, fun n ↦ ?_⟩
  have hpt : ∀ x : Fin n → ∀ j : Fin k, 𝒳 j,
      (if x ∉ multiJointTypicalSet p n δ then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤
      (if (PMF.pi (fun _ : Fin n ↦ p) x).toReal <
          (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Finset.univ + δ)) then
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) +
      ∑ T : Finset (Fin k),
        if (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
            (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) (restrictBlock T x)).toReal then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 := fun x ↦ by
    have hnn0 : 0 ≤ if (PMF.pi (fun _ : Fin n ↦ p) x).toReal <
        (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Finset.univ + δ)) then
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 := by split_ifs <;> positivity
    have hnnS : ∀ T : Finset (Fin k), 0 ≤
        if (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
            (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) (restrictBlock T x)).toReal then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 := fun _ ↦ by split_ifs <;> positivity
    by_cases hmem : x ∈ multiJointTypicalSet p n δ
    · simp only [hmem, not_true_eq_false, ↓reduceIte]
      exact add_nonneg hnn0 (Finset.sum_nonneg fun T _ ↦ hnnS T)
    · simp only [hmem, not_false_eq_true, ↓reduceIte]
      by_cases h0 : (PMF.pi (fun _ : Fin n ↦ p) x).toReal <
          (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Finset.univ + δ))
      · have hsum_nn : 0 ≤ ∑ T : Finset (Fin k),
            if (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
                (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) (restrictBlock T x)).toReal then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 :=
          Finset.sum_nonneg fun T _ ↦ hnnS T
        simp only [h0, ↓reduceIte]; linarith
      · have hex : ∃ T : Finset (Fin k),
            (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
              (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) (restrictBlock T x)).toReal := by
          by_contra hnone; push Not at hnone; apply hmem
          unfold multiJointTypicalSet
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_lt.mp h0, hnone⟩
        obtain ⟨T₀, hT₀⟩ := hex
        have hle_T₀ : (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
            ∑ T : Finset (Fin k),
              if (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
                  (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) (restrictBlock T x)).toReal then
                (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 := by
          have hsingle := Finset.single_le_sum (fun T _ ↦ hnnS T) (Finset.mem_univ T₀)
          simp only [hT₀, ↓reduceIte] at hsingle
          exact hsingle
        linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  have hterm0 :
      (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
        if (PMF.pi (fun _ : Fin n ↦ p) x).toReal <
            (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p Finset.univ + δ)) then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) := by
    have heq := (hE₀ n).1
    rw [← subsetEntropy_univ p] at heq
    exact heq.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (neg_le_neg hE_le_E₀) (Nat.cast_nonneg n)))
  have htermT : ∀ T : Finset (Fin k),
      (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
        if (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
            (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) (restrictBlock T x)).toReal then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) := fun T ↦ by
    rw [sum_pi_toReal_restrictBlock p n T (fun u ↦
      (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
        (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) u).toReal)]
    exact (hE_T T n).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (neg_le_neg (hE_le_T T)) (Nat.cast_nonneg n)))
  have hsumT :
      (∑ T : Finset (Fin k),
        ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
          if (2 : ℝ) ^ (-(n : ℝ) * (subsetEntropy p T - δ)) <
              (PMF.pi (fun _ : Fin n ↦ marginalSubset p T) (restrictBlock T x)).toReal then
            (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤
        ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-E * (n : ℝ)) := by
    refine (Finset.sum_le_sum fun T _ ↦ htermT T).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
  calc
    (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
        if x ∉ multiJointTypicalSet p n δ then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal
        else 0)
      ≤ (2 : ℝ) ^ (-E * (n : ℝ)) + ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-E * (n : ℝ)) := by linarith
    _ = ((2 ^ k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-E * (n : ℝ)) := by push_cast; ring

private lemma exists_multiSourceBlockCode_typical_bound {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] [∀ j, DecidableEq (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (n : ℕ) (kBits : Fin k → ℕ) (δ : ℝ) :
    ∃ C : MultiSourceBlockCode 𝒳 n kBits,
      C.blockErrorProb p ≤
        (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
          if x ∉ multiJointTypicalSet p n δ then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) +
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty,
          (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
            ∑ j ∈ S, (kBits j : ℝ)) := by
  classical
  obtain ⟨x₀, _⟩ := p.support_nonempty
  let block₀ : Fin n → ∀ j : Fin k, 𝒳 j := fun _ ↦ x₀
  let T := multiJointTypicalSet p n δ
  let E := ∀ j : Fin k, (Fin n → 𝒳 j) → (Fin (kBits j) → Bool)
  let CandOf (enc : E) (u : ∀ j : Fin k, Fin (kBits j) → Bool) :
      Finset (Fin n → ∀ j : Fin k, 𝒳 j) :=
    T.filter fun z ↦ ∀ j : Fin k, enc j (fun i ↦ z i j) = u j
  let decOf (enc : E) (u : ∀ j : Fin k, Fin (kBits j) → Bool) :
      Fin n → ∀ j : Fin k, 𝒳 j :=
    if h : (CandOf enc u).Nonempty then h.choose else block₀
  let mkCode (enc : E) : MultiSourceBlockCode 𝒳 n kBits :=
    { enc := enc, dec := decOf enc }
  let N : ℝ := Fintype.card E
  let NonemptySubsets := (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty
  let DiffSet (x z : Fin n → ∀ j : Fin k, 𝒳 j) : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k ↦ (fun i ↦ z i j) ≠ (fun i ↦ x i j)
  let CollSet (x : Fin n → ∀ j : Fin k, 𝒳 j) (S : Finset (Fin k)) :
      Finset (Fin n → ∀ j : Fin k, 𝒳 j) :=
    T.filter fun z ↦ DiffSet x z = S
  have hpt : ∀ (enc : E) (x : Fin n → ∀ j : Fin k, 𝒳 j),
      (if (mkCode enc).dec (fun j ↦ enc j (fun i ↦ x i j)) ≠ x then (1 : ℝ) else 0) ≤
      (if x ∉ T then (1 : ℝ) else 0) +
      ∑ S ∈ NonemptySubsets, ∑ z ∈ CollSet x S,
        ∏ j ∈ S, if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0 := by
    intro enc x
    have hnn0 : 0 ≤ (if x ∉ T then (1 : ℝ) else 0) := by split_ifs <;> positivity
    have hnnS : ∀ (S : Finset (Fin k)) (z : Fin n → ∀ j : Fin k, 𝒳 j), 0 ≤ ∏ j ∈ S,
        if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0 := fun _ _ ↦
      Finset.prod_nonneg fun j _ ↦ by split_ifs <;> positivity
    have hsum_nn : 0 ≤ ∑ S ∈ NonemptySubsets, ∑ z ∈ CollSet x S,
        ∏ j ∈ S, if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun z _ ↦ hnnS S z
    by_cases herr : (mkCode enc).dec (fun j ↦ enc j (fun i ↦ x i j)) = x
    · simp only [ne_eq, herr, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [ne_eq, herr, not_false_eq_true, ↓reduceIte]
      by_cases hmem : x ∈ T
      · let Cand := CandOf enc (fun j ↦ enc j (fun i ↦ x i j))
        have hCand_ne : Cand.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hmem, fun _ ↦ rfl⟩⟩
        have hdec_eq : (mkCode enc).dec (fun j ↦ enc j (fun i ↦ x i j)) = hCand_ne.choose := by
          change (if h : Cand.Nonempty then h.choose else block₀) = hCand_ne.choose
          simp only [hCand_ne, ↓reduceDIte]
        let z := hCand_ne.choose
        have hz_mem : z ∈ Cand := hCand_ne.choose_spec
        have hz_ne : z ≠ x := fun h ↦ herr (hdec_eq.trans h)
        obtain ⟨hzT, henc⟩ := Finset.mem_filter.mp hz_mem
        let S := DiffSet x z
        have hS_ne : S.Nonempty := by
          by_contra hS0; rw [Finset.not_nonempty_iff_eq_empty] at hS0
          apply hz_ne; ext i j
          have hj : j ∉ DiffSet x z := by
            change j ∉ S; rw [hS0]; exact Finset.notMem_empty j
          simp only [DiffSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          exact congrFun hj i
        have hS_mem : S ∈ NonemptySubsets := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_ne⟩
        have hz_coll : z ∈ CollSet x S := Finset.mem_filter.mpr ⟨hzT, rfl⟩
        have hprod_one : (∏ j ∈ S,
            if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by simp [henc j]
        have hle_z : (1 : ℝ) ≤ ∑ z' ∈ CollSet x S,
            ∏ j ∈ S, if enc j (fun i ↦ z' i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum (fun z' _ ↦ hnnS S z') hz_coll
          linarith
        have hle_S : (1 : ℝ) ≤ ∑ S' ∈ NonemptySubsets, ∑ z' ∈ CollSet x S',
            ∏ j ∈ S', if enc j (fun i ↦ z' i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0 :=
          hle_z.trans (Finset.single_le_sum
            (fun S' _ ↦ Finset.sum_nonneg fun z' _ ↦ hnnS S' z') hS_mem)
        linarith
      · have hite0 : (if x ∉ T then (1 : ℝ) else 0) = 1 := by simp [hmem]
        linarith
  let N_j (j : Fin k) : ℝ := Fintype.card ((Fin n → 𝒳 j) → (Fin (kBits j) → Bool))
  have hN_eq : N = ∏ j : Fin k, N_j j := by
    dsimp [N, E, N_j]; rw [Fintype.card_pi, Nat.cast_prod]
  have havg_coll : ∀ (x : Fin n → ∀ j : Fin k, 𝒳 j) (S : Finset (Fin k)),
      S ∈ NonemptySubsets → ∀ z ∈ CollSet x S,
      (∑ enc : E, ∏ j ∈ S,
        if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0) =
        N * (2 : ℝ) ^ (-∑ j ∈ S, (kBits j : ℝ)) := fun x S _ z hz ↦ by
    have hz_diff : DiffSet x z = S := (Finset.mem_filter.mp hz).2
    have hprod_sum := Fintype.prod_sum
      (fun (j : Fin k) (enc_j : (Fin n → 𝒳 j) → (Fin (kBits j) → Bool)) ↦
        if j ∈ S then
          (if enc_j (fun i ↦ z i j) = enc_j (fun i ↦ x i j) then (1 : ℝ) else 0)
        else 1)
    have hrewrite :
        (∑ enc : E, ∏ j ∈ S,
          if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0) =
        ∑ enc : E, ∏ j : Fin k,
          if j ∈ S then
            (if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0)
          else 1 := by
      refine Finset.sum_congr rfl fun enc _ ↦ ?_
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j ↦ j ∈ S)]
      have hinter : Finset.univ.filter (fun j : Fin k ↦ j ∈ S) = S := by ext j; simp
      have hnot : (Finset.univ.filter (fun j : Fin k ↦ j ∉ S)) = Sᶜ := by ext j; simp
      rw [hinter, hnot]
      have hp1 : (∏ j ∈ S,
          if j ∈ S then (if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0)
          else 1) =
          ∏ j ∈ S, if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0 :=
        Finset.prod_congr rfl fun j hj ↦ by simp [hj]
      have hp2 : (∏ j ∈ Sᶜ,
          if j ∈ S then (if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0)
          else 1) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by simp [Finset.mem_compl.mp hj]
      rw [hp1, hp2, mul_one]
    rw [hrewrite, ← hprod_sum]
    have hfactor : ∀ j : Fin k,
        (∑ enc_j : (Fin n → 𝒳 j) → (Fin (kBits j) → Bool),
          if j ∈ S then
            (if enc_j (fun i ↦ z i j) = enc_j (fun i ↦ x i j) then (1 : ℝ) else 0)
          else 1) =
        N_j j * (if j ∈ S then (2 : ℝ) ^ (-(kBits j : ℝ)) else 1) := fun j ↦ by
      by_cases hj : j ∈ S
      · have hmem : j ∈ DiffSet x z := hz_diff.symm ▸ hj
        have hne : (fun i ↦ z i j) ≠ (fun i ↦ x i j) := (Finset.mem_filter.mp hmem).2
        simp only [hj, ↓reduceIte, sum_enc_collision (kBits j) hne]; rfl
      · simp only [hj, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rfl
    rw [Finset.prod_congr rfl fun j _ ↦ hfactor j, Finset.prod_mul_distrib, ← hN_eq]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j ↦ j ∈ S)]
    have hinter : Finset.univ.filter (fun j : Fin k ↦ j ∈ S) = S := by ext j; simp
    have hnot : (Finset.univ.filter (fun j : Fin k ↦ j ∉ S)) = Sᶜ := by ext j; simp
    rw [hinter, hnot]
    have hp1 : (∏ j ∈ S, if j ∈ S then (2 : ℝ) ^ (-(kBits j : ℝ)) else 1) =
        ∏ j ∈ S, (2 : ℝ) ^ (-(kBits j : ℝ)) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [hj]
    have hp2 : (∏ j ∈ Sᶜ, if j ∈ S then (2 : ℝ) ^ (-(kBits j : ℝ)) else 1) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [Finset.mem_compl.mp hj]
    rw [hp1, hp2, mul_one]
    have hpow_prod : ∀ U : Finset (Fin k),
        (∏ j ∈ U, (2 : ℝ) ^ (-(kBits j : ℝ))) = (2 : ℝ) ^ (-∑ j ∈ U, (kBits j : ℝ)) := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
    exact hpow_prod S
  have hsum_enc_x : ∀ x : Fin n → ∀ j : Fin k, 𝒳 j,
      (∑ enc : E,
        if (mkCode enc).dec (fun j ↦ enc j (fun i ↦ x i j)) ≠ x then (1 : ℝ) else 0) ≤
      N * ((if x ∉ T then (1 : ℝ) else 0) +
        ∑ S ∈ NonemptySubsets,
          (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
            ∑ j ∈ S, (kBits j : ℝ))) := fun x ↦ by
    have hle := Finset.sum_le_sum fun enc (_ : enc ∈ Finset.univ) ↦ hpt enc x
    rw [Finset.sum_add_distrib] at hle
    have h0 : (∑ _enc : E, if x ∉ T then (1 : ℝ) else 0) = N * (if x ∉ T then (1 : ℝ) else 0) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (∑ enc : E, ∑ S ∈ NonemptySubsets, ∑ z ∈ CollSet x S,
        ∏ j ∈ S, if enc j (fun i ↦ z i j) = enc j (fun i ↦ x i j) then (1 : ℝ) else 0) ≤
        N * ∑ S ∈ NonemptySubsets,
          (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
            ∑ j ∈ S, (kBits j : ℝ)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      rw [Finset.sum_comm]
      have hterm := Finset.sum_congr rfl fun z hz ↦ havg_coll x S hS z hz
      rw [hterm, Finset.sum_const, nsmul_eq_mul]
      have hsub : CollSet x S ⊆ Finset.univ.filter (fun z : Fin n → ∀ j : Fin k, 𝒳 j ↦
          z ∈ T ∧ ∀ j : Fin k, j ∉ S → (fun i ↦ z i j) = (fun i ↦ x i j)) := by
        intro z hz
        obtain ⟨hzT, hdiff⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzT, fun j hj ↦ ?_⟩
        rw [← hdiff] at hj
        simpa [DiffSet] using hj
      have hcard : ((CollSet x S).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * ((subsetEntropy p Finset.univ - subsetEntropy p Sᶜ) + 2 * δ)) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (card_multiJointTypicalSet_fiber_le p n δ S x)
      calc
        ((CollSet x S).card : ℝ) * (N * (2 : ℝ) ^ (-∑ j ∈ S, (kBits j : ℝ)))
          ≤ (2 : ℝ) ^ ((n : ℝ) * ((subsetEntropy p Finset.univ - subsetEntropy p Sᶜ) + 2 * δ)) *
              (N * (2 : ℝ) ^ (-∑ j ∈ S, (kBits j : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = N * ((2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ)) *
              (2 : ℝ) ^ (-∑ j ∈ S, (kBits j : ℝ))) := by ring
        _ = N * (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
              ∑ j ∈ S, (kBits j : ℝ)) := by
            congr 1; rw [← Real.rpow_add (by norm_num), ← sub_eq_add_neg]
    linarith
  let Q := PMF.pi (fun _ : Fin n ↦ p)
  let B : ℝ := (∑ x : Fin n → ∀ j : Fin k, 𝒳 j, if x ∉ T then (Q x).toReal else 0) +
    ∑ S ∈ NonemptySubsets,
      (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
        ∑ j ∈ S, (kBits j : ℝ))
  have havg : ∑ enc : E, (mkCode enc).blockErrorProb p ≤ ∑ _enc : E, B := by
    have h1 : ∑ enc : E, (mkCode enc).blockErrorProb p =
        ∑ x : Fin n → ∀ j : Fin k, 𝒳 j, (Q x).toReal *
          ∑ enc : E,
            if (mkCode enc).dec (fun j ↦ enc j (fun i ↦ x i j)) ≠ x then (1 : ℝ) else 0 := by
      simp_rw [MultiSourceBlockCode.blockErrorProb_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun enc _ ↦ ?_
      split_ifs <;> ring
    rw [h1]
    have h2 : ∑ x : Fin n → ∀ j : Fin k, 𝒳 j, (Q x).toReal *
        (N * ((if x ∉ T then (1 : ℝ) else 0) +
          ∑ S ∈ NonemptySubsets,
            (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
              ∑ j ∈ S, (kBits j : ℝ)))) =
        ∑ _enc : E, B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ = N * B
      have hterm : ∀ x : Fin n → ∀ j : Fin k, 𝒳 j,
          (Q x).toReal * (N * ((if x ∉ T then (1 : ℝ) else 0) +
            ∑ S ∈ NonemptySubsets,
              (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
                ∑ j ∈ S, (kBits j : ℝ)))) =
          N * ((if x ∉ T then (Q x).toReal else 0) +
            (Q x).toReal * ∑ S ∈ NonemptySubsets,
              (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
                ∑ j ∈ S, (kBits j : ℝ))) :=
        fun x ↦ by split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
        Q.sum_toReal_eq_one, one_mul]
      rfl
    exact (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hsum_enc_x x) ENNReal.toReal_nonneg).trans_eq h2
  have hne : (Finset.univ : Finset E).Nonempty := ⟨fun _ _ _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨enc, _, henc⟩ := Finset.exists_le_of_sum_le hne havg
  exact ⟨mkCode enc, henc⟩

/-- **Master exponential-error multi-source Slepian–Wolf block coding theorem**:
for any rate tuple `R : Fin k → ℝ` in `InMultiSlepianWolfInterior p R`, there exists an error
exponent `E > 0` such that for all `n ≥ 1` and all bit-length vectors `kBits j ≥ n * R j`, there
exists a multi-source block code `C : MultiSourceBlockCode 𝒳 n kBits` with
`C.blockErrorProb p ≤ 2 ^ (-E * n)`. -/
theorem exists_multi_slepian_wolf_block_code_of_ge {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) {R : Fin k → ℝ}
    (hR : InMultiSlepianWolfInterior p R) :
    ∃ E : ℝ, 0 < E ∧ ∀ (n : ℕ) (kBits : Fin k → ℕ), 1 ≤ n →
      (∀ j : Fin k, (n : ℝ) * R j ≤ (kBits j : ℝ)) →
      ∃ C : MultiSourceBlockCode 𝒳 n kBits,
        C.blockErrorProb p ≤ (2 : ℝ) ^ (-E * (n : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, zero_lt_one, fun n kBits _ _ ↦ ?_⟩
    obtain ⟨x₀, _⟩ := p.support_nonempty
    refine ⟨⟨fun j ↦ Fin.elim0 j, fun _ _ j ↦ Fin.elim0 j⟩, ?_⟩
    rw [MultiSourceBlockCode.blockErrorProb_def, Finset.sum_eq_zero]
    · exact Real.rpow_nonneg (by norm_num) _
    · intro x _
      have huniq : (fun _ j ↦ Fin.elim0 j) = x := by ext i j; exact Fin.elim0 j
      simp [huniq]
  · let NonemptySubsets := (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty
    have hNonempty_ne : NonemptySubsets.Nonempty := by
      let j₀ : Fin k := ⟨0, hk_pos⟩
      exact ⟨{j₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty j₀⟩⟩
    let margin : Finset (Fin k) → ℝ := fun S ↦
      ∑ j ∈ S, R j - (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ)
    let minMargin : ℝ := NonemptySubsets.inf' hNonempty_ne margin
    have hminMargin_pos : 0 < minMargin := by
      rw [Finset.lt_inf'_iff]
      intro S hS
      exact sub_pos.mpr (hR S (Finset.mem_filter.mp hS).2)
    let δ : ℝ := minMargin / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_bound : ∀ S ∈ NonemptySubsets,
        4 * δ ≤ ∑ j ∈ S, R j - (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ) := fun S hS ↦ by
      have h1 : minMargin ≤ margin S := Finset.inf'_le margin hS
      dsimp [δ, margin] at h1 ⊢; linarith
    obtain ⟨E_typ, hE_typ_pos, hE_typ⟩ :=
      exists_multiJointTypicalSet_compl_error_exponent p hδ_pos
    let E₁ : ℝ := min δ E_typ
    have hE₁_pos : 0 < E₁ := lt_min hδ_pos hE_typ_pos
    let C_const : ℕ := 2 ^ k + 1 + 2 ^ k
    let N₀ : ℕ := ⌈2 * (C_const : ℝ) / E₁⌉₊ + 1
    have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (by omega)
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    have hp₀_pos : 0 < (p x₀).toReal :=
      ENNReal.toReal_pos ((p.mem_support_iff x₀).mp hx₀) (p.apply_ne_top x₀)
    have hp₀_le1 : (p x₀).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x₀)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let E_small : ℝ :=
      if (p x₀).toReal = 1 then 1
      else -Real.log (1 - (p x₀).toReal ^ N₀) / (Real.log 2 * (N₀ : ℝ))
    have hE_small_pos : 0 < E_small := by
      dsimp [E_small]
      split_ifs with hp1
      · exact zero_lt_one
      · have hp_lt1 : (p x₀).toReal < 1 := lt_of_le_of_ne hp₀_le1 hp1
        have hpow_pos : 0 < (p x₀).toReal ^ N₀ := pow_pos hp₀_pos N₀
        have hpow_lt1 : (p x₀).toReal ^ N₀ < 1 := pow_lt_one₀ hp₀_pos.le hp_lt1 (by omega)
        have hlog_neg : Real.log (1 - (p x₀).toReal ^ N₀) < 0 :=
          Real.log_neg (by linarith) (by linarith)
        exact div_pos (neg_pos.mpr hlog_neg) (mul_pos hlog2_pos hN₀_pos)
    let E : ℝ := min (E₁ / 2) E_small
    have hE_pos : 0 < E := lt_min (by positivity) hE_small_pos
    refine ⟨E, hE_pos, fun n kBits hn hkBits ↦ ?_⟩
    by_cases hnN : N₀ ≤ n
    · obtain ⟨C, hC⟩ := exists_multiSourceBlockCode_typical_bound p n kBits δ
      refine ⟨C, ?_⟩
      have hE₁_le_δ : E₁ ≤ δ := min_le_left _ _
      have hE₁_le_typ : E₁ ≤ E_typ := min_le_right _ _
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hb0 : (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
          if x ∉ multiJointTypicalSet p n δ then
            (PMF.pi (fun _ : Fin n ↦ p) x).toReal
          else 0) ≤ ((2 ^ k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-E₁ * (n : ℝ)) := by
        refine (hE_typ n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right (neg_le_neg hE₁_le_typ) hn_nn)
      have hbS : ∀ S ∈ NonemptySubsets,
          (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
            ∑ j ∈ S, (kBits j : ℝ)) ≤ (2 : ℝ) ^ (-E₁ * (n : ℝ)) := fun S hS ↦ by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hsum_k : (n : ℝ) * ∑ j ∈ S, R j ≤ ∑ j ∈ S, (kBits j : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hkBits j
        have hmarg := hδ_bound S hS
        nlinarith [mul_le_mul_of_nonneg_left hmarg hn_nn]
      have hsumS :
          (∑ S ∈ NonemptySubsets,
            (2 : ℝ) ^ ((n : ℝ) * (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ + 2 * δ) -
              ∑ j ∈ S, (kBits j : ℝ))) ≤ ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-E₁ * (n : ℝ)) := by
        refine (Finset.sum_le_sum hbS).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq
          (by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin])
      have hC_const : (C_const : ℝ) ≤ (2 : ℝ) ^ ((E₁ / 2) * (n : ℝ)) := by
        have hN₀_le : 2 * (C_const : ℝ) / E₁ ≤ (n : ℝ) := by
          calc 2 * (C_const : ℝ) / E₁
              ≤ (⌈2 * (C_const : ℝ) / E₁⌉₊ : ℝ) := Nat.le_ceil _
            _ ≤ (N₀ : ℝ) := by dsimp [N₀]; exact_mod_cast Nat.le_succ _
            _ ≤ (n : ℝ) := by exact_mod_cast hnN
        have hhalf : (C_const : ℝ) ≤ (E₁ / 2) * (n : ℝ) := by
          have := (div_le_iff₀ hE₁_pos).mp hN₀_le; linarith
        have hC_two_pow : (C_const : ℝ) ≤ (2 : ℝ) ^ (C_const : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast Nat.lt_two_pow_self.le
        exact hC_two_pow.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hhalf)
      have hC_sum : C.blockErrorProb p ≤ (C_const : ℝ) * (2 : ℝ) ^ (-E₁ * (n : ℝ)) := by
        have hadd := hC.trans (add_le_add hb0 hsumS)
        have hconst_eq : ((2 ^ k + 1 : ℕ) : ℝ) + ((2 ^ k : ℕ) : ℝ) = (C_const : ℝ) := by
          dsimp [C_const]; push_cast; ring
        have hadd' : C.blockErrorProb p ≤
            (((2 ^ k + 1 : ℕ) : ℝ) + ((2 ^ k : ℕ) : ℝ)) * (2 : ℝ) ^ (-E₁ * (n : ℝ)) := by
          linarith
        rwa [hconst_eq] at hadd'
      calc
        C.blockErrorProb p ≤ (C_const : ℝ) * (2 : ℝ) ^ (-E₁ * (n : ℝ)) := hC_sum
        _ ≤ (2 : ℝ) ^ ((E₁ / 2) * (n : ℝ)) * (2 : ℝ) ^ (-E₁ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hC_const (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (-(E₁ / 2) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-E * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hn_nn)
    · push Not at hnN
      let z₀ : Fin n → ∀ j : Fin k, 𝒳 j := fun _ ↦ x₀
      let C₀ : MultiSourceBlockCode 𝒳 n kBits :=
        { enc := fun _ _ _ ↦ false
          dec := fun _ ↦ z₀ }
      refine ⟨C₀, ?_⟩
      let Q := PMF.pi (fun _ : Fin n ↦ p)
      have hQz₀ : (Q z₀).toReal = (p x₀).toReal ^ n := by
        dsimp [Q, z₀]
        rw [ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have herr_le : C₀.blockErrorProb p ≤ 1 - (p x₀).toReal ^ n := by
        have hsum1 : (Q z₀).toReal + C₀.blockErrorProb p = 1 := by
          rw [← Q.sum_toReal_eq_one, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
          congr 1
          rw [MultiSourceBlockCode.blockErrorProb_def,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
          have hz₀_zero : (if C₀.dec (fun j ↦ C₀.enc j (fun i ↦ z₀ i j)) ≠ z₀ then
              (Q z₀).toReal else 0) = 0 := by simp [C₀]
          rw [hz₀_zero, zero_add]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : z₀ ≠ x := (Finset.mem_erase.mp hx).1.symm
          change (if z₀ ≠ x then (Q x).toReal else 0) = (Q x).toReal
          simp [hne]
        linarith
      have hpow_ge : (p x₀).toReal ^ N₀ ≤ (p x₀).toReal ^ n :=
        pow_le_pow_of_le_one hp₀_pos.le hp₀_le1 hnN.le
      have h1 : 1 - (p x₀).toReal ^ N₀ ≤ (2 : ℝ) ^ (-E_small * (N₀ : ℝ)) := by
        dsimp [E_small]
        split_ifs with hp1
        · rw [hp1, one_pow, sub_self]; exact Real.rpow_nonneg (by norm_num) _
        · have hp_lt1 : (p x₀).toReal < 1 := lt_of_le_of_ne hp₀_le1 hp1
          have hpow_pos : 0 < (p x₀).toReal ^ N₀ := pow_pos hp₀_pos N₀
          have h1mp_pos : 0 < 1 - (p x₀).toReal ^ N₀ := by
            linarith [pow_lt_one₀ hp₀_pos.le hp_lt1 (by omega : N₀ ≠ 0)]
          rw [Real.rpow_def_of_pos (by norm_num)]
          have hexp_eq : Real.log 2 *
              (-(-Real.log (1 - (p x₀).toReal ^ N₀) / (Real.log 2 * (N₀ : ℝ))) * (N₀ : ℝ)) =
              Real.log (1 - (p x₀).toReal ^ N₀) := by
            field_simp [hlog2_pos.ne', hN₀_pos.ne']
          rw [hexp_eq, Real.exp_log h1mp_pos]
      have hn_le_N₀ : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hnN.le
      have hEn_le : E * (n : ℝ) ≤ E_small * (N₀ : ℝ) :=
        mul_le_mul (min_le_right _ _) hn_le_N₀ (Nat.cast_nonneg n) hE_small_pos.le
      have h2 : (2 : ℝ) ^ (-E_small * (N₀ : ℝ)) ≤ (2 : ℝ) ^ (-E * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      linarith

end MultiSourceBlockCoding

end Papers.arxiv_2204_07518

end
