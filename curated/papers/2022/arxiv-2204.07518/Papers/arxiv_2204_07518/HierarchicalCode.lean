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

public import Papers.arxiv_2204_07518.Achievability
public import Papers.arxiv_2204_07518.Concatenation

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Concrete Hierarchical `DistributedBlockCode` and `LocalDistributedCode` Construction (Section V)

Completes the constructive coding bridge for Section V of *Random Access in Distributed Source
Coding* (`arXiv:2204.07518v1`) by instantiating Lemma 5 (`lemma_ach_localdecodability`), Lemma 6
(`lemma_ach_pe`), and Theorem 4 (`thm_achievability`) on concrete `DistributedBlockCode` and
`LocalDistributedCode` objects:
- `refineBlockCode`: combines $b$ sub-block encodings of a level-$(\ell-1)$ `DistributedBlockCode`
  with level-$\ell$ deterministic hashes $(h_1, h_2)$ and the iterative refinement decoder
  `refineLevelDec`.
- `exists_refineBlockCode_le`: proves via random-hash averaging over events $\mathcal{E}_1$,
  $\mathcal{E}_2^A \cap \mathcal{E}_1^c$, and $\mathcal{E}_2^B \cap \mathcal{E}_1^c$ that there
  exist deterministic level-$\ell$ hashes $(h_1, h_2)$ satisfying the inductive error recurrence of
  Lemma 6.
- `exists_hierarchical_level_block_code`: constructs by induction across levels $\ell \ge 0$
  (starting at $\ell = 0$ from `exists_slepian_wolf_block_code_of_ge`) a concrete hierarchy of
  `DistributedBlockCode`s satisfying the bit-count bound of Lemma 5 and the double-exponential
  error bound $P_e^{(\ell)} \le 2^{-\beta (\varepsilon_0 b_0)^{\ell+1} 2^{\ell^2}}$ of Lemma 6.
- `thm_achievability_of_slack` & `thm_achievability`: instantiates Theorem 4
  (, Section III & Section V) on concrete `LocalDistributedCode`
  instances obtained by concatenating the level-$\ell_d$ hierarchical block code via
  `naiveConcatenationGeneralLocalCode`.
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

section HierarchicalBlockCode

variable {𝒳 𝒴 : Type*}

/-- Reshapes a flat block of length `b * n` into `b` sub-blocks of length `n`. -/
def subBlockEquiv (b n : ℕ) (α : Type*) : (Fin (b * n) → α) ≃ (Fin b → (Fin n → α)) :=
  (Equiv.piCongrLeft' (fun _ ↦ α) finProdFinEquiv).symm.trans (Equiv.curry (Fin b) (Fin n) α)

@[simp] theorem subBlockEquiv_apply (b n : ℕ) (α : Type*) (x : Fin (b * n) → α)
    (s : Fin b) (a : Fin n) :
    subBlockEquiv b n α x s a = x (finProdFinEquiv (s, a)) := by
  simp [subBlockEquiv]

@[simp] theorem subBlockEquiv_symm_apply (b n : ℕ) (α : Type*) (w : Fin b → (Fin n → α))
    (i : Fin (b * n)) :
    (subBlockEquiv b n α).symm w i = w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
  simp [subBlockEquiv, Equiv.piCongrLeft'_apply]

/-- Equivalence splitting a bit vector of length `b * k_prev + k_cur` into `b` sub-block codewords
of length `k_prev` and a level-$\ell$ hash of length `k_cur`. -/
def splitHashBitsEquiv (b k_prev k_cur : ℕ) :
    (Fin (b * k_prev + k_cur) → Bool) ≃ ((Fin b → (Fin k_prev → Bool)) × (Fin k_cur → Bool)) :=
  (Equiv.piCongrLeft' (fun _ ↦ Bool) finSumFinEquiv).symm.trans
    ((Equiv.sumArrowEquivProdArrow (Fin (b * k_prev)) (Fin k_cur) Bool).trans
      (Equiv.prodCongr (subBlockEquiv b k_prev Bool) (Equiv.refl _)))

/-- **Single-level hierarchical refinement block code** (Section V, lines 664–701):
given a level-$(\ell-1)$ block code `C_prev : DistributedBlockCode 𝒳 𝒴 n_prev k₁_prev k₂_prev`,
sub-block count `b`, sub-block mismatch radius `t`, and level-$\ell$ hash functions `h₁` and `h₂`,
constructs a level-$\ell$ block code on blocklength `b * n_prev` with bit lengths
`b * k₁_prev + k₁_cur` and `b * k₂_prev + k₂_cur` using `refineLevelDec`. -/
def refineBlockCode [Fintype 𝒳] [DecidableEq 𝒳] [Fintype 𝒴] [DecidableEq 𝒴]
    {b n_prev k₁_prev k₂_prev k₁_cur k₂_cur : ℕ}
    (C_prev : DistributedBlockCode 𝒳 𝒴 n_prev k₁_prev k₂_prev)
    (h₁ : (Fin b → (Fin n_prev → 𝒳)) → (Fin k₁_cur → Bool))
    (h₂ : (Fin b → (Fin n_prev → 𝒴)) → (Fin k₂_cur → Bool))
    (t : ℕ) (x₀ : 𝒳) (y₀ : 𝒴) :
    DistributedBlockCode 𝒳 𝒴 (b * n_prev) (b * k₁_prev + k₁_cur) (b * k₂_prev + k₂_cur) where
  enc₁ x :=
    let xSub := subBlockEquiv b n_prev 𝒳 x
    (splitHashBitsEquiv b k₁_prev k₁_cur).symm (fun j ↦ C_prev.enc₁ (xSub j), h₁ xSub)
  enc₂ y :=
    let ySub := subBlockEquiv b n_prev 𝒴 y
    (splitHashBitsEquiv b k₂_prev k₂_cur).symm (fun j ↦ C_prev.enc₂ (ySub j), h₂ ySub)
  dec u₁ u₂ :=
    let (u₁Sub, u₁Hash) := splitHashBitsEquiv b k₁_prev k₁_cur u₁
    let (u₂Sub, u₂Hash) := splitHashBitsEquiv b k₂_prev k₂_cur u₂
    let zHat : Fin b → (Fin n_prev → 𝒳 × 𝒴) := fun j ↦ C_prev.dec (u₁Sub j) (u₂Sub j)
    let xHat : Fin b → (Fin n_prev → 𝒳) := fun j u ↦ (zHat j u).1
    let yHat : Fin b → (Fin n_prev → 𝒴) := fun j u ↦ (zHat j u).2
    let (xDec, yDec) := refineLevelDec (fun _ _ ↦ x₀) (fun _ _ ↦ y₀) h₁ h₂ t xHat yHat u₁Hash u₂Hash
    (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm (fun j u ↦ (xDec j u, yDec j u))

private lemma subBlockEquiv_fst {b n_prev : ℕ}
    (xy : Fin (b * n_prev) → 𝒳 × 𝒴) :
    subBlockEquiv b n_prev 𝒳 (fun i ↦ (xy i).1) =
      fun j u ↦ (subBlockEquiv b n_prev (𝒳 × 𝒴) xy j u).1 := by
  ext j u; simp [subBlockEquiv]

private lemma subBlockEquiv_snd {b n_prev : ℕ}
    (xy : Fin (b * n_prev) → 𝒳 × 𝒴) :
    subBlockEquiv b n_prev 𝒴 (fun i ↦ (xy i).2) =
      fun j u ↦ (subBlockEquiv b n_prev (𝒳 × 𝒴) xy j u).2 := by
  ext j u; simp [subBlockEquiv]

private lemma pmf_pi_subBlockEquiv_symm (p : PMF (𝒳 × 𝒴))
    (b n_prev : ℕ) (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) :
    (PMF.pi (fun _ : Fin (b * n_prev) ↦ p) ((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w)).toReal =
      ∏ j : Fin b, (PMF.pi (fun _ : Fin n_prev ↦ p) (w j)).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  dsimp [subBlockEquiv]
  simp [Equiv.piCongrLeft'_apply]

/-- Extension of a partial assignment `f : S → A` on a subset `S ⊆ Fin b` by `xHat` outside `S`. -/
private def extendFromSubset {b : ℕ} {A : Type*}
    (S : Finset (Fin b)) (xHat : Fin b → A) (f : S → A) : Fin b → A :=
  fun j ↦ if hj : j ∈ S then f ⟨j, hj⟩ else xHat j

private lemma card_subBlockDist_ball_le {b t : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (ht : t ≤ b) (xHat : Fin b → A) :
    ((Finset.univ.filter (fun x' : Fin b → A ↦ subBlockDist x' xHat ≤ t)).card : ℝ) ≤
      (Nat.choose b t : ℝ) * (Fintype.card A : ℝ) ^ t := by
  have hsub : Finset.univ.filter (fun x' : Fin b → A ↦ subBlockDist x' xHat ≤ t) ⊆
      (Finset.powersetCard t (Finset.univ : Finset (Fin b))).biUnion
        (fun S ↦ Finset.univ.image (extendFromSubset S xHat)) := by
    intro x' hx'
    let D := Finset.univ.filter (fun j : Fin b ↦ x' j ≠ xHat j)
    have hdist : D.card ≤ t := (Finset.mem_filter.mp hx').2
    have hrem : t - D.card ≤ ((Finset.univ : Finset (Fin b)) \ D).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT_sub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let S := D ∪ T
    have hScard : S.card = t := by
      have hdisj : Disjoint D T :=
        Disjoint.mono_right hT_sub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    refine Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨fun j : S ↦ x' j.1, Finset.mem_univ _, ?_⟩
    ext j
    dsimp [extendFromSubset]
    split_ifs with hj
    · rfl
    · by_contra hne
      exact hj (Finset.subset_union_left (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩))
  have hcard_nat :
      (Finset.univ.filter (fun x' : Fin b → A ↦ subBlockDist x' xHat ≤ t)).card ≤
        Nat.choose b t * (Fintype.card A) ^ t := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have hterm : ∀ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin b)),
        (Finset.univ.image (extendFromSubset S xHat)).card ≤ (Fintype.card A) ^ t := by
      intro S hS
      have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hScard]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  exact_mod_cast hcard_nat

private lemma sum_enc_collision_local {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ)
    {a a' : A} (hne : a' ≠ a) :
    (∑ f : A → (Fin k → Bool), if f a' = f a then (1 : ℝ) else 0) =
      (Fintype.card (A → (Fin k → Bool)) : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
  let B := Fin k → Bool
  let eqv := Equiv.piSplitAt a' (fun _ : A ↦ B)
  rw [← eqv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ g : {z : A // z ≠ a'} → B,
      (∑ b : B, if (eqv.symm (b, g)) a' = (eqv.symm (b, g)) a then (1 : ℝ) else 0) = 1 :=
    fun g ↦ by
      have hcongr : ∀ b : B,
          (if (eqv.symm (b, g)) a' = (eqv.symm (b, g)) a then (1 : ℝ) else 0) =
            if b = g ⟨a, hne.symm⟩ then 1 else 0 := fun b ↦ by
        simp [eqv, hne.symm]
      simp_rw [hcongr]
      simp [Finset.sum_ite_eq']
  have hsum_eq :
      (∑ g : {z : A // z ≠ a'} → B,
        ∑ b : B, if (eqv.symm (b, g)) a' = (eqv.symm (b, g)) a then (1 : ℝ) else 0) =
      (Fintype.card ({z : A // z ≠ a'} → B) : ℝ) := by
    refine (Finset.sum_congr rfl fun g _ ↦ hinner g).trans ?_
    simp
  change (∑ g : {z : A // z ≠ a'} → B,
      ∑ b : B, if (eqv.symm (b, g)) a' = (eqv.symm (b, g)) a then (1 : ℝ) else 0) =
    (Fintype.card (A → B) : ℝ) * (2 : ℝ) ^ (-(k : ℝ))
  rw [hsum_eq]
  have hcard : Fintype.card (A → B) = 2 ^ k * Fintype.card ({z : A // z ≠ a'} → B) := by
    have hB : Fintype.card B = 2 ^ k := by simp [B]
    rw [← hB, ← Fintype.card_prod]; exact Fintype.card_congr eqv
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num),
    Real.rpow_natCast]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [h2k]

/-- Union bound over $t$-subsets for independent sub-block failures ($\mathcal{E}_1$ in Lemma 6,
lines 744–746): the probability that at least $t$ of the $b$ independent sub-blocks fail `C_prev`
is at most $\binom{b}{t} (C_{\mathrm{prev}}.\mathrm{blockErrorProb}(p))^t$. -/
private lemma subblock_failure_prob_le [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    {b n_prev k₁_prev k₂_prev t : ℕ}
    (C_prev : DistributedBlockCode 𝒳 𝒴 n_prev k₁_prev k₂_prev) (p : PMF (𝒳 × 𝒴)) :
    (∑ w : Fin b → (Fin n_prev → 𝒳 × 𝒴),
      if t ≤ (Finset.univ.filter (fun j : Fin b ↦
          C_prev.dec (C_prev.enc₁ (fun u ↦ (w j u).1))
            (C_prev.enc₂ (fun u ↦ (w j u).2)) ≠ w j)).card then
        ∏ j : Fin b, (PMF.pi (fun _ : Fin n_prev ↦ p) (w j)).toReal
      else 0) ≤
      (Nat.choose b t : ℝ) * (C_prev.blockErrorProb p) ^ t := by
  let Q := PMF.pi (fun _ : Fin n_prev ↦ p)
  let Bad : (Fin n_prev → 𝒳 × 𝒴) → Prop := fun z ↦
    C_prev.dec (C_prev.enc₁ (fun u ↦ (z u).1)) (C_prev.enc₂ (fun u ↦ (z u).2)) ≠ z
  have hpt : ∀ w : Fin b → (Fin n_prev → 𝒳 × 𝒴),
      (if t ≤ (Finset.univ.filter (fun j : Fin b ↦ Bad (w j))).card then
        ∏ j : Fin b, (Q (w j)).toReal
      else 0) ≤
      ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin b)),
        ∏ j : Fin b,
          (if j ∈ S then (if Bad (w j) then (Q (w j)).toReal else 0) else (Q (w j)).toReal) := by
    intro w
    have hterm_nn : ∀ S : Finset (Fin b),
        0 ≤ ∏ j : Fin b,
          (if j ∈ S then (if Bad (w j) then (Q (w j)).toReal else 0) else (Q (w j)).toReal) :=
      fun S ↦ Finset.prod_nonneg fun j _ ↦ by split_ifs <;> positivity
    by_cases hle : t ≤ (Finset.univ.filter (fun j : Fin b ↦ Bad (w j))).card
    · simp only [hle, ↓reduceIte]
      obtain ⟨S, hS_sub, hScard⟩ := Finset.exists_subset_card_eq hle
      have hS_mem : S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin b)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
      have hS_eq :
          (∏ j : Fin b,
            (if j ∈ S then (if Bad (w j) then (Q (w j)).toReal else 0)
            else (Q (w j)).toReal)) =
          ∏ j : Fin b, (Q (w j)).toReal := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ S
        · have hbad : Bad (w j) := (Finset.mem_filter.mp (hS_sub hj)).2
          simp only [hj, hbad, ↓reduceIte]
        · simp only [hj, ↓reduceIte]
      rw [← hS_eq]
      exact Finset.single_le_sum (fun S' _ ↦ hterm_nn S') hS_mem
    · simp only [hle, ↓reduceIte]
      exact Finset.sum_nonneg fun S _ ↦ hterm_nn S
  refine (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq ?_
  rw [Finset.sum_comm]
  have hS_sum : ∀ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin b)),
      (∑ w : Fin b → (Fin n_prev → 𝒳 × 𝒴),
        ∏ j : Fin b,
          (if j ∈ S then (if Bad (w j) then (Q (w j)).toReal else 0)
          else (Q (w j)).toReal)) =
        (C_prev.blockErrorProb p) ^ t := by
    intro S hS
    rw [← Fintype.prod_sum (fun (j : Fin b) (z : Fin n_prev → 𝒳 × 𝒴) ↦
      if j ∈ S then (if Bad z then (Q z).toReal else 0) else (Q z).toReal)]
    have hfactor : ∀ j : Fin b,
        (∑ z : Fin n_prev → 𝒳 × 𝒴,
          if j ∈ S then (if Bad z then (Q z).toReal else 0) else (Q z).toReal) =
        if j ∈ S then C_prev.blockErrorProb p else 1 := fun j ↦ by
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]; rw [DistributedBlockCode.blockErrorProb_def]
      · simp only [hj, ↓reduceIte]
        rw [← ENNReal.toReal_sum (fun z _ ↦ Q.apply_ne_top z)]
        have htsum := Q.tsum_coe
        rw [tsum_fintype] at htsum
        rw [htsum, ENNReal.toReal_one]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hS_sum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **Probabilistic existence of level-$\ell$ deterministic hashes** (Section V, lines 729–776):
for any level-$(\ell-1)$ block code `C_prev`, sub-block count `b`, mismatch radius `t ≤ b`, and
hash bit lengths `k₁_cur, k₂_cur`, there exist deterministic hash functions `h₁` and `h₂` such
that `refineBlockCode C_prev h₁ h₂ t x₀ y₀` satisfies the Lemma 6 recurrence bound. -/
theorem exists_refineBlockCode_le [Fintype 𝒳] [DecidableEq 𝒳] [Fintype 𝒴] [DecidableEq 𝒴]
    {b n_prev k₁_prev k₂_prev k₁_cur k₂_cur t : ℕ} (ht : t ≤ b)
    (C_prev : DistributedBlockCode 𝒳 𝒴 n_prev k₁_prev k₂_prev) (p : PMF (𝒳 × 𝒴)) :
    ∃ (h₁ : (Fin b → (Fin n_prev → 𝒳)) → (Fin k₁_cur → Bool))
      (h₂ : (Fin b → (Fin n_prev → 𝒴)) → (Fin k₂_cur → Bool)) (x₀ : 𝒳) (y₀ : 𝒴),
      (refineBlockCode C_prev h₁ h₂ t x₀ y₀).blockErrorProb p ≤
        (Nat.choose b t : ℝ) * (C_prev.blockErrorProb p) ^ t +
        (Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t *
          (2 : ℝ) ^ (-(k₁_cur : ℝ)) +
        (Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t *
          (2 : ℝ) ^ (-(k₂_cur : ℝ)) := by
  obtain ⟨⟨x₀, y₀⟩, _⟩ := p.support_nonempty
  let AX := Fin n_prev → 𝒳
  let AY := Fin n_prev → 𝒴
  let H₁ := (Fin b → AX) → (Fin k₁_cur → Bool)
  let H₂ := (Fin b → AY) → (Fin k₂_cur → Bool)
  let N₁ : ℝ := Fintype.card H₁
  let N₂ : ℝ := Fintype.card H₂
  let xOf (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) : Fin b → AX := fun j u ↦ (w j u).1
  let yOf (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) : Fin b → AY := fun j u ↦ (w j u).2
  let zHatOf (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) : Fin b → (Fin n_prev → 𝒳 × 𝒴) :=
    fun j ↦ C_prev.dec (C_prev.enc₁ (xOf w j)) (C_prev.enc₂ (yOf w j))
  let xHatOf (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) : Fin b → AX := fun j u ↦ (zHatOf w j u).1
  let yHatOf (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) : Fin b → AY := fun j u ↦ (zHatOf w j u).2
  let BadJ (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) (j : Fin b) : Prop := zHatOf w j ≠ w j
  let BallX (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) : Finset (Fin b → AX) :=
    Finset.univ.filter fun x' ↦ subBlockDist x' (xHatOf w) ≤ t ∧ x' ≠ xOf w
  let BallY (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)) : Finset (Fin b → AY) :=
    Finset.univ.filter fun y' ↦ subBlockDist y' (yHatOf w) ≤ t ∧ y' ≠ yOf w
  have hpt : ∀ (h : H₁ × H₂) (w : Fin b → (Fin n_prev → 𝒳 × 𝒴)),
      (if (refineBlockCode C_prev h.1 h.2 t x₀ y₀).dec
          ((refineBlockCode C_prev h.1 h.2 t x₀ y₀).enc₁
            (fun i ↦ (((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w) i).1))
          ((refineBlockCode C_prev h.1 h.2 t x₀ y₀).enc₂
            (fun i ↦ (((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w) i).2)) ≠
          (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w then (1 : ℝ) else 0) ≤
      (if t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card then (1 : ℝ) else 0) +
      (∑ x' ∈ BallX w, if h.1 x' = h.1 (xOf w) then (1 : ℝ) else 0) +
      (∑ y' ∈ BallY w, if h.2 y' = h.2 (yOf w) then (1 : ℝ) else 0) := by
    intro h w
    have hnn0 : 0 ≤ (if t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card then
        (1 : ℝ) else 0) := by split_ifs <;> positivity
    have hnn1 : 0 ≤ ∑ x' ∈ BallX w, if h.1 x' = h.1 (xOf w) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hnn2 : 0 ≤ ∑ y' ∈ BallY w, if h.2 y' = h.2 (yOf w) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    by_cases herr : (refineBlockCode C_prev h.1 h.2 t x₀ y₀).dec
        ((refineBlockCode C_prev h.1 h.2 t x₀ y₀).enc₁
          (fun i ↦ (((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w) i).1))
        ((refineBlockCode C_prev h.1 h.2 t x₀ y₀).enc₂
          (fun i ↦ (((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w) i).2)) =
        (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w
    · simp only [ne_eq, herr, not_true_eq_false, ↓reduceIte]; linarith
    · simp only [ne_eq, herr, not_false_eq_true, ↓reduceIte]
      have href_ne :
          refineLevelDec (fun _ _ ↦ x₀) (fun _ _ ↦ y₀) h.1 h.2 t (xHatOf w) (yHatOf w)
            (h.1 (xOf w)) (h.2 (yOf w)) ≠ (xOf w, yOf w) := by
        intro href_eq
        apply herr
        dsimp [refineBlockCode]
        rw [subBlockEquiv_fst, subBlockEquiv_snd, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        let pDec := refineLevelDec (fun _ _ ↦ x₀) (fun _ _ ↦ y₀) h.1 h.2 t
          (xHatOf w) (yHatOf w) (h.1 (xOf w)) (h.2 (yOf w))
        change (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm (fun j u ↦ (pDec.1 j u, pDec.2 j u)) =
          (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w
        have hpDec : pDec = (xOf w, yOf w) := href_eq
        rw [hpDec]
      rcases refineLevelDec_ne_imp_events (fun _ _ ↦ x₀) (fun _ _ ↦ y₀) h.1 h.2 t
        (xOf w) (xHatOf w) (yOf w) (yHatOf w) href_ne with hE1 | ⟨_, x', hx'ne, hx'd, hh1⟩ |
          ⟨_, y', hy'ne, hy'd, hh2⟩
      · have hcard_ge : t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card := by
          rcases hE1 with hX | hY
          · refine hX.le.trans (Finset.card_le_card fun j hj ↦ ?_)
            have hne := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              fun heq ↦ hne (by dsimp [xHatOf, xOf]; rw [heq])⟩
          · refine hY.le.trans (Finset.card_le_card fun j hj ↦ ?_)
            have hne := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              fun heq ↦ hne (by dsimp [yHatOf, yOf]; rw [heq])⟩
        simp only [hcard_ge, ↓reduceIte]; linarith
      · have hmemX : x' ∈ BallX w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x', hx'd, hx'ne⟩
        have hle1 : (1 : ℝ) ≤ ∑ x'' ∈ BallX w, if h.1 x'' = h.1 (xOf w) then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum
            (f := fun x'' ↦ if h.1 x'' = h.1 (xOf w) then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hmemX
          simpa [hh1] using this
        linarith
      · have hmemY : y' ∈ BallY w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y', hy'd, hy'ne⟩
        have hle2 : (1 : ℝ) ≤ ∑ y'' ∈ BallY w, if h.2 y'' = h.2 (yOf w) then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum
            (f := fun y'' ↦ if h.2 y'' = h.2 (yOf w) then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hmemY
          simpa [hh2] using this
        linarith
  have hsum_h : ∀ w : Fin b → (Fin n_prev → 𝒳 × 𝒴),
      (∑ h : H₁ × H₂,
        if (refineBlockCode C_prev h.1 h.2 t x₀ y₀).dec
            ((refineBlockCode C_prev h.1 h.2 t x₀ y₀).enc₁
              (fun i ↦ (((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w) i).1))
            ((refineBlockCode C_prev h.1 h.2 t x₀ y₀).enc₂
              (fun i ↦ (((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w) i).2)) ≠
            (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w then (1 : ℝ) else 0) ≤
      (N₁ * N₂) *
        ((if t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card then (1 : ℝ) else 0) +
          (Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t *
            (2 : ℝ) ^ (-(k₁_cur : ℝ)) +
          (Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t *
            (2 : ℝ) ^ (-(k₂_cur : ℝ))) := fun w ↦ by
    have hle := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hpt h w
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
    have h0 : (∑ _h : H₁ × H₂,
        if t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card then (1 : ℝ) else 0) =
        (N₁ * N₂) *
          (if t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card then (1 : ℝ) else 0) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    have h1 : (∑ h : H₁ × H₂, ∑ x' ∈ BallX w, if h.1 x' = h.1 (xOf w) then (1 : ℝ) else 0) ≤
        (N₁ * N₂) * ((Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t *
          (2 : ℝ) ^ (-(k₁_cur : ℝ))) := by
      rw [Finset.sum_comm]
      have hterm : ∀ x' ∈ BallX w,
          (∑ h : H₁ × H₂, if h.1 x' = h.1 (xOf w) then (1 : ℝ) else 0) =
            (N₁ * N₂) * (2 : ℝ) ^ (-(k₁_cur : ℝ)) := fun x' hx' ↦ by
        rw [Fintype.sum_prod_type]
        dsimp only [H₁, H₂]
        have hinner : ∀ h₁ : (Fin b → AX) → (Fin k₁_cur → Bool),
            (∑ _h₂ : (Fin b → AY) → (Fin k₂_cur → Bool),
              if h₁ x' = h₁ (xOf w) then (1 : ℝ) else 0) =
              N₂ * (if h₁ x' = h₁ (xOf w) then (1 : ℝ) else 0) := fun h₁ ↦ by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [hinner, ← Finset.mul_sum]
        rw [sum_enc_collision_local k₁_cur (Finset.mem_filter.mp hx').2.2]
        dsimp [N₁, N₂, H₁, H₂]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((BallX w).card : ℝ) ≤
          (Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t := by
        refine (Nat.cast_le.mpr (Finset.card_le_card fun x' hx' ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ x', (Finset.mem_filter.mp hx').2.1⟩)).trans ?_
        have hball := card_subBlockDist_ball_le ht (xHatOf w)
        have hcardAX : (Fintype.card AX : ℝ) = (Fintype.card 𝒳 : ℝ) ^ n_prev := by
          simp [AX]
        rwa [hcardAX] at hball
      calc
        ((BallX w).card : ℝ) * (N₁ * N₂ * (2 : ℝ) ^ (-(k₁_cur : ℝ)))
          ≤ ((Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t) *
              (N₁ * N₂ * (2 : ℝ) ^ (-(k₁_cur : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (N₁ * N₂) * ((Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t *
              (2 : ℝ) ^ (-(k₁_cur : ℝ))) := by ring
    have h2 : (∑ h : H₁ × H₂, ∑ y' ∈ BallY w, if h.2 y' = h.2 (yOf w) then (1 : ℝ) else 0) ≤
        (N₁ * N₂) * ((Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t *
          (2 : ℝ) ^ (-(k₂_cur : ℝ))) := by
      rw [Finset.sum_comm]
      have hterm : ∀ y' ∈ BallY w,
          (∑ h : H₁ × H₂, if h.2 y' = h.2 (yOf w) then (1 : ℝ) else 0) =
            (N₁ * N₂) * (2 : ℝ) ^ (-(k₂_cur : ℝ)) := fun y' hy' ↦ by
        rw [Fintype.sum_prod_type]
        dsimp only [H₁, H₂]
        simp_rw [sum_enc_collision_local k₂_cur (Finset.mem_filter.mp hy').2.2,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [N₁, N₂, H₁, H₂]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((BallY w).card : ℝ) ≤
          (Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t := by
        refine (Nat.cast_le.mpr (Finset.card_le_card fun y' hy' ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ y', (Finset.mem_filter.mp hy').2.1⟩)).trans ?_
        have hball := card_subBlockDist_ball_le ht (yHatOf w)
        have hcardAY : (Fintype.card AY : ℝ) = (Fintype.card 𝒴 : ℝ) ^ n_prev := by
          simp [AY]
        rwa [hcardAY] at hball
      calc
        ((BallY w).card : ℝ) * (N₁ * N₂ * (2 : ℝ) ^ (-(k₂_cur : ℝ)))
          ≤ ((Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t) *
              (N₁ * N₂ * (2 : ℝ) ^ (-(k₂_cur : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (N₁ * N₂) * ((Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t *
              (2 : ℝ) ^ (-(k₂_cur : ℝ))) := by ring
    linarith
  let B : ℝ :=
    (Nat.choose b t : ℝ) * (C_prev.blockErrorProb p) ^ t +
    (Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t * (2 : ℝ) ^ (-(k₁_cur : ℝ)) +
    (Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t * (2 : ℝ) ^ (-(k₂_cur : ℝ))
  have havg :
      ∑ h : H₁ × H₂, (refineBlockCode C_prev h.1 h.2 t x₀ y₀).blockErrorProb p ≤
        ∑ _h : H₁ × H₂, B := by
    let Q_prev := PMF.pi (fun _ : Fin n_prev ↦ p)
    have h1 : ∑ h : H₁ × H₂, (refineBlockCode C_prev h.1 h.2 t x₀ y₀).blockErrorProb p =
        ∑ w : Fin b → (Fin n_prev → 𝒳 × 𝒴), (∏ j : Fin b, (Q_prev (w j)).toReal) *
          ∑ h : H₁ × H₂,
            if (refineBlockCode C_prev h.1 h.2 t x₀ y₀).dec
                ((refineBlockCode C_prev h.1 h.2 t x₀ y₀).enc₁
                  (fun i ↦ (((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w) i).1))
                ((refineBlockCode C_prev h.1 h.2 t x₀ y₀).enc₂
                  (fun i ↦ (((subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w) i).2)) ≠
                (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm w then (1 : ℝ) else 0 := by
      simp_rw [DistributedBlockCode.blockErrorProb_def]
      rw [Finset.sum_comm, ← (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm.sum_comp]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [pmf_pi_subBlockEquiv_symm p b n_prev w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> ring
    rw [h1]
    have hsum_w_one :
        ∑ w : Fin b → (Fin n_prev → 𝒳 × 𝒴), ∏ j : Fin b, (Q_prev (w j)).toReal = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin b) (z : Fin n_prev → 𝒳 × 𝒴) ↦ (Q_prev z).toReal)]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [← ENNReal.toReal_sum (fun z _ ↦ Q_prev.apply_ne_top z)]
      have htsum := Q_prev.tsum_coe
      rw [tsum_fintype] at htsum
      rw [htsum, ENNReal.toReal_one]
    have h2 : ∑ w : Fin b → (Fin n_prev → 𝒳 × 𝒴), (∏ j : Fin b, (Q_prev (w j)).toReal) *
          ((N₁ * N₂) *
            ((if t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card then (1 : ℝ) else 0) +
              (Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(k₁_cur : ℝ)) +
              (Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(k₂_cur : ℝ)))) ≤
        ∑ _h : H₁ × H₂, B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
      change _ ≤ (N₁ * N₂) * B
      have hterm : ∀ w : Fin b → (Fin n_prev → 𝒳 × 𝒴),
          (∏ j : Fin b, (Q_prev (w j)).toReal) * ((N₁ * N₂) *
            ((if t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card then (1 : ℝ) else 0) +
              (Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(k₁_cur : ℝ)) +
              (Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(k₂_cur : ℝ)))) =
          (N₁ * N₂) * ((if t ≤ (Finset.univ.filter (fun j : Fin b ↦ BadJ w j)).card then
              ∏ j : Fin b, (Q_prev (w j)).toReal else 0) +
            (∏ j : Fin b, (Q_prev (w j)).toReal) *
              ((Nat.choose b t : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(k₁_cur : ℝ)) +
              (Nat.choose b t : ℝ) * ((Fintype.card 𝒴 : ℝ) ^ n_prev) ^ t *
                (2 : ℝ) ^ (-(k₂_cur : ℝ)))) :=
        fun w ↦ by split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_w_one,
        one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hfail := subblock_failure_prob_le (b := b) (t := t) C_prev p
      dsimp [B, BadJ, zHatOf, xOf, yOf]
      linarith
    exact (Finset.sum_le_sum fun w _ ↦
      mul_le_mul_of_nonneg_left (hsum_h w)
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans h2
  have hne : (Finset.univ : Finset (H₁ × H₂)).Nonempty :=
    ⟨(fun _ _ ↦ false, fun _ _ ↦ false), Finset.mem_univ _⟩
  obtain ⟨h, _, hh⟩ := Finset.exists_le_of_sum_le hne havg
  exact ⟨h.1, h.2, x₀, y₀, hh⟩

/-- Total compressed bit length of source $X$ up to level $\ell$ in the hierarchical scheme
(Section V, lines 664–675). -/
def hierarchicalBitsNat (R ε₀ β : ℝ) (cardA b₀ : ℕ) : ℕ → ℕ
  | 0 => kZero R ε₀ b₀
  | ℓ + 1 =>
    subBlocks b₀ (ℓ + 1) * hierarchicalBitsNat R ε₀ β cardA b₀ ℓ + kLevel ε₀ β cardA b₀ (ℓ + 1)

theorem hierarchicalBitsNat_zero (R ε₀ β : ℝ) (cardA b₀ : ℕ) :
    hierarchicalBitsNat R ε₀ β cardA b₀ 0 = kZero R ε₀ b₀ := rfl

theorem hierarchicalBitsNat_succ (R ε₀ β : ℝ) (cardA b₀ ℓ : ℕ) :
    hierarchicalBitsNat R ε₀ β cardA b₀ (ℓ + 1) =
      subBlocks b₀ (ℓ + 1) * hierarchicalBitsNat R ε₀ β cardA b₀ ℓ +
        kLevel ε₀ β cardA b₀ (ℓ + 1) := rfl

theorem hierarchicalBitsNat_add (R₁ R₂ ε₀ β : ℝ) (cardX cardY : ℕ) {b₀ : ℕ} (hb₀ : 1 ≤ b₀)
    (ℓ_d : ℕ) :
    hierarchicalBitsNat R₁ ε₀ β cardX b₀ ℓ_d + hierarchicalBitsNat R₂ ε₀ β cardY b₀ ℓ_d =
      probedBitsNat R₁ R₂ ε₀ β cardX cardY b₀ ℓ_d := by
  induction ℓ_d with
  | zero => rw [probedBitsNat_def]; simp [hierarchicalBitsNat, Nat.div_self hb₀]
  | succ ℓ ih =>
    have hrec : probedBitsNat R₁ R₂ ε₀ β cardX cardY b₀ (ℓ + 1) =
        subBlocks b₀ (ℓ + 1) * probedBitsNat R₁ R₂ ε₀ β cardX cardY b₀ ℓ +
          (kLevel ε₀ β cardX b₀ (ℓ + 1) + kLevel ε₀ β cardY b₀ (ℓ + 1)) := by
      rw [probedBitsNat_def, probedBitsNat_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 ℓ),
        Nat.div_self (blockLen_pos hb₀ (ℓ + 1)), one_mul]
      have h0 : blockLen b₀ (ℓ + 1) / b₀ = subBlocks b₀ (ℓ + 1) * (blockLen b₀ ℓ / b₀) := by
        rw [blockLen_succ, Nat.mul_div_assoc _ (b₀_dvd_blockLen b₀ ℓ)]
      have hsum : (∑ j ∈ Finset.Icc 1 ℓ,
          blockLen b₀ (ℓ + 1) / blockLen b₀ j *
            (kLevel ε₀ β cardX b₀ j + kLevel ε₀ β cardY b₀ j)) =
          subBlocks b₀ (ℓ + 1) * ∑ j ∈ Finset.Icc 1 ℓ,
            blockLen b₀ ℓ / blockLen b₀ j * (kLevel ε₀ β cardX b₀ j + kLevel ε₀ β cardY b₀ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [blockLen_succ,
          Nat.mul_div_assoc _ (blockLen_dvd_blockLen b₀ (Finset.mem_Icc.mp hj).2), mul_assoc]
      rw [h0, hsum]; ring
    rw [hrec, ← ih, hierarchicalBitsNat, hierarchicalBitsNat]; ring

theorem hierarchicalBitsNat_le_blockLen_mul {R ε₀ β : ℝ} (cardA : ℕ) {b₀ : ℕ}
    (hR : 0 ≤ R) (hε₀ : 0 < ε₀) (hβ : 0 ≤ β) (hb₀ : 1 ≤ b₀)
    (hεb : 1 ≤ ε₀ * (b₀ : ℝ)) (ℓ : ℕ) :
    (hierarchicalBitsNat R ε₀ β cardA b₀ ℓ : ℝ) ≤
      (blockLen b₀ ℓ : ℝ) * (R + achGamma1 β cardA 0 * ε₀) := by
  have hle_nat : hierarchicalBitsNat R ε₀ β cardA b₀ ℓ ≤
      probedBitsNat R 0 ε₀ β cardA 0 b₀ ℓ := by
    rw [← hierarchicalBitsNat_add R 0 ε₀ β cardA 0 hb₀ ℓ]
    exact Nat.le_add_right _ _
  have hle_real : (hierarchicalBitsNat R ε₀ β cardA b₀ ℓ : ℝ) ≤
      (probedBitsNat R 0 ε₀ β cardA 0 b₀ ℓ : ℝ) := by exact_mod_cast hle_nat
  have hprobe := probedBitsNat_le (cardX := cardA) (cardY := 0) hR le_rfl hε₀ hβ hb₀ hεb ℓ
  have hblk_cast :
      (b₀ : ℝ) ^ (ℓ + 1) * (4 : ℝ) ^ (ℓ * (ℓ + 1)) = (blockLen b₀ ℓ : ℝ) := by
    rw [blockLen_def]; push_cast; ring
  rw [hblk_cast, add_zero] at hprobe
  exact hle_real.trans hprobe

/-- Views a `DistributedBlockCode` as a `LocalDistributedCode` probing all `k₁ + k₂` bits. -/
def blockToLocalCode {n k₁ k₂ : ℕ} (C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂) :
    LocalDistributedCode 𝒳 𝒴 n k₁ k₂ where
  enc₁ := C.enc₁
  enc₂ := C.enc₂
  I₁ _ := Finset.univ
  I₂ _ := Finset.univ
  decLoc i u₁ u₂ :=
    C.dec (fun idx ↦ u₁ ⟨idx, Finset.mem_univ idx⟩) (fun idx ↦ u₂ ⟨idx, Finset.mem_univ idx⟩) i

lemma blockToLocalCode_wcLocality_eq {n k₁ k₂ : ℕ} (hn : 1 ≤ n)
    (C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂) :
    (blockToLocalCode C).wcLocality = k₁ + k₂ := by
  have hdeg : ∀ i : Fin n, (blockToLocalCode C).probeDegree i = k₁ + k₂ := fun i ↦ by
    simp [LocalDistributedCode.probeDegree_def, blockToLocalCode]
  refine le_antisymm (Finset.sup_le fun i _ ↦ (hdeg i).le) ?_
  let i₀ : Fin n := ⟨0, hn⟩
  exact (hdeg i₀).symm.le.trans ((blockToLocalCode C).probeDegree_le_wcLocality i₀)

lemma blockToLocalCode_locErrorProb_le [Fintype 𝒳] [Fintype 𝒴] {n k₁ k₂ : ℕ}
    (C : DistributedBlockCode 𝒳 𝒴 n k₁ k₂) (p : PMF (𝒳 × 𝒴)) :
    (blockToLocalCode C).locErrorProb p ≤ C.blockErrorProb p := by
  classical
  have hcoord : ∀ i : Fin n, (blockToLocalCode C).coordErrorProb p i ≤ C.blockErrorProb p := by
    intro i
    rw [LocalDistributedCode.coordErrorProb_def, DistributedBlockCode.blockErrorProb_def]
    refine Finset.sum_le_sum fun xy _ ↦ ?_
    by_cases herr : (blockToLocalCode C).estimate xy i = xy i
    · simp only [ne_eq, herr, not_true_eq_false, ↓reduceIte]
      split_ifs <;> positivity
    · have hblk : C.dec (C.enc₁ (fun u ↦ (xy u).1)) (C.enc₂ (fun u ↦ (xy u).2)) ≠ xy :=
        fun h ↦ herr (congrFun h i)
      simp only [ne_eq, herr, hblk, not_false_eq_true, ↓reduceIte, le_rfl]
  rw [LocalDistributedCode.locErrorProb_def]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ ↦ hcoord i
  · rw [DistributedBlockCode.blockErrorProb_def]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Embeds bit index `r` of sub-block `j` into the level-$\ell$ codeword of length
`b * k_prev + k_cur`. -/
def embedSubBit (b k_prev k_cur : ℕ) (j : Fin b) (r : Fin k_prev) :
    Fin (b * k_prev + k_cur) :=
  finSumFinEquiv (Sum.inl (finProdFinEquiv (j, r)))

theorem embedSubBit_injective (b k_prev k_cur : ℕ) (j : Fin b) :
    Function.Injective (embedSubBit b k_prev k_cur j) := fun _ _ h ↦
  (Prod.mk.inj (finProdFinEquiv.injective (Sum.inl.inj (finSumFinEquiv.injective h)))).2

theorem splitHashBitsEquiv_symm_embedSubBit (b k_prev k_cur : ℕ)
    (uSub : Fin b → (Fin k_prev → Bool)) (uHash : Fin k_cur → Bool)
    (j : Fin b) (r : Fin k_prev) :
    (splitHashBitsEquiv b k_prev k_cur).symm (uSub, uHash) (embedSubBit b k_prev k_cur j r) =
      uSub j r := by
  dsimp [splitHashBitsEquiv, subBlockEquiv, embedSubBit, Equiv.sumArrowEquivProdArrow,
    Equiv.prodCongr, Equiv.curry]
  simp [Equiv.piCongrLeft'_apply]

/-- Lifts a level-$(\ell-1)$ local distributed code `L_prev` through one step of `refineBlockCode`,
sharing the exact level-$\ell$ encoders `(refineBlockCode C_prev h₁ h₂ t x₀ y₀).enc₁` and `.enc₂`
while probing only the sub-block bits of `L_prev` corresponding to the sub-block containing `i`. -/
def liftRefineLocalCode {b n_prev k₁_prev k₂_prev k₁_cur k₂_cur : ℕ}
    (L_prev : LocalDistributedCode 𝒳 𝒴 n_prev k₁_prev k₂_prev)
    (h₁ : (Fin b → (Fin n_prev → 𝒳)) → (Fin k₁_cur → Bool))
    (h₂ : (Fin b → (Fin n_prev → 𝒴)) → (Fin k₂_cur → Bool)) :
    LocalDistributedCode 𝒳 𝒴 (b * n_prev) (b * k₁_prev + k₁_cur) (b * k₂_prev + k₂_cur) where
  enc₁ x :=
    let xSub := subBlockEquiv b n_prev 𝒳 x
    (splitHashBitsEquiv b k₁_prev k₁_cur).symm (fun j ↦ L_prev.enc₁ (xSub j), h₁ xSub)
  enc₂ y :=
    let ySub := subBlockEquiv b n_prev 𝒴 y
    (splitHashBitsEquiv b k₂_prev k₂_cur).symm (fun j ↦ L_prev.enc₂ (ySub j), h₂ ySub)
  I₁ i :=
    let ju := finProdFinEquiv.symm i
    (L_prev.I₁ ju.2).image (embedSubBit b k₁_prev k₁_cur ju.1)
  I₂ i :=
    let ju := finProdFinEquiv.symm i
    (L_prev.I₂ ju.2).image (embedSubBit b k₂_prev k₂_cur ju.1)
  decLoc i bits₁ bits₂ :=
    let ju := finProdFinEquiv.symm i
    L_prev.decLoc ju.2
      (fun r₁ : L_prev.I₁ ju.2 ↦
        bits₁ ⟨embedSubBit b k₁_prev k₁_cur ju.1 r₁.1, Finset.mem_image_of_mem _ r₁.2⟩)
      (fun r₂ : L_prev.I₂ ju.2 ↦
        bits₂ ⟨embedSubBit b k₂_prev k₂_cur ju.1 r₂.1, Finset.mem_image_of_mem _ r₂.2⟩)

private lemma liftRefineLocalCode_probeDegree {b n_prev k₁_prev k₂_prev k₁_cur k₂_cur : ℕ}
    (L_prev : LocalDistributedCode 𝒳 𝒴 n_prev k₁_prev k₂_prev)
    (h₁ : (Fin b → (Fin n_prev → 𝒳)) → (Fin k₁_cur → Bool))
    (h₂ : (Fin b → (Fin n_prev → 𝒴)) → (Fin k₂_cur → Bool))
    (i : Fin (b * n_prev)) :
    (liftRefineLocalCode L_prev h₁ h₂).probeDegree i =
      L_prev.probeDegree (finProdFinEquiv.symm i).2 := by
  rw [LocalDistributedCode.probeDegree_def, LocalDistributedCode.probeDegree_def]
  dsimp [liftRefineLocalCode]
  rw [Finset.card_image_of_injective _ (embedSubBit_injective _ _ _ _),
    Finset.card_image_of_injective _ (embedSubBit_injective _ _ _ _)]

private lemma liftRefineLocalCode_wcLocality_eq {b n_prev k₁_prev k₂_prev k₁_cur k₂_cur : ℕ}
    (hb : 1 ≤ b) (L_prev : LocalDistributedCode 𝒳 𝒴 n_prev k₁_prev k₂_prev)
    (h₁ : (Fin b → (Fin n_prev → 𝒳)) → (Fin k₁_cur → Bool))
    (h₂ : (Fin b → (Fin n_prev → 𝒴)) → (Fin k₂_cur → Bool)) :
    (liftRefineLocalCode L_prev h₁ h₂).wcLocality = L_prev.wcLocality := by
  refine le_antisymm
    (Finset.sup_le fun i _ ↦ (liftRefineLocalCode_probeDegree L_prev h₁ h₂ i).le.trans
      (L_prev.probeDegree_le_wcLocality _)) ?_
  refine Finset.sup_le fun u _ ↦ ?_
  let j₀ : Fin b := ⟨0, hb⟩
  let i := finProdFinEquiv (j₀, u)
  have hdeg := liftRefineLocalCode_probeDegree L_prev h₁ h₂ i
  simp only [i, Equiv.symm_apply_apply] at hdeg
  exact hdeg.symm.le.trans ((liftRefineLocalCode L_prev h₁ h₂).probeDegree_le_wcLocality i)

private lemma sum_subBlockEquiv_coord_indicator [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) {b n_prev : ℕ} (j₀ : Fin b)
    (P : (Fin n_prev → 𝒳 × 𝒴) → Prop) [DecidablePred P] :
    (∑ xy : Fin (b * n_prev) → 𝒳 × 𝒴,
      if P (subBlockEquiv b n_prev (𝒳 × 𝒴) xy j₀) then
        (PMF.pi (fun _ : Fin (b * n_prev) ↦ p) xy).toReal else 0) =
    ∑ z : Fin n_prev → 𝒳 × 𝒴,
      if P z then (PMF.pi (fun _ : Fin n_prev ↦ p) z).toReal else 0 := by
  let Q := PMF.pi (fun _ : Fin n_prev ↦ p)
  have hQ_sum : (∑ z : Fin n_prev → 𝒳 × 𝒴, (Q z).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ ↦ Q.apply_ne_top z)]
    have htsum := Q.tsum_coe
    rw [tsum_fintype] at htsum
    rw [htsum, ENNReal.toReal_one]
  rw [← (subBlockEquiv b n_prev (𝒳 × 𝒴)).symm.sum_comp]
  simp_rw [Equiv.apply_symm_apply, pmf_pi_subBlockEquiv_symm]
  have hpt : ∀ w : Fin b → (Fin n_prev → 𝒳 × 𝒴),
      (if P (w j₀) then ∏ j : Fin b, (Q (w j)).toReal else 0) =
      ∏ j : Fin b,
        (if j = j₀ then (if P (w j) then (Q (w j)).toReal else 0) else (Q (w j)).toReal) :=
    fun w ↦ by
      by_cases hP : P (w j₀)
      · simp only [hP, ↓reduceIte]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j = j₀
        · subst hj; simp [hP]
        · simp [hj]
      · simp only [hP, ↓reduceIte]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp [hP]
  rw [Finset.sum_congr rfl fun w _ ↦ hpt w]
  rw [← Fintype.prod_sum (fun (j : Fin b) (z : Fin n_prev → 𝒳 × 𝒴) ↦
    if j = j₀ then (if P z then (Q z).toReal else 0) else (Q z).toReal)]
  have hfactor : ∀ j : Fin b,
      (∑ z : Fin n_prev → 𝒳 × 𝒴,
        if j = j₀ then (if P z then (Q z).toReal else 0) else (Q z).toReal) =
      if j = j₀ then ∑ z : Fin n_prev → 𝒳 × 𝒴, (if P z then (Q z).toReal else 0) else 1 :=
    fun j ↦ by
      by_cases hj : j = j₀
      · simp only [hj, ↓reduceIte]
      · simp only [hj, ↓reduceIte]; exact hQ_sum
  simp_rw [hfactor]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

private lemma liftRefineLocalCode_locErrorProb_le [Fintype 𝒳] [Fintype 𝒴]
    {b n_prev k₁_prev k₂_prev k₁_cur k₂_cur : ℕ}
    (L_prev : LocalDistributedCode 𝒳 𝒴 n_prev k₁_prev k₂_prev)
    (h₁ : (Fin b → (Fin n_prev → 𝒳)) → (Fin k₁_cur → Bool))
    (h₂ : (Fin b → (Fin n_prev → 𝒴)) → (Fin k₂_cur → Bool))
    (p : PMF (𝒳 × 𝒴)) :
    (liftRefineLocalCode L_prev h₁ h₂).locErrorProb p ≤ L_prev.locErrorProb p := by
  classical
  have hcoord : ∀ i : Fin (b * n_prev),
      (liftRefineLocalCode L_prev h₁ h₂).coordErrorProb p i ≤ L_prev.locErrorProb p := by
    intro i
    let ju := finProdFinEquiv.symm i
    have hest : ∀ xy : Fin (b * n_prev) → 𝒳 × 𝒴,
        ((liftRefineLocalCode L_prev h₁ h₂).estimate xy i ≠ xy i) ↔
          (L_prev.estimate (subBlockEquiv b n_prev (𝒳 × 𝒴) xy ju.1) ju.2 ≠
            subBlockEquiv b n_prev (𝒳 × 𝒴) xy ju.1 ju.2) := fun xy ↦ by
      have h1 : (liftRefineLocalCode L_prev h₁ h₂).estimate xy i =
          L_prev.estimate (subBlockEquiv b n_prev (𝒳 × 𝒴) xy ju.1) ju.2 := by
        rw [LocalDistributedCode.estimate_def, LocalDistributedCode.estimate_def]
        dsimp [liftRefineLocalCode, ju]
        simp only [splitHashBitsEquiv_symm_embedSubBit, subBlockEquiv_fst, subBlockEquiv_snd]
      have h2 : xy i = subBlockEquiv b n_prev (𝒳 × 𝒴) xy ju.1 ju.2 := by
        rw [subBlockEquiv_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      rw [h1, h2]
    rw [LocalDistributedCode.coordErrorProb_def]
    simp_rw [hest]
    rw [sum_subBlockEquiv_coord_indicator p ju.1
      (fun z ↦ L_prev.estimate z ju.2 ≠ z ju.2), ← L_prev.coordErrorProb_def p ju.2]
    exact L_prev.coordErrorProb_le_locErrorProb p ju.2
  rw [LocalDistributedCode.locErrorProb_def]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ ↦ hcoord i
  · rw [LocalDistributedCode.locErrorProb_def]
    split_ifs with hne_prev
    · obtain ⟨u₀, hu₀⟩ := hne_prev
      refine le_trans ?_ (Finset.le_sup' (f := L_prev.coordErrorProb p) hu₀)
      rw [LocalDistributedCode.coordErrorProb_def]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · exact le_rfl

private def castBlockLen {n₁ n₂ k₁ k₂ : ℕ} (h : n₁ = n₂)
    (C : DistributedBlockCode 𝒳 𝒴 n₁ k₁ k₂) : DistributedBlockCode 𝒳 𝒴 n₂ k₁ k₂ :=
  h ▸ C

private lemma castBlockLen_blockErrorProb [Fintype 𝒳] [Fintype 𝒴] {n₁ n₂ k₁ k₂ : ℕ}
    (h : n₁ = n₂) (C : DistributedBlockCode 𝒳 𝒴 n₁ k₁ k₂) (p : PMF (𝒳 × 𝒴)) :
    (castBlockLen h C).blockErrorProb p = C.blockErrorProb p := by
  subst h; rfl

private def castLocalBlockLen {n₁ n₂ k₁ k₂ : ℕ} (h : n₁ = n₂)
    (L : LocalDistributedCode 𝒳 𝒴 n₁ k₁ k₂) : LocalDistributedCode 𝒳 𝒴 n₂ k₁ k₂ :=
  h ▸ L

private lemma castLocalBlockLen_enc₁ {n₁ n₂ k₁ k₂ : ℕ} (h : n₁ = n₂)
    (L : LocalDistributedCode 𝒳 𝒴 n₁ k₁ k₂) (C : DistributedBlockCode 𝒳 𝒴 n₁ k₁ k₂)
    (henc : L.enc₁ = C.enc₁) :
    (castLocalBlockLen h L).enc₁ = (castBlockLen h C).enc₁ := by
  subst h; exact henc

private lemma castLocalBlockLen_enc₂ {n₁ n₂ k₁ k₂ : ℕ} (h : n₁ = n₂)
    (L : LocalDistributedCode 𝒳 𝒴 n₁ k₁ k₂) (C : DistributedBlockCode 𝒳 𝒴 n₁ k₁ k₂)
    (henc : L.enc₂ = C.enc₂) :
    (castLocalBlockLen h L).enc₂ = (castBlockLen h C).enc₂ := by
  subst h; exact henc

private lemma castLocalBlockLen_wcLocality {n₁ n₂ k₁ k₂ : ℕ} (h : n₁ = n₂)
    (L : LocalDistributedCode 𝒳 𝒴 n₁ k₁ k₂) :
    (castLocalBlockLen h L).wcLocality = L.wcLocality := by
  subst h; rfl

private lemma castLocalBlockLen_locErrorProb [Fintype 𝒳] [Fintype 𝒴] {n₁ n₂ k₁ k₂ : ℕ}
    (h : n₁ = n₂) (L : LocalDistributedCode 𝒳 𝒴 n₁ k₁ k₂) (p : PMF (𝒳 × 𝒴)) :
    (castLocalBlockLen h L).locErrorProb p = L.locErrorProb p := by
  subst h; rfl

/-- **Constructive Multi-Level Hierarchical Block and Local Code Existence across Levels
$\ell_{\max} \ge 0$** (instantiating Lemma 5 and Lemma 6 on actual `DistributedBlockCode` and
`LocalDistributedCode` objects with shared level-$\ell_{\max}$ encoders):
For every maximum hierarchy level $\ell_{\max} \in \mathbb{N}$, there exists a level-$\ell_{\max}$
block code `C_max` at blocklength `blockLen b₀ ℓ_max` such that for **every** target decoding level
$\ell_d \le \ell_{\max}$, there exists a `LocalDistributedCode` `L_d` with the **exact same
encoders** `L_d.enc₁ = C_max.enc₁` and `L_d.enc₂ = C_max.enc₂`, worst-case locality
`L_d.wcLocality = probedBitsNat R₁ R₂ ... ℓ_d`, and local decoding error probability
$$L_d.\mathrm{locErrorProb}(p) \le 2^{-\beta (\varepsilon_0 b_0)^{\ell_d+1} 2^{\ell_d^2}}.$$ -/
theorem exists_hierarchical_multilevel_local_codes [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) {R₁ R₂ ε₀ β : ℝ} {b₀ m : ℕ}
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hβ : 0 < β) (hb₀ : 1 ≤ b₀) (hm : 1 ≤ m)
    (hm_le_b₀ : m ≤ b₀) (hεb_eq : ε₀ * (b₀ : ℝ) = (m : ℝ))
    (hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)))
    (C₀ : DistributedBlockCode 𝒳 𝒴 b₀ (kZero R₁ ε₀ b₀) (kZero R₂ ε₀ b₀))
    (hC₀ : C₀.blockErrorProb p ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ))))
    (ℓ_max : ℕ) :
    ∃ C_max : DistributedBlockCode 𝒳 𝒴 (blockLen b₀ ℓ_max)
        (hierarchicalBitsNat R₁ ε₀ β (Fintype.card 𝒳) b₀ ℓ_max)
        (hierarchicalBitsNat R₂ ε₀ β (Fintype.card 𝒴) b₀ ℓ_max),
      C_max.blockErrorProb p ≤
        (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_max + 1) * (2 : ℝ) ^ (ℓ_max ^ 2)) ∧
      ∀ ℓ_d : ℕ, ℓ_d ≤ ℓ_max →
        ∃ L_d : LocalDistributedCode 𝒳 𝒴 (blockLen b₀ ℓ_max)
            (hierarchicalBitsNat R₁ ε₀ β (Fintype.card 𝒳) b₀ ℓ_max)
            (hierarchicalBitsNat R₂ ε₀ β (Fintype.card 𝒴) b₀ ℓ_max),
          L_d.enc₁ = C_max.enc₁ ∧ L_d.enc₂ = C_max.enc₂ ∧
          L_d.wcLocality =
            probedBitsNat R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀ ℓ_d ∧
          L_d.locErrorProb p ≤
            (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) := by
  classical
  have hεb : 1 ≤ ε₀ * (b₀ : ℝ) := by rw [hεb_eq]; exact Nat.one_le_cast.mpr hm
  obtain ⟨⟨x₀, y₀⟩, _⟩ := p.support_nonempty
  have hcardX : 1 ≤ Fintype.card 𝒳 := Finset.card_pos.mpr ⟨x₀, Finset.mem_univ x₀⟩
  have hcardY : 1 ≤ Fintype.card 𝒴 := Finset.card_pos.mpr ⟨y₀, Finset.mem_univ y₀⟩
  induction ℓ_max with
  | zero =>
    let C_z := castBlockLen (blockLen_zero b₀).symm C₀
    have hC_z : C_z.blockErrorProb p ≤
        (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (0 + 1) * (2 : ℝ) ^ (0 ^ 2)) :=
      (castBlockLen_blockErrorProb (blockLen_zero b₀).symm C₀ p).trans_le (by simpa using hC₀)
    refine ⟨C_z, hC_z, fun ℓ_d hℓ_d ↦ ?_⟩
    obtain rfl : ℓ_d = 0 := Nat.eq_zero_of_le_zero hℓ_d
    refine ⟨blockToLocalCode C_z, rfl, rfl,
      (blockToLocalCode_wcLocality_eq (blockLen_pos hb₀ 0) C_z).trans
        (hierarchicalBitsNat_add R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) hb₀ 0),
      (blockToLocalCode_locErrorProb_le C_z p).trans hC_z⟩
  | succ k ih =>
    obtain ⟨C_prev, hC_prev, hL_prev⟩ := ih
    let ℓ := k + 1
    have hℓ : 1 ≤ ℓ := Nat.le_add_left 1 k
    let t_ℓ : ℕ := m * 8 ^ ℓ
    have ht_pos : 1 ≤ t_ℓ := Nat.mul_pos hm (Nat.pow_pos (by decide))
    have ht_le_b : t_ℓ ≤ subBlocks b₀ ℓ := by
      dsimp [t_ℓ]; rw [subBlocks_def, mul_comm (16 ^ ℓ) b₀]
      exact Nat.mul_le_mul hm_le_b₀ (Nat.pow_le_pow_left (by decide) ℓ)
    have ht_eq : (t_ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ) := by
      rw [epsLevel_mul_subBlocks, hεb_eq]; dsimp [t_ℓ]; push_cast; rfl
    obtain ⟨h₁, h₂, xDef, yDef, href⟩ := exists_refineBlockCode_le (k₁_cur :=
      kLevel ε₀ β (Fintype.card 𝒳) b₀ ℓ) (k₂_cur := kLevel ε₀ β (Fintype.card 𝒴) b₀ ℓ)
      ht_le_b C_prev p
    have hblk_rec : subBlocks b₀ ℓ * blockLen b₀ k = blockLen b₀ ℓ := (blockLen_succ b₀ k).symm
    have ht_blk_eq : ((t_ℓ * blockLen b₀ k : ℕ) : ℝ) = epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) := by
      push_cast; rw [ht_eq, mul_assoc, ← Nat.cast_mul, hblk_rec]
    have hpowX : ((Fintype.card 𝒳 : ℝ) ^ blockLen b₀ k) ^ t_ℓ =
        (Fintype.card 𝒳 : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) := by
      rw [← pow_mul, mul_comm (blockLen b₀ k) t_ℓ, ← Real.rpow_natCast, ht_blk_eq]
    have hpowY : ((Fintype.card 𝒴 : ℝ) ^ blockLen b₀ k) ^ t_ℓ =
        (Fintype.card 𝒴 : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) := by
      rw [← pow_mul, mul_comm (blockLen b₀ k) t_ℓ, ← Real.rpow_natCast, ht_blk_eq]
    rw [hpowX, hpowY] at href
    have hPe_prev_nn : 0 ≤ C_prev.blockErrorProb p := by
      rw [DistributedBlockCode.blockErrorProb_def]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hstep := lemma_ach_pe_step hℓ hε₀ hε₀_le hβ hb₀ hεb hβ_large hcardX hcardY
      ht_pos ht_eq hPe_prev_nn (by simpa [ℓ] using hC_prev)
    let C_cur := refineBlockCode C_prev h₁ h₂ t_ℓ xDef yDef
    let C_next := castBlockLen hblk_rec C_cur
    have hC_next : C_next.blockErrorProb p ≤
        (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) :=
      (castBlockLen_blockErrorProb hblk_rec C_cur p).trans_le (href.trans hstep)
    refine ⟨C_next, hC_next, fun ℓ_d hℓ_d ↦ ?_⟩
    rcases Nat.of_le_succ hℓ_d with hle | rfl
    · obtain ⟨L_prev, henc₁, henc₂, hwc, hloc⟩ := hL_prev ℓ_d hle
      let L_cur := liftRefineLocalCode L_prev h₁ h₂
      let L_next := castLocalBlockLen hblk_rec L_cur
      have henc₁_cur : L_cur.enc₁ = C_cur.enc₁ := by
        dsimp [L_cur, C_cur, liftRefineLocalCode, refineBlockCode]; rw [henc₁]
      have henc₂_cur : L_cur.enc₂ = C_cur.enc₂ := by
        dsimp [L_cur, C_cur, liftRefineLocalCode, refineBlockCode]; rw [henc₂]
      refine ⟨L_next,
        castLocalBlockLen_enc₁ hblk_rec L_cur C_cur henc₁_cur,
        castLocalBlockLen_enc₂ hblk_rec L_cur C_cur henc₂_cur,
        (castLocalBlockLen_wcLocality hblk_rec L_cur).trans
          ((liftRefineLocalCode_wcLocality_eq (subBlocks_pos hb₀ ℓ) L_prev h₁ h₂).trans hwc),
        (castLocalBlockLen_locErrorProb hblk_rec L_cur p).trans_le
          ((liftRefineLocalCode_locErrorProb_le L_prev h₁ h₂ p).trans hloc)⟩
    · refine ⟨blockToLocalCode C_next, rfl, rfl,
        (blockToLocalCode_wcLocality_eq (blockLen_pos hb₀ ℓ) C_next).trans
          (hierarchicalBitsNat_add R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) hb₀ ℓ),
        (blockToLocalCode_locErrorProb_le C_next p).trans hC_next⟩

/-- **Constructive Hierarchical Block Code Existence across Levels $\ell \ge 0$**
(corollary of `exists_hierarchical_multilevel_local_codes`). -/
theorem exists_hierarchical_level_block_code [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) {R₁ R₂ ε₀ β : ℝ} {b₀ m : ℕ}
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hβ : 0 < β) (hb₀ : 1 ≤ b₀) (hm : 1 ≤ m)
    (hm_le_b₀ : m ≤ b₀) (hεb_eq : ε₀ * (b₀ : ℝ) = (m : ℝ))
    (hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)))
    (C₀ : DistributedBlockCode 𝒳 𝒴 b₀ (kZero R₁ ε₀ b₀) (kZero R₂ ε₀ b₀))
    (hC₀ : C₀.blockErrorProb p ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ))))
    (ℓ : ℕ) :
    ∃ C_ℓ : DistributedBlockCode 𝒳 𝒴 (blockLen b₀ ℓ)
        (hierarchicalBitsNat R₁ ε₀ β (Fintype.card 𝒳) b₀ ℓ)
        (hierarchicalBitsNat R₂ ε₀ β (Fintype.card 𝒴) b₀ ℓ),
      C_ℓ.blockErrorProb p ≤
        (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) := by
  obtain ⟨C_ℓ, hC_ℓ, _⟩ := exists_hierarchical_multilevel_local_codes
    p hε₀ hε₀_le hβ hb₀ hm hm_le_b₀ hεb_eq hβ_large C₀ hC₀ ℓ
  exact ⟨C_ℓ, hC_ℓ⟩

/-- **Section V Hierarchical Coding with Fixed Rate Slack** (Section V, lines 648–778):
for any $(R_1, R_2)$ in `InSlepianWolfInterior p R₁ R₂` and any rate slack $\delta > 0$, there
exist $N_0 \ge 1$, $c' > 0$, polynomial degree $C_2 \in \mathbb{N}$, and hierarchical parameters
$(\varepsilon_0, b_0, \beta, \gamma_1, \gamma_2)$ with $\gamma_1 \varepsilon_0 \le \delta$ such
that for every blocklength $n \ge N_0$, there exist fixed encoders at rates
$k_1 \le n (R_1 + \delta)$ and $k_2 \le n (R_2 + \delta)$ achieving simultaneous local decoding
for every $1 > \eta \ge 2^{-2^{c' \log_2 n}}$ with
$r^{\mathrm{wc}} = \mathrm{probedBitsNat}(\ell_d) \le 2^{\gamma_2 \ell_d^2} \le
(\log_2(1/\eta) + 2)^{C_2}$ and
$P_e^{(\mathrm{loc})} \le 2^{-\beta (\varepsilon_0 b_0)^{\ell_d+1} 2^{\ell_d^2}} \le \eta$. -/
private def HierarchicalInnerTarget [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) (R₁ R₂ ε₀ β γ₂ : ℝ) (b₀ C₂ n k₁ k₂ : ℕ)
    (enc₁ : (Fin n → 𝒳) → (Fin k₁ → Bool)) (enc₂ : (Fin n → 𝒴) → (Fin k₂ → Bool))
    (η : ℝ) : Prop :=
  let ℓ_d := targetDecodingLevel η
  1 ≤ ℓ_d ∧
  ∃ C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂,
    C.enc₁ = enc₁ ∧ C.enc₂ = enc₂ ∧
    C.wcLocality =
      probedBitsNat R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀ ℓ_d ∧
    (C.wcLocality : ℝ) ≤ (2 : ℝ) ^ (γ₂ * (ℓ_d : ℝ) ^ 2) ∧
    (C.wcLocality : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
    C.locErrorProb p ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) ∧
    C.locErrorProb p ≤ η

private theorem thm_achievability_interior_slack [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) {R₁ R₂ δ : ℝ}
    (hSW : InSlepianWolfInterior p R₁ R₂) (hδ : 0 < δ) :
    ∃ (N₀ : ℕ) (c' : ℝ) (C₂ : ℕ) (ε₀ : ℝ) (b₀ : ℕ) (β γ₁ γ₂ : ℝ),
      1 ≤ N₀ ∧ 0 < c' ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ 0 < β ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ γ₁ * ε₀ ≤ δ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (k₁ k₂ : ℕ)
          (enc₁ : (Fin n → 𝒳) → (Fin k₁ → Bool))
          (enc₂ : (Fin n → 𝒴) → (Fin k₂ → Bool)),
          (k₁ : ℝ) ≤ (n : ℝ) * (R₁ + δ) ∧
          (k₂ : ℝ) ≤ (n : ℝ) * (R₂ + δ) ∧
          ∀ η : ℝ, (2 : ℝ) ^ (-(2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ))) ≤ η → η < 1 →
            HierarchicalInnerTarget p R₁ R₂ ε₀ β γ₂ b₀ C₂ n k₁ k₂ enc₁ enc₂ η := by
  classical
  have hR₁ : 0 ≤ R₁ := (condEntropyXGivenY_nonneg p).trans hSW.1.le
  have hR₂ : 0 ≤ R₂ := (condEntropyYGivenX_nonneg p).trans hSW.2.1.le
  obtain ⟨β, hβ, hSW_code⟩ := exists_slepian_wolf_block_code_of_ge p hSW
  let γ₁ : ℝ := achGamma1 β (Fintype.card 𝒳) (Fintype.card 𝒴)
  have hγ₁ : 0 < γ₁ := achGamma1_pos hβ.le (Fintype.card 𝒳) (Fintype.card 𝒴)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let N : ℕ := ⌈γ₁ / (δ / 2)⌉₊ + 1
  have hN_pos : 1 ≤ N := Nat.le_add_left 1 _
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let ε₀ : ℝ := 1 / (N : ℝ)
  have hε₀ : 0 < ε₀ := one_div_pos.mpr hN_cast_pos
  have hε₀_le : ε₀ ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN_pos) hN_cast_pos.le
  have hγ₁_ε₀_half : γ₁ * ε₀ ≤ δ / 2 := by
    have h2 : γ₁ ≤ (⌈γ₁ / (δ / 2)⌉₊ : ℝ) * (δ / 2) := (div_le_iff₀ hδ2).mp (Nat.le_ceil _)
    dsimp [ε₀, N]; rw [mul_one_div, div_le_iff₀ hN_cast_pos]; dsimp [N]; push_cast; linarith
  have hγ₁_ε₀ : γ₁ * ε₀ ≤ δ := hγ₁_ε₀_half.trans (by linarith)
  let m : ℕ := ⌈2 * (1 + 2 * (N : ℝ)) / β⌉₊ + 1
  have hm_pos : 1 ≤ m := Nat.le_add_left 1 _
  let b₀ : ℕ := m * N
  have hb₀ : 1 ≤ b₀ := Nat.mul_pos hm_pos hN_pos
  have hm_le_b₀ : m ≤ b₀ := Nat.le_mul_of_pos_right m hN_pos
  have hεb_eq : ε₀ * (b₀ : ℝ) = (m : ℝ) := by
    dsimp [ε₀, b₀]; push_cast; field_simp [hN_cast_pos.ne']
  have hεb : 1 ≤ ε₀ * (b₀ : ℝ) := by rw [hεb_eq]; exact Nat.one_le_cast.mpr hm_pos
  have hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)) := by
    rw [hεb_eq]
    have hdivN : 2 / ε₀ = 2 * (N : ℝ) := by dsimp [ε₀]; field_simp [hN_cast_pos.ne']
    rw [hdivN]
    have hceil : 2 * (1 + 2 * (N : ℝ)) / β ≤ (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.le_ceil (2 * (1 + 2 * (N : ℝ)) / β)]
    linarith [(div_le_iff₀ hβ).mp hceil]
  have hk₁_0 : (b₀ : ℝ) * R₁ ≤ (kZero R₁ ε₀ b₀ : ℝ) := by
    rw [kZero_def]; nlinarith [Nat.cast_nonneg (α := ℝ) b₀, Nat.le_ceil ((R₁ + ε₀) * (b₀ : ℝ))]
  have hk₂_0 : (b₀ : ℝ) * R₂ ≤ (kZero R₂ ε₀ b₀ : ℝ) := by
    rw [kZero_def]; nlinarith [Nat.cast_nonneg (α := ℝ) b₀, Nat.le_ceil ((R₂ + ε₀) * (b₀ : ℝ))]
  obtain ⟨C₀, hC₀_raw⟩ := hSW_code b₀ (kZero R₁ ε₀ b₀) (kZero R₂ ε₀ b₀) hb₀ hk₁_0 hk₂_0
  have hC₀ : C₀.blockErrorProb p ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ))) := by
    refine hC₀_raw.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have h1 := mul_le_mul_of_nonneg_right hε₀_le (Nat.cast_nonneg b₀)
    linarith [mul_le_mul_of_nonneg_left h1 hβ.le]
  let γ₂_nat : ℕ := achGamma2Nat R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀
  let γ₂ : ℝ := achGamma2 R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀
  have hγ₂ : 0 < γ₂ := achGamma2_pos R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀
  let M : ℕ := ⌈(R₁ + R₂ + δ) / (δ / 2)⌉₊ + 1
  have hM_pos : 1 ≤ M := Nat.le_add_left 1 _
  have hM_rate : R₁ + R₂ + δ ≤ (M : ℝ) * (δ / 2) := by
    have h1 : R₁ + R₂ + δ ≤ (⌈(R₁ + R₂ + δ) / (δ / 2)⌉₊ : ℝ) * (δ / 2) :=
      (div_le_iff₀ hδ2).mp (Nat.le_ceil _)
    dsimp [M]; push_cast; linarith
  let N₀ : ℕ := M * blockLen b₀ 1
  have hN₀_pos : 1 ≤ N₀ := Nat.mul_pos hM_pos (blockLen_pos hb₀ 1)
  let c' : ℝ := 1 / ((M + 3 * b₀ + 12 : ℕ) : ℝ)
  have hc'_pos : 0 < c' := by dsimp [c']; positivity
  refine ⟨N₀, c', 4 * γ₂_nat, ε₀, b₀, β, γ₁, γ₂,
    hN₀_pos, hc'_pos, hε₀, hε₀_le, hb₀, hβ, hγ₁, hγ₂, hγ₁_ε₀, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := hN₀_pos.trans hn
  let ℓ_max := maxHierarchyLevel M b₀ n
  obtain ⟨hℓ_max1, hMB_le, _⟩ := maxHierarchyLevel_spec hM_pos hb₀ hn
  let B := blockLen b₀ ℓ_max
  have hB_pos : 1 ≤ B := blockLen_pos hb₀ ℓ_max
  have hBn : B ≤ n := (le_mul_of_one_le_left (Nat.zero_le B) hM_pos).trans hMB_le
  let k₁_B := hierarchicalBitsNat R₁ ε₀ β (Fintype.card 𝒳) b₀ ℓ_max
  let k₂_B := hierarchicalBitsNat R₂ ε₀ β (Fintype.card 𝒴) b₀ ℓ_max
  obtain ⟨C_max, _, hL_family⟩ := exists_hierarchical_multilevel_local_codes (R₁ := R₁) (R₂ := R₂)
    p hε₀ hε₀_le hβ hb₀ hm_pos hm_le_b₀ hεb_eq hβ_large C₀ hC₀ ℓ_max
  let C_base := naiveConcatenationGeneralCode n B hB_pos hBn C_max
  let k₁ := (n / B + 1) * k₁_B
  let k₂ := (n / B + 1) * k₂_B
  have hMB_real : (M : ℝ) * (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMB_le
  have hdivB_real : ((n / B : ℕ) : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n B
  have hγX_le : achGamma1 β (Fintype.card 𝒳) 0 * ε₀ ≤ δ / 2 := by
    have : achGamma1 β (Fintype.card 𝒳) 0 ≤ γ₁ := by
      dsimp [γ₁]; rw [achGamma1_def, achGamma1_def]; simp only [Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card 𝒴)]
    exact (mul_le_mul_of_nonneg_right this hε₀.le).trans hγ₁_ε₀_half
  have hγY_le : achGamma1 β (Fintype.card 𝒴) 0 * ε₀ ≤ δ / 2 := by
    have : achGamma1 β (Fintype.card 𝒴) 0 ≤ γ₁ := by
      dsimp [γ₁]; rw [achGamma1_def, achGamma1_def]; simp only [Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card 𝒳)]
    exact (mul_le_mul_of_nonneg_right this hε₀.le).trans hγ₁_ε₀_half
  have hk₁_B_le : (k₁_B : ℝ) ≤ (B : ℝ) * (R₁ + δ / 2) :=
    (hierarchicalBitsNat_le_blockLen_mul (Fintype.card 𝒳) hR₁ hε₀ hβ.le hb₀ hεb ℓ_max).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B))
  have hk₂_B_le : (k₂_B : ℝ) ≤ (B : ℝ) * (R₂ + δ / 2) :=
    (hierarchicalBitsNat_le_blockLen_mul (Fintype.card 𝒴) hR₂ hε₀ hβ.le hb₀ hεb ℓ_max).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B))
  have hk₁_rate : (k₁ : ℝ) ≤ (n : ℝ) * (R₁ + δ) := by
    have hB_tail : (B : ℝ) * (R₁ + δ / 2) ≤ (n : ℝ) * (δ / 2) := by
      calc (B : ℝ) * (R₁ + δ / 2) ≤ (B : ℝ) * ((M : ℝ) * (δ / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B)
        _ = ((M : ℝ) * (B : ℝ)) * (δ / 2) := by ring
        _ ≤ (n : ℝ) * (δ / 2) := mul_le_mul_of_nonneg_right hMB_real hδ2.le
    calc
      (k₁ : ℝ) = ((n / B : ℕ) + 1 : ℝ) * (k₁_B : ℝ) := by dsimp [k₁]; push_cast; ring
      _ ≤ ((n / B : ℕ) + 1 : ℝ) * ((B : ℝ) * (R₁ + δ / 2)) :=
          mul_le_mul_of_nonneg_left hk₁_B_le (by positivity)
      _ = (((n / B : ℕ) : ℝ) * (B : ℝ)) * (R₁ + δ / 2) + (B : ℝ) * (R₁ + δ / 2) := by ring
      _ ≤ (n : ℝ) * (R₁ + δ / 2) + (n : ℝ) * (δ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hdivB_real (by linarith)) hB_tail
      _ = (n : ℝ) * (R₁ + δ) := by ring
  have hk₂_rate : (k₂ : ℝ) ≤ (n : ℝ) * (R₂ + δ) := by
    have hB_tail : (B : ℝ) * (R₂ + δ / 2) ≤ (n : ℝ) * (δ / 2) := by
      calc (B : ℝ) * (R₂ + δ / 2) ≤ (B : ℝ) * ((M : ℝ) * (δ / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B)
        _ = ((M : ℝ) * (B : ℝ)) * (δ / 2) := by ring
        _ ≤ (n : ℝ) * (δ / 2) := mul_le_mul_of_nonneg_right hMB_real hδ2.le
    calc
      (k₂ : ℝ) = ((n / B : ℕ) + 1 : ℝ) * (k₂_B : ℝ) := by dsimp [k₂]; push_cast; ring
      _ ≤ ((n / B : ℕ) + 1 : ℝ) * ((B : ℝ) * (R₂ + δ / 2)) :=
          mul_le_mul_of_nonneg_left hk₂_B_le (by positivity)
      _ = (((n / B : ℕ) : ℝ) * (B : ℝ)) * (R₂ + δ / 2) + (B : ℝ) * (R₂ + δ / 2) := by ring
      _ ≤ (n : ℝ) * (R₂ + δ / 2) + (n : ℝ) * (δ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hdivB_real (by linarith)) hB_tail
      _ = (n : ℝ) * (R₂ + δ) := by ring
  refine ⟨k₁, k₂, C_base.enc₁, C_base.enc₂, hk₁_rate, hk₂_rate, ?_⟩
  intro η hη_lo hη₁
  dsimp only [HierarchicalInnerTarget]
  have hη₀ : 0 < η := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hη_lo
  have hη_lo' : (2 : ℝ) ^ (-(n : ℝ) ^ c') ≤ η := by
    rwa [← two_rpow_logb_eq_rpow hn1 c']
  have hℓ_d_le : targetDecodingLevel η ≤ ℓ_max :=
    targetDecodingLevel_le_maxHierarchyLevel hM_pos hb₀ hn hη₀ hη_lo'
  have hspec := targetDecodingLevel_spec η
  have hℓ_d : 1 ≤ targetDecodingLevel η := hspec.1
  have hprobe1 :=
    (probedBitsNat_le (cardX := Fintype.card 𝒳) (cardY := Fintype.card 𝒴)
      hR₁ hR₂ hε₀ hβ.le hb₀ hεb (targetDecodingLevel η)).trans
      (probedBitsUpper_le_two_rpow (Fintype.card 𝒳) (Fintype.card 𝒴) b₀ hR₁ hR₂ hε₀ hβ.le hℓ_d)
  have hprobe2 : (2 : ℝ) ^ (γ₂ * (targetDecodingLevel η : ℝ) ^ 2) ≤
      (Real.logb 2 (1 / η) + 2) ^ (4 * γ₂_nat) := by
    have hexp : γ₂ * (targetDecodingLevel η : ℝ) ^ 2 =
        ((γ₂_nat * (targetDecodingLevel η) ^ 2 : ℕ) : ℝ) := by
      dsimp [γ₂, γ₂_nat]; rw [achGamma2_def]; push_cast; ring
    rw [hexp, Real.rpow_natCast, mul_comm γ₂_nat ((targetDecodingLevel η) ^ 2), pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (two_pow_targetDecodingLevel_sq_le hη₀ hη₁) γ₂_nat
  have herr_eta : (2 : ℝ) ^
      (-β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
        (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2)) ≤ η := by
    have hβm_ge1 : 1 ≤ β * (ε₀ * (b₀ : ℝ)) := by
      have : 0 < 2 / ε₀ := by positivity
      linarith
    have h1_le : 1 ≤ β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) := by
      calc (1 : ℝ) ≤ (β * (ε₀ * (b₀ : ℝ))) * 1 := by linarith
        _ ≤ (β * (ε₀ * (b₀ : ℝ))) * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hεb) (by positivity)
        _ = β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) := by rw [pow_succ']; ring
    have hL_le : Real.logb 2 (1 / η) ≤
        β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
          (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2) := by
      calc Real.logb 2 (1 / η) ≤ 1 * (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2) := by
            simpa using hspec.2
        _ ≤ β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
              (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2) :=
            mul_le_mul_of_nonneg_right h1_le (by positivity)
    calc
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
          (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2))
        ≤ (2 : ℝ) ^ (-Real.logb 2 (1 / η)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ (Real.logb 2 (1 / η)))⁻¹ := Real.rpow_neg (by norm_num) _
      _ = (1 / η)⁻¹ := by
          rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
            (one_div_pos.mpr hη₀)]
      _ = η := by rw [one_div, inv_inv]
  obtain ⟨L_d, henc₁_d, henc₂_d, hwc_d, hloc_d⟩ := hL_family (targetDecodingLevel η) hℓ_d_le
  let C := naiveConcatenationGeneralLocalCode n B hB_pos hBn L_d
  have henc₁ : C.enc₁ = C_base.enc₁ :=
    naiveConcatenationGeneralLocalCode_enc₁_eq hB_pos hBn L_d C_max henc₁_d
  have henc₂ : C.enc₂ = C_base.enc₂ :=
    naiveConcatenationGeneralLocalCode_enc₂_eq hB_pos hBn L_d C_max henc₂_d
  have hwc : C.wcLocality =
      probedBitsNat R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀ (targetDecodingLevel η) :=
    (naiveConcatenationGeneralLocalCode_wcLocality_eq hB_pos hBn L_d).trans hwc_d
  have hwc_cast : (C.wcLocality : ℝ) =
      (probedBitsNat R₁ R₂ ε₀ β (Fintype.card 𝒳) (Fintype.card 𝒴) b₀
        (targetDecodingLevel η) : ℝ) := by exact_mod_cast hwc
  have hloc : C.locErrorProb p ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
        (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2)) :=
    (naiveConcatenationGeneralLocalCode_locErrorProb_le hB_pos hBn L_d p).trans hloc_d
  exact ⟨hℓ_d, C, henc₁, henc₂, hwc, hwc_cast.trans_le hprobe1,
    hwc_cast.trans_le (hprobe1.trans hprobe2), hloc, hloc.trans herr_eta⟩

/-- **Section V Hierarchical Coding with Fixed Rate Slack** (Section V, lines 648–778):
for any $(R_1, R_2)$ in `InSlepianWolfRegion p R₁ R₂` (including boundary rate pairs) and any rate
slack $\delta > 0$, there exist $N_0 \ge 1$, $c' > 0$, polynomial degree $C_2 \in \mathbb{N}$, and
hierarchical parameters $(\varepsilon_0, b_0, \beta, \gamma_1, \gamma_2)$ with
$\gamma_1 \varepsilon_0 \le \delta$ such that for every blocklength $n \ge N_0$, there exist fixed
encoders at rates $k_1 \le n (R_1 + \delta)$ and $k_2 \le n (R_2 + \delta)$ achieving
simultaneous local decoding for every $1 > \eta \ge 2^{-2^{c' \log_2 n}}$. -/
theorem thm_achievability_of_slack [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) {R₁ R₂ δ : ℝ}
    (hSW : InSlepianWolfRegion p R₁ R₂) (hδ : 0 < δ) :
    ∃ (N₀ : ℕ) (c' : ℝ) (C₂ : ℕ) (ε₀ : ℝ) (b₀ : ℕ) (β γ₁ γ₂ : ℝ),
      1 ≤ N₀ ∧ 0 < c' ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ 0 < β ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ γ₁ * ε₀ ≤ δ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (k₁ k₂ : ℕ)
          (enc₁ : (Fin n → 𝒳) → (Fin k₁ → Bool))
          (enc₂ : (Fin n → 𝒴) → (Fin k₂ → Bool)),
          (k₁ : ℝ) ≤ (n : ℝ) * (R₁ + δ) ∧
          (k₂ : ℝ) ≤ (n : ℝ) * (R₂ + δ) ∧
          ∀ η : ℝ, (2 : ℝ) ^ (-(2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ))) ≤ η → η < 1 →
            let ℓ_d := targetDecodingLevel η
            1 ≤ ℓ_d ∧
            ∃ C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂,
              C.enc₁ = enc₁ ∧ C.enc₂ = enc₂ ∧
              C.wcLocality =
                probedBitsNat (R₁ + δ / 2) (R₂ + δ / 2) ε₀ β
                  (Fintype.card 𝒳) (Fintype.card 𝒴) b₀ ℓ_d ∧
              (C.wcLocality : ℝ) ≤ (2 : ℝ) ^ (γ₂ * (ℓ_d : ℝ) ^ 2) ∧
              (C.wcLocality : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
              C.locErrorProb p ≤
                (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) ∧
              C.locErrorProb p ≤ η := by
  have hSW' : InSlepianWolfInterior p (R₁ + δ / 2) (R₂ + δ / 2) :=
    ⟨by linarith [hSW.1], by linarith [hSW.2.1], by linarith [hSW.2.2]⟩
  obtain ⟨N₀, c', C₂, ε₀, b₀, β, γ₁, γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hγ₁, hγ₂, hγ₁_le, hn⟩ :=
    thm_achievability_interior_slack p hSW' (half_pos hδ)
  refine ⟨N₀, c', C₂, ε₀, b₀, β, γ₁, γ₂,
    hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hγ₁, hγ₂, hγ₁_le.trans (by linarith), fun n h_n ↦ ?_⟩
  obtain ⟨k₁, k₂, enc₁, enc₂, hk₁, hk₂, hη⟩ := hn n h_n
  rw [show R₁ + δ / 2 + δ / 2 = R₁ + δ by ring] at hk₁
  rw [show R₂ + δ / 2 + δ / 2 = R₂ + δ by ring] at hk₂
  exact ⟨k₁, k₂, enc₁, enc₂, hk₁, hk₂, hη⟩

/-- **Theorem 4 (, Section II.C, lines 218–220 & Section V,
lines 646–778)**:
For any rate pair $(R_1, R_2)$ in the interior of the Slepian–Wolf rate region, there exist
$N_0 \ge 1$, $c' > 0$, polynomial degree $C_2 \in \mathbb{N}$, and hierarchical parameters
$(\varepsilon_0, b_0, \beta, \gamma_2)$ such that for every blocklength $n \ge N_0$, there exist
codeword bit lengths $(k_1, k_2)$ and **fixed encoders**
$$\mathrm{enc}_1 : \mathcal{X}^n \to \{0, 1\}^{k_1}, \qquad
  \mathrm{enc}_2 : \mathcal{Y}^n \to \{0, 1\}^{k_2}$$
satisfying exact separate per-source rate bounds
$$k_1 \le n R_1, \qquad k_2 \le n R_2,$$
such that for **every** target error $1 > \eta \ge 2^{-2^{c' \log_2 n}} = 2^{-n^{c'}}$ specified at
the decoder (without modifying $\mathrm{enc}_1$ or $\mathrm{enc}_2$), setting
$\ell_d = \mathrm{targetDecodingLevel}(\eta)$, there exists a local distributed code
`C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂` with `C.enc₁ = enc₁` and `C.enc₂ = enc₂` whose:
1. worst-case locality satisfies
   $$C.\mathrm{wcLocality} \le 2^{\gamma_2 \ell_d^2}
     \le (\log_2(1 / \eta) + 2)^{C_2} = \mathrm{poly}(\log(1 / \eta)),$$
2. local decoding error probability satisfies
   $$C.\mathrm{locErrorProb}(p) \le 2^{-\beta (\varepsilon_0 b_0)^{\ell_d+1} 2^{\ell_d^2}}
     \le \eta.$$ -/
theorem thm_achievability [Fintype 𝒳] [Fintype 𝒴]
    (p : PMF (𝒳 × 𝒴)) {R₁ R₂ : ℝ} (hSW : InSlepianWolfInterior p R₁ R₂) :
    ∃ (N₀ : ℕ) (c' : ℝ) (C₂ : ℕ) (ε₀ : ℝ) (b₀ : ℕ) (β γ₂ : ℝ),
      1 ≤ N₀ ∧ 0 < c' ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ 0 < β ∧ 0 < γ₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (k₁ k₂ : ℕ)
          (enc₁ : (Fin n → 𝒳) → (Fin k₁ → Bool))
          (enc₂ : (Fin n → 𝒴) → (Fin k₂ → Bool)),
          (k₁ : ℝ) ≤ (n : ℝ) * R₁ ∧
          (k₂ : ℝ) ≤ (n : ℝ) * R₂ ∧
          ∀ η : ℝ, (2 : ℝ) ^ (-(2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ))) ≤ η → η < 1 →
            let ℓ_d := targetDecodingLevel η
            1 ≤ ℓ_d ∧
            ∃ C : LocalDistributedCode 𝒳 𝒴 n k₁ k₂,
              C.enc₁ = enc₁ ∧ C.enc₂ = enc₂ ∧
              (C.wcLocality : ℝ) ≤ (2 : ℝ) ^ (γ₂ * (ℓ_d : ℝ) ^ 2) ∧
              (C.wcLocality : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
              C.locErrorProb p ≤
                (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) ∧
              C.locErrorProb p ≤ η := by
  let gap : ℝ := min (R₁ - condEntropyXGivenY p)
    (min (R₂ - condEntropyYGivenX p) (R₁ + R₂ - jointEntropy p))
  have hgap : 0 < gap := lt_min (sub_pos.mpr hSW.1)
    (lt_min (sub_pos.mpr hSW.2.1) (sub_pos.mpr hSW.2.2))
  let δ : ℝ := gap / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hgap1 : gap ≤ R₁ - condEntropyXGivenY p := min_le_left _ _
  have hgap2 : gap ≤ R₂ - condEntropyYGivenX p := (min_le_right _ _).trans (min_le_left _ _)
  have hgap12 : gap ≤ R₁ + R₂ - jointEntropy p := (min_le_right _ _).trans (min_le_right _ _)
  have hSW' : InSlepianWolfInterior p (R₁ - δ) (R₂ - δ) :=
    ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  obtain ⟨N₀, c', C₂, ε₀, b₀, β, _, γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, _, hγ₂, _, hn⟩ :=
    thm_achievability_interior_slack p hSW' hδ
  refine ⟨N₀, c', C₂, ε₀, b₀, β, γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hγ₂, fun n h_n ↦ ?_⟩
  obtain ⟨k₁, k₂, enc₁, enc₂, hk₁, hk₂, hη⟩ := hn n h_n
  rw [sub_add_cancel] at hk₁ hk₂
  refine ⟨k₁, k₂, enc₁, enc₂, hk₁, hk₂, fun η hη_lo hη_hi ↦ ?_⟩
  obtain ⟨hℓ_d, C, henc₁, henc₂, _, hpow, hpoly, herr_exp, herr⟩ := hη η hη_lo hη_hi
  exact ⟨hℓ_d, C, henc₁, henc₂, hpow, hpoly, herr_exp, herr⟩

end HierarchicalBlockCode

end Papers.arxiv_2204_07518

end
