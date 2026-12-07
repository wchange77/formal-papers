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

public import Papers.arxiv_2204_07518.SlepianWolf

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Naive Sub-Block Concatenation and Weak Locality (Section II.B.2, Corollary 1)

Formalization of the naive sub-block concatenation scheme and Corollary 1
(, Section II.B.2, lines 145–152) of
*Random Access in Distributed Source Coding* (`arXiv:2204.07518v1`):
- General and aligned sub-block concatenation constructions (`concatSubblockCode`,
  `naiveConcatenationCode`, `naiveConcatenationGeneralCode`) with worst-case locality
  $r^{\mathrm{wc}} = k_{1,b} + k_{2,b}$ and local decoding error probability
  $P_e^{(\mathrm{loc})} \le P_e(C_b)$.
- **Corollary 1** (`corollary_naive_concatenation`, ): for any
  source `p : PMF (𝒳 × 𝒴)` and any rate pair $(R_1, R_2)$ in the interior of the Slepian–Wolf
  rate region (`InSlepianWolfInterior p R₁ R₂`), the naive concatenation scheme achieves
  exponential local error decay $P_e^{(\mathrm{loc})} \le 2^{-c r^{\mathrm{wc}}}$ ($c > 0$) and
  weak locality `IsAchievableWithWeakLocality p R₁ R₂`.
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

/-! ### Corollary 1: Naive concatenation and weak locality -/

section NaiveConcatenation

variable {𝒳 𝒴 : Type*}

/-- General sub-block concatenation local distributed code encoding `m` contiguous sub-blocks of
length `b` at offsets `offset J` (`offset J + b ≤ n`) with a block code
`C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b`, and locally decoding coordinate `i : Fin n` from
block `blk i : Fin m` at intra-block position `pos i : Fin b`. -/
def concatSubblockCode {n b m k₁_b k₂_b : ℕ} (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) :
    LocalDistributedCode 𝒳 𝒴 n (m * k₁_b) (m * k₂_b) where
  enc₁ x idx :=
    let (J, r₁) := finProdFinEquiv.symm idx
    C_b.enc₁ (fun u : Fin b ↦ x ⟨offset J + u.1, by have := hoff J; omega⟩) r₁
  enc₂ y idx :=
    let (J, r₂) := finProdFinEquiv.symm idx
    C_b.enc₂ (fun u : Fin b ↦ y ⟨offset J + u.1, by have := hoff J; omega⟩) r₂
  I₁ i := Finset.univ.image fun r₁ : Fin k₁_b ↦ finProdFinEquiv (blk i, r₁)
  I₂ i := Finset.univ.image fun r₂ : Fin k₂_b ↦ finProdFinEquiv (blk i, r₂)
  decLoc i bits₁ bits₂ :=
    C_b.dec
      (fun r₁ : Fin k₁_b ↦
        bits₁ ⟨finProdFinEquiv (blk i, r₁), Finset.mem_image_of_mem _ (Finset.mem_univ r₁)⟩)
      (fun r₂ : Fin k₂_b ↦
        bits₂ ⟨finProdFinEquiv (blk i, r₂), Finset.mem_image_of_mem _ (Finset.mem_univ r₂)⟩)
      (pos i)

lemma concatSubblockCode_probeDegree_eq {n b m k₁_b k₂_b : ℕ} (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) (i : Fin n) :
    (concatSubblockCode offset hoff blk pos C_b).probeDegree i = k₁_b + k₂_b := by
  rw [LocalDistributedCode.probeDegree_def]
  dsimp [concatSubblockCode]
  have h1 : (Finset.univ.image fun r₁ : Fin k₁_b ↦ finProdFinEquiv (blk i, r₁)).card = k₁_b := by
    rw [Finset.card_image_of_injective _ fun a b h ↦
      (Prod.mk.inj (finProdFinEquiv.injective h)).2, Finset.card_fin]
  have h2 : (Finset.univ.image fun r₂ : Fin k₂_b ↦ finProdFinEquiv (blk i, r₂)).card = k₂_b := by
    rw [Finset.card_image_of_injective _ fun a b h ↦
      (Prod.mk.inj (finProdFinEquiv.injective h)).2, Finset.card_fin]
  rw [h1, h2]

lemma concatSubblockCode_wcLocality_le {n b m k₁_b k₂_b : ℕ} (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) :
    (concatSubblockCode offset hoff blk pos C_b).wcLocality ≤ k₁_b + k₂_b :=
  Finset.sup_le fun i _ ↦ (concatSubblockCode_probeDegree_eq offset hoff blk pos C_b i).le

lemma concatSubblockCode_wcLocality_eq {n b m k₁_b k₂_b : ℕ} (hn : 1 ≤ n) (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) :
    (concatSubblockCode offset hoff blk pos C_b).wcLocality = k₁_b + k₂_b := by
  refine le_antisymm (concatSubblockCode_wcLocality_le offset hoff blk pos C_b) ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  exact (concatSubblockCode_probeDegree_eq offset hoff blk pos C_b i₀).symm.le.trans
    ((concatSubblockCode offset hoff blk pos C_b).probeDegree_le_wcLocality i₀)

lemma concatSubblockCode_locErrorProb_le [Fintype 𝒳] [Fintype 𝒴] {n b m k₁_b k₂_b : ℕ}
    (offset : Fin m → ℕ) (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m)
    (pos : Fin n → Fin b) (hcov : ∀ i : Fin n, offset (blk i) + (pos i).1 = i.1)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) (p : PMF (𝒳 × 𝒴)) :
    (concatSubblockCode offset hoff blk pos C_b).locErrorProb p ≤ C_b.blockErrorProb p := by
  classical
  have hcoord : ∀ i : Fin n,
      (concatSubblockCode offset hoff blk pos C_b).coordErrorProb p i ≤ C_b.blockErrorProb p := by
    intro i
    let J := blk i
    have hpt : ∀ xy : Fin n → 𝒳 × 𝒴,
        (if (concatSubblockCode offset hoff blk pos C_b).estimate xy i ≠ xy i then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) ≤
        (if C_b.dec
            (C_b.enc₁ (fun u : Fin b ↦ (xy ⟨offset J + u.1, by have := hoff J; omega⟩).1))
            (C_b.enc₂ (fun u : Fin b ↦ (xy ⟨offset J + u.1, by have := hoff J; omega⟩).2)) ≠
              (fun u : Fin b ↦ xy ⟨offset J + u.1, by have := hoff J; omega⟩) then
          (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) := fun xy ↦ by
      by_cases herr : (concatSubblockCode offset hoff blk pos C_b).estimate xy i = xy i
      · simp only [ne_eq, herr, not_true_eq_false, ↓reduceIte]
        split_ifs <;> positivity
      · simp only [ne_eq, herr, not_false_eq_true, ↓reduceIte]
        have hblk_err : C_b.dec
            (C_b.enc₁ (fun u : Fin b ↦ (xy ⟨offset J + u.1, by have := hoff J; omega⟩).1))
            (C_b.enc₂ (fun u : Fin b ↦ (xy ⟨offset J + u.1, by have := hoff J; omega⟩).2)) ≠
              (fun u : Fin b ↦ xy ⟨offset J + u.1, by have := hoff J; omega⟩) := by
          intro hdec_eq
          apply herr
          rw [LocalDistributedCode.estimate_def]
          dsimp [concatSubblockCode]
          simp only [Equiv.symm_apply_apply]
          have hval := congrFun hdec_eq (pos i)
          refine hval.trans ?_
          congr 1; ext; exact hcov i
        simp only [hblk_err, not_false_eq_true, ↓reduceIte, le_rfl]
    rw [LocalDistributedCode.coordErrorProb_def]
    refine (Finset.sum_le_sum fun xy _ ↦ hpt xy).trans_eq ?_
    exact (sum_pi_subblock_indicator p (hoff J) fun w : Fin b → 𝒳 × 𝒴 ↦
      C_b.dec (C_b.enc₁ (fun u ↦ (w u).1)) (C_b.enc₂ (fun u ↦ (w u).2)) ≠ w).trans
      (C_b.blockErrorProb_def p).symm
  rw [LocalDistributedCode.locErrorProb_def]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ ↦ hcoord i
  · rw [DistributedBlockCode.blockErrorProb_def]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- **Naive concatenation code (, Section II.B.2, lines 145–152)** on
`n = m * b`: decomposes source sequences into `m` consecutive disjoint blocks of size `b > 0` and
compresses each block independently with `C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b`. -/
def naiveConcatenationCode (m : ℕ) {b k₁_b k₂_b : ℕ} (hb : 1 ≤ b)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) :
    LocalDistributedCode 𝒳 𝒴 (m * b) (m * k₁_b) (m * k₂_b) :=
  concatSubblockCode
    (fun J : Fin m ↦ J.1 * b)
    (fun J ↦ by
      have : (J.1 + 1) * b ≤ m * b := Nat.mul_le_mul_right b J.2
      linarith)
    (fun i : Fin (m * b) ↦
      ⟨i.1 / b, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩)
    (fun i : Fin (m * b) ↦ ⟨i.1 % b, Nat.mod_lt i.1 (by omega)⟩)
    C_b

theorem naiveConcatenationCode_wcLocality_le (m : ℕ) {b k₁_b k₂_b : ℕ} (hb : 1 ≤ b)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) :
    (naiveConcatenationCode m hb C_b).wcLocality ≤ k₁_b + k₂_b :=
  concatSubblockCode_wcLocality_le _ _ _ _ C_b

theorem naiveConcatenationCode_wcLocality_eq {m b k₁_b k₂_b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) :
    (naiveConcatenationCode m hb C_b).wcLocality = k₁_b + k₂_b :=
  concatSubblockCode_wcLocality_eq (Nat.mul_pos hm hb) _ _ _ _ C_b

theorem naiveConcatenationCode_locErrorProb_le [Fintype 𝒳] [Fintype 𝒴] (m : ℕ)
    {b k₁_b k₂_b : ℕ} (hb : 1 ≤ b) (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b)
    (p : PMF (𝒳 × 𝒴)) :
    (naiveConcatenationCode m hb C_b).locErrorProb p ≤ C_b.blockErrorProb p :=
  concatSubblockCode_locErrorProb_le _ _ _ _
    (fun i ↦ by
      have := Nat.div_add_mod i.1 b
      linarith)
    C_b p

/-- General-blocklength naive concatenation code for any `1 ≤ b ≤ n`, covering `Fin n` by `n / b`
disjoint blocks of length `b` together with the final length-`b` suffix `[n - b, n)`. -/
def naiveConcatenationGeneralCode (n b : ℕ) {k₁_b k₂_b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) :
    LocalDistributedCode 𝒳 𝒴 n ((n / b + 1) * k₁_b) ((n / b + 1) * k₂_b) :=
  concatSubblockCode
    (fun J : Fin (n / b + 1) ↦ if J.1 < n / b then J.1 * b else n - b)
    (fun J ↦ by
      split_ifs with hJ
      · have h1 : (J.1 + 1) * b ≤ (n / b) * b := Nat.mul_le_mul_right b hJ
        have h2 : (n / b) * b ≤ n := Nat.div_mul_le_self n b
        linarith
      · omega)
    (fun i : Fin n ↦
      if hi : i.1 < (n / b) * b then
        ⟨i.1 / b, Nat.lt_succ_of_lt (Nat.div_lt_of_lt_mul (by linarith))⟩
      else ⟨n / b, Nat.lt_succ_self _⟩)
    (fun i : Fin n ↦
      if hi : i.1 < (n / b) * b then
        ⟨i.1 % b, Nat.mod_lt i.1 (by omega)⟩
      else
        ⟨i.1 - (n - b), by
          have h1 : b * (n / b) + n % b = n := Nat.div_add_mod n b
          have h2 : n % b < b := Nat.mod_lt n (by omega)
          have h3 : (n / b) * b = b * (n / b) := mul_comm _ _
          omega⟩)
    C_b

theorem naiveConcatenationGeneralCode_wcLocality_eq {n b k₁_b k₂_b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b) :
    (naiveConcatenationGeneralCode n b hb hbn C_b).wcLocality = k₁_b + k₂_b :=
  concatSubblockCode_wcLocality_eq (hb.trans hbn) _ _ _ _ C_b

theorem naiveConcatenationGeneralCode_locErrorProb_le [Fintype 𝒳] [Fintype 𝒴]
    {n b k₁_b k₂_b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b)
    (p : PMF (𝒳 × 𝒴)) :
    (naiveConcatenationGeneralCode n b hb hbn C_b).locErrorProb p ≤ C_b.blockErrorProb p :=
  concatSubblockCode_locErrorProb_le _ _ _ _
    (fun i ↦ by
      split_ifs with hi hdiv hdiv2
      · dsimp only; have := Nat.div_add_mod i.1 b; linarith
      · exfalso; exact hdiv (Nat.div_lt_of_lt_mul (by linarith))
      · exfalso; exact lt_irrefl (n / b) hdiv2
      · dsimp only
        have h1 : b * (n / b) + n % b = n := Nat.div_add_mod n b
        have h2 : n % b < b := Nat.mod_lt n (by omega)
        have h3 : (n / b) * b = b * (n / b) := mul_comm _ _
        omega)
    C_b p

/-- Sub-block concatenation of a local distributed code `L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b`
across `m` sub-blocks of length `b` at offsets `offset J` (`offset J + b ≤ n`), probing only the
sub-block bits `L_b.I₁ (pos i)` and `L_b.I₂ (pos i)` inside block `blk i`. -/
def concatLocalSubblockCode {n b m k₁_b k₂_b : ℕ} (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) :
    LocalDistributedCode 𝒳 𝒴 n (m * k₁_b) (m * k₂_b) where
  enc₁ x idx :=
    let (J, r₁) := finProdFinEquiv.symm idx
    L_b.enc₁ (fun u : Fin b ↦ x ⟨offset J + u.1, by have := hoff J; omega⟩) r₁
  enc₂ y idx :=
    let (J, r₂) := finProdFinEquiv.symm idx
    L_b.enc₂ (fun u : Fin b ↦ y ⟨offset J + u.1, by have := hoff J; omega⟩) r₂
  I₁ i := (L_b.I₁ (pos i)).image fun r₁ : Fin k₁_b ↦ finProdFinEquiv (blk i, r₁)
  I₂ i := (L_b.I₂ (pos i)).image fun r₂ : Fin k₂_b ↦ finProdFinEquiv (blk i, r₂)
  decLoc i bits₁ bits₂ :=
    L_b.decLoc (pos i)
      (fun r₁ : L_b.I₁ (pos i) ↦
        bits₁ ⟨finProdFinEquiv (blk i, r₁.1), Finset.mem_image_of_mem _ r₁.2⟩)
      (fun r₂ : L_b.I₂ (pos i) ↦
        bits₂ ⟨finProdFinEquiv (blk i, r₂.1), Finset.mem_image_of_mem _ r₂.2⟩)

lemma concatLocalSubblockCode_probeDegree_eq {n b m k₁_b k₂_b : ℕ} (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) (i : Fin n) :
    (concatLocalSubblockCode offset hoff blk pos L_b).probeDegree i =
      L_b.probeDegree (pos i) := by
  rw [LocalDistributedCode.probeDegree_def, LocalDistributedCode.probeDegree_def]
  dsimp [concatLocalSubblockCode]
  have h1 : ((L_b.I₁ (pos i)).image fun r₁ : Fin k₁_b ↦ finProdFinEquiv (blk i, r₁)).card =
      (L_b.I₁ (pos i)).card :=
    Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2
  have h2 : ((L_b.I₂ (pos i)).image fun r₂ : Fin k₂_b ↦ finProdFinEquiv (blk i, r₂)).card =
      (L_b.I₂ (pos i)).card :=
    Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2
  rw [h1, h2]

lemma concatLocalSubblockCode_wcLocality_le {n b m k₁_b k₂_b : ℕ} (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) :
    (concatLocalSubblockCode offset hoff blk pos L_b).wcLocality ≤ L_b.wcLocality :=
  Finset.sup_le fun i _ ↦
    (concatLocalSubblockCode_probeDegree_eq offset hoff blk pos L_b i).le.trans
      (L_b.probeDegree_le_wcLocality (pos i))

lemma concatLocalSubblockCode_wcLocality_eq {n b m k₁_b k₂_b : ℕ} (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (hpos : Function.Surjective pos) (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) :
    (concatLocalSubblockCode offset hoff blk pos L_b).wcLocality = L_b.wcLocality := by
  refine le_antisymm (concatLocalSubblockCode_wcLocality_le offset hoff blk pos L_b) ?_
  refine Finset.sup_le fun u _ ↦ ?_
  obtain ⟨i, rfl⟩ := hpos u
  exact (concatLocalSubblockCode_probeDegree_eq offset hoff blk pos L_b i).symm.le.trans
    ((concatLocalSubblockCode offset hoff blk pos L_b).probeDegree_le_wcLocality i)

lemma concatLocalSubblockCode_locErrorProb_le [Fintype 𝒳] [Fintype 𝒴] {n b m k₁_b k₂_b : ℕ}
    (offset : Fin m → ℕ) (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m)
    (pos : Fin n → Fin b) (hcov : ∀ i : Fin n, offset (blk i) + (pos i).1 = i.1)
    (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) (p : PMF (𝒳 × 𝒴)) :
    (concatLocalSubblockCode offset hoff blk pos L_b).locErrorProb p ≤ L_b.locErrorProb p := by
  classical
  have hcoord : ∀ i : Fin n,
      (concatLocalSubblockCode offset hoff blk pos L_b).coordErrorProb p i ≤
        L_b.locErrorProb p := by
    intro i
    let J := blk i
    have hest : ∀ xy : Fin n → 𝒳 × 𝒴,
        ((concatLocalSubblockCode offset hoff blk pos L_b).estimate xy i ≠ xy i) ↔
          (L_b.estimate (fun u : Fin b ↦ xy ⟨offset J + u.1, by have := hoff J; omega⟩) (pos i) ≠
            (fun u : Fin b ↦ xy ⟨offset J + u.1, by have := hoff J; omega⟩) (pos i)) :=
      fun xy ↦ by
        rw [LocalDistributedCode.estimate_def, LocalDistributedCode.estimate_def]
        dsimp [concatLocalSubblockCode]
        simp only [Equiv.symm_apply_apply]
        have hxy_eq : xy ⟨offset J + (pos i).1, by have := hoff J; omega⟩ = xy i := by
          congr 1; ext; exact hcov i
        rw [hxy_eq]
    rw [LocalDistributedCode.coordErrorProb_def]
    have hsum :
        (∑ xy : Fin n → 𝒳 × 𝒴,
          if (concatLocalSubblockCode offset hoff blk pos L_b).estimate xy i ≠ xy i then
            (PMF.pi (fun _ : Fin n ↦ p) xy).toReal else 0) =
        L_b.coordErrorProb p (pos i) := by
      simp_rw [hest]
      exact (sum_pi_subblock_indicator p (hoff J) fun w : Fin b → 𝒳 × 𝒴 ↦
        L_b.estimate w (pos i) ≠ w (pos i)).trans (L_b.coordErrorProb_def p (pos i)).symm
    rw [hsum]
    exact L_b.coordErrorProb_le_locErrorProb p (pos i)
  rw [LocalDistributedCode.locErrorProb_def]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ ↦ hcoord i
  · rw [LocalDistributedCode.locErrorProb_def]
    split_ifs with hne_b
    · obtain ⟨u₀, hu₀⟩ := hne_b
      refine le_trans ?_ (Finset.le_sup' (f := L_b.coordErrorProb p) hu₀)
      rw [LocalDistributedCode.coordErrorProb_def]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · exact le_rfl

/-- General-blocklength concatenation of a local distributed code
`L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b` for any `1 ≤ b ≤ n`, covering `Fin n` by `n / b`
disjoint blocks of length `b` together with the final length-`b` suffix `[n - b, n)`. -/
def naiveConcatenationGeneralLocalCode (n b : ℕ) {k₁_b k₂_b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) :
    LocalDistributedCode 𝒳 𝒴 n ((n / b + 1) * k₁_b) ((n / b + 1) * k₂_b) :=
  concatLocalSubblockCode
    (fun J : Fin (n / b + 1) ↦ if J.1 < n / b then J.1 * b else n - b)
    (fun J ↦ by
      split_ifs with hJ
      · have h1 : (J.1 + 1) * b ≤ (n / b) * b := Nat.mul_le_mul_right b hJ
        have h2 : (n / b) * b ≤ n := Nat.div_mul_le_self n b
        linarith
      · omega)
    (fun i : Fin n ↦
      if hi : i.1 < (n / b) * b then
        ⟨i.1 / b, Nat.lt_succ_of_lt (Nat.div_lt_of_lt_mul (by linarith))⟩
      else ⟨n / b, Nat.lt_succ_self _⟩)
    (fun i : Fin n ↦
      if hi : i.1 < (n / b) * b then
        ⟨i.1 % b, Nat.mod_lt i.1 (by omega)⟩
      else
        ⟨i.1 - (n - b), by
          have h1 : b * (n / b) + n % b = n := Nat.div_add_mod n b
          have h2 : n % b < b := Nat.mod_lt n (by omega)
          have h3 : (n / b) * b = b * (n / b) := mul_comm _ _
          omega⟩)
    L_b

theorem naiveConcatenationGeneralLocalCode_enc₁_eq {n b k₁_b k₂_b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b)
    (h : L_b.enc₁ = C_b.enc₁) :
    (naiveConcatenationGeneralLocalCode n b hb hbn L_b).enc₁ =
      (naiveConcatenationGeneralCode n b hb hbn C_b).enc₁ := by
  ext x idx; dsimp [naiveConcatenationGeneralLocalCode, naiveConcatenationGeneralCode,
    concatLocalSubblockCode, concatSubblockCode]; rw [h]

theorem naiveConcatenationGeneralLocalCode_enc₂_eq {n b k₁_b k₂_b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) (C_b : DistributedBlockCode 𝒳 𝒴 b k₁_b k₂_b)
    (h : L_b.enc₂ = C_b.enc₂) :
    (naiveConcatenationGeneralLocalCode n b hb hbn L_b).enc₂ =
      (naiveConcatenationGeneralCode n b hb hbn C_b).enc₂ := by
  ext y idx; dsimp [naiveConcatenationGeneralLocalCode, naiveConcatenationGeneralCode,
    concatLocalSubblockCode, concatSubblockCode]; rw [h]

theorem naiveConcatenationGeneralLocalCode_wcLocality_eq {n b k₁_b k₂_b : ℕ} (hb : 1 ≤ b)
    (hbn : b ≤ n) (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) :
    (naiveConcatenationGeneralLocalCode n b hb hbn L_b).wcLocality = L_b.wcLocality := by
  refine concatLocalSubblockCode_wcLocality_eq _ _ _ _ (fun u ↦ ?_) L_b
  have h1 : 1 ≤ n / b := Nat.div_pos hbn hb
  have hu_lt : u.1 < (n / b) * b := lt_of_lt_of_le u.2 (Nat.le_mul_of_pos_left b h1)
  refine ⟨⟨u.1, u.2.trans_le hbn⟩, ?_⟩
  dsimp only
  rw [dite_eq_left_iff.mpr fun h ↦ absurd hu_lt h]
  ext; exact Nat.mod_eq_of_lt u.2

theorem naiveConcatenationGeneralLocalCode_locErrorProb_le [Fintype 𝒳] [Fintype 𝒴]
    {n b k₁_b k₂_b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (L_b : LocalDistributedCode 𝒳 𝒴 b k₁_b k₂_b) (p : PMF (𝒳 × 𝒴)) :
    (naiveConcatenationGeneralLocalCode n b hb hbn L_b).locErrorProb p ≤ L_b.locErrorProb p :=
  concatLocalSubblockCode_locErrorProb_le _ _ _ _
    (fun i ↦ by
      split_ifs with hi hdiv hdiv2
      · dsimp only; have := Nat.div_add_mod i.1 b; linarith
      · exfalso; exact hdiv (Nat.div_lt_of_lt_mul (by linarith))
      · exfalso; exact lt_irrefl (n / b) hdiv2
      · dsimp only
        have h1 : b * (n / b) + n % b = n := Nat.div_add_mod n b
        have h2 : n % b < b := Nat.mod_lt n (by omega)
        have h3 : (n / b) * b = b * (n / b) := mul_comm _ _
        omega)
    L_b p

/-- **Corollary 1 (, Naive concatenation, Section II.B.2,
lines 145–152)**: for any source `p : PMF (𝒳 × 𝒴)` and any rate pair $(R_1, R_2)$ in the
interior of the Slepian–Wolf rate region (`InSlepianWolfInterior p R₁ R₂`), the naive
concatenation scheme achieves:
1. Quantitative exponential decay $P_e^{(\mathrm{loc})} \le 2^{-c r^{\mathrm{wc}}}$ ($c > 0$)
   for every block count $m \ge 1$ and sub-block length $b \ge 1$, and
2. Weak locality `IsAchievableWithWeakLocality p R₁ R₂`. -/
theorem corollary_naive_concatenation [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴)) {R₁ R₂ : ℝ}
    (hR : InSlepianWolfInterior p R₁ R₂) :
    (∃ c : ℝ, 0 < c ∧ ∀ m b : ℕ, 1 ≤ m → 1 ≤ b →
      ∃ C : LocalDistributedCode 𝒳 𝒴 (m * b) (m * ⌈R₁ * (b : ℝ)⌉₊) (m * ⌈R₂ * (b : ℝ)⌉₊),
        C.wcLocality = ⌈R₁ * (b : ℝ)⌉₊ + ⌈R₂ * (b : ℝ)⌉₊ ∧
        C.locErrorProb p ≤ (2 : ℝ) ^ (-c * (C.wcLocality : ℝ))) ∧
    IsAchievableWithWeakLocality p R₁ R₂ := by
  classical
  obtain ⟨E, hE_pos, hSW⟩ := exists_slepian_wolf_block_code_of_ge p hR
  have hR₁_nn : 0 ≤ R₁ := (condEntropyXGivenY_nonneg p).trans hR.1.le
  have hR₂_nn : 0 ≤ R₂ := (condEntropyYGivenX_nonneg p).trans hR.2.1.le
  constructor
  · -- Part 1: P_e^{(loc)} ≤ 2^{-c r^{wc}}
    let c : ℝ := E / (R₁ + R₂ + 2)
    have hc_pos : 0 < c := div_pos hE_pos (by linarith)
    refine ⟨c, hc_pos, fun m b hm hb ↦ ?_⟩
    obtain ⟨C_b, hC_b⟩ := hSW b ⌈R₁ * (b : ℝ)⌉₊ ⌈R₂ * (b : ℝ)⌉₊ hb
      (by linarith [Nat.le_ceil (R₁ * (b : ℝ))]) (by linarith [Nat.le_ceil (R₂ * (b : ℝ))])
    let C := naiveConcatenationCode m hb C_b
    have hwc : C.wcLocality = ⌈R₁ * (b : ℝ)⌉₊ + ⌈R₂ * (b : ℝ)⌉₊ :=
      naiveConcatenationCode_wcLocality_eq hm hb C_b
    refine ⟨C, hwc, (naiveConcatenationCode_locErrorProb_le m hb C_b p).trans (hC_b.trans ?_)⟩
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hk₁_lt : (⌈R₁ * (b : ℝ)⌉₊ : ℝ) ≤ R₁ * (b : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hk₂_lt : (⌈R₂ * (b : ℝ)⌉₊ : ℝ) ≤ R₂ * (b : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hwc_le : (C.wcLocality : ℝ) ≤ (R₁ + R₂ + 2) * (b : ℝ) := by
      rw [hwc, Nat.cast_add]; nlinarith
    have hc_mul : c * (C.wcLocality : ℝ) ≤ E * (b : ℝ) := by
      calc c * (C.wcLocality : ℝ) ≤ (E / (R₁ + R₂ + 2)) * ((R₁ + R₂ + 2) * (b : ℝ)) :=
            mul_le_mul_of_nonneg_left hwc_le hc_pos.le
        _ = E * (b : ℝ) := by field_simp [show R₁ + R₂ + 2 ≠ 0 by linarith]
    linarith
  · -- Part 2: IsAchievableWithWeakLocality p R₁ R₂ with sub-block size b(n) = Nat.sqrt n
    intro ε hε
    let b : ℕ → ℕ := fun n ↦ max (Nat.sqrt n) 1
    let k₁_b : ℕ → ℕ := fun n ↦ ⌈(R₁ + ε / 2) * (b n : ℝ)⌉₊ + 1
    let k₂_b : ℕ → ℕ := fun n ↦ ⌈(R₂ + ε / 2) * (b n : ℝ)⌉₊
    have hb_ge1 : ∀ n, 1 ≤ b n := fun n ↦ le_max_right _ _
    have hb_le_n : ∀ n ≥ 1, b n ≤ n := fun n hn ↦
      max_le ((Nat.le_mul_self (Nat.sqrt n)).trans (Nat.sqrt_le n)) hn
    have hex_Cb : ∀ n : ℕ, ∃ C_b : DistributedBlockCode 𝒳 𝒴 (b n) (k₁_b n) (k₂_b n),
        C_b.blockErrorProb p ≤ (2 : ℝ) ^ (-E * (b n : ℝ)) := fun n ↦
      hSW (b n) (k₁_b n) (k₂_b n) (hb_ge1 n)
        (by
          dsimp [k₁_b]
          rw [Nat.cast_add, Nat.cast_one]
          have hmul : 0 ≤ (ε / 2) * (b n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg (b n))
          linarith [Nat.le_ceil ((R₁ + ε / 2) * (b n : ℝ))])
        (by
          dsimp [k₂_b]
          have hmul : 0 ≤ (ε / 2) * (b n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg (b n))
          linarith [Nat.le_ceil ((R₂ + ε / 2) * (b n : ℝ))])
    choose C_b hC_b using hex_Cb
    obtain ⟨⟨x₀, y₀⟩, _⟩ := p.support_nonempty
    let k₁ : ℕ → ℕ := fun n ↦ (n / b n + 1) * k₁_b n
    let k₂ : ℕ → ℕ := fun n ↦ (n / b n + 1) * k₂_b n
    let C : ∀ n, LocalDistributedCode 𝒳 𝒴 n (k₁ n) (k₂ n) := fun n ↦
      if hn : 1 ≤ n then
        naiveConcatenationGeneralCode n (b n) (hb_ge1 n) (hb_le_n n hn) (C_b n)
      else
        { enc₁ := fun _ _ ↦ false
          enc₂ := fun _ _ ↦ false
          I₁ := fun _ ↦ ∅
          I₂ := fun _ ↦ ∅
          decLoc := fun _ _ _ ↦ (x₀, y₀) }
    have hwc_eq : ∀ n ≥ 1, (C n).wcLocality = k₁_b n + k₂_b n := fun n hn ↦ by
      dsimp [C]; simp only [hn, ↓reduceDIte]
      exact naiveConcatenationGeneralCode_wcLocality_eq (hb_ge1 n) (hb_le_n n hn) (C_b n)
    have hloc_le : ∀ n ≥ 1, (C n).locErrorProb p ≤ (2 : ℝ) ^ (-E * (b n : ℝ)) := fun n hn ↦ by
      dsimp [C]; simp only [hn, ↓reduceDIte]
      exact (naiveConcatenationGeneralCode_locErrorProb_le
        (hb_ge1 n) (hb_le_n n hn) (C_b n) p).trans (hC_b n)
    -- Asymptotics of b n = max (Nat.sqrt n) 1
    have hb_atTop : Tendsto b atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨M * M, fun n hn ↦ ?_⟩
      calc M = Nat.sqrt (M * M) := (Nat.sqrt_eq M).symm
        _ ≤ Nat.sqrt n := Nat.sqrt_le_sqrt hn
        _ ≤ b n := le_max_left _ _
    have h1_div_b : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (b n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hb_atTop)
    have h2_div_b : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (b n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hb_atTop)
    have hb_div_n : Tendsto (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) h1_div_b
      have hbn_eq : b n = Nat.sqrt n :=
        max_eq_left (by simpa using Nat.sqrt_le_sqrt hn)
      have hb_pos : (0 : ℝ) < b n := Nat.cast_pos.mpr (hb_ge1 n)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_of_nonneg (div_nonneg hb_pos.le hn_pos.le)]
      have hsq : (b n : ℝ) * (b n : ℝ) ≤ (n : ℝ) := by
        rw [hbn_eq]; exact_mod_cast Nat.sqrt_le n
      rw [div_le_div_iff₀ hn_pos hb_pos]
      linarith
    refine ⟨k₁, k₂, C, ?_, ?_, ?_, ?_⟩
    · -- 1. Eventual rate bounds k₁ n ≤ n * (R₁ + ε) and k₂ n ≤ n * (R₂ + ε)
      have hlim1 : Tendsto (fun n : ℕ ↦ (R₁ + ε / 2) + 2 / (b n : ℝ) +
          (R₁ + ε / 2) * ((b n : ℝ) / (n : ℝ)) + 2 * (1 / (b n : ℝ)) * ((b n : ℝ) / (n : ℝ)))
          atTop (𝓝 (R₁ + ε / 2)) := by
        have h02 : Tendsto (fun n : ℕ ↦ (R₁ + ε / 2) * ((b n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
          simpa using hb_div_n.const_mul (R₁ + ε / 2)
        have h03 : Tendsto (fun n : ℕ ↦ 2 * (1 / (b n : ℝ)) * ((b n : ℝ) / (n : ℝ)))
            atTop (𝓝 0) := by
          simpa using (h1_div_b.const_mul 2).mul hb_div_n
        simpa using ((tendsto_const_nhds.add h2_div_b).add h02).add h03
      have hlim2 : Tendsto (fun n : ℕ ↦ (R₂ + ε / 2) + 2 / (b n : ℝ) +
          (R₂ + ε / 2) * ((b n : ℝ) / (n : ℝ)) + 2 * (1 / (b n : ℝ)) * ((b n : ℝ) / (n : ℝ)))
          atTop (𝓝 (R₂ + ε / 2)) := by
        have h02 : Tendsto (fun n : ℕ ↦ (R₂ + ε / 2) * ((b n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
          simpa using hb_div_n.const_mul (R₂ + ε / 2)
        have h03 : Tendsto (fun n : ℕ ↦ 2 * (1 / (b n : ℝ)) * ((b n : ℝ) / (n : ℝ)))
            atTop (𝓝 0) := by
          simpa using (h1_div_b.const_mul 2).mul hb_div_n
        simpa using ((tendsto_const_nhds.add h2_div_b).add h02).add h03
      have hev1 := hlim1.eventually (gt_mem_nhds (show R₁ + ε / 2 < R₁ + ε by linarith))
      have hev2 := hlim2.eventually (gt_mem_nhds (show R₂ + ε / 2 < R₂ + ε by linarith))
      refine ((eventually_ge_atTop 1).and (hev1.and hev2)).mono fun n ⟨hn, hlt1, hlt2⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hb_pos : (0 : ℝ) < b n := Nat.cast_pos.mpr (hb_ge1 n)
      have hdiv_le : ((n / b n : ℕ) : ℝ) ≤ (n : ℝ) / (b n : ℝ) := by
        rw [le_div_iff₀ hb_pos]
        exact_mod_cast Nat.div_mul_le_self n (b n)
      have hk1_b_le : (k₁_b n : ℝ) ≤ (R₁ + ε / 2) * (b n : ℝ) + 2 := by
        dsimp [k₁_b]; rw [Nat.cast_add, Nat.cast_one]
        linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (R₁ + ε / 2) * (b n : ℝ))).le]
      have hk2_b_le : (k₂_b n : ℝ) ≤ (R₂ + ε / 2) * (b n : ℝ) + 2 := by
        dsimp [k₂_b]
        linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (R₂ + ε / 2) * (b n : ℝ))).le]
      constructor
      · calc
          (k₁ n : ℝ) = (((n / b n : ℕ) : ℝ) + 1) * (k₁_b n : ℝ) := by dsimp [k₁]; push_cast; ring
          _ ≤ ((n : ℝ) / (b n : ℝ) + 1) * ((R₁ + ε / 2) * (b n : ℝ) + 2) :=
              mul_le_mul (by linarith) hk1_b_le (Nat.cast_nonneg _) (by positivity)
          _ = (n : ℝ) * ((R₁ + ε / 2) + 2 / (b n : ℝ) +
                (R₁ + ε / 2) * ((b n : ℝ) / (n : ℝ)) +
                2 * (1 / (b n : ℝ)) * ((b n : ℝ) / (n : ℝ))) := by
              have hne_n : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hne_b : (b n : ℝ) ≠ 0 := hb_pos.ne'
              field_simp [hne_n, hne_b]; ring
          _ ≤ (n : ℝ) * (R₁ + ε) := mul_le_mul_of_nonneg_left hlt1.le hn_pos.le
      · calc
          (k₂ n : ℝ) = (((n / b n : ℕ) : ℝ) + 1) * (k₂_b n : ℝ) := by dsimp [k₂]; push_cast; ring
          _ ≤ ((n : ℝ) / (b n : ℝ) + 1) * ((R₂ + ε / 2) * (b n : ℝ) + 2) :=
              mul_le_mul (by linarith) hk2_b_le (Nat.cast_nonneg _) (by positivity)
          _ = (n : ℝ) * ((R₂ + ε / 2) + 2 / (b n : ℝ) +
                (R₂ + ε / 2) * ((b n : ℝ) / (n : ℝ)) +
                2 * (1 / (b n : ℝ)) * ((b n : ℝ) / (n : ℝ))) := by
              have hne_n : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hne_b : (b n : ℝ) ≠ 0 := hb_pos.ne'
              field_simp [hne_n, hne_b]; ring
          _ ≤ (n : ℝ) * (R₂ + ε) := mul_le_mul_of_nonneg_left hlt2.le hn_pos.le
    · -- 2. wcLocality(n) → ∞
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
        ((tendsto_natCast_atTop_atTop.comp hb_atTop).const_mul_atTop (show 0 < ε / 2 by linarith)) M
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hN_le : (M : ℝ) ≤ (ε / 2) * (b n : ℝ) := hN n ((le_max_left N 1).trans hn)
      have hwc_ge : (ε / 2) * (b n : ℝ) ≤ ((C n).wcLocality : ℝ) := by
        rw [hwc_eq n hn1, Nat.cast_add]
        dsimp [k₁_b, k₂_b]
        rw [Nat.cast_add, Nat.cast_one]
        have hb_nn : (0 : ℝ) ≤ b n := Nat.cast_nonneg (b n)
        have hceil_nn : (0 : ℝ) ≤ ⌈(R₂ + ε / 2) * (b n : ℝ)⌉₊ := Nat.cast_nonneg _
        nlinarith [Nat.le_ceil ((R₁ + ε / 2) * (b n : ℝ))]
      exact_mod_cast hN_le.trans hwc_ge
    · -- 3. wcLocality(n) / n → 0
      have hbound_lim : Tendsto (fun n : ℕ ↦ (R₁ + R₂ + ε + 3) * ((b n : ℝ) / (n : ℝ)))
          atTop (𝓝 0) := by
        simpa using hb_div_n.const_mul (R₁ + R₂ + ε + 3)
      refine squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) hbound_lim
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
      have hb_ge1_real : (1 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hb_ge1 n
      have hk1_b_le : (k₁_b n : ℝ) ≤ (R₁ + ε / 2) * (b n : ℝ) + 2 := by
        dsimp [k₁_b]; rw [Nat.cast_add, Nat.cast_one]
        linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (R₁ + ε / 2) * (b n : ℝ))).le]
      have hk2_b_le : (k₂_b n : ℝ) ≤ (R₂ + ε / 2) * (b n : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ (R₂ + ε / 2) * (b n : ℝ))).le
      have hwc_le : ((C n).wcLocality : ℝ) ≤ (R₁ + R₂ + ε + 3) * (b n : ℝ) := by
        rw [hwc_eq n hn, Nat.cast_add]; nlinarith
      calc ((C n).wcLocality : ℝ) / (n : ℝ)
          ≤ ((R₁ + R₂ + ε + 3) * (b n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hwc_le hn_pos.le
        _ = (R₁ + R₂ + ε + 3) * ((b n : ℝ) / (n : ℝ)) := by ring
    · -- 4. locErrorProb(n) → 0
      have hexp_lim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-E * (b n : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ -E * (b n : ℝ)) atTop atBot :=
          (tendsto_natCast_atTop_atTop.comp hb_atTop).const_mul_atTop_of_neg
            (neg_lt_zero.mpr hE_pos)
        exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp h1
      refine squeeze_zero_norm' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) hexp_lim
      have hnn : 0 ≤ (C n).locErrorProb p := by
        have h0 := (C n).coordErrorProb_le_locErrorProb p ⟨0, by omega⟩
        refine le_trans ?_ h0
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      rw [Real.norm_of_nonneg hnn]
      exact hloc_le n hn

end NaiveConcatenation

end Papers.arxiv_2204_07518

end
