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

public import Papers.arxiv_2204_07518.MultiSourceAchievability
public import Papers.arxiv_2204_07518.Concatenation

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Concrete Multi-Source Hierarchical Local Codes and Theorem 7 (, Section VI)

Completes Section VI (, lines 799–801) of *Random Access in Distributed
Source Coding* (`arXiv:2204.07518v1`) by instantiating the $k$-source hierarchical scheme on
concrete `MultiSourceBlockCode` and `LocalMultiSourceCode` objects:
- `sum_hierarchicalBitsNat_eq_multiProbedBitsNat`: relates per-source level-$\ell_d$ compressed bit
  counts `hierarchicalBitsNat` to `multiProbedBitsNat`.
- `multiBlockToLocalCode`, `multiLiftRefineLocalCode`, and
  `exists_multi_hierarchical_multilevel_local_codes`: constructs by induction across levels
  $\ell_{\max} \ge 0$ a level-$\ell_{\max}$ `MultiSourceBlockCode` together with a family of
  `LocalMultiSourceCode` decoders for all $\ell_d \le \ell_{\max}$ sharing the **exact same
  level-$\ell_{\max}$ encoders**.
- `concatMultiSubblockCode`, `concatLocalMultiSubblockCode`,
  `naiveConcatenationGeneralMultiCode`, and `naiveConcatenationGeneralMultiLocalCode`: extends the
  level-$\ell_{\max}$ multi-source hierarchical code to arbitrary blocklengths $n \ge N_0$.
- **Theorem 7** (`thm_ext3_achievability_multisource` and
  `thm_ext3_achievability_multisource_of_slack`, , Section VI, lines 798–801):
  for any rate tuple $(R_1, \dots, R_k)$ in the interior of the multi-source Slepian–Wolf rate
  region (or in the closed region with any rate slack $\delta > 0$), there exist fixed encoders at
  rates $\le R_j$ (resp. $\le R_j + \delta$) such that for every $1 > \eta \ge 2^{-2^{c' \log_2 n}}$
  specified at the decoder, the local decoder achieves
  $r^{\mathrm{wc}} \le (\log_2(1/\eta) + 2)^{C_2} = \mathrm{poly}(\log(1/\eta))$ and
  $P_e^{(\mathrm{loc})} \le \eta$.
-/

@[expose] public section

noncomputable section

open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_07518

section MultiSourceLocalHierarchical

/-- Sum of per-source compressed bit counts up to level $\ell_d$ equals `multiProbedBitsNat`. -/
theorem sum_hierarchicalBitsNat_eq_multiProbedBitsNat {k : ℕ} (R : Fin k → ℝ) (ε₀ β : ℝ)
    (cardX : Fin k → ℕ) {b₀ : ℕ} (hb₀ : 1 ≤ b₀) (ℓ_d : ℕ) :
    (∑ j : Fin k, hierarchicalBitsNat (R j) ε₀ β (cardX j) b₀ ℓ_d) =
      multiProbedBitsNat k R ε₀ β cardX b₀ ℓ_d := by
  induction ℓ_d with
  | zero =>
    rw [multiProbedBitsNat_def]
    simp only [hierarchicalBitsNat_zero, blockLen_zero, Nat.div_self hb₀, one_mul,
      Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero]
  | succ ℓ ih =>
    have hrec : multiProbedBitsNat k R ε₀ β cardX b₀ (ℓ + 1) =
        subBlocks b₀ (ℓ + 1) * multiProbedBitsNat k R ε₀ β cardX b₀ ℓ +
          ∑ j : Fin k, kLevel ε₀ β (cardX j) b₀ (ℓ + 1) := by
      rw [multiProbedBitsNat_def, multiProbedBitsNat_def,
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 ℓ),
        Nat.div_self (blockLen_pos hb₀ (ℓ + 1)), one_mul]
      have h0 : blockLen b₀ (ℓ + 1) / b₀ = subBlocks b₀ (ℓ + 1) * (blockLen b₀ ℓ / b₀) := by
        rw [blockLen_succ, Nat.mul_div_assoc _ (b₀_dvd_blockLen b₀ ℓ)]
      have hsum : (∑ m ∈ Finset.Icc 1 ℓ,
          blockLen b₀ (ℓ + 1) / blockLen b₀ m * ∑ j : Fin k, kLevel ε₀ β (cardX j) b₀ m) =
          subBlocks b₀ (ℓ + 1) * ∑ m ∈ Finset.Icc 1 ℓ,
            blockLen b₀ ℓ / blockLen b₀ m * ∑ j : Fin k, kLevel ε₀ β (cardX j) b₀ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [blockLen_succ,
          Nat.mul_div_assoc _ (blockLen_dvd_blockLen b₀ (Finset.mem_Icc.mp hm).2), mul_assoc]
      rw [h0, hsum]; ring
    rw [hrec, ← ih]
    simp only [hierarchicalBitsNat_succ, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Views a `MultiSourceBlockCode` as a `LocalMultiSourceCode` probing all codeword bits. -/
def multiBlockToLocalCode {k : ℕ} {𝒳 : Fin k → Type*} {n : ℕ} {kBits : Fin k → ℕ}
    (C : MultiSourceBlockCode 𝒳 n kBits) : LocalMultiSourceCode 𝒳 n kBits where
  enc := C.enc
  I _ _ := Finset.univ
  locDec i bits := C.dec (fun j idx ↦ bits j ⟨idx, Finset.mem_univ idx⟩) i

/-- Worst-case locality of `multiBlockToLocalCode C` equals `∑ j, kBits j` when `1 ≤ n`. -/
theorem multiBlockToLocalCode_wcLocality_eq {k : ℕ} {𝒳 : Fin k → Type*} {n : ℕ}
    {kBits : Fin k → ℕ} (hn : 1 ≤ n) (C : MultiSourceBlockCode 𝒳 n kBits) :
    (multiBlockToLocalCode C).wcLocality = ∑ j : Fin k, kBits j := by
  have hdeg : ∀ i : Fin n, (multiBlockToLocalCode C).probeDegree i = ∑ j : Fin k, kBits j :=
    fun i ↦ by simp [LocalMultiSourceCode.probeDegree_def, multiBlockToLocalCode]
  refine le_antisymm (Finset.sup_le fun i _ ↦ (hdeg i).le) ?_
  let i₀ : Fin n := ⟨0, hn⟩
  exact (hdeg i₀).symm.le.trans ((multiBlockToLocalCode C).probeDegree_le_wcLocality i₀)

/-- Local error probability of `multiBlockToLocalCode C` is at most `C.blockErrorProb p`. -/
theorem multiBlockToLocalCode_locErrorProb_le {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    {n : ℕ} {kBits : Fin k → ℕ} (C : MultiSourceBlockCode 𝒳 n kBits)
    (p : PMF (∀ j : Fin k, 𝒳 j)) :
    (multiBlockToLocalCode C).locErrorProb p ≤ C.blockErrorProb p := by
  classical
  have hcoord : ∀ i : Fin n,
      (multiBlockToLocalCode C).coordErrorProb p i ≤ C.blockErrorProb p := by
    intro i
    rw [LocalMultiSourceCode.coordErrorProb_def, MultiSourceBlockCode.blockErrorProb_def]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases herr : (multiBlockToLocalCode C).estimate x i = x i
    · simp only [ne_eq, herr, not_true_eq_false, ↓reduceIte]
      split_ifs <;> positivity
    · have hblk : C.dec (fun j ↦ C.enc j (fun t ↦ x t j)) ≠ x :=
        fun h ↦ herr (congrFun h i)
      simp only [ne_eq, herr, hblk, not_false_eq_true, ↓reduceIte, le_rfl]
  rw [LocalMultiSourceCode.locErrorProb_def]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ ↦ hcoord i
  · rw [MultiSourceBlockCode.blockErrorProb_def]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma splitHashBitsEquiv_symm_embedSubBit' (b k_prev k_cur : ℕ)
    (uSub : Fin b → (Fin k_prev → Bool)) (uHash : Fin k_cur → Bool)
    (s : Fin b) (r : Fin k_prev) :
    (splitHashBitsEquiv b k_prev k_cur).symm (uSub, uHash) (embedSubBit b k_prev k_cur s r) =
      uSub s r :=
  splitHashBitsEquiv_symm_embedSubBit b k_prev k_cur uSub uHash s r

private lemma pmf_pi_multiSubBlockEquiv_symm' {k : ℕ} {𝒳 : Fin k → Type*}
    (p : PMF (∀ j : Fin k, 𝒳 j)) (b n_prev : ℕ) (w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j)) :
    (PMF.pi (fun _ : Fin (b * n_prev) ↦ p) ((multiSubBlockEquiv 𝒳 b n_prev).symm w)).toReal =
      ∏ s : Fin b, (PMF.pi (fun _ : Fin n_prev ↦ p) (w s)).toReal := by
  rw [PMF.pi_apply, ENNReal.toReal_prod, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [multiSubBlockEquiv_symm_apply, Equiv.symm_apply_apply]

private lemma multiSubBlockEquiv_proj' {k b n_prev : ℕ} {𝒳 : Fin k → Type*}
    (x : Fin (b * n_prev) → ∀ j : Fin k, 𝒳 j) (j : Fin k) :
    subBlockEquiv b n_prev (𝒳 j) (fun i ↦ x i j) =
      fun s a ↦ multiSubBlockEquiv 𝒳 b n_prev x s a j := by
  ext s a; rw [subBlockEquiv_apply, multiSubBlockEquiv_apply]

/-- Lifts a level-$(\ell-1)$ local multi-source code `L_prev` through one step of
`multiRefineBlockCode`, sharing the exact level-$\ell$ encoders while probing only the sub-block
bits corresponding to the sub-block containing `i`. -/
def multiLiftRefineLocalCode {k : ℕ} {𝒳 : Fin k → Type*} {b n_prev : ℕ}
    {kPrev kCur : Fin k → ℕ} (L_prev : LocalMultiSourceCode 𝒳 n_prev kPrev)
    (h : ∀ j : Fin k, (Fin b → (Fin n_prev → 𝒳 j)) → (Fin (kCur j) → Bool)) :
    LocalMultiSourceCode 𝒳 (b * n_prev) (fun j ↦ b * kPrev j + kCur j) where
  enc j x :=
    let xSub := subBlockEquiv b n_prev (𝒳 j) x
    (splitHashBitsEquiv b (kPrev j) (kCur j)).symm (fun s ↦ L_prev.enc j (xSub s), h j xSub)
  I i j :=
    let sa := finProdFinEquiv.symm i
    (L_prev.I sa.2 j).image (embedSubBit b (kPrev j) (kCur j) sa.1)
  locDec i bits :=
    let sa := finProdFinEquiv.symm i
    L_prev.locDec sa.2 fun j r ↦
      bits j ⟨embedSubBit b (kPrev j) (kCur j) sa.1 r.1, Finset.mem_image_of_mem _ r.2⟩

private lemma multiLiftRefineLocalCode_probeDegree {k : ℕ} {𝒳 : Fin k → Type*} {b n_prev : ℕ}
    {kPrev kCur : Fin k → ℕ} (L_prev : LocalMultiSourceCode 𝒳 n_prev kPrev)
    (h : ∀ j : Fin k, (Fin b → (Fin n_prev → 𝒳 j)) → (Fin (kCur j) → Bool))
    (i : Fin (b * n_prev)) :
    (multiLiftRefineLocalCode L_prev h).probeDegree i =
      L_prev.probeDegree (finProdFinEquiv.symm i).2 := by
  rw [LocalMultiSourceCode.probeDegree_def, LocalMultiSourceCode.probeDegree_def]
  dsimp [multiLiftRefineLocalCode]
  refine Finset.sum_congr rfl fun j _ ↦
    Finset.card_image_of_injective _ (embedSubBit_injective _ _ _ _)

private lemma multiLiftRefineLocalCode_wcLocality_eq {k : ℕ} {𝒳 : Fin k → Type*}
    {b n_prev : ℕ} {kPrev kCur : Fin k → ℕ} (hb : 1 ≤ b)
    (L_prev : LocalMultiSourceCode 𝒳 n_prev kPrev)
    (h : ∀ j : Fin k, (Fin b → (Fin n_prev → 𝒳 j)) → (Fin (kCur j) → Bool)) :
    (multiLiftRefineLocalCode L_prev h).wcLocality = L_prev.wcLocality := by
  refine le_antisymm
    (Finset.sup_le fun i _ ↦ (multiLiftRefineLocalCode_probeDegree L_prev h i).le.trans
      (L_prev.probeDegree_le_wcLocality _)) ?_
  refine Finset.sup_le fun a _ ↦ ?_
  let s₀ : Fin b := ⟨0, hb⟩
  let i := finProdFinEquiv (s₀, a)
  have hdeg := multiLiftRefineLocalCode_probeDegree L_prev h i
  simp only [i, Equiv.symm_apply_apply] at hdeg
  exact hdeg.symm.le.trans ((multiLiftRefineLocalCode L_prev h).probeDegree_le_wcLocality i)

private lemma sum_multiSubBlockEquiv_coord_indicator {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) {b n_prev : ℕ} (s₀ : Fin b)
    (P : (Fin n_prev → ∀ j : Fin k, 𝒳 j) → Prop) [DecidablePred P] :
    (∑ x : Fin (b * n_prev) → ∀ j : Fin k, 𝒳 j,
      if P (multiSubBlockEquiv 𝒳 b n_prev x s₀) then
        (PMF.pi (fun _ : Fin (b * n_prev) ↦ p) x).toReal else 0) =
    ∑ z : Fin n_prev → ∀ j : Fin k, 𝒳 j,
      if P z then (PMF.pi (fun _ : Fin n_prev ↦ p) z).toReal else 0 := by
  let Q := PMF.pi (fun _ : Fin n_prev ↦ p)
  have hQ_sum : (∑ z : Fin n_prev → ∀ j : Fin k, 𝒳 j, (Q z).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun z _ ↦ Q.apply_ne_top z)]
    have htsum := Q.tsum_coe
    rw [tsum_fintype] at htsum
    rw [htsum, ENNReal.toReal_one]
  rw [← (multiSubBlockEquiv 𝒳 b n_prev).symm.sum_comp]
  simp_rw [Equiv.apply_symm_apply, pmf_pi_multiSubBlockEquiv_symm']
  have hpt : ∀ w : Fin b → (Fin n_prev → ∀ j : Fin k, 𝒳 j),
      (if P (w s₀) then ∏ s : Fin b, (Q (w s)).toReal else 0) =
      ∏ s : Fin b,
        (if s = s₀ then (if P (w s) then (Q (w s)).toReal else 0) else (Q (w s)).toReal) :=
    fun w ↦ by
      by_cases hP : P (w s₀)
      · simp only [hP, ↓reduceIte]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        by_cases hs : s = s₀
        · subst hs; simp [hP]
        · simp [hs]
      · simp only [hP, ↓reduceIte]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
        simp [hP]
  rw [Finset.sum_congr rfl fun w _ ↦ hpt w]
  rw [← Fintype.prod_sum (fun (s : Fin b) (z : Fin n_prev → ∀ j : Fin k, 𝒳 j) ↦
    if s = s₀ then (if P z then (Q z).toReal else 0) else (Q z).toReal)]
  have hfactor : ∀ s : Fin b,
      (∑ z : Fin n_prev → ∀ j : Fin k, 𝒳 j,
        if s = s₀ then (if P z then (Q z).toReal else 0) else (Q z).toReal) =
      if s = s₀ then ∑ z : Fin n_prev → ∀ j : Fin k, 𝒳 j, (if P z then (Q z).toReal else 0)
      else 1 := fun s ↦ by
    by_cases hs : s = s₀
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]; exact hQ_sum
  simp_rw [hfactor]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

private lemma multiLiftRefineLocalCode_locErrorProb_le {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] {b n_prev : ℕ} {kPrev kCur : Fin k → ℕ}
    (L_prev : LocalMultiSourceCode 𝒳 n_prev kPrev)
    (h : ∀ j : Fin k, (Fin b → (Fin n_prev → 𝒳 j)) → (Fin (kCur j) → Bool))
    (p : PMF (∀ j : Fin k, 𝒳 j)) :
    (multiLiftRefineLocalCode L_prev h).locErrorProb p ≤ L_prev.locErrorProb p := by
  classical
  have hcoord : ∀ i : Fin (b * n_prev),
      (multiLiftRefineLocalCode L_prev h).coordErrorProb p i ≤ L_prev.locErrorProb p := by
    intro i
    let sa := finProdFinEquiv.symm i
    have hest : ∀ x : Fin (b * n_prev) → ∀ j : Fin k, 𝒳 j,
        ((multiLiftRefineLocalCode L_prev h).estimate x i ≠ x i) ↔
          (L_prev.estimate (multiSubBlockEquiv 𝒳 b n_prev x sa.1) sa.2 ≠
            multiSubBlockEquiv 𝒳 b n_prev x sa.1 sa.2) := fun x ↦ by
      have h1 : (multiLiftRefineLocalCode L_prev h).estimate x i =
          L_prev.estimate (multiSubBlockEquiv 𝒳 b n_prev x sa.1) sa.2 := by
        rw [LocalMultiSourceCode.estimate_def, LocalMultiSourceCode.estimate_def]
        dsimp [multiLiftRefineLocalCode, sa]
        simp only [splitHashBitsEquiv_symm_embedSubBit', multiSubBlockEquiv_proj']
      have h2 : x i = multiSubBlockEquiv 𝒳 b n_prev x sa.1 sa.2 := by
        rw [multiSubBlockEquiv_apply]; dsimp [sa]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
      rw [h1, h2]
    rw [LocalMultiSourceCode.coordErrorProb_def]
    simp_rw [hest]
    rw [sum_multiSubBlockEquiv_coord_indicator p sa.1
      (fun z ↦ L_prev.estimate z sa.2 ≠ z sa.2), ← L_prev.coordErrorProb_def p sa.2]
    exact L_prev.coordErrorProb_le_locErrorProb p sa.2
  rw [LocalMultiSourceCode.locErrorProb_def]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ ↦ hcoord i
  · rw [LocalMultiSourceCode.locErrorProb_def]
    split_ifs with hne_prev
    · obtain ⟨a₀, ha₀⟩ := hne_prev
      refine le_trans ?_ (Finset.le_sup' (f := L_prev.coordErrorProb p) ha₀)
      rw [LocalMultiSourceCode.coordErrorProb_def]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · exact le_rfl

private def multiCastBlockLen {k : ℕ} {𝒳 : Fin k → Type*} {n₁ n₂ : ℕ} {kBits : Fin k → ℕ}
    (h : n₁ = n₂) (C : MultiSourceBlockCode 𝒳 n₁ kBits) : MultiSourceBlockCode 𝒳 n₂ kBits :=
  h ▸ C

private lemma multiCastBlockLen_blockErrorProb {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    {n₁ n₂ : ℕ} {kBits : Fin k → ℕ} (h : n₁ = n₂) (C : MultiSourceBlockCode 𝒳 n₁ kBits)
    (p : PMF (∀ j : Fin k, 𝒳 j)) :
    (multiCastBlockLen h C).blockErrorProb p = C.blockErrorProb p := by
  subst h; rfl

private def multiCastLocalBlockLen {k : ℕ} {𝒳 : Fin k → Type*} {n₁ n₂ : ℕ}
    {kBits : Fin k → ℕ} (h : n₁ = n₂) (L : LocalMultiSourceCode 𝒳 n₁ kBits) :
    LocalMultiSourceCode 𝒳 n₂ kBits :=
  h ▸ L

private lemma multiCastLocalBlockLen_enc {k : ℕ} {𝒳 : Fin k → Type*} {n₁ n₂ : ℕ}
    {kBits : Fin k → ℕ} (h : n₁ = n₂) (L : LocalMultiSourceCode 𝒳 n₁ kBits)
    (C : MultiSourceBlockCode 𝒳 n₁ kBits) (henc : L.enc = C.enc) :
    (multiCastLocalBlockLen h L).enc = (multiCastBlockLen h C).enc := by
  subst h; exact henc

private lemma multiCastLocalBlockLen_wcLocality {k : ℕ} {𝒳 : Fin k → Type*} {n₁ n₂ : ℕ}
    {kBits : Fin k → ℕ} (h : n₁ = n₂) (L : LocalMultiSourceCode 𝒳 n₁ kBits) :
    (multiCastLocalBlockLen h L).wcLocality = L.wcLocality := by
  subst h; rfl

private lemma multiCastLocalBlockLen_locErrorProb {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] {n₁ n₂ : ℕ} {kBits : Fin k → ℕ} (h : n₁ = n₂)
    (L : LocalMultiSourceCode 𝒳 n₁ kBits) (p : PMF (∀ j : Fin k, 𝒳 j)) :
    (multiCastLocalBlockLen h L).locErrorProb p = L.locErrorProb p := by
  subst h; rfl

/-- **Constructive Multi-Level $k$-Source Hierarchical Block and Local Code Existence across Levels
$\ell_{\max} \ge 0$** (Section VI, line 798):
For every maximum hierarchy level $\ell_{\max} \in \mathbb{N}$, there exists a level-$\ell_{\max}$
`MultiSourceBlockCode` `C_max` at blocklength `blockLen b₀ ℓ_max` such that for **every** target
decoding level $\ell_d \le \ell_{\max}$, there exists a `LocalMultiSourceCode` `L_d` with the
**exact same encoders** `L_d.enc = C_max.enc`, worst-case locality
`L_d.wcLocality = multiProbedBitsNat k R ε₀ β ... b₀ ℓ_d`, and local decoding error probability
$$L_d.\mathrm{locErrorProb}(p) \le 2^{-\beta (\varepsilon_0 b_0)^{\ell_d+1} 2^{\ell_d^2}}.$$ -/
theorem exists_multi_hierarchical_multilevel_local_codes {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j))
    {R : Fin k → ℝ} {ε₀ β : ℝ} {b₀ m : ℕ}
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) (hβ : (k : ℝ) + 1 ≤ β) (hb₀ : 1 ≤ b₀) (hm : 1 ≤ m)
    (hm_le_b₀ : m ≤ b₀) (hεb_eq : ε₀ * (b₀ : ℝ) = (m : ℝ))
    (hβ_large : 2 * (1 + 2 / ε₀) ≤ β * (ε₀ * (b₀ : ℝ)))
    (C₀ : MultiSourceBlockCode 𝒳 b₀ (fun j ↦ kZero (R j) ε₀ b₀))
    (hC₀ : C₀.blockErrorProb p ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ))))
    (ℓ_max : ℕ) :
    ∃ C_max : MultiSourceBlockCode 𝒳 (blockLen b₀ ℓ_max)
        (fun j ↦ hierarchicalBitsNat (R j) ε₀ β (Fintype.card (𝒳 j)) b₀ ℓ_max),
      C_max.blockErrorProb p ≤
        (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_max + 1) * (2 : ℝ) ^ (ℓ_max ^ 2)) ∧
      ∀ ℓ_d : ℕ, ℓ_d ≤ ℓ_max →
        ∃ L_d : LocalMultiSourceCode 𝒳 (blockLen b₀ ℓ_max)
            (fun j ↦ hierarchicalBitsNat (R j) ε₀ β (Fintype.card (𝒳 j)) b₀ ℓ_max),
          L_d.enc = C_max.enc ∧
          L_d.wcLocality =
            multiProbedBitsNat k R ε₀ β (fun j ↦ Fintype.card (𝒳 j)) b₀ ℓ_d ∧
          L_d.locErrorProb p ≤
            (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) := by
  classical
  have hεb : 1 ≤ ε₀ * (b₀ : ℝ) := by rw [hεb_eq]; exact Nat.one_le_cast.mpr hm
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have hcardX : ∀ j : Fin k, 1 ≤ Fintype.card (𝒳 j) := fun j ↦
    Finset.card_pos.mpr ⟨x₀ j, Finset.mem_univ (x₀ j)⟩
  induction ℓ_max with
  | zero =>
    let C_z := multiCastBlockLen (blockLen_zero b₀).symm C₀
    have hC_z : C_z.blockErrorProb p ≤
        (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (0 + 1) * (2 : ℝ) ^ (0 ^ 2)) :=
      (multiCastBlockLen_blockErrorProb (blockLen_zero b₀).symm C₀ p).trans_le
        (by simpa using hC₀)
    refine ⟨C_z, hC_z, fun ℓ_d hℓ_d ↦ ?_⟩
    obtain rfl : ℓ_d = 0 := Nat.eq_zero_of_le_zero hℓ_d
    refine ⟨multiBlockToLocalCode C_z, rfl,
      (multiBlockToLocalCode_wcLocality_eq (blockLen_pos hb₀ 0) C_z).trans
        (sum_hierarchicalBitsNat_eq_multiProbedBitsNat R ε₀ β (fun j ↦ Fintype.card (𝒳 j)) hb₀ 0),
      (multiBlockToLocalCode_locErrorProb_le C_z p).trans hC_z⟩
  | succ l ih =>
    obtain ⟨C_prev, hC_prev, hL_prev⟩ := ih
    let ℓ := l + 1
    have hℓ : 1 ≤ ℓ := Nat.le_add_left 1 l
    let t_ℓ : ℕ := m * 8 ^ ℓ
    have ht_pos : 1 ≤ t_ℓ := Nat.mul_pos hm (Nat.pow_pos (by decide))
    have ht_le_b : t_ℓ ≤ subBlocks b₀ ℓ := by
      dsimp [t_ℓ]; rw [subBlocks_def, mul_comm (16 ^ ℓ) b₀]
      exact Nat.mul_le_mul hm_le_b₀ (Nat.pow_le_pow_left (by decide) ℓ)
    have ht_eq : (t_ℓ : ℝ) = epsLevel ε₀ ℓ * (subBlocks b₀ ℓ : ℝ) := by
      rw [epsLevel_mul_subBlocks, hεb_eq]; dsimp [t_ℓ]; push_cast; rfl
    obtain ⟨h, xDef, href⟩ := exists_multiRefineBlockCode_le
      (kCur := fun j ↦ kLevel ε₀ β (Fintype.card (𝒳 j)) b₀ ℓ) ht_le_b C_prev p
    have hblk_rec : subBlocks b₀ ℓ * blockLen b₀ l = blockLen b₀ ℓ := (blockLen_succ b₀ l).symm
    have ht_blk_eq : ((t_ℓ * blockLen b₀ l : ℕ) : ℝ) = epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ) := by
      push_cast; rw [ht_eq, mul_assoc, ← Nat.cast_mul, hblk_rec]
    have hpowX : ∀ j : Fin k,
        ((Fintype.card (𝒳 j) : ℝ) ^ blockLen b₀ l) ^ t_ℓ =
          (Fintype.card (𝒳 j) : ℝ) ^ (epsLevel ε₀ ℓ * (blockLen b₀ ℓ : ℝ)) := fun j ↦ by
      rw [← pow_mul, mul_comm (blockLen b₀ l) t_ℓ, ← Real.rpow_natCast, ht_blk_eq]
    simp_rw [hpowX] at href
    have hPe_prev_nn : 0 ≤ C_prev.blockErrorProb p := by
      rw [MultiSourceBlockCode.blockErrorProb_def]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hstep := lemma_multi_ach_pe_step hℓ hε₀ hε₀_le hβ hb₀ hεb hβ_large hcardX
      ht_pos ht_eq hPe_prev_nn (by simpa [ℓ] using hC_prev)
    let C_cur := multiRefineBlockCode C_prev h t_ℓ xDef
    let C_next := multiCastBlockLen hblk_rec C_cur
    have hC_next : C_next.blockErrorProb p ≤
        (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ + 1) * (2 : ℝ) ^ (ℓ ^ 2)) :=
      (multiCastBlockLen_blockErrorProb hblk_rec C_cur p).trans_le (href.trans hstep)
    refine ⟨C_next, hC_next, fun ℓ_d hℓ_d ↦ ?_⟩
    rcases Nat.of_le_succ hℓ_d with hle | rfl
    · obtain ⟨L_prev, henc, hwc, hloc⟩ := hL_prev ℓ_d hle
      let L_cur := multiLiftRefineLocalCode L_prev h
      let L_next := multiCastLocalBlockLen hblk_rec L_cur
      have henc_cur : L_cur.enc = C_cur.enc := by
        dsimp [L_cur, C_cur, multiLiftRefineLocalCode]; rw [multiRefineBlockCode_enc_def, henc]
      refine ⟨L_next,
        multiCastLocalBlockLen_enc hblk_rec L_cur C_cur henc_cur,
        (multiCastLocalBlockLen_wcLocality hblk_rec L_cur).trans
          ((multiLiftRefineLocalCode_wcLocality_eq (subBlocks_pos hb₀ ℓ) L_prev h).trans hwc),
        (multiCastLocalBlockLen_locErrorProb hblk_rec L_cur p).trans_le
          ((multiLiftRefineLocalCode_locErrorProb_le L_prev h p).trans hloc)⟩
    · refine ⟨multiBlockToLocalCode C_next, rfl,
        (multiBlockToLocalCode_wcLocality_eq (blockLen_pos hb₀ ℓ) C_next).trans
          (sum_hierarchicalBitsNat_eq_multiProbedBitsNat R ε₀ β
            (fun j ↦ Fintype.card (𝒳 j)) hb₀ ℓ),
        (multiBlockToLocalCode_locErrorProb_le C_next p).trans hC_next⟩

/-- General multi-source sub-block concatenation local code. -/
def concatMultiSubblockCode {k n b m : ℕ} {𝒳 : Fin k → Type*} {kB : Fin k → ℕ}
    (offset : Fin m → ℕ) (hoff : ∀ J : Fin m, offset J + b ≤ n)
    (blk : Fin n → Fin m) (pos : Fin n → Fin b) (C_b : MultiSourceBlockCode 𝒳 b kB) :
    LocalMultiSourceCode 𝒳 n (fun j ↦ m * kB j) where
  enc j x idx :=
    let (J, r) := finProdFinEquiv.symm idx
    C_b.enc j (fun u : Fin b ↦ x ⟨offset J + u.1, by have := hoff J; omega⟩) r
  I i j := Finset.univ.image fun r : Fin (kB j) ↦ finProdFinEquiv (blk i, r)
  locDec i bits :=
    C_b.dec
      (fun j r ↦
        bits j ⟨finProdFinEquiv (blk i, r), Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
      (pos i)

/-- General multi-source sub-block concatenation preserving local decoders `L_b`. -/
def concatLocalMultiSubblockCode {k n b m : ℕ} {𝒳 : Fin k → Type*} {kB : Fin k → ℕ}
    (offset : Fin m → ℕ) (hoff : ∀ J : Fin m, offset J + b ≤ n)
    (blk : Fin n → Fin m) (pos : Fin n → Fin b) (L_b : LocalMultiSourceCode 𝒳 b kB) :
    LocalMultiSourceCode 𝒳 n (fun j ↦ m * kB j) where
  enc j x idx :=
    let (J, r) := finProdFinEquiv.symm idx
    L_b.enc j (fun u : Fin b ↦ x ⟨offset J + u.1, by have := hoff J; omega⟩) r
  I i j := (L_b.I (pos i) j).image fun r : Fin (kB j) ↦ finProdFinEquiv (blk i, r)
  locDec i bits :=
    L_b.locDec (pos i)
      (fun j r ↦
        bits j ⟨finProdFinEquiv (blk i, r.1), Finset.mem_image_of_mem _ r.2⟩)

private lemma concatLocalMultiSubblockCode_probeDegree_eq {k n b m : ℕ} {𝒳 : Fin k → Type*}
    {kB : Fin k → ℕ} (offset : Fin m → ℕ) (hoff : ∀ J : Fin m, offset J + b ≤ n)
    (blk : Fin n → Fin m) (pos : Fin n → Fin b) (L_b : LocalMultiSourceCode 𝒳 b kB) (i : Fin n) :
    (concatLocalMultiSubblockCode offset hoff blk pos L_b).probeDegree i =
      L_b.probeDegree (pos i) := by
  rw [LocalMultiSourceCode.probeDegree_def, LocalMultiSourceCode.probeDegree_def]
  dsimp [concatLocalMultiSubblockCode]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦ ?_
  exact (Prod.mk.inj (finProdFinEquiv.injective h)).2

private lemma concatLocalMultiSubblockCode_wcLocality_eq {k n b m : ℕ} {𝒳 : Fin k → Type*}
    {kB : Fin k → ℕ} (offset : Fin m → ℕ) (hoff : ∀ J : Fin m, offset J + b ≤ n)
    (blk : Fin n → Fin m) (pos : Fin n → Fin b) (hpos : Function.Surjective pos)
    (L_b : LocalMultiSourceCode 𝒳 b kB) :
    (concatLocalMultiSubblockCode offset hoff blk pos L_b).wcLocality = L_b.wcLocality := by
  refine le_antisymm
    (Finset.sup_le fun i _ ↦
      (concatLocalMultiSubblockCode_probeDegree_eq offset hoff blk pos L_b i).le.trans
        (L_b.probeDegree_le_wcLocality (pos i))) ?_
  refine Finset.sup_le fun u _ ↦ ?_
  obtain ⟨i, rfl⟩ := hpos u
  exact (concatLocalMultiSubblockCode_probeDegree_eq offset hoff blk pos L_b i).symm.le.trans
    ((concatLocalMultiSubblockCode offset hoff blk pos L_b).probeDegree_le_wcLocality i)

private lemma concatLocalMultiSubblockCode_locErrorProb_le {k n b m : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] {kB : Fin k → ℕ} (offset : Fin m → ℕ)
    (hoff : ∀ J : Fin m, offset J + b ≤ n) (blk : Fin n → Fin m) (pos : Fin n → Fin b)
    (hcov : ∀ i : Fin n, offset (blk i) + (pos i).1 = i.1)
    (L_b : LocalMultiSourceCode 𝒳 b kB) (p : PMF (∀ j : Fin k, 𝒳 j)) :
    (concatLocalMultiSubblockCode offset hoff blk pos L_b).locErrorProb p ≤ L_b.locErrorProb p := by
  classical
  have hcoord : ∀ i : Fin n,
      (concatLocalMultiSubblockCode offset hoff blk pos L_b).coordErrorProb p i ≤
        L_b.locErrorProb p := by
    intro i
    let J := blk i
    have hest : ∀ x : Fin n → ∀ j : Fin k, 𝒳 j,
        ((concatLocalMultiSubblockCode offset hoff blk pos L_b).estimate x i ≠ x i) ↔
          (L_b.estimate (fun u : Fin b ↦ x ⟨offset J + u.1, by have := hoff J; omega⟩) (pos i) ≠
            (fun u : Fin b ↦ x ⟨offset J + u.1, by have := hoff J; omega⟩) (pos i)) :=
      fun x ↦ by
        rw [LocalMultiSourceCode.estimate_def, LocalMultiSourceCode.estimate_def]
        dsimp [concatLocalMultiSubblockCode]
        simp only [Equiv.symm_apply_apply]
        have hx_eq : x ⟨offset J + (pos i).1, by have := hoff J; omega⟩ = x i := by
          congr 1; ext; exact hcov i
        rw [hx_eq]
    rw [LocalMultiSourceCode.coordErrorProb_def]
    have hsum :
        (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
          if (concatLocalMultiSubblockCode offset hoff blk pos L_b).estimate x i ≠ x i then
            (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) =
        L_b.coordErrorProb p (pos i) := by
      simp_rw [hest]
      exact (sum_pi_subblock_indicator p (hoff J) fun w : Fin b → ∀ j : Fin k, 𝒳 j ↦
        L_b.estimate w (pos i) ≠ w (pos i)).trans (L_b.coordErrorProb_def p (pos i)).symm
    rw [hsum]
    exact L_b.coordErrorProb_le_locErrorProb p (pos i)
  rw [LocalMultiSourceCode.locErrorProb_def]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ ↦ hcoord i
  · rw [LocalMultiSourceCode.locErrorProb_def]
    split_ifs with hne_b
    · obtain ⟨u₀, hu₀⟩ := hne_b
      refine le_trans ?_ (Finset.le_sup' (f := L_b.coordErrorProb p) hu₀)
      rw [LocalMultiSourceCode.coordErrorProb_def]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · exact le_rfl

/-- General-blocklength concatenation of a multi-source block code for `1 ≤ b ≤ n`. -/
def naiveConcatenationGeneralMultiCode {k : ℕ} {𝒳 : Fin k → Type*} (n b : ℕ) {kB : Fin k → ℕ}
    (hb : 1 ≤ b) (hbn : b ≤ n) (C_b : MultiSourceBlockCode 𝒳 b kB) :
    LocalMultiSourceCode 𝒳 n (fun j ↦ (n / b + 1) * kB j) :=
  concatMultiSubblockCode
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

/-- General-blocklength concatenation of a local multi-source code for `1 ≤ b ≤ n`. -/
def naiveConcatenationGeneralMultiLocalCode {k : ℕ} {𝒳 : Fin k → Type*} (n b : ℕ)
    {kB : Fin k → ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (L_b : LocalMultiSourceCode 𝒳 b kB) :
    LocalMultiSourceCode 𝒳 n (fun j ↦ (n / b + 1) * kB j) :=
  concatLocalMultiSubblockCode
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

theorem naiveConcatenationGeneralMultiLocalCode_enc_eq {k n b : ℕ} {𝒳 : Fin k → Type*}
    {kB : Fin k → ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (L_b : LocalMultiSourceCode 𝒳 b kB) (C_b : MultiSourceBlockCode 𝒳 b kB)
    (h : L_b.enc = C_b.enc) :
    (naiveConcatenationGeneralMultiLocalCode n b hb hbn L_b).enc =
      (naiveConcatenationGeneralMultiCode n b hb hbn C_b).enc := by
  ext j x idx
  dsimp [naiveConcatenationGeneralMultiLocalCode, naiveConcatenationGeneralMultiCode,
    concatLocalMultiSubblockCode, concatMultiSubblockCode]
  rw [h]

theorem naiveConcatenationGeneralMultiLocalCode_wcLocality_eq {k n b : ℕ} {𝒳 : Fin k → Type*}
    {kB : Fin k → ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (L_b : LocalMultiSourceCode 𝒳 b kB) :
    (naiveConcatenationGeneralMultiLocalCode n b hb hbn L_b).wcLocality = L_b.wcLocality := by
  refine concatLocalMultiSubblockCode_wcLocality_eq _ _ _ _ (fun u ↦ ?_) L_b
  have h1 : 1 ≤ n / b := Nat.div_pos hbn hb
  have hu_lt : u.1 < (n / b) * b := lt_of_lt_of_le u.2 (Nat.le_mul_of_pos_left b h1)
  refine ⟨⟨u.1, u.2.trans_le hbn⟩, ?_⟩
  dsimp only
  rw [dite_eq_left_iff.mpr fun h ↦ absurd hu_lt h]
  ext; exact Nat.mod_eq_of_lt u.2

theorem naiveConcatenationGeneralMultiLocalCode_locErrorProb_le {k n b : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] {kB : Fin k → ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    (L_b : LocalMultiSourceCode 𝒳 b kB) (p : PMF (∀ j : Fin k, 𝒳 j)) :
    (naiveConcatenationGeneralMultiLocalCode n b hb hbn L_b).locErrorProb p ≤
      L_b.locErrorProb p :=
  concatLocalMultiSubblockCode_locErrorProb_le _ _ _ _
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

/-- **Multi-source hierarchical scheme with fixed rate slack** (Section VI, lines 799–801):
for any rate tuple $(R_1, \dots, R_k)$ in `InMultiSlepianWolfInterior p R` and any rate slack
$\delta > 0$, there exist fixed encoders at rates $\le (R_j + \delta)$ achieving simultaneous local
decoding for every $1 > \eta \ge 2^{-2^{c' \log_2 n}}$. -/
private def MultiHierarchicalInnerTarget {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (R : Fin k → ℝ) (ε₀ β Γ₂ : ℝ) (b₀ C₂ n : ℕ)
    (kBits : Fin k → ℕ) (enc : ∀ j : Fin k, (Fin n → 𝒳 j) → (Fin (kBits j) → Bool))
    (η : ℝ) : Prop :=
  let ℓ_d := targetDecodingLevel η
  1 ≤ ℓ_d ∧
  ∃ C : LocalMultiSourceCode 𝒳 n kBits,
    C.enc = enc ∧
    C.wcLocality =
      multiProbedBitsNat k R ε₀ β (fun j ↦ Fintype.card (𝒳 j)) b₀ ℓ_d ∧
    (C.wcLocality : ℝ) ≤ (2 : ℝ) ^ (Γ₂ * (ℓ_d : ℝ) ^ 2) ∧
    (C.wcLocality : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
    C.locErrorProb p ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) ∧
    C.locErrorProb p ≤ η

private theorem thm_ext3_achievability_multisource_interior_slack {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) {R : Fin k → ℝ} {δ : ℝ}
    (hSW : InMultiSlepianWolfInterior p R) (hδ : 0 < δ) :
    ∃ (N₀ : ℕ) (c' : ℝ) (C₂ : ℕ) (ε₀ : ℝ) (b₀ : ℕ) (β Γ₁ Γ₂ : ℝ),
      1 ≤ N₀ ∧ 0 < c' ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ (k : ℝ) + 1 ≤ β ∧
      0 < Γ₁ ∧ 0 < Γ₂ ∧ Γ₁ * ε₀ ≤ δ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (kBits : Fin k → ℕ)
          (enc : ∀ j : Fin k, (Fin n → 𝒳 j) → (Fin (kBits j) → Bool)),
          (∀ j : Fin k, (kBits j : ℝ) ≤ (n : ℝ) * (R j + δ)) ∧
          ∀ η : ℝ, (2 : ℝ) ^ (-(2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ))) ≤ η → η < 1 →
            MultiHierarchicalInnerTarget p R ε₀ β Γ₂ b₀ C₂ n kBits enc η := by
  classical
  have hR : ∀ j : Fin k, 0 ≤ R j := hSW.rate_nonneg
  let cardX : Fin k → ℕ := fun j ↦ Fintype.card (𝒳 j)
  obtain ⟨E_sw, hE_sw_pos, hSW_code⟩ := exists_multi_slepian_wolf_block_code_of_ge p hSW
  let β : ℝ := (k : ℝ) + 1
  have hβ_ge_k1 : (k : ℝ) + 1 ≤ β := le_rfl
  have hβ : 0 < β := by dsimp [β]; positivity
  let Γ₁ : ℝ := multiAchGamma1 k β cardX
  have hΓ₁ : 0 < Γ₁ := multiAchGamma1_pos hβ.le cardX
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let N : ℕ := max (⌈Γ₁ / (δ / 2)⌉₊ + 1) (⌈β / E_sw⌉₊ + 1)
  have hN_ge1 : ⌈Γ₁ / (δ / 2)⌉₊ + 1 ≤ N := le_max_left _ _
  have hN_ge2 : ⌈β / E_sw⌉₊ + 1 ≤ N := le_max_right _ _
  have hN_pos : 1 ≤ N := (Nat.le_add_left 1 _).trans hN_ge1
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let ε₀ : ℝ := 1 / (N : ℝ)
  have hε₀ : 0 < ε₀ := one_div_pos.mpr hN_cast_pos
  have hε₀_le : ε₀ ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN_pos) hN_cast_pos.le
  have hΓ₁_ε₀_half : Γ₁ * ε₀ ≤ δ / 2 := by
    have h2 : Γ₁ ≤ (⌈Γ₁ / (δ / 2)⌉₊ : ℝ) * (δ / 2) := (div_le_iff₀ hδ2).mp (Nat.le_ceil _)
    have hN_real : (⌈Γ₁ / (δ / 2)⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    dsimp [ε₀]; rw [mul_one_div, div_le_iff₀ hN_cast_pos]; nlinarith
  have hΓ₁_ε₀ : Γ₁ * ε₀ ≤ δ := hΓ₁_ε₀_half.trans (by linarith)
  have hβε₀_le_E : β * ε₀ ≤ E_sw := by
    have h1 : β ≤ (⌈β / E_sw⌉₊ : ℝ) * E_sw := (div_le_iff₀ hE_sw_pos).mp (Nat.le_ceil _)
    have hN_real : (⌈β / E_sw⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    dsimp [ε₀]; rw [mul_one_div, div_le_iff₀ hN_cast_pos]; nlinarith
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
  have hk_0 : ∀ j : Fin k, (b₀ : ℝ) * R j ≤ (kZero (R j) ε₀ b₀ : ℝ) := fun j ↦ by
    rw [kZero_def]; nlinarith [Nat.cast_nonneg (α := ℝ) b₀, Nat.le_ceil ((R j + ε₀) * (b₀ : ℝ))]
  obtain ⟨C₀, hC₀_raw⟩ := hSW_code b₀ (fun j ↦ kZero (R j) ε₀ b₀) hb₀ hk_0
  have hC₀ : C₀.blockErrorProb p ≤ (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ))) := by
    refine hC₀_raw.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have hb₀_nn : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg b₀
    have hmul : (β * ε₀) * (b₀ : ℝ) ≤ E_sw * (b₀ : ℝ) :=
      mul_le_mul_of_nonneg_right hβε₀_le_E hb₀_nn
    linarith
  let Γ₂_nat : ℕ := multiAchGamma2Nat k R ε₀ β cardX b₀
  let Γ₂ : ℝ := multiAchGamma2 k R ε₀ β cardX b₀
  have hΓ₂ : 0 < Γ₂ := multiAchGamma2_pos k R ε₀ β cardX b₀
  let M : ℕ := ⌈((∑ j : Fin k, R j) + δ) / (δ / 2)⌉₊ + 1
  have hM_pos : 1 ≤ M := Nat.le_add_left 1 _
  have hM_rate : (∑ j : Fin k, R j) + δ ≤ (M : ℝ) * (δ / 2) := by
    have h1 : (∑ j : Fin k, R j) + δ ≤
        (⌈((∑ j : Fin k, R j) + δ) / (δ / 2)⌉₊ : ℝ) * (δ / 2) :=
      (div_le_iff₀ hδ2).mp (Nat.le_ceil _)
    dsimp [M]; push_cast; linarith
  let N₀ : ℕ := M * blockLen b₀ 1
  have hN₀_pos : 1 ≤ N₀ := Nat.mul_pos hM_pos (blockLen_pos hb₀ 1)
  let c' : ℝ := 1 / ((M + 3 * b₀ + 12 : ℕ) : ℝ)
  have hc'_pos : 0 < c' := by dsimp [c']; positivity
  refine ⟨N₀, c', 4 * Γ₂_nat, ε₀, b₀, β, Γ₁, Γ₂,
    hN₀_pos, hc'_pos, hε₀, hε₀_le, hb₀, hβ_ge_k1, hΓ₁, hΓ₂, hΓ₁_ε₀, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := hN₀_pos.trans hn
  let ℓ_max := maxHierarchyLevel M b₀ n
  obtain ⟨hℓ_max1, hMB_le, _⟩ := maxHierarchyLevel_spec hM_pos hb₀ hn
  let B := blockLen b₀ ℓ_max
  have hB_pos : 1 ≤ B := blockLen_pos hb₀ ℓ_max
  have hBn : B ≤ n := (le_mul_of_one_le_left (Nat.zero_le B) hM_pos).trans hMB_le
  let k_B : Fin k → ℕ := fun j ↦ hierarchicalBitsNat (R j) ε₀ β (cardX j) b₀ ℓ_max
  obtain ⟨C_max, _, hL_family⟩ := exists_multi_hierarchical_multilevel_local_codes
    p hε₀ hε₀_le hβ_ge_k1 hb₀ hm_pos hm_le_b₀ hεb_eq hβ_large C₀ hC₀ ℓ_max
  let C_base := naiveConcatenationGeneralMultiCode n B hB_pos hBn C_max
  let kBits : Fin k → ℕ := fun j ↦ (n / B + 1) * k_B j
  have hMB_real : (M : ℝ) * (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMB_le
  have hdivB_real : ((n / B : ℕ) : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n B
  have hk_rate : ∀ j : Fin k, (kBits j : ℝ) ≤ (n : ℝ) * (R j + δ) := fun j ↦ by
    have hγj_le : achGamma1 β (cardX j) 0 * ε₀ ≤ δ / 2 := by
      have h1 : achGamma1 β (cardX j) 0 ≤ Γ₁ := by
        dsimp [Γ₁]; rw [multiAchGamma1_def]
        have hmem := Finset.single_le_sum
          (f := fun j' : Fin k ↦ achGamma1 β (cardX j') 0)
          (fun j' _ ↦ (achGamma1_pos hβ.le (cardX j') 0).le) (Finset.mem_univ j)
        linarith [(achGamma1_pos hβ.le 0 0).le]
      exact (mul_le_mul_of_nonneg_right h1 hε₀.le).trans hΓ₁_ε₀_half
    have hkB_le : (k_B j : ℝ) ≤ (B : ℝ) * (R j + δ / 2) :=
      (hierarchicalBitsNat_le_blockLen_mul (cardX j) (hR j) hε₀ hβ.le hb₀ hεb ℓ_max).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg B))
    have hRj_le : R j + δ / 2 ≤ (M : ℝ) * (δ / 2) := by
      have hRj_sum : R j ≤ ∑ j' : Fin k, R j' :=
        Finset.single_le_sum (fun j' _ ↦ hR j') (Finset.mem_univ j)
      linarith
    have hB_tail : (B : ℝ) * (R j + δ / 2) ≤ (n : ℝ) * (δ / 2) := by
      calc (B : ℝ) * (R j + δ / 2) ≤ (B : ℝ) * ((M : ℝ) * (δ / 2)) :=
            mul_le_mul_of_nonneg_left hRj_le (Nat.cast_nonneg B)
        _ = ((M : ℝ) * (B : ℝ)) * (δ / 2) := by ring
        _ ≤ (n : ℝ) * (δ / 2) := mul_le_mul_of_nonneg_right hMB_real hδ2.le
    calc
      (kBits j : ℝ) = ((n / B : ℕ) + 1 : ℝ) * (k_B j : ℝ) := by dsimp [kBits]; push_cast; ring
      _ ≤ ((n / B : ℕ) + 1 : ℝ) * ((B : ℝ) * (R j + δ / 2)) :=
          mul_le_mul_of_nonneg_left hkB_le (by positivity)
      _ = (((n / B : ℕ) : ℝ) * (B : ℝ)) * (R j + δ / 2) + (B : ℝ) * (R j + δ / 2) := by ring
      _ ≤ (n : ℝ) * (R j + δ / 2) + (n : ℝ) * (δ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hdivB_real (by linarith [hR j])) hB_tail
      _ = (n : ℝ) * (R j + δ) := by ring
  refine ⟨kBits, C_base.enc, hk_rate, ?_⟩
  intro η hη_lo hη₁
  dsimp only [MultiHierarchicalInnerTarget]
  have hη₀ : 0 < η := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hη_lo
  have hη_lo' : (2 : ℝ) ^ (-(n : ℝ) ^ c') ≤ η := by
    rwa [← two_rpow_logb_eq_rpow hn1 c']
  have hℓ_d_le : targetDecodingLevel η ≤ ℓ_max :=
    targetDecodingLevel_le_maxHierarchyLevel hM_pos hb₀ hn hη₀ hη_lo'
  have hspec := targetDecodingLevel_spec η
  have hℓ_d : 1 ≤ targetDecodingLevel η := hspec.1
  have hprobe1 := multiProbedBitsNat_le_two_rpow cardX hR hε₀ hβ.le hb₀ hεb hℓ_d
  have hprobe2 : (2 : ℝ) ^ (Γ₂ * (targetDecodingLevel η : ℝ) ^ 2) ≤
      (Real.logb 2 (1 / η) + 2) ^ (4 * Γ₂_nat) := by
    have hexp : Γ₂ * (targetDecodingLevel η : ℝ) ^ 2 =
        ((Γ₂_nat * (targetDecodingLevel η) ^ 2 : ℕ) : ℝ) := by
      dsimp [Γ₂, Γ₂_nat]
      rw [multiAchGamma2_def, achGamma2_def, multiAchGamma2Nat_def]; push_cast; ring
    rw [hexp, Real.rpow_natCast, mul_comm Γ₂_nat ((targetDecodingLevel η) ^ 2), pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (two_pow_targetDecodingLevel_sq_le hη₀ hη₁) Γ₂_nat
  have herr_eta : (2 : ℝ) ^
      (-β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
        (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2)) ≤ η := by
    have h1_le : 1 ≤ β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) := by
      nlinarith [one_le_pow₀ hεb (n := targetDecodingLevel η + 1)]
    have hL_le : Real.logb 2 (1 / η) ≤
        β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
          (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2) :=
      (by simpa using hspec.2 : Real.logb 2 (1 / η) ≤ 1 * (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2))
        |>.trans (mul_le_mul_of_nonneg_right h1_le (by positivity))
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
  obtain ⟨L_d, henc_d, hwc_d, hloc_d⟩ := hL_family (targetDecodingLevel η) hℓ_d_le
  let C := naiveConcatenationGeneralMultiLocalCode n B hB_pos hBn L_d
  have henc : C.enc = C_base.enc :=
    naiveConcatenationGeneralMultiLocalCode_enc_eq hB_pos hBn L_d C_max henc_d
  have hwc : C.wcLocality =
      multiProbedBitsNat k R ε₀ β cardX b₀ (targetDecodingLevel η) :=
    (naiveConcatenationGeneralMultiLocalCode_wcLocality_eq hB_pos hBn L_d).trans hwc_d
  have hwc_cast : (C.wcLocality : ℝ) =
      (multiProbedBitsNat k R ε₀ β cardX b₀ (targetDecodingLevel η) : ℝ) := by exact_mod_cast hwc
  have hloc : C.locErrorProb p ≤
      (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (targetDecodingLevel η + 1) *
        (2 : ℝ) ^ ((targetDecodingLevel η) ^ 2)) :=
    (naiveConcatenationGeneralMultiLocalCode_locErrorProb_le hB_pos hBn L_d p).trans hloc_d
  exact ⟨hℓ_d, C, henc, hwc, hwc_cast.trans_le hprobe1,
    hwc_cast.trans_le (hprobe1.trans hprobe2), hloc, hloc.trans herr_eta⟩

/-- **Multi-source hierarchical scheme with fixed rate slack** (Section VI, lines 798–801):
for any rate tuple $(R_1, \dots, R_k)$ in `InMultiSlepianWolfRegion p R` (including boundary
rate tuples) and any rate slack $\delta > 0$, there exist fixed encoders at rates
$\le (R_j + \delta)$ achieving simultaneous local decoding for every
$1 > \eta \ge 2^{-2^{c' \log_2 n}}$. -/
theorem thm_ext3_achievability_multisource_of_slack {k : ℕ} {𝒳 : Fin k → Type*}
    [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) {R : Fin k → ℝ} {δ : ℝ}
    (hSW : InMultiSlepianWolfRegion p R) (hδ : 0 < δ) :
    ∃ (N₀ : ℕ) (c' : ℝ) (C₂ : ℕ) (ε₀ : ℝ) (b₀ : ℕ) (β Γ₁ Γ₂ : ℝ),
      1 ≤ N₀ ∧ 0 < c' ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ (k : ℝ) + 1 ≤ β ∧
      0 < Γ₁ ∧ 0 < Γ₂ ∧ Γ₁ * ε₀ ≤ δ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (kBits : Fin k → ℕ)
          (enc : ∀ j : Fin k, (Fin n → 𝒳 j) → (Fin (kBits j) → Bool)),
          (∀ j : Fin k, (kBits j : ℝ) ≤ (n : ℝ) * (R j + δ)) ∧
          ∀ η : ℝ, (2 : ℝ) ^ (-(2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ))) ≤ η → η < 1 →
            let ℓ_d := targetDecodingLevel η
            1 ≤ ℓ_d ∧
            ∃ C : LocalMultiSourceCode 𝒳 n kBits,
              C.enc = enc ∧
              C.wcLocality =
                multiProbedBitsNat k (fun j ↦ R j + δ / 2) ε₀ β
                  (fun j ↦ Fintype.card (𝒳 j)) b₀ ℓ_d ∧
              (C.wcLocality : ℝ) ≤ (2 : ℝ) ^ (Γ₂ * (ℓ_d : ℝ) ^ 2) ∧
              (C.wcLocality : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
              C.locErrorProb p ≤
                (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) ∧
              C.locErrorProb p ≤ η := by
  have hSW' : InMultiSlepianWolfInterior p (fun j ↦ R j + δ / 2) := fun S hS ↦ by
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hmul_pos : 0 < (S.card : ℝ) * (δ / 2) := mul_pos hcard_pos (half_pos hδ)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hSW S hS]
  obtain ⟨N₀, c', C₂, ε₀, b₀, β, Γ₁, Γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hΓ₁, hΓ₂, hΓ₁_le, hn⟩ :=
    thm_ext3_achievability_multisource_interior_slack p hSW' (half_pos hδ)
  refine ⟨N₀, c', C₂, ε₀, b₀, β, Γ₁, Γ₂,
    hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hΓ₁, hΓ₂, hΓ₁_le.trans (by linarith), fun n h_n ↦ ?_⟩
  obtain ⟨kBits, enc, hk, hη⟩ := hn n h_n
  refine ⟨kBits, enc, fun j ↦ ?_, hη⟩
  simpa [add_assoc, add_halves] using hk j

/-- **Theorem 7 (, Section VI, lines 799–801)**:
For any rate tuple $(R_1, \dots, R_k)$ in the interior of the multi-source Slepian–Wolf rate
region (`InMultiSlepianWolfInterior p R`), there exist $N_0 \ge 1$, $c' > 0$, polynomial degree
$C_2 \in \mathbb{N}$, and hierarchical parameters $(\varepsilon_0, b_0, \beta, \Gamma_2)$ such that
for every blocklength $n \ge N_0$, there exist codeword bit lengths `kBits : Fin k → ℕ` and
**fixed encoders** `enc : ∀ j : Fin k, (Fin n → 𝒳 j) → (Fin (kBits j) → Bool)` operating at exact
rates `kBits j ≤ n * R j` for all $j$, such that for **every** target error
$1 > \eta \ge 2^{-2^{c' \log_2 n}}$ specified at the decoder, setting
$\ell_d = \mathrm{targetDecodingLevel}(\eta)$, there exists a local multi-source code
`C : LocalMultiSourceCode 𝒳 n kBits` with `C.enc = enc` achieving
$C.\mathrm{wcLocality} \le 2^{\Gamma_2 \ell_d^2} \le (\log_2(1/\eta) + 2)^{C_2}
= \mathrm{poly}(\log(1/\eta))$ and $C.\mathrm{locErrorProb}(p) \le \eta$. -/
theorem thm_ext3_achievability_multisource {k : ℕ} {𝒳 : Fin k → Type*} [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) {R : Fin k → ℝ} (hSW : InMultiSlepianWolfInterior p R) :
    ∃ (N₀ : ℕ) (c' : ℝ) (C₂ : ℕ) (ε₀ : ℝ) (b₀ : ℕ) (β Γ₂ : ℝ),
      1 ≤ N₀ ∧ 0 < c' ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 1 ≤ b₀ ∧ (k : ℝ) + 1 ≤ β ∧ 0 < Γ₂ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (kBits : Fin k → ℕ)
          (enc : ∀ j : Fin k, (Fin n → 𝒳 j) → (Fin (kBits j) → Bool)),
          (∀ j : Fin k, (kBits j : ℝ) ≤ (n : ℝ) * R j) ∧
          ∀ η : ℝ, (2 : ℝ) ^ (-(2 : ℝ) ^ (c' * Real.logb 2 (n : ℝ))) ≤ η → η < 1 →
            let ℓ_d := targetDecodingLevel η
            1 ≤ ℓ_d ∧
            ∃ C : LocalMultiSourceCode 𝒳 n kBits,
              C.enc = enc ∧
              (C.wcLocality : ℝ) ≤ (2 : ℝ) ^ (Γ₂ * (ℓ_d : ℝ) ^ 2) ∧
              (C.wcLocality : ℝ) ≤ (Real.logb 2 (1 / η) + 2) ^ C₂ ∧
              C.locErrorProb p ≤
                (2 : ℝ) ^ (-β * (ε₀ * (b₀ : ℝ)) ^ (ℓ_d + 1) * (2 : ℝ) ^ (ℓ_d ^ 2)) ∧
              C.locErrorProb p ≤ η := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨N₀, c', C₂, ε₀, b₀, β, _, Γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, _, hΓ₂, _, hn⟩ :=
      thm_ext3_achievability_multisource_interior_slack p hSW zero_lt_one
    refine ⟨N₀, c', C₂, ε₀, b₀, β, Γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hΓ₂, fun n h_n ↦ ?_⟩
    obtain ⟨kBits, enc, _, hη⟩ := hn n h_n
    refine ⟨kBits, enc, fun j ↦ j.elim0, fun η hη_lo hη_hi ↦ ?_⟩
    obtain ⟨hℓ_d, C, henc, _, hpow, hpoly, herr_exp, herr⟩ := hη η hη_lo hη_hi
    exact ⟨hℓ_d, C, henc, hpow, hpoly, herr_exp, herr⟩
  · let NonemptySubsets := (Finset.univ : Finset (Finset (Fin k))).filter Finset.Nonempty
    have hne : NonemptySubsets.Nonempty := by
      let j₀ : Fin k := ⟨0, hk_pos⟩
      exact ⟨{j₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty j₀⟩⟩
    let margin : Finset (Fin k) → ℝ := fun S ↦
      ∑ j ∈ S, R j - (subsetEntropy p Finset.univ - subsetEntropy p Sᶜ)
    let minMargin : ℝ := NonemptySubsets.inf' hne margin
    have hminMargin_pos : 0 < minMargin := by
      rw [Finset.lt_inf'_iff]
      intro S hS
      exact sub_pos.mpr (hSW S (Finset.mem_filter.mp hS).2)
    let δ : ℝ := minMargin / ((k : ℝ) + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let R' : Fin k → ℝ := fun j ↦ R j - δ
    have hSW' : InMultiSlepianWolfInterior p R' := fun S hS ↦ by
      have hS_mem : S ∈ NonemptySubsets := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
      have hmarg : minMargin ≤ margin S := Finset.inf'_le margin hS_mem
      have hcard_le : (S.card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
      have hS_δ : (S.card : ℝ) * δ < minMargin := by
        have hk_lt : (k : ℝ) * δ < minMargin := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          nlinarith
        exact (mul_le_mul_of_nonneg_right hcard_le hδ.le).trans_lt hk_lt
      dsimp [R', margin] at hmarg ⊢
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
    obtain ⟨N₀, c', C₂, ε₀, b₀, β, _, Γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, _, hΓ₂, _, hn⟩ :=
      thm_ext3_achievability_multisource_interior_slack p hSW' hδ
    refine ⟨N₀, c', C₂, ε₀, b₀, β, Γ₂, hN₀, hc', hε₀, hε₀_le, hb₀, hβ, hΓ₂, fun n h_n ↦ ?_⟩
    obtain ⟨kBits, enc, hk, hη⟩ := hn n h_n
    refine ⟨kBits, enc, fun j ↦ ?_, fun η hη_lo hη_hi ↦ ?_⟩
    · simpa [R'] using hk j
    · obtain ⟨hℓ_d, C, henc, _, hpow, hpoly, herr_exp, herr⟩ := hη η hη_lo hη_hi
      exact ⟨hℓ_d, C, henc, hpow, hpoly, herr_exp, herr⟩

end MultiSourceLocalHierarchical

end Papers.arxiv_2204_07518

end
