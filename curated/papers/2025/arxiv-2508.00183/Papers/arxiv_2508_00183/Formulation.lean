module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Fang Li, Mary Wootters, "Improved
   Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2508.00183
   (v1), https://arxiv.org/abs/2508.00183. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00183.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Problem Formulation, Alphabet Equivalence, Block Replication, and Baseline Lower Bound

This module formalizes Section II.A and Section II.B.2 (`v2/formulation.tex`) of Ching-Fang Li and
Mary Wootters, *Improved Bounds on Access-Redundancy Tradeoffs in Quantized Linear Computations*
(`arXiv:2508.00183v1`), building on the core definitions in `Papers.arxiv_2508_00183.Defs`:

1. **Rank, access, and binary-alphabet equivalence bounds**:
   - Rank lower bound `k ≤ n` (`Protocol.le_len_of_two_le_card`, `PmOneProtocol.le_len`) and
     non-trivial query lower bound `1 ≤ ℓ` (`Protocol.one_le_access_of_pos_of_two_le_card`,
     `PmOneProtocol.one_le_access_of_pos`) for any alphabet of size at least `2`.
   - Equivalence of feasible pairs across all size-2 alphabets
     (`isFeasiblePair_iff_isPmOneFeasiblePair_of_card_eq_two`) and parameter bounds `1 ≤ ν`,
     `0 ≤ λ` (`IsFeasiblePair.one_le_fst_and_nonneg_snd_of_two_le_card`,
     `IsPmOneFeasiblePair.one_le_fst_and_nonneg_snd`).
2. **Kronecker $m$-block replication**:
   - Block word slicing (`Protocol.blockWord`) and $m$-fold block replication
     $\mathbf{D} = \mathbf{I}_m \otimes \mathbf{M}$ (`Protocol.blockReplicate`), showing
     feasibility of $(n_0 / k_0, \ell_0 / k_0)$ for any single protocol with $k_0 \ge 1$
     (`Protocol.isFeasiblePair_of_protocol`).
3. **Subspace sign-vector bound and Theorem 1**:
   - Raviv–Bitar–Yaakobi Lemma 1 (`ncard_signVec_mem_submodule_le`,
     `ncard_signVec_mem_colSubspace_le`): any $d$-dimensional subspace of $\mathbb{R}^k$ contains at
     most $2^d$ vectors in $\{\pm 1\}^k$.
   - Theorem 1 (`\label{thm:old_bound}`, `two_pow_le_choose_mul_two_pow`): every
     $\{\pm 1\}$-protocol with parameters $(k, n, \ell)$ and $\ell \le n$ satisfies
     $\binom{n}{\ell} 2^\ell \ge 2^k$.

## Main declarations

- `Papers.arxiv_2508_00183.Protocol.le_len_of_two_le_card`,
  `Papers.arxiv_2508_00183.PmOneProtocol.le_len`,
  `Papers.arxiv_2508_00183.isFeasiblePair_iff_isPmOneFeasiblePair_of_card_eq_two`,
  `Papers.arxiv_2508_00183.IsPmOneFeasiblePair.one_le_fst_and_nonneg_snd`
- `Papers.arxiv_2508_00183.Protocol.blockWord`,
  `Papers.arxiv_2508_00183.Protocol.blockReplicate`,
  `Papers.arxiv_2508_00183.Protocol.hammingNorm_blockReplicate_block_le`,
  `Papers.arxiv_2508_00183.Protocol.isFeasiblePair_of_protocol`
- `Papers.arxiv_2508_00183.ncard_signVec_mem_submodule_le`,
  `Papers.arxiv_2508_00183.ncard_signVec_mem_colSubspace_le`,
  `Papers.arxiv_2508_00183.two_pow_le_choose_mul_two_pow`

## Source correspondence

- `v2/formulation.tex`:
  - Lines 24–27 (`\label{def:feasible}` and size-2 alphabet equivalence):
    `isFeasiblePair_iff_isPmOneFeasiblePair_of_card_eq_two`, `Protocol.le_len_of_two_le_card`,
    `IsFeasiblePair.one_le_fst_and_nonneg_snd_of_two_le_card`.
  - Lines 57–64: `ncard_signVec_mem_submodule_le`,
    `ncard_signVec_mem_colSubspace_le`, `two_pow_le_choose_mul_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00183

open Filter Finset Function Matrix Set
open scoped Kronecker Matrix Topology

/-! ### 1. Rank, access, and size-2 alphabet equivalence bounds -/

private lemma exists_two_mem_ne {A : Finset ℝ} (hA : 2 ≤ A.card) :
    ∃ a₀ ∈ A, ∃ a₁ ∈ A, a₀ ≠ a₁ := by
  obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  exact ⟨a₀, ha₀, a₁, ha₁, hne⟩

/-- Every $\mathcal{A}$-protocol over an alphabet $\mathcal{A}$ of size at least $2$ satisfies
$k \le n$, because the differences of vectors in $\mathcal{A}^k$ span $\mathbb{R}^k$ and factor
through $\mathbf{D} \in \mathbb{R}^{k \times n}$. -/
theorem Protocol.le_len_of_two_le_card {A : Finset ℝ} {k n ℓ : ℕ} (hA : 2 ≤ A.card)
    (P : Protocol A k n ℓ) : k ≤ n := by
  obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := exists_two_mem_ne hA
  let w0 : Fin k → A := fun _ ↦ ⟨a₀, ha₀⟩
  let wFlip (i : Fin k) : Fin k → A := fun j ↦ if j = i then ⟨a₁, ha₁⟩ else ⟨a₀, ha₀⟩
  have hsingle : ∀ i : Fin k,
      (a₁ - a₀)⁻¹ • ((fun j ↦ (wFlip i j : ℝ)) - (fun j ↦ (w0 j : ℝ))) =
        Pi.single i (1 : ℝ) := by
    intro i
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, wFlip, w0, ↓reduceIte,
        Pi.single_eq_same]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, wFlip, w0, hj, ↓reduceIte, sub_self,
        mul_zero, Pi.single_eq_of_ne hj]
  have htop : LinearMap.range (Matrix.mulVecLin P.encodingMatrix) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) ?_
    rw [← hsingle i]
    refine Submodule.smul_mem _ ((a₁ - a₀)⁻¹) (Submodule.sub_mem _ ?_ ?_)
    · exact ⟨P.decodeCol (wFlip i), by
        rw [Matrix.mulVecLin_apply]
        exact P.mulVec_decodeCol (wFlip i)⟩
    · exact ⟨P.decodeCol w0, by
        rw [Matrix.mulVecLin_apply]
        exact P.mulVec_decodeCol w0⟩
  have hrank := LinearMap.finrank_range_le (Matrix.mulVecLin P.encodingMatrix)
  rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
  exact hrank

/-- Any $\mathcal{A}$-protocol with $\lvert\mathcal{A}\rvert \ge 2$ and $k \ge 1$ requires
$\ell \ge 1$. -/
theorem Protocol.one_le_access_of_pos_of_two_le_card {A : Finset ℝ} {k n ℓ : ℕ}
    (hA : 2 ≤ A.card) (P : Protocol A k n ℓ) (hk : 1 ≤ k) : 1 ≤ ℓ := by
  obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := exists_two_mem_ne hA
  have hnz : ∃ a ∈ A, a ≠ (0 : ℝ) := by
    by_cases ha0 : a₀ = 0
    · exact ⟨a₁, ha₁, fun h ↦ hne (ha0.trans h.symm)⟩
    · exact ⟨a₀, ha₀, ha0⟩
  obtain ⟨a, ha, ha_nz⟩ := hnz
  by_contra hlt
  have hnorm : hammingNorm (P.decodeCol (fun _ ↦ ⟨a, ha⟩)) = 0 :=
    Nat.eq_zero_of_le_zero ((P.hammingNorm_decodeCol_le _).trans (by omega))
  have hcol0 : P.decodeCol (fun _ ↦ ⟨a, ha⟩) = 0 := hammingNorm_eq_zero.mp hnorm
  have hmul := congrFun (P.mulVec_decodeCol (fun _ ↦ ⟨a, ha⟩)) ⟨0, hk⟩
  rw [hcol0, mulVec_zero] at hmul
  exact ha_nz (congrArg id hmul).symm

namespace PmOneProtocol

variable {k n ℓ : ℕ}

/-- Every $\{\pm 1\}$-protocol with parameters $(k, n, \ell)$ satisfies $k \le n$. -/
theorem le_len (P : PmOneProtocol k n ℓ) : k ≤ n :=
  P.le_len_of_two_le_card (by rw [card_pmOneAlphabet])

/-- Any $\{\pm 1\}$-protocol with $k \ge 1$ requires $\ell \ge 1$. -/
theorem one_le_access_of_pos (P : PmOneProtocol k n ℓ) (hk : 1 ≤ k) : 1 ≤ ℓ :=
  P.one_le_access_of_pos_of_two_le_card (by rw [card_pmOneAlphabet]) hk

end PmOneProtocol

/-- Every $\mathcal{A}$-feasible pair $(\nu, \lambda)$ over an alphabet of size at least $2$
satisfies $\nu \ge 1$ and $\lambda \ge 0$. -/
theorem IsFeasiblePair.one_le_fst_and_nonneg_snd_of_two_le_card {A : Finset ℝ} {p : ℝ × ℝ}
    (hA : 2 ≤ A.card) (hp : IsFeasiblePair A p) : 1 ≤ p.1 ∧ 0 ≤ p.2 := by
  rcases (isFeasiblePair_def A p).mp hp with ⟨k, n, ℓ, hk, hP, hlim⟩
  rw [Prod.tendsto_iff] at hlim
  refine ⟨ge_of_tendsto hlim.1 ?_, ge_of_tendsto hlim.2 ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with i hi
    obtain ⟨Pi⟩ := hP i
    have hki : 1 ≤ k i := (StrictMono.id_le hk i).trans' hi
    have hkn : (k i : ℝ) ≤ (n i : ℝ) := by exact_mod_cast Pi.le_len_of_two_le_card hA
    exact (one_le_div (by positivity)).mpr hkn
  · filter_upwards with i
    positivity

/-- Every $\{\pm 1\}$-feasible pair $(\nu, \lambda)$ satisfies $\nu \ge 1$ and $\lambda \ge 0$. -/
theorem IsPmOneFeasiblePair.one_le_fst_and_nonneg_snd {p : ℝ × ℝ} (hp : IsPmOneFeasiblePair p) :
    1 ≤ p.1 ∧ 0 ≤ p.2 :=
  IsFeasiblePair.one_le_fst_and_nonneg_snd_of_two_le_card (by rw [card_pmOneAlphabet])
    ((isPmOneFeasiblePair_def p).mp hp)

private lemma card_eq_two_exists_pair {A : Finset ℝ} (hA : A.card = 2) :
    ∃ a₀ a₁ : ℝ, a₀ ≠ a₁ ∧ A = {a₀, a₁} :=
  Finset.card_eq_two.mp hA

private noncomputable def affineProtocolToPmOne {A : Finset ℝ} {a₀ a₁ : ℝ} (hne : a₀ ≠ a₁)
    (hA : A = {a₀, a₁}) {k n ℓ : ℕ} (P : Protocol A k n ℓ) :
    PmOneProtocol k (n + 1) (ℓ + 1) := by
  let α : ℝ := (a₀ + a₁) / 2
  let β : ℝ := (a₁ - a₀) / 2
  have hβ : β ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm) (by norm_num)
  have hphi_mem : ∀ s : pmOneAlphabet, α + β * (s : ℝ) ∈ A := fun s ↦ by
    rw [hA]
    rcases (mem_pmOneAlphabet_iff (s : ℝ)).mp s.2 with hs | hs
    · have : α + β * (s : ℝ) = a₁ := by dsimp [α, β]; rw [hs]; ring
      simp [this]
    · have : α + β * (s : ℝ) = a₀ := by dsimp [α, β]; rw [hs]; ring
      simp [this]
  let phi (w : Fin k → pmOneAlphabet) : Fin k → A := fun i ↦ ⟨α + β * (w i : ℝ), hphi_mem (w i)⟩
  refine
    { encodingMatrix := Matrix.of fun i j ↦
        if h : j.1 < n then P.encodingMatrix i ⟨j.1, h⟩ else 1
      decodingMatrix := Matrix.of fun j w ↦
        if h : j.1 < n then β⁻¹ * P.decodingMatrix ⟨j.1, h⟩ (phi w) else -(α / β)
      mul_eq_targetMatrix := ?_
      col_hammingNorm_le := ?_ }
  · ext i w
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, targetMatrix_apply]
    simp only [Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
      lt_self_iff_false, one_mul]
    have hsplit : ∑ j : Fin n, P.encodingMatrix i j * (β⁻¹ * P.decodingMatrix j (phi w)) =
        β⁻¹ * (P.encodingMatrix * P.decodingMatrix) i (phi w) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit, P.mul_eq_targetMatrix, targetMatrix_apply]
    change β⁻¹ * (α + β * (w i : ℝ)) + -(α / β) = (w i : ℝ)
    field_simp [hβ]
    ring
  · intro w
    classical
    let supp := Finset.univ.filter fun j : Fin n ↦ P.decodeCol (phi w) j ≠ 0
    have hsub :
        (Finset.univ.filter fun j : Fin (n + 1) ↦
          (if h : j.1 < n then β⁻¹ * P.decodingMatrix ⟨j.1, h⟩ (phi w) else -(α / β)) ≠ 0) ⊆
        insert (Fin.last n) (supp.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hlt : j.1 < n
      · simp only [hlt, ↓reduceDIte] at hj'
        refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, ?_, by ext; rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hj' ?_⟩
        rw [Protocol.decodeCol_apply] at h0
        rw [h0, mul_zero]
      · have hlast : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        exact hlast ▸ Finset.mem_insert_self _ _
    calc hammingNorm (fun j : Fin (n + 1) ↦
          if h : j.1 < n then β⁻¹ * P.decodingMatrix ⟨j.1, h⟩ (phi w) else -(α / β))
        ≤ (insert (Fin.last n) (supp.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)).card :=
          Finset.card_le_card hsub
      _ ≤ supp.card + 1 :=
          (Finset.card_insert_le _ _).trans_eq (by simp [Finset.card_map])
      _ ≤ ℓ + 1 := Nat.add_le_add_right (P.hammingNorm_decodeCol_le (phi w)) 1

private noncomputable def affinePmOneToProtocol {A : Finset ℝ} {a₀ a₁ : ℝ} (hne : a₀ ≠ a₁)
    (hA : A = {a₀, a₁}) {k n ℓ : ℕ} (P : PmOneProtocol k n ℓ) :
    Protocol A k (n + 1) (ℓ + 1) := by
  let α : ℝ := (a₀ + a₁) / 2
  let β : ℝ := (a₁ - a₀) / 2
  let psi (a : A) : pmOneAlphabet :=
    if (a : ℝ) = a₁ then ⟨1, one_mem_pmOneAlphabet⟩ else ⟨-1, neg_one_mem_pmOneAlphabet⟩
  have hpsi_eq : ∀ a : A, (a : ℝ) = α + β * (psi a : ℝ) := fun a ↦ by
    have ha : (a : ℝ) = a₀ ∨ (a : ℝ) = a₁ := by simpa [hA] using a.2
    rcases ha with ha0 | ha1
    · simp [psi, ha0, hne, α, β]
      ring
    · simp [psi, ha1, α, β]
      ring
  let psiv (w : Fin k → A) : Fin k → pmOneAlphabet := fun i ↦ psi (w i)
  refine
    { encodingMatrix := Matrix.of fun i j ↦
        if h : j.1 < n then P.encodingMatrix i ⟨j.1, h⟩ else 1
      decodingMatrix := Matrix.of fun j w ↦
        if h : j.1 < n then β * P.decodingMatrix ⟨j.1, h⟩ (psiv w) else α
      mul_eq_targetMatrix := ?_
      col_hammingNorm_le := ?_ }
  · ext i w
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, targetMatrix_apply]
    simp only [Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
      lt_self_iff_false, one_mul]
    have hsplit : ∑ j : Fin n, P.encodingMatrix i j * (β * P.decodingMatrix j (psiv w)) =
        β * (P.encodingMatrix * P.decodingMatrix) i (psiv w) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit, P.mul_eq_targetMatrix, targetMatrix_apply, add_comm]
    exact (hpsi_eq (w i)).symm
  · intro w
    classical
    let supp := Finset.univ.filter fun j : Fin n ↦ P.decodeCol (psiv w) j ≠ 0
    have hsub :
        (Finset.univ.filter fun j : Fin (n + 1) ↦
          (if h : j.1 < n then β * P.decodingMatrix ⟨j.1, h⟩ (psiv w) else α) ≠ 0) ⊆
        insert (Fin.last n) (supp.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hlt : j.1 < n
      · simp only [hlt, ↓reduceDIte] at hj'
        refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, ?_, by ext; rfl⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hj' ?_⟩
        rw [Protocol.decodeCol_apply] at h0
        rw [h0, mul_zero]
      · have hlast : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        exact hlast ▸ Finset.mem_insert_self _ _
    calc hammingNorm (fun j : Fin (n + 1) ↦
          if h : j.1 < n then β * P.decodingMatrix ⟨j.1, h⟩ (psiv w) else α)
        ≤ (insert (Fin.last n) (supp.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)).card :=
          Finset.card_le_card hsub
      _ ≤ supp.card + 1 :=
          (Finset.card_insert_le _ _).trans_eq (by simp [Finset.card_map])
      _ ≤ ℓ + 1 := Nat.add_le_add_right (P.hammingNorm_decodeCol_le (psiv w)) 1

private lemma tendsto_add_one_div_of_strictMono {k n : ℕ → ℕ} (hk : StrictMono k) {L : ℝ}
    (hlim : Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) atTop (nhds L)) :
    Tendsto (fun i ↦ ((n i + 1 : ℕ) : ℝ) / (k i : ℝ)) atTop (nhds L) := by
  have hinv : Tendsto (fun i : ℕ ↦ (1 : ℝ) / (k i : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk.tendsto_atTop)
  have hadd := hlim.add hinv
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i _
  rw [Nat.cast_add, Nat.cast_one, add_div]

/-- Alphabet invariance (`v2/formulation.tex` line 27, Ramkumar–Raviv–Tamo): every size-$2$
alphabet $\mathcal{A} \subset \mathbb{R}$ defines the exact same set of feasible
access-redundancy pairs as $\{\pm 1\}$. -/
theorem isFeasiblePair_iff_isPmOneFeasiblePair_of_card_eq_two {A : Finset ℝ} (hA : A.card = 2)
    (p : ℝ × ℝ) : IsFeasiblePair A p ↔ IsPmOneFeasiblePair p := by
  obtain ⟨a₀, a₁, hne, hAeq⟩ := card_eq_two_exists_pair hA
  constructor
  · intro hp
    rcases (isFeasiblePair_def A p).mp hp with ⟨k, n, ℓ, hk, hP, hlim⟩
    rw [Prod.tendsto_iff] at hlim
    rw [isPmOneFeasiblePair_def, isFeasiblePair_def]
    refine ⟨k, fun i ↦ n i + 1, fun i ↦ ℓ i + 1, hk,
      fun i ↦ ⟨affineProtocolToPmOne hne hAeq (Classical.choice (hP i))⟩, ?_⟩
    rw [Prod.tendsto_iff]
    exact ⟨tendsto_add_one_div_of_strictMono hk hlim.1,
      tendsto_add_one_div_of_strictMono hk hlim.2⟩
  · intro hp
    rcases (isFeasiblePair_def pmOneAlphabet p).mp
      ((isPmOneFeasiblePair_def p).mp hp) with ⟨k, n, ℓ, hk, hP, hlim⟩
    rw [Prod.tendsto_iff] at hlim
    rw [isFeasiblePair_def]
    refine ⟨k, fun i ↦ n i + 1, fun i ↦ ℓ i + 1, hk,
      fun i ↦ ⟨affinePmOneToProtocol hne hAeq (Classical.choice (hP i))⟩, ?_⟩
    rw [Prod.tendsto_iff]
    exact ⟨tendsto_add_one_div_of_strictMono hk hlim.1,
      tendsto_add_one_div_of_strictMono hk hlim.2⟩

/-! ### 2. $m$-block Kronecker replication -/

namespace Protocol

variable {A : Finset ℝ} {k₀ n₀ ℓ₀ : ℕ}

/-- Restriction of a length-$(m k_0)$ word to its $b$-th block of length $k_0$ under
`finProdFinEquiv`. -/
def blockWord (m k₀ : ℕ) (w : Fin (m * k₀) → A) (b : Fin m) : Fin k₀ → A :=
  fun i ↦ w (finProdFinEquiv (b, i))

theorem blockWord_def (m k₀ : ℕ) (w : Fin (m * k₀) → A) (b : Fin m) :
    blockWord m k₀ w b = fun i ↦ w (finProdFinEquiv (b, i)) := by rfl

@[simp, grind =]
theorem blockWord_apply (m k₀ : ℕ) (w : Fin (m * k₀) → A) (b : Fin m) (i : Fin k₀) :
    blockWord m k₀ w b i = w (finProdFinEquiv (b, i)) := by rfl

/-- The $m$-fold Kronecker block encoding matrix
$\mathbf{D} = \mathbf{I}_m \otimes \mathbf{M} \in \mathbb{R}^{(m k_0) \times (m n_0)}$ reindexed
along `finProdFinEquiv`. -/
def blockEncodingMatrix (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ) :
    Matrix (Fin (m * k₀)) (Fin (m * n₀)) ℝ :=
  ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ P₀.encodingMatrix).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

theorem blockEncodingMatrix_def (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ) :
    P₀.blockEncodingMatrix m =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ P₀.encodingMatrix).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

/-- The $m$-fold block decoding matrix
$\mathbf{A} \in \mathbb{R}^{(m n_0) \times \lvert\mathcal{A}\rvert^{m k_0}}$ decoding each of the
$m$ blocks independently via `P₀.decodingMatrix`. -/
def blockDecodingMatrix (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ) :
    Matrix (Fin (m * n₀)) (Fin (m * k₀) → A) ℝ :=
  Matrix.of fun j w ↦
    P₀.decodingMatrix (finProdFinEquiv.symm j).2 (blockWord m k₀ w (finProdFinEquiv.symm j).1)

theorem blockDecodingMatrix_def (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ) :
    P₀.blockDecodingMatrix m =
      Matrix.of fun j w ↦
        P₀.decodingMatrix (finProdFinEquiv.symm j).2
          (blockWord m k₀ w (finProdFinEquiv.symm j).1) := by rfl

@[simp, grind =]
theorem blockDecodingMatrix_apply (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ) (j : Fin (m * n₀))
    (w : Fin (m * k₀) → A) :
    P₀.blockDecodingMatrix m j w =
      P₀.decodingMatrix (finProdFinEquiv.symm j).2
        (blockWord m k₀ w (finProdFinEquiv.symm j).1) := by rfl

private lemma hammingNorm_comp_finProdFinEquiv {m n₀ : ℕ} (f : Fin m → Fin n₀ → ℝ) :
    hammingNorm
        (fun j : Fin (m * n₀) ↦ f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) =
      ∑ b : Fin m, hammingNorm (f b) := by
  have h := Equiv.hammingNorm_comp finProdFinEquiv
    (fun j : Fin (m * n₀) ↦ f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
  rw [← h]
  have hcomp :
      ((fun j : Fin (m * n₀) ↦ f (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) ∘
        ⇑finProdFinEquiv) = fun p : Fin m × Fin n₀ ↦ f p.1 p.2 := by
    ext p
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply]
  rw [hcomp]
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- Given a single block protocol `P₀ : Protocol A k₀ n₀ ℓ₀`, its $m$-fold block replication
$\mathbf{D} = \mathbf{I}_m \otimes \mathbf{M}$ forms an $\mathcal{A}$-protocol with parameters
$(m k_0, m n_0, m \ell_0)$. -/
def blockReplicate (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ) :
    Protocol A (m * k₀) (m * n₀) (m * ℓ₀) where
  encodingMatrix := P₀.blockEncodingMatrix m
  decodingMatrix := P₀.blockDecodingMatrix m
  mul_eq_targetMatrix := by
    ext i w
    simp only [Matrix.mul_apply, blockEncodingMatrix, blockDecodingMatrix, submatrix_apply,
      kroneckerMap_apply, Matrix.of_apply, targetMatrix_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hsum : ∑ b : Fin m, ∑ j₀ : Fin n₀,
        (if (finProdFinEquiv.symm i).1 = b then (1 : ℝ) else 0) *
          P₀.encodingMatrix (finProdFinEquiv.symm i).2 j₀ *
          P₀.decodingMatrix j₀ (blockWord m k₀ w b) =
        ∑ j₀ : Fin n₀,
          P₀.encodingMatrix (finProdFinEquiv.symm i).2 j₀ *
            P₀.decodingMatrix j₀ (blockWord m k₀ w (finProdFinEquiv.symm i).1) := by
      have hinner : ∀ b : Fin m,
          (∑ j₀ : Fin n₀,
            (if (finProdFinEquiv.symm i).1 = b then (1 : ℝ) else 0) *
              P₀.encodingMatrix (finProdFinEquiv.symm i).2 j₀ *
              P₀.decodingMatrix j₀ (blockWord m k₀ w b)) =
          if (finProdFinEquiv.symm i).1 = b then
            ∑ j₀ : Fin n₀,
              P₀.encodingMatrix (finProdFinEquiv.symm i).2 j₀ *
                P₀.decodingMatrix j₀ (blockWord m k₀ w b)
          else 0 := by
        intro b
        by_cases hb : (finProdFinEquiv.symm i).1 = b
        · subst hb
          simp
        · simp
      simp_rw [hinner]
      simp
    rw [hsum]
    have h := congrFun (congrFun P₀.mul_eq_targetMatrix (finProdFinEquiv.symm i).2)
      (blockWord m k₀ w (finProdFinEquiv.symm i).1)
    simp only [Matrix.mul_apply, targetMatrix_apply, blockWord] at h
    rw [h, Prod.mk.eta, Equiv.apply_symm_apply]
  col_hammingNorm_le w := by
    dsimp [blockDecodingMatrix]
    rw [hammingNorm_comp_finProdFinEquiv
      (fun b j₀ ↦ P₀.decodingMatrix j₀ (blockWord m k₀ w b))]
    calc ∑ b : Fin m, hammingNorm (fun j₀ ↦ P₀.decodingMatrix j₀ (blockWord m k₀ w b))
        ≤ ∑ _b : Fin m, ℓ₀ := Finset.sum_le_sum fun b _ ↦ P₀.col_hammingNorm_le _
      _ = m * ℓ₀ := by simp

@[simp]
theorem blockReplicate_encodingMatrix (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ) :
    (P₀.blockReplicate m).encodingMatrix = P₀.blockEncodingMatrix m := by rfl

@[simp]
theorem blockReplicate_decodingMatrix (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ) :
    (P₀.blockReplicate m).decodingMatrix = P₀.blockDecodingMatrix m := by rfl

/-- In `P₀.blockReplicate m`, every block $b \in [m]$ of every decoding column uses at most
$\ell_0$ nonzero entries. -/
theorem hammingNorm_blockReplicate_block_le (P₀ : Protocol A k₀ n₀ ℓ₀) (m : ℕ)
    (w : Fin (m * k₀) → A) (b : Fin m) :
    hammingNorm (fun j₀ : Fin n₀ ↦
      (P₀.blockReplicate m).decodingMatrix (finProdFinEquiv (b, j₀)) w) ≤ ℓ₀ := by
  have hEq : (fun j₀ : Fin n₀ ↦
      (P₀.blockReplicate m).decodingMatrix (finProdFinEquiv (b, j₀)) w) =
      fun j₀ : Fin n₀ ↦ P₀.decodingMatrix j₀ (blockWord m k₀ w b) := by
    ext j₀
    rw [blockReplicate_decodingMatrix, blockDecodingMatrix_apply, Equiv.symm_apply_apply]
  rw [hEq]
  exact P₀.col_hammingNorm_le (blockWord m k₀ w b)

/-- Any single $\mathcal{A}$-protocol with parameters $(k_0, n_0, \ell_0)$ and $k_0 \ge 1$ generates
an infinite family of block protocols showing that $(n_0 / k_0, \ell_0 / k_0)$ is
$\mathcal{A}$-feasible. -/
theorem isFeasiblePair_of_protocol (P₀ : Protocol A k₀ n₀ ℓ₀) (hk₀ : 1 ≤ k₀) :
    IsFeasiblePair A ((n₀ : ℝ) / (k₀ : ℝ), (ℓ₀ : ℝ) / (k₀ : ℝ)) := by
  rw [isFeasiblePair_def]
  refine ⟨fun m ↦ (m + 1) * k₀, fun m ↦ (m + 1) * n₀, fun m ↦ (m + 1) * ℓ₀, ?_, ?_, ?_⟩
  · intro a b hab
    exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hab) hk₀
  · intro m
    exact ⟨P₀.blockReplicate (m + 1)⟩
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    ext
    · dsimp
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm]
    · dsimp
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hm]

end Protocol

/-! ### 3. Subspace sign-vector bound and Theorem 1 -/

private def coordRestrictLinearMap {k : ℕ} (V : Submodule ℝ (Fin k → ℝ)) (I : Finset (Fin k)) :
    V →ₗ[ℝ] (I → ℝ) where
  toFun v j := v.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma exists_finset_card_le_finrank_ker_coordRestrict_eq_bot {k : ℕ}
    (V : Submodule ℝ (Fin k → ℝ)) :
    ∃ I : Finset (Fin k), I.card ≤ Module.finrank ℝ V ∧
      LinearMap.ker (coordRestrictLinearMap V I) = ⊥ := by
  classical
  have hstep : ∀ (m : ℕ) (I : Finset (Fin k)),
      Module.finrank ℝ (LinearMap.ker (coordRestrictLinearMap V I)) ≤ m →
      ∃ J : Finset (Fin k), J.card ≤ I.card + m ∧
        LinearMap.ker (coordRestrictLinearMap V J) = ⊥ := by
    intro m
    induction m with
    | zero =>
      intro I h0
      refine ⟨I, by omega, ?_⟩
      exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    | succ m ih =>
      intro I hm
      by_cases hbot : LinearMap.ker (coordRestrictLinearMap V I) = ⊥
      · exact ⟨I, by omega, hbot⟩
      · obtain ⟨v, hvKer, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hvFunNe : (v : Fin k → ℝ) ≠ 0 := fun h0 ↦ hvNe (Subtype.ext h0)
        obtain ⟨j, hjNe⟩ : ∃ j : Fin k, (v : Fin k → ℝ) j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hvFunNe (funext hall)
        have hjNotMem : j ∉ I := by
          intro hjI
          have h0 := congrFun (LinearMap.mem_ker.mp hvKer) ⟨j, hjI⟩
          exact hjNe h0
        have hlt : LinearMap.ker (coordRestrictLinearMap V (insert j I)) <
            LinearMap.ker (coordRestrictLinearMap V I) := by
          refine lt_of_le_of_ne ?_ ?_
          · intro u hu
            rw [LinearMap.mem_ker] at hu ⊢
            ext i
            exact congrFun hu ⟨i.1, Finset.mem_insert_of_mem i.2⟩
          · intro hEq
            have hvIns : v ∈ LinearMap.ker (coordRestrictLinearMap V (insert j I)) :=
              hEq.symm ▸ hvKer
            have h0 := congrFun (LinearMap.mem_ker.mp hvIns) ⟨j, Finset.mem_insert_self j I⟩
            exact hjNe h0
        have hfin_lt :
            Module.finrank ℝ (LinearMap.ker (coordRestrictLinearMap V (insert j I))) <
              Module.finrank ℝ (LinearMap.ker (coordRestrictLinearMap V I)) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨J, hJcard, hJbot⟩ := ih (insert j I) (by omega)
        rw [Finset.card_insert_of_notMem hjNotMem] at hJcard
        exact ⟨J, by omega, hJbot⟩
  have h0 : Module.finrank ℝ (LinearMap.ker (coordRestrictLinearMap V ∅)) ≤
      Module.finrank ℝ V := Submodule.finrank_le _
  obtain ⟨J, hJcard, hJbot⟩ := hstep (Module.finrank ℝ V) ∅ h0
  rw [Finset.card_empty, zero_add] at hJcard
  exact ⟨J, hJcard, hJbot⟩

/-- **Raviv–Bitar–Yaakobi Lemma 1** (`\cite[Lemma 1]{RavivYaakobi_22}`): any subspace
$V \le \mathbb{R}^k$ contains at most $2^{\dim V}$ sign vectors in $\{\pm 1\}^k$. -/
theorem ncard_signVec_mem_submodule_le {k : ℕ} (V : Submodule ℝ (Fin k → ℝ)) :
    ({w : Fin k → pmOneAlphabet | coeSignVec w ∈ V} : Set _).ncard ≤
      2 ^ Module.finrank ℝ V := by
  classical
  obtain ⟨I, hIcard, hIker⟩ := exists_finset_card_le_finrank_ker_coordRestrict_eq_bot V
  let sFin : Finset (Fin k → pmOneAlphabet) :=
    Finset.univ.filter fun w : Fin k → pmOneAlphabet ↦ coeSignVec w ∈ V
  have hsEq : (sFin : Set (Fin k → pmOneAlphabet)) =
      {w : Fin k → pmOneAlphabet | coeSignVec w ∈ V} := by
    ext w
    simp [sFin]
  rw [← hsEq, Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun (w : Fin k → pmOneAlphabet) (j : I) ↦ w j.1) sFin := by
    intro u hu v hv huv
    simp only [sFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hEq : coordRestrictLinearMap V I ⟨coeSignVec u, hu⟩ =
        coordRestrictLinearMap V I ⟨coeSignVec v, hv⟩ := by
      ext j
      simp only [coordRestrictLinearMap, LinearMap.coe_mk, AddHom.coe_mk, coeSignVec_apply]
      exact congrArg (fun a : pmOneAlphabet ↦ (a : ℝ)) (congrFun huv j)
    have hSubEq := (LinearMap.ker_eq_bot.mp hIker) hEq
    exact coeSignVec_injective k (Subtype.ext_iff.mp hSubEq)
  have hle1 : sFin.card ≤ Fintype.card (I → pmOneAlphabet) :=
    Finset.card_le_card_of_injOn (fun w j ↦ w j.1) (fun _ _ ↦ Finset.mem_univ _) hinj
  have hcard : Fintype.card (I → pmOneAlphabet) = 2 ^ I.card := by
    simp
  rw [hcard] at hle1
  exact hle1.trans (Nat.pow_le_pow_right (by decide) hIcard)

/-- For any encoding matrix $\mathbf{D} \in \mathbb{R}^{k \times n}$ and column subset
$\mathcal{S} \subseteq [n]$, the span of $\mathbf{D}|_{\mathcal{S}}$ contains at most
$2^{\lvert\mathcal{S}\rvert}$ vectors in $\{\pm 1\}^k$. -/
theorem ncard_signVec_mem_colSubspace_le {k n : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    (S : Finset (Fin n)) :
    ({w : Fin k → pmOneAlphabet | coeSignVec w ∈ colSubspace D S} : Set _).ncard ≤
      2 ^ S.card :=
  (ncard_signVec_mem_submodule_le (colSubspace D S)).trans
    (Nat.pow_le_pow_right (by decide) (finrank_colSubspace_le D S))

/-- **Theorem 1** (`\label{thm:old_bound}`, Lower Bound in Ramkumar–Raviv–Tamo):
A $\{\pm 1\}$-protocol with parameters $(k, n, \ell)$ (with $\ell \le n$) must satisfy
$\binom{n}{\ell} 2^\ell \ge 2^k$. -/
theorem two_pow_le_choose_mul_two_pow {k n ℓ : ℕ} (P : PmOneProtocol k n ℓ) (hℓ : ℓ ≤ n) :
    2 ^ k ≤ n.choose ℓ * 2 ^ ℓ := by
  classical
  let subSets : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard ℓ
  let spanSignVecs (S : Finset (Fin n)) : Finset (Fin k → pmOneAlphabet) :=
    Finset.univ.filter fun w : Fin k → pmOneAlphabet ↦
      coeSignVec w ∈ colSubspace P.encodingMatrix S
  have hcover : (Finset.univ : Finset (Fin k → pmOneAlphabet)) ⊆
      subSets.biUnion spanSignVecs := by
    intro w _
    obtain ⟨S, hS, hwS⟩ := P.exists_mem_powersetCard_mem_colSubspace hℓ w
    rw [← coeSignVec_def] at hwS
    exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩⟩
  calc 2 ^ k
      = (Finset.univ : Finset (Fin k → pmOneAlphabet)).card := by
        rw [Finset.card_univ, card_signVec]
    _ ≤ (subSets.biUnion spanSignVecs).card := Finset.card_le_card hcover
    _ ≤ ∑ S ∈ subSets, (spanSignVecs S).card := Finset.card_biUnion_le
    _ ≤ ∑ S ∈ subSets, 2 ^ ℓ := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hScard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
        have hEq : (spanSignVecs S : Set (Fin k → pmOneAlphabet)) =
            {w : Fin k → pmOneAlphabet | coeSignVec w ∈ colSubspace P.encodingMatrix S} := by
          ext w
          simp [spanSignVecs]
        rw [← Set.ncard_coe_finset, hEq]
        exact (ncard_signVec_mem_colSubspace_le P.encodingMatrix S).trans_eq (by rw [hScard])
    _ = n.choose ℓ * 2 ^ ℓ := by
        rw [Finset.sum_const, smul_eq_mul]
        simp [subSets]

end Papers.arxiv_2508_00183
