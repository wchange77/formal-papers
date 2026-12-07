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

public import Papers.arxiv_2508_00183.ApproxRecovery

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Converse Bounds for Approximate Recovery and Literal Proposition 1 Refutations

This module establishes the information-theoretic converse bounds for $\varepsilon$-approximation
$\{\pm 1\}$-protocols and uses them to give explicit finite-code counterexamples refuting
the literal statement of Proposition 1 (`v2/approx.tex:14-17`) when complement-closure (or the
repaired conditions $r + b \le k_0$ and $2r \le k_0$) is omitted:

1. **Spectral redundancy lower bound $1 - \nu \le \varepsilon$**:
   - Bessel's inequality and the Rademacher average
     $\sum_{\mathbf{w} \in \{\pm 1\}^k} \langle\mathbf{w}, \mathbf{z}\rangle^2 =
     2^k \lVert\mathbf{z}\rVert_2^2$
     on `EuclideanSpace ℝ (Fin k)` imply $1 - n / k \le \varepsilon$ for any
     `PmOneApproxProtocol ε k n ℓ` with $k \ge 1$ (`approxProtocol_one_sub_div_le`), and hence
     $1 - \nu \le \varepsilon$ for any $\varepsilon$-approximately feasible pair $(\nu, \mu)$
     (`one_sub_fst_le_of_isPmOneApproxFeasiblePair`).
2. **Schläfli subspace sign-pattern bound and approximate entropy converse**:
   - Coordinate sign patterns `signPatternVec` of an arbitrary subspace
     $V \le \mathbb{R}^k$ satisfy
     $\lvert\mathrm{signPatternFinset}(V)\rvert \le \mathrm{hammingBallVolume}(2, k, \dim V)$
     (`card_signPatternFinset_le`).
   - Combining with the Hamming-ball error bound (`hammingDist_signPatternVec_le_l2SqNorm`) yields
     $2^k \le \binom{n}{\ell'} \cdot \mathrm{hammingBallVolume}(2, k, \ell') \cdot
     \mathrm{hammingBallVolume}(2, k, \lfloor\varepsilon k\rfloor)$
     (`two_pow_le_approx_covering_bound`) and the asymptotic entropy lower bound
     $1 \le \nu H_2(\lambda / \nu) + H_2(\lambda) + H_2(\varepsilon)$ for $\varepsilon \le 1/2$
     and $\lambda \le 1/2$ (`one_le_approx_entropy_bound`).
3. **Missing-hypothesis refutations of literal Proposition 1 (`v2/approx.tex:14-17`)**:
   - The explicit two-codeword covering code `twoCodewordSignCode` has cardinality $2$, is its own
     antipodal selector (`isAntipodalSelector_twoCodewordSignCode`), and has covering radius
     $r = k_0 - 1$ (`signCoveringRadius_twoCodewordSignCode`).
   - At $k_0 = 10, r = 9$, literal Proposition 1 Part 2 (`v2/approx.tex:16`) predicts that
     $(1 / 5, 1 / 10)$ is $9 / 25$-feasible, refuted by $1 - 1 / 5 = 4 / 5 > 9 / 25$
     (`not_isPmOneApproxFeasiblePair_literal_prop1_part2`).
   - At $k_0 = 100, r = 99, b = 98$, literal Proposition 1 Part 1 (`v2/approx.tex:14-15`) predicts
     that $(51 / 50, 1 / 50)$ is $98 / 2475$-feasible, refuted by `one_le_approx_entropy_bound`
     (`not_isPmOneApproxFeasiblePair_literal_prop1_part1`).

## Main declarations

- `Papers.arxiv_2508_00183.approxProtocol_one_sub_div_le`,
  `Papers.arxiv_2508_00183.one_sub_fst_le_of_isPmOneApproxFeasiblePair`
- `Papers.arxiv_2508_00183.signPatternVec`,
  `Papers.arxiv_2508_00183.signPatternFinset`,
  `Papers.arxiv_2508_00183.card_signPatternFinset_le`,
  `Papers.arxiv_2508_00183.hammingDist_signPatternVec_le_l2SqNorm`
- `Papers.arxiv_2508_00183.two_pow_le_approx_covering_bound`,
  `Papers.arxiv_2508_00183.one_le_approx_entropy_bound`
- `Papers.arxiv_2508_00183.twoCodewordSignCode`,
  `Papers.arxiv_2508_00183.isAntipodalSelector_twoCodewordSignCode`,
  `Papers.arxiv_2508_00183.signCoveringRadius_twoCodewordSignCode`
- `Papers.arxiv_2508_00183.not_isPmOneApproxFeasiblePair_literal_prop1_part1`,
  `Papers.arxiv_2508_00183.not_isPmOneApproxFeasiblePair_literal_prop1_part2`

## Source correspondence

- `v2/approx.tex`:
  - Lines 14–17 (Proposition 1): repaired in `ApproxRecovery.lean`; literal missing-hypothesis
    refutations proved in `not_isPmOneApproxFeasiblePair_literal_prop1_part1` and
    `not_isPmOneApproxFeasiblePair_literal_prop1_part2`.

## Formalization Notes

Proposition 1 (`v2/approx.tex:14-17`) omits complement-closure (or $r + b \le k_0$ and
$2 r \le k_0$), rendering both literal parts false as proved by
`not_isPmOneApproxFeasiblePair_literal_prop1_part1` and
`not_isPmOneApproxFeasiblePair_literal_prop1_part2`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_00183

open Filter Finset Function Matrix Set
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Spectral lower bound `1 - ν ≤ ε` -/

private lemma bessel_ineq_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ι → E} (hu : Orthonormal ℝ u) (x : E) :
    ∑ r : ι, (inner ℝ (u r) x) ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let p : E := ∑ r : ι, (inner ℝ (u r) x) • u r
  have hnonneg : 0 ≤ ‖x - p‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq] at hnonneg
  have hu_orth : ∀ r s : ι, inner ℝ (u r) (u s) = if r = s then 1 else 0 := fun r s ↦ by
    split_ifs with hrs
    · subst hrs
      rw [real_inner_self_eq_norm_sq, hu.1 r, one_pow]
    · exact hu.2 hrs
  have hxp : inner ℝ x p = ∑ r : ι, (inner ℝ (u r) x) ^ 2 := by
    simp only [p, inner_sum, inner_smul_right, real_inner_comm x]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hpx : inner ℝ p x = ∑ r : ι, (inner ℝ (u r) x) ^ 2 := by
    simp only [p, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hpp : inner ℝ p p = ∑ r : ι, (inner ℝ (u r) x) ^ 2 := by
    simp only [p, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [hu_orth]
    simp [sq]
  linarith

private lemma sum_coeSignVec_mul_coeSignVec {k : ℕ} (i j : Fin k) :
    (∑ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w j : ℝ)) =
      if i = j then (2 : ℝ) ^ k else 0 := by
  classical
  split_ifs with hij
  · subst hij
    have hterm : ∀ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w i : ℝ) = 1 := fun w ↦ by
      rw [← sq, sq_coe_pmOneAlphabet]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_signVec, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · let flipCoord : pmOneAlphabet → pmOneAlphabet := fun a ↦
      ⟨-(a : ℝ), by
        rcases mem_pmOneAlphabet_iff (a : ℝ) |>.mp a.2 with h | h <;>
          simp [mem_pmOneAlphabet_iff, h]⟩
    have hflip_invol : ∀ a : pmOneAlphabet, flipCoord (flipCoord a) = a := fun a ↦
      Subtype.ext (neg_neg (a : ℝ))
    let flip : (Fin k → pmOneAlphabet) ≃ (Fin k → pmOneAlphabet) :=
      { toFun := fun w ↦ Function.update w i (flipCoord (w i))
        invFun := fun w ↦ Function.update w i (flipCoord (w i))
        left_inv := fun w ↦ by
          ext r
          by_cases hr : r = i
          · subst hr; simp [hflip_invol]
          · simp [hr]
        right_inv := fun w ↦ by
          ext r
          by_cases hr : r = i
          · subst hr; simp [hflip_invol]
          · simp [hr] }
    have hneg :
        (∑ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w j : ℝ)) =
          -(∑ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w j : ℝ)) := by
      calc (∑ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w j : ℝ))
          = ∑ w : Fin k → pmOneAlphabet, ((flip w i : ℝ) * (flip w j : ℝ)) := by
            symm
            exact Fintype.sum_equiv flip _ _ fun w ↦ rfl
        _ = ∑ w : Fin k → pmOneAlphabet, -((w i : ℝ) * (w j : ℝ)) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hj : j ≠ i := fun h ↦ hij h.symm
            have hi : (flip w i : ℝ) = -(w i : ℝ) := by simp [flip, flipCoord]
            have hjj : (flip w j : ℝ) = (w j : ℝ) := by simp [flip, hj]
            rw [hi, hjj, neg_mul]
        _ = -(∑ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w j : ℝ)) := by
            rw [Finset.sum_neg_distrib]
    linarith

private lemma sum_sq_inner_coeSignVec {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) :
    (∑ w : Fin k → pmOneAlphabet,
        (inner ℝ (WithLp.toLp 2 (coeSignVec w)) z) ^ 2) =
      (2 : ℝ) ^ k * ‖z‖ ^ 2 := by
  have hinner : ∀ w : Fin k → pmOneAlphabet,
      (inner ℝ (WithLp.toLp 2 (coeSignVec w)) z) ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, ((w i : ℝ) * (w j : ℝ)) * (z.ofLp i * z.ofLp j) := by
    intro w
    have h1 : inner ℝ (WithLp.toLp 2 (coeSignVec w)) z =
        ∑ i : Fin k, (w i : ℝ) * z.ofLp i := by
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [dotProduct, coeSignVec_apply, mul_comm]
    rw [h1, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hswap :
      (∑ i : Fin k, ∑ w : Fin k → pmOneAlphabet, ∑ j : Fin k,
          ((w i : ℝ) * (w j : ℝ)) * (z.ofLp i * z.ofLp j)) =
        ∑ i : Fin k, ∑ j : Fin k,
          (∑ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w j : ℝ)) *
            (z.ofLp i * z.ofLp j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap]
  have hdiag : ∀ i : Fin k,
      (∑ j : Fin k,
        (∑ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w j : ℝ)) * (z.ofLp i * z.ofLp j)) =
      (2 : ℝ) ^ k * (z.ofLp i) ^ 2 := fun i ↦ by
    have hterm : ∀ j : Fin k,
        (∑ w : Fin k → pmOneAlphabet, (w i : ℝ) * (w j : ℝ)) * (z.ofLp i * z.ofLp j) =
          if j = i then (2 : ℝ) ^ k * (z.ofLp i) ^ 2 else 0 := fun j ↦ by
      rw [sum_coeSignVec_mul_coeSignVec i j]
      by_cases hij : j = i
      · subst hij
        simp [sq]
      · have hij' : i ≠ j := Ne.symm hij
        simp [hij, hij']
    simp_rw [hterm]
    simp
  simp_rw [hdiag, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

/-- Finite-block spectral redundancy bound (`v2/approx.tex`): every $\varepsilon$-approximate
$\{\pm 1\}$-protocol `P : PmOneApproxProtocol ε k n ℓ` with $k \ge 1$ satisfies
$1 - n / k \le \varepsilon$. -/
theorem approxProtocol_one_sub_div_le {ε : ℝ} {k n ℓ : ℕ} (P : PmOneApproxProtocol ε k n ℓ)
    (hk : 1 ≤ k) :
    1 - (n : ℝ) / (k : ℝ) ≤ ε := by
  let toE : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap
  let T : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := toE.comp P.encodingMatrix.mulVecLin
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.range T
  have hfin_n : Module.finrank ℝ (Fin n → ℝ) = n := by
    rw [← (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).finrank_eq, finrank_euclideanSpace_fin]
  have hfin_V : Module.finrank ℝ V ≤ n := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [hfin_n] at h
    exact le_trans (Nat.le_add_right _ _) h.le
  have hfin_orth : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = k := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal V
  let b := stdOrthonormalBasis ℝ Vᗮ
  let u : Fin (Module.finrank ℝ Vᗮ) → EuclideanSpace ℝ (Fin k) := fun r ↦ (b r : Vᗮ)
  have hu_orth : Orthonormal ℝ u :=
    ⟨fun r ↦ b.orthonormal.1 r, fun {r s} hrs ↦ b.orthonormal.2 hrs⟩
  have hrad :
      (Module.finrank ℝ Vᗮ : ℝ) * (2 : ℝ) ^ k =
        ∑ r : Fin (Module.finrank ℝ Vᗮ), ∑ w : Fin k → pmOneAlphabet,
          (inner ℝ (u r) (toE (coeSignVec w))) ^ 2 := by
    have hconst : ∀ r : Fin (Module.finrank ℝ Vᗮ),
        (∑ w : Fin k → pmOneAlphabet, (inner ℝ (u r) (toE (coeSignVec w))) ^ 2) =
          (2 : ℝ) ^ k := fun r ↦ by
      have hcomm : ∀ w : Fin k → pmOneAlphabet,
          inner ℝ (u r) (toE (coeSignVec w)) =
            inner ℝ (WithLp.toLp 2 (coeSignVec w)) (u r) := fun w ↦ by
        rw [real_inner_comm]; rfl
      simp_rw [hcomm, sum_sq_inner_coeSignVec, hu_orth.1 r, one_pow, mul_one]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinner_eq : ∀ (r : Fin (Module.finrank ℝ Vᗮ)) (w : Fin k → pmOneAlphabet),
      inner ℝ (u r) (toE (coeSignVec w)) =
        inner ℝ (u r) (toE (coeSignVec w) - toE (P.encodingMatrix *ᵥ P.decodeCol w)) := by
    intro r w
    have hv : toE (P.encodingMatrix *ᵥ P.decodeCol w) ∈ V :=
      ⟨P.decodeCol w, rfl⟩
    have horth : inner ℝ (u r) (toE (P.encodingMatrix *ᵥ P.decodeCol w)) = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hv (b r).2
    rw [inner_sub_right, horth, sub_zero]
  have hsum_ub :
      (∑ w : Fin k → pmOneAlphabet, ∑ r : Fin (Module.finrank ℝ Vᗮ),
          (inner ℝ (u r) (toE (coeSignVec w) - toE (P.encodingMatrix *ᵥ P.decodeCol w))) ^ 2) ≤
        (2 : ℝ) ^ k * (ε * (k : ℝ)) := by
    calc (∑ w : Fin k → pmOneAlphabet, ∑ r : Fin (Module.finrank ℝ Vᗮ),
            (inner ℝ (u r)
              (toE (coeSignVec w) - toE (P.encodingMatrix *ᵥ P.decodeCol w))) ^ 2)
        ≤ ∑ w : Fin k → pmOneAlphabet,
            ‖toE (coeSignVec w) - toE (P.encodingMatrix *ᵥ P.decodeCol w)‖ ^ 2 := by
          refine Finset.sum_le_sum fun w _ ↦ bessel_ineq_orthonormal hu_orth _
      _ = ∑ w : Fin k → pmOneAlphabet,
            l2SqNorm (fun i ↦ (w i : ℝ) - (P.encodingMatrix *ᵥ P.decodeCol w) i) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hsub :
              toE (coeSignVec w - P.encodingMatrix *ᵥ P.decodeCol w) =
                (WithLp.equiv 2 (Fin k → ℝ)).symm
                  (fun i ↦ (w i : ℝ) - (P.encodingMatrix *ᵥ P.decodeCol w) i) := by
            ext i
            simp [toE, coeSignVec_apply]
          rw [← map_sub, hsub, ← l2SqNorm_eq_norm_sq]
      _ ≤ ∑ _w : Fin k → pmOneAlphabet, ε * (k : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ P.l2SqNorm_sub_mulVec_decodeCol_le w
      _ = (2 : ℝ) ^ k * (ε * (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, card_signVec, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
  have hcombined : (Module.finrank ℝ Vᗮ : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (ε * (k : ℝ)) := by
    calc (Module.finrank ℝ Vᗮ : ℝ) * (2 : ℝ) ^ k
        = ∑ r, ∑ w, (inner ℝ (u r) (toE (coeSignVec w))) ^ 2 := hrad
      _ = ∑ r, ∑ w,
            (inner ℝ (u r) (toE (coeSignVec w) - toE (P.encodingMatrix *ᵥ P.decodeCol w))) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          rw [hinner_eq r w]
      _ = ∑ w, ∑ r,
            (inner ℝ (u r) (toE (coeSignVec w) - toE (P.encodingMatrix *ᵥ P.decodeCol w))) ^ 2 :=
          Finset.sum_comm
      _ ≤ (2 : ℝ) ^ k * (ε * (k : ℝ)) := hsum_ub
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have horth_le : (Module.finrank ℝ Vᗮ : ℝ) ≤ ε * (k : ℝ) := by
    nlinarith
  have hkn : (k : ℝ) - (n : ℝ) ≤ (Module.finrank ℝ Vᗮ : ℝ) := by
    have : k - n ≤ Module.finrank ℝ Vᗮ := by omega
    have h1 : ((k - n : ℕ) : ℝ) ≤ (Module.finrank ℝ Vᗮ : ℝ) := Nat.cast_le.mpr this
    have h2 : (k : ℝ) - (n : ℝ) ≤ ((k - n : ℕ) : ℝ) := by
      by_cases hkn_le : n ≤ k
      · rw [Nat.cast_sub hkn_le]
      · have hk_lt : k ≤ n := Nat.le_of_not_ge hkn_le
        have : (k : ℝ) - (n : ℝ) ≤ 0 := by
          have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_lt
          linarith
        exact this.trans (Nat.cast_nonneg _)
    exact h2.trans h1
  have hsub_le : (k : ℝ) - (n : ℝ) ≤ ε * (k : ℝ) := hkn.trans horth_le
  have hdiv := div_le_div_of_nonneg_right hsub_le hk_pos.le
  rwa [sub_div, div_self hk_pos.ne', mul_div_cancel_right₀ _ hk_pos.ne'] at hdiv

/-- Any $\varepsilon$-approximately $\{\pm 1\}$-feasible pair $(\nu, \mu)$ satisfies
$1 - \nu \le \varepsilon$. -/
theorem one_sub_fst_le_of_isPmOneApproxFeasiblePair {ε ν μ : ℝ}
    (hfeas : IsPmOneApproxFeasiblePair ε (ν, μ)) :
    1 - ν ≤ ε := by
  rw [isPmOneApproxFeasiblePair_def, isApproxFeasiblePair_def] at hfeas
  rcases hfeas with ⟨k, n, ℓ, hk, hP, hlim⟩
  rw [Prod.tendsto_iff] at hlim
  have hlim_n : Tendsto (fun i ↦ (n i : ℝ) / (k i : ℝ)) atTop (nhds ν) := hlim.1
  have hlim_sub : Tendsto (fun i ↦ 1 - (n i : ℝ) / (k i : ℝ)) atTop (nhds (1 - ν)) :=
    tendsto_const_nhds.sub hlim_n
  refine le_of_tendsto hlim_sub ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  obtain ⟨Pi⟩ := hP i
  exact approxProtocol_one_sub_div_le Pi (hi.trans (StrictMono.id_le hk i))

/-! ### 2. Schläfli subspace sign-pattern bound and approximate entropy converse -/

/-- Sign pattern vector of $\mathbf{x} \in \mathbb{R}^k$, sending nonnegative entries to $+1$ and
strictly negative entries to $-1$. -/
noncomputable def signPatternVec {k : ℕ} (x : Fin k → ℝ) : Fin k → pmOneAlphabet :=
  fun i ↦ if 0 ≤ x i then ⟨1, one_mem_pmOneAlphabet⟩ else ⟨-1, neg_one_mem_pmOneAlphabet⟩

theorem signPatternVec_def {k : ℕ} (x : Fin k → ℝ) :
    signPatternVec x =
      fun i ↦ if 0 ≤ x i then ⟨1, one_mem_pmOneAlphabet⟩ else ⟨-1, neg_one_mem_pmOneAlphabet⟩ := by
  rfl

@[simp, grind =]
theorem signPatternVec_apply {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    signPatternVec x i =
      if 0 ≤ x i then ⟨1, one_mem_pmOneAlphabet⟩ else ⟨-1, neg_one_mem_pmOneAlphabet⟩ := by rfl

/-- The finset of $\{\pm 1\}^k$-sign patterns realized by vectors in a linear subspace
$V \le \mathbb{R}^k$. -/
noncomputable def signPatternFinset {k : ℕ} (V : Submodule ℝ (Fin k → ℝ)) :
    Finset (Fin k → pmOneAlphabet) :=
  @Finset.filter _ (fun w ↦ ∃ v ∈ V, signPatternVec v = w) (Classical.decPred _) Finset.univ

theorem signPatternFinset_def {k : ℕ} (V : Submodule ℝ (Fin k → ℝ)) :
    signPatternFinset V =
      @Finset.filter _ (fun w ↦ ∃ v ∈ V, signPatternVec v = w)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_signPatternFinset_iff {k : ℕ} (V : Submodule ℝ (Fin k → ℝ))
    (w : Fin k → pmOneAlphabet) :
    w ∈ signPatternFinset V ↔ ∃ v ∈ V, signPatternVec v = w := by
  simp [signPatternFinset]

private lemma hammingBallVolume_mono_radius (q n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    TauCeti.hammingBallVolume q n r₁ ≤ TauCeti.hammingBallVolume q n r₂ := by
  rw [TauCeti.hammingBallVolume_def, TauCeti.hammingBallVolume_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hr 1))

private lemma hammingBallVolume_two_succ_succ (k d : ℕ) :
    TauCeti.hammingBallVolume 2 (k + 1) (d + 1) =
      TauCeti.hammingBallVolume 2 k (d + 1) + TauCeti.hammingBallVolume 2 k d := by
  rw [TauCeti.hammingBallVolume_def, TauCeti.hammingBallVolume_def,
    TauCeti.hammingBallVolume_def]
  simp only [Nat.add_one_sub_one, one_pow, mul_one]
  rw [Finset.sum_range_succ' (fun j ↦ (k + 1).choose j) (d + 1), Nat.choose_zero_right]
  have hpascal :
      (∑ j ∈ Finset.range (d + 1), (k + 1).choose (j + 1)) =
        (∑ j ∈ Finset.range (d + 1), k.choose j) +
          (∑ j ∈ Finset.range (d + 1), k.choose (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, add_comm]
  rw [hpascal, Finset.sum_range_succ' (fun j ↦ k.choose j) (d + 1), Nat.choose_zero_right]
  omega

private lemma signPatternVec_tail {k : ℕ} (v : Fin (k + 1) → ℝ) :
    signPatternVec (Fin.tail v) = Fin.tail (signPatternVec v) := by
  funext i
  rw [signPatternVec_apply, Fin.tail, Fin.tail, signPatternVec_apply]

/-- **Schläfli / subspace sign-pattern bound**: any subspace $V \le \mathbb{R}^k$ of dimension
$d = \dim V$ realizes at most $\sum_{j=0}^d \binom{k}{j} = \mathrm{hammingBallVolume}(2, k, d)$
sign patterns in $\{\pm 1\}^k$. -/
theorem card_signPatternFinset_le :
    ∀ (k : ℕ) (V : Submodule ℝ (Fin k → ℝ)),
      (signPatternFinset V).card ≤ TauCeti.hammingBallVolume 2 k (Module.finrank ℝ V) := by
  intro k
  induction k with
  | zero =>
    intro V
    calc (signPatternFinset V).card
        ≤ (Finset.univ : Finset (Fin 0 → pmOneAlphabet)).card :=
          Finset.card_le_univ _
      _ = 1 := by simp
      _ ≤ TauCeti.hammingBallVolume 2 0 (Module.finrank ℝ V) :=
          TauCeti.hammingBallVolume_pos 2 0 _
  | succ k ih =>
    intro V
    classical
    let tailLin : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := Fin.tail
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let coord0 : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (0 : Fin (k + 1))
    let V' : Submodule ℝ (Fin k → ℝ) := V.map tailLin
    let K : Submodule ℝ (Fin (k + 1) → ℝ) := V ⊓ LinearMap.ker coord0
    let K' : Submodule ℝ (Fin k → ℝ) := K.map tailLin
    let posSign : pmOneAlphabet := ⟨1, one_mem_pmOneAlphabet⟩
    let negSign : pmOneAlphabet := ⟨-1, neg_one_mem_pmOneAlphabet⟩
    let S := signPatternFinset V
    let Spos := S.filter fun w ↦ w 0 = posSign
    let Sneg := S.filter fun w ↦ w 0 = negSign
    let Tpos := Spos.image Fin.tail
    let Tneg := Sneg.image Fin.tail
    have hV'_fin : Module.finrank ℝ V' ≤ Module.finrank ℝ V :=
      Submodule.finrank_map_le tailLin V
    have hTpos_sub : Tpos ⊆ signPatternFinset V' := by
      intro w' hw'
      rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
      rcases (mem_signPatternFinset_iff V w).mp (Finset.mem_filter.mp hw).1 with ⟨v, hv, hvw⟩
      refine (mem_signPatternFinset_iff V' (Fin.tail w)).mpr ⟨Fin.tail v, ⟨v, hv, rfl⟩, ?_⟩
      rw [signPatternVec_tail, hvw]
    have hTneg_sub : Tneg ⊆ signPatternFinset V' := by
      intro w' hw'
      rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
      rcases (mem_signPatternFinset_iff V w).mp (Finset.mem_filter.mp hw).1 with ⟨v, hv, hvw⟩
      refine (mem_signPatternFinset_iff V' (Fin.tail w)).mpr ⟨Fin.tail v, ⟨v, hv, rfl⟩, ?_⟩
      rw [signPatternVec_tail, hvw]
    have hSpos_inj : Set.InjOn Fin.tail (Spos : Set (Fin (k + 1) → pmOneAlphabet)) := by
      intro w₁ hw₁ w₂ hw₂ htail
      have h1 : w₁ 0 = posSign := (Finset.mem_filter.mp hw₁).2
      have h2 : w₂ 0 = posSign := (Finset.mem_filter.mp hw₂).2
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact h1.trans h2.symm
      · exact congrFun htail j
    have hSneg_inj : Set.InjOn Fin.tail (Sneg : Set (Fin (k + 1) → pmOneAlphabet)) := by
      intro w₁ hw₁ w₂ hw₂ htail
      have h1 : w₁ 0 = negSign := (Finset.mem_filter.mp hw₁).2
      have h2 : w₂ 0 = negSign := (Finset.mem_filter.mp hw₂).2
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact h1.trans h2.symm
      · exact congrFun htail j
    have hSpos_eq : Spos.card = Tpos.card := (Finset.card_image_of_injOn hSpos_inj).symm
    have hSneg_eq : Sneg.card = Tneg.card := (Finset.card_image_of_injOn hSneg_inj).symm
    have hS_part : S.card = Spos.card + Sneg.card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun w ↦ w 0 = posSign)
      have hEq : (S.filter fun w ↦ ¬(w 0 = posSign)) = Sneg := by
        ext w
        simp only [Sneg, Finset.mem_filter, and_congr_right_iff]
        intro _
        constructor
        · intro hne
          rcases mem_pmOneAlphabet_iff (w 0 : ℝ) |>.mp (w 0).2 with h1 | h1
          · exact False.elim (hne (Subtype.ext h1))
          · exact Subtype.ext h1
        · intro heq hpos
          have h0 : (1 : ℝ) = -1 := by
            simpa [posSign, negSign] using congrArg (fun a : pmOneAlphabet ↦ (a : ℝ))
              (hpos.symm.trans heq)
          norm_num at h0
      rw [hEq] at hpart
      exact hpart.symm
    by_cases hcoord0 : ∀ v ∈ V, v 0 = 0
    · have hSneg_empty : Sneg = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hw' := Finset.mem_filter.mp hw
        rcases (mem_signPatternFinset_iff V w).mp hw'.1 with ⟨v, hv, hvw⟩
        have hv0 : v 0 = 0 := hcoord0 v hv
        have hw0 : w 0 = posSign := by
          rw [← hvw, signPatternVec_apply]
          simp [hv0, posSign]
        have hbad : (1 : ℝ) = -1 := by
          simpa [posSign, negSign] using congrArg (fun a : pmOneAlphabet ↦ (a : ℝ))
            (hw0.symm.trans hw'.2)
        norm_num at hbad
      rw [hS_part, hSneg_empty, Finset.card_empty, add_zero, hSpos_eq]
      calc Tpos.card
          ≤ (signPatternFinset V').card := Finset.card_le_card hTpos_sub
        _ ≤ TauCeti.hammingBallVolume 2 k (Module.finrank ℝ V') := ih V'
        _ ≤ TauCeti.hammingBallVolume 2 k (Module.finrank ℝ V) :=
            hammingBallVolume_mono_radius 2 k hV'_fin
        _ ≤ TauCeti.hammingBallVolume 2 (k + 1) (Module.finrank ℝ V) :=
            TauCeti.hammingBallVolume_mono_length (Nat.le_succ k) _
    · push Not at hcoord0
      rcases hcoord0 with ⟨v₀, hv₀, hv₀_ne⟩
      let f : V →ₗ[ℝ] ℝ := coord0.domRestrict V
      have hf_range : Module.finrank ℝ f.range = 1 := by
        have hne0 : Module.finrank ℝ f.range ≠ 0 := by
          intro h0
          have hbot : f.range = ⊥ := Submodule.finrank_eq_zero.mp h0
          have hmem : v₀ 0 ∈ f.range := ⟨⟨v₀, hv₀⟩, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hv₀_ne hmem
        have hle : Module.finrank ℝ f.range ≤ 1 := by
          simpa using Submodule.finrank_le (R := ℝ) (M := ℝ) f.range
        omega
      have hker_eq : (LinearMap.ker f).map V.subtype = K := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
          K, Submodule.mem_inf, coord0, f]
        constructor
        · rintro ⟨⟨y, hyV⟩, hy0, rfl⟩
          exact ⟨hyV, hy0⟩
        · rintro ⟨hxV, hx0⟩
          exact ⟨⟨x, hxV⟩, hx0, rfl⟩
      have hker_fin : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker f) := by
        rw [← hker_eq]
        exact LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective V.subtype Subtype.val_injective (LinearMap.ker f)).symm
      have hrank_null := LinearMap.finrank_range_add_finrank_ker f
      have hV_pos : 1 ≤ Module.finrank ℝ V := by omega
      have hK_fin : Module.finrank ℝ K + 1 = Module.finrank ℝ V := by omega
      have hK'_fin : Module.finrank ℝ K' ≤ Module.finrank ℝ V - 1 := by
        have h1 : Module.finrank ℝ K' ≤ Module.finrank ℝ K :=
          Submodule.finrank_map_le tailLin K
        omega
      have hinter_sub : Tpos ∩ Tneg ⊆ signPatternFinset K' := by
        intro w' hw'
        rcases Finset.mem_inter.mp hw' with ⟨h1, h2⟩
        rcases Finset.mem_image.mp h1 with ⟨w₁, hw₁, hw₁_tail⟩
        rcases Finset.mem_image.mp h2 with ⟨w₂, hw₂, hw₂_tail⟩
        have hw₁' := Finset.mem_filter.mp hw₁
        have hw₂' := Finset.mem_filter.mp hw₂
        rcases (mem_signPatternFinset_iff V w₁).mp hw₁'.1 with ⟨u, hu, huw⟩
        rcases (mem_signPatternFinset_iff V w₂).mp hw₂'.1 with ⟨v, hv, hvw⟩
        have hu0 : 0 ≤ u 0 := by
          by_contra hu_neg
          have hbad : w₁ 0 = negSign := by
            rw [← huw, signPatternVec_apply]; simp [hu_neg, negSign]
          have h0 : (1 : ℝ) = -1 := by
            simpa [posSign, negSign] using congrArg (fun a : pmOneAlphabet ↦ (a : ℝ))
              (hw₁'.2.symm.trans hbad)
          norm_num at h0
        have hv0 : v 0 < 0 := by
          by_contra hv_nonneg
          have hv_nn : 0 ≤ v 0 := not_lt.mp hv_nonneg
          have hbad : w₂ 0 = posSign := by
            rw [← hvw, signPatternVec_apply]; simp [hv_nn, posSign]
          have h0 : (1 : ℝ) = -1 := by
            simpa [posSign, negSign] using congrArg (fun a : pmOneAlphabet ↦ (a : ℝ))
              (hbad.symm.trans hw₂'.2)
          norm_num at h0
        have hden_pos : 0 < u 0 - v 0 := by linarith
        let t : ℝ := u 0 / (u 0 - v 0)
        have ht0 : 0 ≤ t := div_nonneg hu0 hden_pos.le
        have h1t_pos : 0 < 1 - t := by
          have hEq : 1 - t = (-v 0) / (u 0 - v 0) := by
            dsimp [t]; field_simp [hden_pos.ne']; ring
          rw [hEq]
          exact div_pos (neg_pos.mpr hv0) hden_pos
        let z : Fin (k + 1) → ℝ := (1 - t) • u + t • v
        have hzV : z ∈ V := V.add_mem (V.smul_mem (1 - t) hu) (V.smul_mem t hv)
        have hz0 : z 0 = 0 := by
          dsimp [z, t]
          field_simp [hden_pos.ne']
          ring
        have hzK : z ∈ K := ⟨hzV, hz0⟩
        refine (mem_signPatternFinset_iff K' w').mpr ⟨Fin.tail z, ⟨z, hzK, rfl⟩, ?_⟩
        ext i
        have hu_tail : signPatternVec (Fin.tail u) i = w' i := by
          rw [signPatternVec_tail, huw, hw₁_tail]
        have hv_tail : signPatternVec (Fin.tail v) i = w' i := by
          rw [signPatternVec_tail, hvw, hw₂_tail]
        have hzi : Fin.tail z i = (1 - t) * Fin.tail u i + t * Fin.tail v i := rfl
        rw [signPatternVec_apply, hzi]
        by_cases hwi : 0 ≤ Fin.tail u i
        · have hw'i : w' i = posSign := by
            rw [← hu_tail, signPatternVec_apply]; simp [hwi, posSign]
          have hvi : 0 ≤ Fin.tail v i := by
            by_contra hv_neg
            have hbad : w' i = negSign := by
              rw [← hv_tail, signPatternVec_apply]; simp [hv_neg, negSign]
            have h0 : (1 : ℝ) = -1 := by
              simpa [posSign, negSign] using congrArg (fun a : pmOneAlphabet ↦ (a : ℝ))
                (hw'i.symm.trans hbad)
            norm_num at h0
          have hz_nn : 0 ≤ (1 - t) * Fin.tail u i + t * Fin.tail v i :=
            add_nonneg (mul_nonneg h1t_pos.le hwi) (mul_nonneg ht0 hvi)
          simp [hz_nn, hw'i, posSign]
        · have hui : Fin.tail u i < 0 := not_le.mp hwi
          have hw'i : w' i = negSign := by
            rw [← hu_tail, signPatternVec_apply]; simp [hwi, negSign]
          have hvi : Fin.tail v i < 0 := by
            by_contra hv_nn
            have hv_nn' : 0 ≤ Fin.tail v i := not_lt.mp hv_nn
            have hbad : w' i = posSign := by
              rw [← hv_tail, signPatternVec_apply]; simp [hv_nn', posSign]
            have h0 : (1 : ℝ) = -1 := by
              simpa [posSign, negSign] using congrArg (fun a : pmOneAlphabet ↦ (a : ℝ))
                (hbad.symm.trans hw'i)
            norm_num at h0
          have h1_neg : (1 - t) * Fin.tail u i < 0 := mul_neg_of_pos_of_neg h1t_pos hui
          have h2_le : t * Fin.tail v i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hvi.le
          have hz_neg : ¬(0 ≤ (1 - t) * Fin.tail u i + t * Fin.tail v i) := by linarith
          simp [hz_neg, hw'i, negSign]
      have hd : Module.finrank ℝ V = (Module.finrank ℝ V - 1) + 1 := by omega
      have hvol_eq :
          TauCeti.hammingBallVolume 2 k (Module.finrank ℝ V) +
              TauCeti.hammingBallVolume 2 k (Module.finrank ℝ V - 1) =
            TauCeti.hammingBallVolume 2 (k + 1) (Module.finrank ℝ V) := by
        conv_lhs => arg 1; rw [hd]
        conv_rhs => rw [hd]
        exact (hammingBallVolume_two_succ_succ k (Module.finrank ℝ V - 1)).symm
      rw [hS_part, hSpos_eq, hSneg_eq, ← Finset.card_union_add_card_inter Tpos Tneg]
      calc (Tpos ∪ Tneg).card + (Tpos ∩ Tneg).card
          ≤ (signPatternFinset V').card + (signPatternFinset K').card :=
            Nat.add_le_add (Finset.card_le_card (Finset.union_subset hTpos_sub hTneg_sub))
              (Finset.card_le_card hinter_sub)
        _ ≤ TauCeti.hammingBallVolume 2 k (Module.finrank ℝ V') +
              TauCeti.hammingBallVolume 2 k (Module.finrank ℝ K') :=
            Nat.add_le_add (ih V') (ih K')
        _ ≤ TauCeti.hammingBallVolume 2 k (Module.finrank ℝ V) +
              TauCeti.hammingBallVolume 2 k (Module.finrank ℝ V - 1) :=
            Nat.add_le_add (hammingBallVolume_mono_radius 2 k hV'_fin)
              (hammingBallVolume_mono_radius 2 k hK'_fin)
        _ = TauCeti.hammingBallVolume 2 (k + 1) (Module.finrank ℝ V) := hvol_eq

/-- For every $\mathbf{w} \in \{\pm 1\}^k$ and $\mathbf{v} \in \mathbb{R}^k$, the Hamming
distance between $\mathbf{w}$ and `signPatternVec v` is bounded by the squared $\ell_2$-norm
$\lVert\mathbf{w} - \mathbf{v}\rVert_2^2$. -/
theorem hammingDist_signPatternVec_le_l2SqNorm {k : ℕ} (w : Fin k → pmOneAlphabet)
    (v : Fin k → ℝ) :
    (hammingDist w (signPatternVec v) : ℝ) ≤ l2SqNorm (fun i ↦ (w i : ℝ) - v i) := by
  rw [hammingDist, Finset.card_filter, l2SqNorm_def, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hne
  · simp only [Nat.cast_one]
    rw [signPatternVec_apply] at hne
    by_cases hv : 0 ≤ v i
    · simp only [hv, ↓reduceIte] at hne
      have hw : (w i : ℝ) = -1 := by
        rcases mem_pmOneAlphabet_iff (w i : ℝ) |>.mp (w i).2 with h | h
        · exact False.elim (hne (Subtype.ext h))
        · exact h
      rw [hw]
      nlinarith
    · simp only [hv, ↓reduceIte] at hne
      have hv_lt : v i < 0 := not_le.mp hv
      have hw : (w i : ℝ) = 1 := by
        rcases mem_pmOneAlphabet_iff (w i : ℝ) |>.mp (w i).2 with h | h
        · exact h
        · exact False.elim (hne (Subtype.ext h))
      rw [hw]
      nlinarith
  · simp only [Nat.cast_zero]
    exact sq_nonneg _

/-- Finite covering bound for $\varepsilon$-approximation $\{\pm 1\}$-protocols:
with $\ell' = \min(\ell, n)$,
$2^k \le \binom{n}{\ell'} \cdot \mathrm{hammingBallVolume}(2, k, \ell') \cdot
  \mathrm{hammingBallVolume}(2, k, \lfloor\varepsilon k\rfloor)$. -/
theorem two_pow_le_approx_covering_bound {ε : ℝ} {k n ℓ : ℕ}
    (P : PmOneApproxProtocol ε k n ℓ) :
    2 ^ k ≤
      n.choose (min ℓ n) *
        TauCeti.hammingBallVolume 2 k (min ℓ n) *
        TauCeti.hammingBallVolume 2 k ⌊ε * (k : ℝ)⌋₊ := by
  classical
  let ℓ' := min ℓ n
  let P' : PmOneApproxProtocol ε k n ℓ' := P.monoAccess_min_len
  let r := ⌊ε * (k : ℝ)⌋₊
  have hℓ' : ℓ' ≤ n := min_le_right ℓ n
  have hcov :
      (Finset.univ : Finset (Fin k → pmOneAlphabet)) ⊆
        ((Finset.univ : Finset (Fin n)).powersetCard ℓ').biUnion fun S ↦
          (signPatternFinset (colSubspace P'.encodingMatrix S)).biUnion fun u ↦
            TauCeti.hammingBall u r := by
    intro w _
    let supp := Finset.univ.filter fun j : Fin n ↦ P'.decodeCol w j ≠ 0
    have hsupp_le : supp.card ≤ ℓ' := by
      simpa [supp, hammingNorm, ApproxProtocol.decodeCol_apply] using P'.col_hammingNorm_le w
    obtain ⟨S, hsuppS, hScard⟩ := Finset.exists_superset_card_eq hsupp_le
      (by simpa using hℓ')
    have hS_pow : S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ' :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    let v : Fin k → ℝ := P'.encodingMatrix *ᵥ P'.decodeCol w
    have hv_mem : v ∈ colSubspace P'.encodingMatrix S :=
      mulVec_mem_colSubspace_of_support_subset P'.encodingMatrix fun j hj ↦
        hsuppS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hu_mem : signPatternVec v ∈ signPatternFinset (colSubspace P'.encodingMatrix S) :=
      (mem_signPatternFinset_iff _ _).mpr ⟨v, hv_mem, rfl⟩
    have hd_real : (hammingDist w (signPatternVec v) : ℝ) ≤ ε * (k : ℝ) :=
      (hammingDist_signPatternVec_le_l2SqNorm w v).trans
        (P'.l2SqNorm_sub_mulVec_decodeCol_le w)
    have hd_le : hammingDist (signPatternVec v) w ≤ r := by
      rw [hammingDist_comm]
      exact Nat.le_floor hd_real
    have hw_ball : w ∈ TauCeti.hammingBall (signPatternVec v) r :=
      TauCeti.mem_hammingBall.mpr hd_le
    exact Finset.mem_biUnion.mpr
      ⟨S, hS_pow, Finset.mem_biUnion.mpr ⟨signPatternVec v, hu_mem, hw_ball⟩⟩
  have hcard_pm : Fintype.card pmOneAlphabet = 2 := by
    rw [Fintype.card_coe, card_pmOneAlphabet]
  have hball_card : ∀ u : Fin k → pmOneAlphabet,
      (TauCeti.hammingBall u r).card = TauCeti.hammingBallVolume 2 k r := fun u ↦ by
    rw [TauCeti.card_hammingBall, hcard_pm, Fintype.card_fin]
  have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ',
      ((signPatternFinset (colSubspace P'.encodingMatrix S)).biUnion fun u ↦
        TauCeti.hammingBall u r).card ≤
      TauCeti.hammingBallVolume 2 k ℓ' * TauCeti.hammingBallVolume 2 k r := by
    intro S hS
    have hScard : S.card = ℓ' := (Finset.mem_powersetCard.mp hS).2
    calc ((signPatternFinset (colSubspace P'.encodingMatrix S)).biUnion fun u ↦
            TauCeti.hammingBall u r).card
        ≤ ∑ u ∈ signPatternFinset (colSubspace P'.encodingMatrix S),
            (TauCeti.hammingBall u r).card := Finset.card_biUnion_le
      _ = (signPatternFinset (colSubspace P'.encodingMatrix S)).card *
            TauCeti.hammingBallVolume 2 k r := by
          simp_rw [hball_card, Finset.sum_const, smul_eq_mul]
      _ ≤ TauCeti.hammingBallVolume 2 k (Module.finrank ℝ (colSubspace P'.encodingMatrix S)) *
            TauCeti.hammingBallVolume 2 k r :=
          Nat.mul_le_mul_right _ (card_signPatternFinset_le k _)
      _ ≤ TauCeti.hammingBallVolume 2 k ℓ' * TauCeti.hammingBallVolume 2 k r := by
          refine Nat.mul_le_mul_right _ (hammingBallVolume_mono_radius 2 k ?_)
          exact (finrank_colSubspace_le _ _).trans_eq hScard
  calc 2 ^ k
      = (Finset.univ : Finset (Fin k → pmOneAlphabet)).card := by
        rw [Finset.card_univ, card_signVec]
    _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard ℓ').biUnion fun S ↦
          (signPatternFinset (colSubspace P'.encodingMatrix S)).biUnion fun u ↦
            TauCeti.hammingBall u r).card := Finset.card_le_card hcov
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ',
          ((signPatternFinset (colSubspace P'.encodingMatrix S)).biUnion fun u ↦
            TauCeti.hammingBall u r).card := Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ',
          TauCeti.hammingBallVolume 2 k ℓ' * TauCeti.hammingBallVolume 2 k r :=
        Finset.sum_le_sum hS_bound
    _ = n.choose ℓ' * TauCeti.hammingBallVolume 2 k ℓ' * TauCeti.hammingBallVolume 2 k r := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_assoc]

private lemma hammingBallVolume_two_le_rpow_qaryEntropyBase_min {k r : ℕ} (hk : 1 ≤ k) :
    (TauCeti.hammingBallVolume 2 k r : ℝ) ≤
      (2 : ℝ) ^ ((k : ℝ) * Real.qaryEntropyBase 2 (min ((r : ℝ) / (k : ℝ)) (1 / 2))) := by
  by_cases hr : (r : ℝ) / (k : ℝ) ≤ 1 / 2
  · rw [min_eq_left hr]
    exact TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (by decide) hk
      (by norm_num; exact hr)
  · have hr' : 1 / 2 ≤ (r : ℝ) / (k : ℝ) := le_of_not_ge hr
    rw [min_eq_right hr', Real.qaryEntropyBase_two_half, mul_one, Real.rpow_natCast]
    exact_mod_cast TauCeti.hammingBallVolume_le_pow (q := 2) (by decide) k r

/-- Asymptotic entropy lower bound for $\varepsilon$-approximation $\{\pm 1\}$-protocols:
any $\varepsilon$-approximately feasible pair $(\nu, \mu)$ with $0 \le \varepsilon \le 1 / 2$ and
$\mu \le 1 / 2$ satisfies
$1 \le \nu H_2(\mu / \nu) + H_2(\mu) + H_2(\varepsilon)$. -/
theorem one_le_approx_entropy_bound {ε ν μ : ℝ} (hfeas : IsPmOneApproxFeasiblePair ε (ν, μ))
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) (hμ : μ ≤ 1 / 2) :
    1 ≤ ν * Real.qaryEntropyBase 2 (μ / ν) + Real.qaryEntropyBase 2 μ +
      Real.qaryEntropyBase 2 ε := by
  have hν_lb : 1 - ν ≤ ε := one_sub_fst_le_of_isPmOneApproxFeasiblePair hfeas
  have hν_ge_half : 1 / 2 ≤ ν := by linarith
  have hν_pos : 0 < ν := by linarith
  rw [isPmOneApproxFeasiblePair_def, isApproxFeasiblePair_def] at hfeas
  rcases hfeas with ⟨k, n, ℓ, hk, hP, hlim⟩
  rw [Prod.tendsto_iff] at hlim
  rcases hlim with ⟨hlim_n, hlim_ℓ⟩
  have hμ0 : 0 ≤ μ := by
    refine ge_of_tendsto hlim_ℓ ?_
    filter_upwards with i
    positivity
  have hμν : μ ≤ ν := by linarith
  let ℓ' : ℕ → ℕ := fun i ↦ min (ℓ i) (n i)
  have hlim_ℓ' : Tendsto (fun i ↦ (ℓ' i : ℝ) / (k i : ℝ)) atTop (nhds μ) := by
    have h1 : Tendsto (fun i ↦ min ((ℓ i : ℝ) / (k i : ℝ)) ((n i : ℝ) / (k i : ℝ)))
        atTop (nhds (min μ ν)) := hlim_ℓ.min hlim_n
    rw [min_eq_left hμν] at h1
    refine h1.congr fun i ↦ ?_
    dsimp [ℓ']
    rw [min_div_div_right (by positivity : (0 : ℝ) ≤ (k i : ℝ)), Nat.cast_min]
  have hlim_ℓn : Tendsto (fun i ↦ (ℓ' i : ℝ) / (n i : ℝ)) atTop (nhds (μ / ν)) := by
    have hev : ∀ᶠ i in atTop, 1 ≤ k i ∧ 1 ≤ n i := by
      have hn_pos : ∀ᶠ i in atTop, (1 / 4 : ℝ) < (n i : ℝ) / (k i : ℝ) :=
        hlim_n (Ioi_mem_nhds (by linarith : (1 / 4 : ℝ) < ν))
      filter_upwards [eventually_ge_atTop 1, hn_pos] with i hi hfrac
      have hki : 1 ≤ k i := hi.trans (StrictMono.id_le hk i)
      have hni_real : (0 : ℝ) < (n i : ℝ) := by
        have hk_pos : (0 : ℝ) < (k i : ℝ) := by positivity
        have hmul : (1 / 4 : ℝ) * (k i : ℝ) < (n i : ℝ) := (lt_div_iff₀ hk_pos).mp hfrac
        linarith
      exact ⟨hki, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hni_real⟩
    have hq := hlim_ℓ'.div hlim_n hν_pos.ne'
    refine hq.congr' ?_
    filter_upwards [hev] with i ⟨hki, _⟩
    have hk_ne : (k i : ℝ) ≠ 0 := by positivity
    dsimp
    field_simp [hk_ne]
  have hlim_min :
      Tendsto (fun i ↦ min ((ℓ' i : ℝ) / (k i : ℝ)) (1 / 2)) atTop (nhds μ) := by
    have h1 := hlim_ℓ'.min (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rwa [min_eq_left hμ] at h1
  have hlim_rhs :
      Tendsto
        (fun i ↦
          ((n i : ℝ) / (k i : ℝ)) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) +
            Real.qaryEntropyBase 2 (min ((ℓ' i : ℝ) / (k i : ℝ)) (1 / 2)) +
            Real.qaryEntropyBase 2 ε)
        atTop
        (nhds (ν * Real.qaryEntropyBase 2 (μ / ν) + Real.qaryEntropyBase 2 μ +
          Real.qaryEntropyBase 2 ε)) := by
    have hA := hlim_n.mul (((Real.qaryEntropyBase_continuous 2).tendsto (μ / ν)).comp hlim_ℓn)
    have hB := ((Real.qaryEntropyBase_continuous 2).tendsto μ).comp hlim_min
    exact (hA.add hB).add tendsto_const_nhds
  refine ge_of_tendsto hlim_rhs ?_
  have hn_pos : ∀ᶠ i in atTop, (1 / 4 : ℝ) < (n i : ℝ) / (k i : ℝ) :=
    hlim_n (Ioi_mem_nhds (by linarith : (1 / 4 : ℝ) < ν))
  filter_upwards [eventually_ge_atTop 1, hn_pos] with i hi hfrac
  obtain ⟨Pi⟩ := hP i
  have hki : 1 ≤ k i := hi.trans (StrictMono.id_le hk i)
  have hk_pos : (0 : ℝ) < (k i : ℝ) := by positivity
  have hni_pos : 1 ≤ n i := by
    have hmul : (1 / 4 : ℝ) * (k i : ℝ) < (n i : ℝ) := (lt_div_iff₀ hk_pos).mp hfrac
    have hni_real : (0 : ℝ) < (n i : ℝ) := by linarith
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hni_real
  have hcov :
      (2 : ℝ) ^ k i ≤
        ((n i).choose (ℓ' i) : ℝ) *
          (TauCeti.hammingBallVolume 2 (k i) (ℓ' i) : ℝ) *
          (TauCeti.hammingBallVolume 2 (k i) ⌊ε * (k i : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast two_pow_le_approx_covering_bound Pi
  have h1 :
      ((n i).choose (ℓ' i) : ℝ) ≤
        (2 : ℝ) ^ ((n i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ))) :=
    choose_le_two_pow_mul_qaryEntropyBase hni_pos (min_le_right _ _)
  have h2 :
      (TauCeti.hammingBallVolume 2 (k i) (ℓ' i) : ℝ) ≤
        (2 : ℝ) ^ ((k i : ℝ) * Real.qaryEntropyBase 2 (min ((ℓ' i : ℝ) / (k i : ℝ)) (1 / 2))) :=
    hammingBallVolume_two_le_rpow_qaryEntropyBase_min hki
  have h3 :
      (TauCeti.hammingBallVolume 2 (k i) ⌊ε * (k i : ℝ)⌋₊ : ℝ) ≤
        (2 : ℝ) ^ ((k i : ℝ) * Real.qaryEntropyBase 2 ε) :=
    TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase (q := 2) (by decide) hki
      ⟨hε0, by norm_num; exact hε_half⟩
  have hprod :
      (2 : ℝ) ^ (k i : ℝ) ≤
        (2 : ℝ) ^ ((n i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) +
          (k i : ℝ) * Real.qaryEntropyBase 2 (min ((ℓ' i : ℝ) / (k i : ℝ)) (1 / 2)) +
          (k i : ℝ) * Real.qaryEntropyBase 2 ε) := by
    calc (2 : ℝ) ^ (k i : ℝ)
        = (2 : ℝ) ^ (k i) := Real.rpow_natCast 2 (k i)
      _ ≤ ((n i).choose (ℓ' i) : ℝ) *
            (TauCeti.hammingBallVolume 2 (k i) (ℓ' i) : ℝ) *
            (TauCeti.hammingBallVolume 2 (k i) ⌊ε * (k i : ℝ)⌋₊ : ℝ) := hcov
      _ ≤ (2 : ℝ) ^ ((n i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ))) *
            (2 : ℝ) ^ ((k i : ℝ) *
              Real.qaryEntropyBase 2 (min ((ℓ' i : ℝ) / (k i : ℝ)) (1 / 2))) *
            (2 : ℝ) ^ ((k i : ℝ) * Real.qaryEntropyBase 2 ε) := by
          refine mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) h3
            (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ ((n i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) +
            (k i : ℝ) * Real.qaryEntropyBase 2 (min ((ℓ' i : ℝ) / (k i : ℝ)) (1 / 2)) +
            (k i : ℝ) * Real.qaryEntropyBase 2 ε) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp :
      (k i : ℝ) ≤
        (n i : ℝ) * Real.qaryEntropyBase 2 ((ℓ' i : ℝ) / (n i : ℝ)) +
          (k i : ℝ) * Real.qaryEntropyBase 2 (min ((ℓ' i : ℝ) / (k i : ℝ)) (1 / 2)) +
          (k i : ℝ) * Real.qaryEntropyBase 2 ε :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hprod
  have hdiv := div_le_div_of_nonneg_right hexp hk_pos.le
  rw [div_self hk_pos.ne', add_div, add_div, mul_div_right_comm,
    mul_div_cancel_left₀ _ hk_pos.ne', mul_div_cancel_left₀ _ hk_pos.ne'] at hdiv
  exact hdiv

/-! ### 3. Missing-hypothesis refutations of literal Proposition 1 (`v2/approx.tex:14-17`) -/

/-- Explicit two-codeword sign code $\mathcal{C}_{k_0} = \{\mathbf{1}_{k_0}, (-1, 1, \dots, 1)\}$
of length $k_0 \ge 1$. -/
noncomputable def twoCodewordSignCode (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    Finset (Fin k₀ → pmOneAlphabet) :=
  {allOnesSignVec k₀, singleFlipSignVec ⟨0, hk₀⟩}

theorem twoCodewordSignCode_def (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    twoCodewordSignCode k₀ hk₀ = {allOnesSignVec k₀, singleFlipSignVec ⟨0, hk₀⟩} := by rfl

/-- The explicit code `twoCodewordSignCode k₀ hk₀` has cardinality `2`. -/
theorem card_twoCodewordSignCode {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (twoCodewordSignCode k₀ hk₀).card = 2 := by
  rw [twoCodewordSignCode_def, Finset.card_pair]
  intro h
  have h0 : (1 : ℝ) = -1 := by
    have := congrArg (fun v : Fin k₀ → pmOneAlphabet ↦ (v ⟨0, hk₀⟩ : ℝ)) h
    simpa only [coe_allOnesSignVec_apply, coe_singleFlipSignVec_apply, ↓reduceIte] using this
  norm_num at h0

/-- For $k_0 \ge 3$, `twoCodewordSignCode k₀ hk₀` contains neither pair of antipodal vectors, so it
is its own antipodal selector `IsAntipodalSelector C C` with $\hat{c} = 2$. -/
theorem isAntipodalSelector_twoCodewordSignCode {k₀ : ℕ} (hk₀ : 3 ≤ k₀) :
    IsAntipodalSelector (twoCodewordSignCode k₀ (by omega))
      (twoCodewordSignCode k₀ (by omega)) := by
  have hk0 : 0 < k₀ := by omega
  have hk1 : 1 < k₀ := by omega
  let i₀ : Fin k₀ := ⟨0, hk0⟩
  let i₁ : Fin k₀ := ⟨1, hk1⟩
  let C := twoCodewordSignCode k₀ hk0
  have hi1_ne : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
  rw [isAntipodalSelector_def]
  refine ⟨Finset.Subset.rfl, fun c hc ↦ Or.inl hc, fun c hc hneg ↦ ?_⟩
  have hmem_neg : ∀ x ∈ C, (x i₀ : ℝ) ≠ -1 ∨ (x i₁ : ℝ) ≠ -1 := fun x hx ↦ by
    dsimp only [C] at hx
    rw [twoCodewordSignCode_def] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · left; rw [coe_allOnesSignVec_apply]; norm_num
    · rw [Finset.mem_singleton.mp hx']
      right
      rw [coe_singleFlipSignVec_apply, ite_eq_right_of_eq_false _ _ (eq_false hi1_ne)]
      norm_num
  have hmem_pos : ∀ x ∈ C, (x i₀ : ℝ) ≠ 1 ∨ (x i₁ : ℝ) ≠ -1 := fun x hx ↦ by
    dsimp only [C] at hx
    rw [twoCodewordSignCode_def] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · right; rw [coe_allOnesSignVec_apply]; norm_num
    · rw [Finset.mem_singleton.mp hx']
      left
      rw [coe_singleFlipSignVec_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      norm_num
  rw [twoCodewordSignCode_def] at hc
  rcases Finset.mem_insert.mp hc with rfl | hc'
  · rcases hmem_neg _ hneg with h0 | h1
    · apply h0; rw [coe_negSignVec_apply, coe_allOnesSignVec_apply]
    · apply h1; rw [coe_negSignVec_apply, coe_allOnesSignVec_apply]
  · rw [Finset.mem_singleton.mp hc'] at hneg
    rcases hmem_pos _ hneg with h0 | h1
    · apply h0
      rw [coe_negSignVec_apply, coe_singleFlipSignVec_apply,
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      norm_num
    · apply h1
      rw [coe_negSignVec_apply, coe_singleFlipSignVec_apply,
        ite_eq_right_of_eq_false _ _ (eq_false hi1_ne)]

/-- For $k_0 \ge 3$, `signCoveringRadius (twoCodewordSignCode k₀ hk₀) = k₀ - 1`. -/
theorem signCoveringRadius_twoCodewordSignCode {k₀ : ℕ} (hk₀ : 3 ≤ k₀) :
    signCoveringRadius (twoCodewordSignCode k₀ (by omega)) = k₀ - 1 := by
  have hk0 : 0 < k₀ := by omega
  let i₀ : Fin k₀ := ⟨0, hk0⟩
  let C := twoCodewordSignCode k₀ hk0
  have hC : C.Nonempty := ⟨allOnesSignVec k₀, by
    dsimp only [C]; rw [twoCodewordSignCode_def]; exact Finset.mem_insert_self _ _⟩
  refine le_antisymm ?_ ?_
  · rw [signCoveringRadius_le_iff hC, isSignCoveringCode_def]
    intro w
    by_cases hw : w = negSignVec (allOnesSignVec k₀)
    · refine ⟨singleFlipSignVec i₀, by
        dsimp only [C]
        rw [twoCodewordSignCode_def]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      have h0 : ¬(w i₀ ≠ singleFlipSignVec i₀ i₀) := by
        rw [not_not, hw]
        refine Subtype.ext ?_
        rw [coe_negSignVec_apply, coe_allOnesSignVec_apply, coe_singleFlipSignVec_apply,
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      rw [hammingDist]
      have hsub : (Finset.univ.filter fun i : Fin k₀ ↦
          w i ≠ singleFlipSignVec i₀ i) ⊆ Finset.univ.erase i₀ := by
        intro i hi
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ i⟩
        subst heq
        exact h0 (Finset.mem_filter.mp hi).2
      calc (Finset.univ.filter fun i : Fin k₀ ↦
              w i ≠ singleFlipSignVec i₀ i).card
          ≤ (Finset.univ.erase i₀ : Finset (Fin k₀)).card :=
            Finset.card_le_card hsub
        _ = k₀ - 1 := by simp [Finset.card_erase_of_mem]
    · have hex : ∃ i : Fin k₀, w i = allOnesSignVec k₀ i := by
        by_contra hall
        push Not at hall
        apply hw
        funext i
        refine Subtype.ext ?_
        rw [coe_negSignVec_apply, coe_allOnesSignVec_apply]
        exact (coe_eq_neg_of_ne (hall i)).trans (by rw [coe_allOnesSignVec_apply])
      rcases hex with ⟨j₀, hj₀⟩
      refine ⟨allOnesSignVec k₀, by
        dsimp only [C]; rw [twoCodewordSignCode_def]; exact Finset.mem_insert_self _ _, ?_⟩
      rw [hammingDist]
      have hsub : (Finset.univ.filter fun i : Fin k₀ ↦ w i ≠ allOnesSignVec k₀ i) ⊆
          Finset.univ.erase j₀ := by
        intro i hi
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ i⟩
        subst heq
        exact (Finset.mem_filter.mp hi).2 hj₀
      calc (Finset.univ.filter fun i : Fin k₀ ↦ w i ≠ allOnesSignVec k₀ i).card
          ≤ (Finset.univ.erase j₀ : Finset (Fin k₀)).card := Finset.card_le_card hsub
        _ = k₀ - 1 := by simp [Finset.card_erase_of_mem]
  · let y : Fin k₀ → pmOneAlphabet := negSignVec (singleFlipSignVec i₀)
    have hinf_le : TauCeti.hammingDistInf y (C : Set (Fin k₀ → pmOneAlphabet)) ≤
        signCoveringRadius C := by
      rw [signCoveringRadius_def]
      exact TauCeti.hammingDistInf_le_coveringRadius (Finset.coe_nonempty.mpr hC) y
    have hlb : k₀ - 1 ≤ TauCeti.hammingDistInf y (C : Set (Fin k₀ → pmOneAlphabet)) := by
      rcases TauCeti.exists_mem_hammingDist_eq_hammingDistInf y (Finset.coe_nonempty.mpr hC) with
        ⟨c, hc, hceq⟩
      rw [← hceq]
      have hc' : c ∈ twoCodewordSignCode k₀ hk0 := hc
      rw [twoCodewordSignCode_def] at hc'
      rcases Finset.mem_insert.mp hc' with rfl | hc''
      · have hfilt : (Finset.univ.filter fun i : Fin k₀ ↦ y i ≠ allOnesSignVec k₀ i) =
            Finset.univ.erase i₀ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hi : i = i₀
          · subst i
            have hEq : y i₀ = allOnesSignVec k₀ i₀ := by
              refine Subtype.ext ?_
              rw [coe_negSignVec_apply, coe_singleFlipSignVec_apply,
                ite_eq_left_of_eq_true _ _ (eq_true rfl), coe_allOnesSignVec_apply]
              norm_num
            simp [hEq]
          · have hne : y i ≠ allOnesSignVec k₀ i := by
              intro hEq
              have hval := congrArg (fun a : pmOneAlphabet ↦ (a : ℝ)) hEq
              rw [coe_negSignVec_apply, coe_singleFlipSignVec_apply,
                ite_eq_right_of_eq_false _ _ (eq_false hi), coe_allOnesSignVec_apply] at hval
              norm_num at hval
            simp [hi, hne]
        rw [hammingDist, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
      · rw [Finset.mem_singleton.mp hc'']
        have hfilt : (Finset.univ.filter fun i : Fin k₀ ↦
            y i ≠ singleFlipSignVec i₀ i) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro hEq
          have hval := congrArg (fun a : pmOneAlphabet ↦ (a : ℝ)) hEq
          rw [coe_negSignVec_apply, coe_singleFlipSignVec_apply] at hval
          by_cases hi : i = i₀
          · simp [hi] at hval; norm_num at hval
          · simp [hi] at hval; norm_num at hval
        rw [hammingDist, hfilt, Finset.card_univ, Fintype.card_fin]
        omega
    exact hlb.trans hinf_le

/-- **Missing-hypothesis counterexample to literal Proposition 1, Part 2** (`v2/approx.tex:16-17`):
without complement-closure (or $2 r \le k_0$), the code $C = \mathrm{twoCodewordSignCode}\ 10$
has covering radius $r = 9 \ge 1$ and antipodal selector $\hat{C} = C$ of size $\hat{c} = 2$, yet
$(\hat{c} / k_0, 1 / k_0) = (1 / 5, 1 / 10)$ is **not**
$\frac{4 r (k_0 - r)}{k_0^2}$-approximately $\{\pm 1\}$-feasible ($9 / 25 < 4 / 5 = 1 - 1 / 5$). -/
theorem not_isPmOneApproxFeasiblePair_literal_prop1_part2 :
    let C := twoCodewordSignCode 10 (by decide)
    let r := signCoveringRadius C
    1 ≤ r ∧
      IsAntipodalSelector C C ∧
      ((C.card : ℝ) / 10, 1 / (10 : ℝ)) = (1 / 5, 1 / 10) ∧
      ((4 * r * (10 - r) : ℕ) : ℝ) / ((10 ^ 2 : ℕ) : ℝ) = 9 / 25 ∧
      ¬IsPmOneApproxFeasiblePair (9 / 25) (1 / 5, 1 / 10) := by
  dsimp only
  have hr : signCoveringRadius (twoCodewordSignCode 10 (by decide)) = 9 :=
    signCoveringRadius_twoCodewordSignCode (by decide)
  have hcard : (twoCodewordSignCode 10 (by decide)).card = 2 :=
    card_twoCodewordSignCode (by decide)
  refine ⟨by omega, isAntipodalSelector_twoCodewordSignCode (by decide),
    by rw [hcard]; ext <;> norm_num, by rw [hr]; norm_num, fun hfeas ↦ ?_⟩
  have hlb := one_sub_fst_le_of_isPmOneApproxFeasiblePair hfeas
  norm_num at hlb

private lemma qaryEntropyBase_two_upper_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.qaryEntropyBase 2 p ≤ p * (Real.log (1 / p) / Real.log 2 + 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (-(1 / 2 : ℝ) + 1) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.add_one_le_exp _
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos] at h1
      linarith
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hrem_le : -(1 - p) * Real.log (1 - p) ≤ p := by
    have hinv_le := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp_pos)
    rw [Real.log_inv] at hinv_le
    have hneg_log : -Real.log (1 - p) ≤ p / (1 - p) := by
      calc -Real.log (1 - p) ≤ (1 - p)⁻¹ - 1 := hinv_le
        _ = p / (1 - p) := by field_simp [h1mp_pos.ne']; ring
    calc -(1 - p) * Real.log (1 - p) = (1 - p) * (-Real.log (1 - p)) := by ring
      _ ≤ (1 - p) * (p / (1 - p)) := mul_le_mul_of_nonneg_left hneg_log h1mp_pos.le
      _ = p := mul_div_cancel₀ p h1mp_pos.ne'
  rw [qaryEntropyBase_two_eq_binEntropy_div, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog_def]
  dsimp only
  have hlog_inv : -p * Real.log p = p * Real.log (1 / p) := by
    rw [one_div, Real.log_inv]; ring
  rw [hlog_inv]
  have hnum : p * Real.log (1 / p) + -(1 - p) * Real.log (1 - p) ≤ p * Real.log (1 / p) + p := by
    linarith
  have hdiv1 :
      (p * Real.log (1 / p) + -(1 - p) * Real.log (1 - p)) / Real.log 2 ≤
        (p * Real.log (1 / p) + p) / Real.log 2 :=
    div_le_div_of_nonneg_right hnum hlog2_pos.le
  have hdiv2 : p / Real.log 2 ≤ p * 2 := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith [hexp_half]
  calc (p * Real.log (1 / p) + -(1 - p) * Real.log (1 - p)) / Real.log 2
      ≤ (p * Real.log (1 / p) + p) / Real.log 2 := hdiv1
    _ = p * (Real.log (1 / p) / Real.log 2) + p / Real.log 2 := by ring
    _ ≤ p * (Real.log (1 / p) / Real.log 2) + p * 2 := by linarith
    _ = p * (Real.log (1 / p) / Real.log 2 + 2) := by ring

/-- **Missing-hypothesis counterexample to literal Proposition 1, Part 1** (`v2/approx.tex:14-15`):
without complement-closure (or $r + b \le k_0$), the code $C = \mathrm{twoCodewordSignCode}\ 100$
has covering radius $r = 99 \ge 1$, antipodal selector $\hat{C} = C$ of size $\hat{c} = 2$, and
$b = 98 \in \{0, \dots, r - 1\}$, yet $((k_0 + \hat{c}) / k_0, (r - b + 1) / k_0) =
(51 / 50, 1 / 50)$ is **not** $\frac{4 b (k_0 - r)}{k_0 (k_0 - r + b)}$-approximately
$\{\pm 1\}$-feasible ($\varepsilon = 98 / 2475$), refuted by `one_le_approx_entropy_bound`. -/
theorem not_isPmOneApproxFeasiblePair_literal_prop1_part1 :
    let C := twoCodewordSignCode 100 (by decide)
    let r := signCoveringRadius C
    let b := 98
    1 ≤ r ∧ b < r ∧
      IsAntipodalSelector C C ∧
      (((100 + C.card : ℕ) : ℝ) / 100, ((r - b + 1 : ℕ) : ℝ) / 100) = (51 / 50, 1 / 50) ∧
      ((4 * b * (100 - r) : ℕ) : ℝ) / ((100 * (100 - r + b) : ℕ) : ℝ) = 98 / 2475 ∧
      ¬IsPmOneApproxFeasiblePair (98 / 2475) (51 / 50, 1 / 50) := by
  dsimp only
  have hr : signCoveringRadius (twoCodewordSignCode 100 (by decide)) = 99 :=
    signCoveringRadius_twoCodewordSignCode (by decide)
  have hcard : (twoCodewordSignCode 100 (by decide)).card = 2 :=
    card_twoCodewordSignCode (by decide)
  refine ⟨by omega, by omega, isAntipodalSelector_twoCodewordSignCode (by decide),
    by rw [hcard, hr]; ext <;> norm_num, by rw [hr]; norm_num, fun hfeas ↦ ?_⟩
  have hbound := one_le_approx_entropy_bound hfeas (by norm_num) (by norm_num) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h51_lt : Real.log (1 / (1 / 51 : ℝ)) / Real.log 2 < 6 := by
    rw [div_lt_iff₀ hlog2_pos]
    have h1 : Real.log (1 / (1 / 51 : ℝ)) = Real.log 51 := by norm_num
    have h2 : (6 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [h1, h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h50_lt : Real.log (1 / (1 / 50 : ℝ)) / Real.log 2 < 6 := by
    rw [div_lt_iff₀ hlog2_pos]
    have h1 : Real.log (1 / (1 / 50 : ℝ)) = Real.log 50 := by norm_num
    have h2 : (6 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [h1, h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h98_lt : Real.log (1 / (98 / 2475 : ℝ)) / Real.log 2 < 5 := by
    rw [div_lt_iff₀ hlog2_pos]
    have h1 : Real.log (1 / (98 / 2475 : ℝ)) = Real.log (2475 / 98 : ℝ) := by norm_num
    have h2 : (5 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (5 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [h1, h2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hH1 : Real.qaryEntropyBase 2 ((1 / 50 : ℝ) / (51 / 50 : ℝ)) < 8 / 51 := by
    have hrat : (1 / 50 : ℝ) / (51 / 50 : ℝ) = 1 / 51 := by norm_num
    rw [hrat]
    calc Real.qaryEntropyBase 2 (1 / 51 : ℝ)
        ≤ (1 / 51 : ℝ) * (Real.log (1 / (1 / 51 : ℝ)) / Real.log 2 + 2) :=
          qaryEntropyBase_two_upper_bound (by norm_num) (by norm_num)
      _ < (1 / 51 : ℝ) * (6 + 2) := by linarith
      _ = 8 / 51 := by norm_num
  have hH2 : Real.qaryEntropyBase 2 (1 / 50 : ℝ) < 8 / 50 := by
    calc Real.qaryEntropyBase 2 (1 / 50 : ℝ)
        ≤ (1 / 50 : ℝ) * (Real.log (1 / (1 / 50 : ℝ)) / Real.log 2 + 2) :=
          qaryEntropyBase_two_upper_bound (by norm_num) (by norm_num)
      _ < (1 / 50 : ℝ) * (6 + 2) := by linarith
      _ = 8 / 50 := by norm_num
  have hH3 : Real.qaryEntropyBase 2 (98 / 2475 : ℝ) < 7 / 25 := by
    calc Real.qaryEntropyBase 2 (98 / 2475 : ℝ)
        ≤ (98 / 2475 : ℝ) * (Real.log (1 / (98 / 2475 : ℝ)) / Real.log 2 + 2) :=
          qaryEntropyBase_two_upper_bound (by norm_num) (by norm_num)
      _ < (98 / 2475 : ℝ) * (5 + 2) := by
          exact mul_lt_mul_of_pos_left (by linarith) (by norm_num)
      _ < 7 / 25 := by norm_num
  nlinarith

end Papers.arxiv_2508_00183
