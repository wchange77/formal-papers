module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Truman Hickok and Sriram Nagaraj,
   "Marrying Compressed Sensing and Deep Signal Separation", arXiv:2406.15623 (v1, 2024-06-21),
   https://arxiv.org/abs/2406.15623v1. Original paper copyright (c) 2024 Truman Hickok and Sriram
   Nagaraj, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2406_15623.Defs

/-!
# Compressive Separation Oracles, Reconstruction Error Bounds, and Autoencoder Separation

This module formalizes the theoretical results on compressive signal separation oracles, blockwise
reconstruction error propagation, and two-source compressive autoencoder separation from Sections
II.C and III of Truman Hickok and Sriram Nagaraj, *Marrying Compressed Sensing and Deep Signal
Separation* (`arXiv:2406.15623v1`):

1. **Compressed separation oracles and converse characterizations**: under homomorphic sensing
   $\Phi(x_{i_1} \circledast \dots \circledast x_{i_k}) =
   \Phi x_{i_1} \circledast \dots \circledast \Phi x_{i_k}$ and perfect reconstruction $R$ on
   $\bigcup_{m=1}^N \bar{\mathcal{X}}_m$, the composite operator
   $\hat{\mathcal{O}} = (I_k \otimes \Phi) \circ \mathcal{O} \circ R$
   (`Papers.arxiv_2406_15623.compressedSeparator`) transfers canonical monotone-index,
   permutation-invariant, and ordered separation from $\bar{\mathcal{X}}_k$ to
   $\Phi\bar{\mathcal{X}}_k$. Conversely, any canonical separator on $\Phi\bar{\mathcal{X}}_k$
   agrees pointwise with `compressedSeparator Φ O R` on `compressedMixedSignals Φ opd x k`
   (`Set.EqOn`), yielding a full biconditional characterization
   (`Papers.arxiv_2406_15623.isCanonicalSeparator_compressed_iff_eqOn`), while any
   permutation-invariant separator agrees pointwise up to a block permutation in $\mathfrak{S}_k$
   (`Papers.arxiv_2406_15623.exists_perm_compressedSeparator_of_isPermSeparator`).
2. **Reconstruction error propagation and $\ell^p$ norm scaling**: when an approximate
   reconstructor $R$ satisfies $\|x_i - R(\Phi x_i)\|_2 < \varepsilon$ for every source signal
   $x_i$, applying $R$ blockwise to any canonical or permutation-invariant compressed separator
   $\hat{\mathcal{O}}$ on $\Phi\bar{\mathcal{X}}_k$ recovers the constituent uncompressed signals
   within stacked Euclidean error $\sqrt{k}\,\varepsilon$
   (`Papers.arxiv_2406_15623.norm_blockMap_sub_lt_sqrt_mul_of_isCanonicalSeparator`,
   `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_sub_lt_sqrt_mul`,
   `Papers.arxiv_2406_15623.exists_perm_norm_blockMap_sub_lt_sqrt_mul_of_isPermSeparator`), and more
   generally within $k^{1/p} \varepsilon$ in $\Pi_{L^p}(\mathrm{Fin}\, k, \mathbb{R}^D)$ for
   $1 \le p < \infty$ (`Papers.arxiv_2406_15623.piLp_norm_blockMap_sub_lt_of_isCanonicalSeparator`)
   and within $\varepsilon$ for $p = \infty$
   (`piLp_infty_norm_blockMap_sub_lt_of_isCanonicalSeparator`). When the same
   imperfect reconstructor $R$ is also substituted inside `compressedSeparator Φ O R` under
   Lipschitz continuity of $\mathcal{O}$ and $R \circ \Phi$ and mixture reconstruction error at
   most $\varepsilon$ on $\bar{\mathcal{X}}_k$, the stacked Euclidean error is bounded by
   $(L_{R\Phi} L_{\mathcal{O}} + \sqrt{k}) \varepsilon$
   (`Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_self_sub_lt`).
3. **Two-branch compressive autoencoder separation**: explicit branch-decoder equations
   characterizing when `Papers.arxiv_2406_15623.twoBranchAutoencoder` is a canonical $2$-source
   compressed separator (`Papers.arxiv_2406_15623.isCanonicalSeparator_twoBranchAutoencoder_iff`),
   together with its $\sqrt{2}\,\varepsilon$ post-reconstruction error bound
   (`Papers.arxiv_2406_15623.norm_blockMap_twoBranchAutoencoder_sub_lt_sqrt_two_mul`).

## Main declarations

- `Papers.arxiv_2406_15623.isCanonicalSeparator_compressedSeparator`,
  `Papers.arxiv_2406_15623.isPermSeparator_compressedSeparator`,
  `Papers.arxiv_2406_15623.isOrderedSeparator_compressedSeparator`,
  `Papers.arxiv_2406_15623.eqOn_compressedSeparator_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.isCanonicalSeparator_compressed_iff_eqOn`,
  `Papers.arxiv_2406_15623.exists_perm_compressedSeparator_of_isPermSeparator`.
- `Papers.arxiv_2406_15623.norm_blockMap_toLp_sub_lt_sqrt_mul`,
  `Papers.arxiv_2406_15623.norm_blockMap_sub_lt_sqrt_mul_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_sub_lt_sqrt_mul`,
  `Papers.arxiv_2406_15623.exists_perm_norm_blockMap_sub_lt_sqrt_mul_of_isPermSeparator`.
- `Papers.arxiv_2406_15623.piLp_norm_sub_lt_rpow_mul`,
  `Papers.arxiv_2406_15623.piLp_infty_norm_sub_lt`,
  `Papers.arxiv_2406_15623.piLp_norm_blockMap_sub_lt_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.piLp_infty_norm_blockMap_sub_lt_of_isCanonicalSeparator`.
- `Papers.arxiv_2406_15623.lipschitzWith_blockMap`,
  `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_self_sub_lt`.
- `Papers.arxiv_2406_15623.isCanonicalSeparator_twoBranchAutoencoder_iff`,
  `Papers.arxiv_2406_15623.norm_blockMap_twoBranchAutoencoder_sub_lt_sqrt_two_mul`.

## Source correspondence

Corresponds to compiled `cdss.tex` (`arXiv:2406.15623v1`):
- Section II.C, Theorem 1 (lines 87–91):
  `Papers.arxiv_2406_15623.isCanonicalSeparator_compressedSeparator`,
  `Papers.arxiv_2406_15623.isPermSeparator_compressedSeparator`,
  `Papers.arxiv_2406_15623.isOrderedSeparator_compressedSeparator`,
  `Papers.arxiv_2406_15623.eqOn_compressedSeparator_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.isCanonicalSeparator_compressed_iff_eqOn`,
  `Papers.arxiv_2406_15623.exists_perm_compressedSeparator_of_isPermSeparator`.
- Section II.C, unlabelled reconstruction-error theorem and norm-scaling remark (lines 93–97):
  `Papers.arxiv_2406_15623.norm_blockMap_toLp_sub_lt_sqrt_mul`,
  `Papers.arxiv_2406_15623.norm_blockMap_sub_lt_sqrt_mul_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_sub_lt_sqrt_mul`,
  `Papers.arxiv_2406_15623.exists_perm_norm_blockMap_sub_lt_sqrt_mul_of_isPermSeparator`,
  `Papers.arxiv_2406_15623.piLp_norm_sub_lt_rpow_mul`,
  `Papers.arxiv_2406_15623.piLp_infty_norm_sub_lt`,
  `Papers.arxiv_2406_15623.piLp_norm_blockMap_sub_lt_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.piLp_infty_norm_blockMap_sub_lt_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.lipschitzWith_blockMap`,
  `Papers.arxiv_2406_15623.norm_blockMap_compressedSeparator_self_sub_lt`.
- Section III.A–B, two-source compressive autoencoder separation (lines 101–118):
  `Papers.arxiv_2406_15623.isCanonicalSeparator_twoBranchAutoencoder_iff`,
  `Papers.arxiv_2406_15623.norm_blockMap_twoBranchAutoencoder_sub_lt_sqrt_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2406_15623

/-! ### Section II.C: Compressed Separation Oracles and Converse Characterizations -/

section CompressedOracles

/-- Under homomorphic compressive sensing on $k$-fold mixtures ($1 \le k \le N$), a canonical
monotone-index uncompressed separator $\mathcal{O}$, and a perfect reconstructor $R$ across mixture
orders $1 \le m \le N$, the composite operator `compressedSeparator Φ O R` is a canonical
monotone-index separator for the compressed signal collection $i \mapsto \Phi x_i$. -/
theorem isCanonicalSeparator_compressedSeparator {d D N k : ℕ} (hk₁ : 1 ≤ k) (hkN : k ≤ N)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO : IsCanonicalSeparator opD x k O)
    (hR : IsPerfectReconstructor Φ R opD x) :
    IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k
      (compressedSeparator Φ O R) := by
  rw [isCanonicalSeparator_iff]
  intro idx hmono
  change compressedSeparator Φ O R
      (iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j)))) =
    WithLp.toLp 2 (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j)))
  rw [← hhom.apply idx, compressedSeparator_apply, hR.apply_iteratedMix hk₁ hkN idx,
    hO.apply hmono, kroneckerLift_toLp]
  rfl

/-- Under homomorphic compressive sensing on $k$-fold mixtures ($1 \le k \le N$), a
permutation-invariant uncompressed separator $\mathcal{O}$, and a perfect reconstructor $R$ across
mixture orders $1 \le m \le N$, the composite operator `compressedSeparator Φ O R` is a
permutation-invariant separator for the compressed signal collection $i \mapsto \Phi x_i$. -/
theorem isPermSeparator_compressedSeparator {d D N k : ℕ} (hk₁ : 1 ≤ k) (hkN : k ≤ N)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO : IsPermSeparator opD x k O)
    (hR : IsPerfectReconstructor Φ R opD x) :
    IsPermSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k
      (compressedSeparator Φ O R) := by
  rw [isPermSeparator_iff]
  intro idx
  obtain ⟨σ, hσ⟩ := hO.apply idx
  refine ⟨σ, ?_⟩
  change compressedSeparator Φ O R
      (iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j)))) =
    WithLp.toLp 2 (fun j ↦ Matrix.toEuclideanLin Φ (x (idx (σ j))))
  rw [← hhom.apply idx, compressedSeparator_apply, hR.apply_iteratedMix hk₁ hkN idx, hσ,
    kroneckerLift_toLp]
  rfl

/-- Under homomorphic compressive sensing on $k$-fold mixtures ($1 \le k \le N$), an ordered
uncompressed separator $\mathcal{O}$, and a perfect reconstructor $R$ across mixture orders
$1 \le m \le N$, the composite operator `compressedSeparator Φ O R` is an ordered separator for the
compressed signal collection $i \mapsto \Phi x_i$. -/
theorem isOrderedSeparator_compressedSeparator {d D N k : ℕ} (hk₁ : 1 ≤ k) (hkN : k ≤ N)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO : IsOrderedSeparator opD x k O)
    (hR : IsPerfectReconstructor Φ R opD x) :
    IsOrderedSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k
      (compressedSeparator Φ O R) := by
  rw [isOrderedSeparator_iff]
  intro idx
  change compressedSeparator Φ O R
      (iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j)))) =
    WithLp.toLp 2 (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j)))
  rw [← hhom.apply idx, compressedSeparator_apply, hR.apply_iteratedMix hk₁ hkN idx,
    hO.apply idx, kroneckerLift_toLp]
  rfl

/-- Pointwise converse for canonical compressed separators: when `opd` satisfies
`EuclideanSpace.IsMixingOp`, $1 \le k \le N$, $\Phi$ is a $k$-fold sensing homomorphism,
$\mathcal{O}$ is a canonical uncompressed separator, and $R$ is a perfect reconstructor, every
canonical separator $\hat{\mathcal{O}}$ for $i \mapsto \Phi x_i$ agrees pointwise with
`compressedSeparator Φ O R` on `compressedMixedSignals Φ opd x k`. -/
theorem eqOn_compressedSeparator_of_isCanonicalSeparator {d D N k : ℕ}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hopd : IsMixingOp opd) (hk₁ : 1 ≤ k) (hkN : k ≤ N)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {O_hat : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO : IsCanonicalSeparator opD x k O)
    (hR : IsPerfectReconstructor Φ R opD x)
    (hO_hat : IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k O_hat) :
    Set.EqOn O_hat (compressedSeparator Φ O R) (compressedMixedSignals Φ opd x k) := by
  intro y hy
  rw [hopd.compressedMixedSignals_eq_monotone_setOf] at hy
  obtain ⟨idx, hmono, rfl⟩ := hy
  have hcomp := isCanonicalSeparator_compressedSeparator hk₁ hkN hhom hO hR
  exact (hO_hat.apply hmono).trans (hcomp.apply hmono).symm

/-- Necessary and sufficient characterization of canonical compressed separators: under a
commutative associative distributive compressed mixing operator `opd`, homomorphic sensing on
$k$-fold mixtures ($1 \le k \le N$), a canonical uncompressed separator $\mathcal{O}$, and a
perfect reconstructor $R$, an operator $\hat{\mathcal{O}}$ is a canonical separator for
$i \mapsto \Phi x_i$ if and only if it agrees pointwise with `compressedSeparator Φ O R` on
`compressedMixedSignals Φ opd x k`. -/
theorem isCanonicalSeparator_compressed_iff_eqOn {d D N k : ℕ}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hopd : IsMixingOp opd) (hk₁ : 1 ≤ k) (hkN : k ≤ N)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO : IsCanonicalSeparator opD x k O)
    (hR : IsPerfectReconstructor Φ R opD x)
    (O_hat : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))) :
    IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k O_hat ↔
      Set.EqOn O_hat (compressedSeparator Φ O R) (compressedMixedSignals Φ opd x k) := by
  refine ⟨eqOn_compressedSeparator_of_isCanonicalSeparator hopd hk₁ hkN hhom hO hR, fun heq ↦ ?_⟩
  rw [isCanonicalSeparator_iff]
  intro idx hmono
  have hmem :
      iteratedMix opd ((fun i ↦ Matrix.toEuclideanLin Φ (x i)) ∘ idx) ∈
        compressedMixedSignals Φ opd x k :=
    mem_compressedMixedSignals_iff.mpr ⟨idx, rfl⟩
  exact (heq hmem).trans ((isCanonicalSeparator_compressedSeparator hk₁ hkN hhom hO hR).apply hmono)

/-- Permutation converse for multiset compressed separators: under homomorphic sensing on $k$-fold
mixtures ($1 \le k \le N$), a permutation-invariant uncompressed separator $\mathcal{O}$, and a
perfect reconstructor $R$, every permutation-invariant compressed separator $\hat{\mathcal{O}}$
agrees at each $y \in \Phi\bar{\mathcal{X}}_k$ with `compressedSeparator Φ O R y` up to a block
permutation $\sigma \in \mathfrak{S}_k$. -/
theorem exists_perm_compressedSeparator_of_isPermSeparator {d D N k : ℕ}
    (hk₁ : 1 ≤ k) (hkN : k ≤ N)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {O_hat : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO : IsPermSeparator opD x k O)
    (hR : IsPerfectReconstructor Φ R opD x)
    (hO_hat : IsPermSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k O_hat)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ compressedMixedSignals Φ opd x k) :
    ∃ σ : Equiv.Perm (Fin k), (O_hat y).ofLp = (compressedSeparator Φ O R y).ofLp ∘ σ := by
  obtain ⟨idx, rfl⟩ := mem_compressedMixedSignals_iff.mp hy
  obtain ⟨σ₁, hσ₁⟩ := hO_hat.apply idx
  obtain ⟨σ₂, hσ₂⟩ := (isPermSeparator_compressedSeparator hk₁ hkN hhom hO hR).apply idx
  refine ⟨σ₁.trans σ₂.symm, ?_⟩
  change (O_hat (iteratedMix opd ((fun i ↦ Matrix.toEuclideanLin Φ (x i)) ∘ idx))).ofLp =
    (compressedSeparator Φ O R
      (iteratedMix opd ((fun i ↦ Matrix.toEuclideanLin Φ (x i)) ∘ idx))).ofLp ∘
      (σ₁.trans σ₂.symm)
  rw [hσ₁, hσ₂]
  funext j
  change Matrix.toEuclideanLin Φ (x (idx (σ₁ j))) =
    Matrix.toEuclideanLin Φ (x (idx (σ₂ (σ₂.symm (σ₁ j)))))
  rw [Equiv.apply_symm_apply]

end CompressedOracles

/-! ### Section II.C: Error Bounds for Non-Perfect Reconstruction and $\ell^p$ Scaling -/

section ReconstructionErrorBounds

/-- Componentwise strict $\varepsilon$-bounds across a nonempty tuple of $k \ge 1$ vectors in
$\mathbb{R}^D$ imply a strict $\sqrt{k}\,\varepsilon$ bound in the stacked Euclidean norm on
$\Pi_{L^2}(\mathrm{Fin}\, k, \mathbb{R}^D)$. -/
theorem norm_blockMap_toLp_sub_lt_sqrt_mul {D k : ℕ} {ε : ℝ} (hk : 1 ≤ k)
    {g u : Fin k → EuclideanSpace ℝ (Fin D)} (hgu : ∀ j : Fin k, ‖g j - u j‖ < ε) :
    ‖WithLp.toLp 2 g - WithLp.toLp 2 u‖ < Real.sqrt (k : ℝ) * ε := by
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hε : 0 < ε := (norm_nonneg _).trans_lt (hgu ⟨0, hk⟩)
  have hrhs_nonneg : 0 ≤ Real.sqrt (k : ℝ) * ε := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 hrhs_nonneg ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hsum : ∑ j : Fin k, ‖(WithLp.toLp 2 g - WithLp.toLp 2 u) j‖ ^ 2 <
      ∑ _j : Fin k, ε ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
    exact pow_lt_pow_left₀ (hgu j) (norm_nonneg _) two_ne_zero
  simpa using hsum

private lemma blockMap_apply_of_isCanonicalSeparator {d D N k : ℕ}
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O_hat : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO_hat : IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k O_hat)
    {idx : Fin k → Fin N} (hmono : Monotone idx) :
    blockMap k R (O_hat (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)))) =
      WithLp.toLp 2 (fun j ↦ R (Matrix.toEuclideanLin Φ (x (idx j)))) := by
  have hO_eq :
      O_hat (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx))) =
        WithLp.toLp 2 (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j))) := by
    rw [hhom.apply idx]
    exact hO_hat.apply hmono
  rw [hO_eq, blockMap_toLp]

/-- Blockwise approximate reconstruction error bound for a canonical compressed separator: if
$k \ge 1$, $\Phi$ is a $k$-fold sensing homomorphism, $\hat{\mathcal{O}}$ is a canonical separator
on the compressed signal family $i \mapsto \Phi x_i$, and $R$ reconstructs each source signal $x_i$
within Euclidean error $\varepsilon$, then applying `blockMap k R` to $\hat{\mathcal{O}}(\Phi z)$
recovers $(x_{i_1}, \dots, x_{i_k})$ within stacked Euclidean error $\sqrt{k}\,\varepsilon$ for
every monotone index tuple `idx`. -/
theorem norm_blockMap_sub_lt_sqrt_mul_of_isCanonicalSeparator {d D N k : ℕ} {ε : ℝ} (hk : 1 ≤ k)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O_hat : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO_hat : IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k O_hat)
    (hR : ∀ i : Fin N, ‖x i - R (Matrix.toEuclideanLin Φ (x i))‖ < ε)
    {idx : Fin k → Fin N} (hmono : Monotone idx) :
    ‖blockMap k R (O_hat (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)))) -
      WithLp.toLp 2 (x ∘ idx)‖ < Real.sqrt (k : ℝ) * ε := by
  rw [blockMap_apply_of_isCanonicalSeparator hhom hO_hat hmono]
  refine norm_blockMap_toLp_sub_lt_sqrt_mul hk fun j ↦ ?_
  rw [Function.comp_apply, norm_sub_rev]
  exact hR (idx j)

/-- Blockwise approximate reconstruction error bound for `compressedSeparator Φ O R₀` built from an
exact inner reconstructor $R_0$: when $1 \le k \le N$, $\Phi$ is a $k$-fold sensing homomorphism,
$\mathcal{O}$ is a canonical uncompressed separator, $R_0$ is a perfect reconstructor across mixture
orders $1 \le m \le N$, and an approximate output reconstructor $R$ satisfies
$\|x_i - R(\Phi x_i)\|_2 < \varepsilon$ for all $i$, the stacked reconstruction error is strictly
less than $\sqrt{k}\,\varepsilon$ for every monotone index tuple `idx`. -/
theorem norm_blockMap_compressedSeparator_sub_lt_sqrt_mul {d D N k : ℕ} {ε : ℝ}
    (hk₁ : 1 ≤ k) (hkN : k ≤ N)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    {R₀ R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO : IsCanonicalSeparator opD x k O)
    (hR₀ : IsPerfectReconstructor Φ R₀ opD x)
    (hR : ∀ i : Fin N, ‖x i - R (Matrix.toEuclideanLin Φ (x i))‖ < ε)
    {idx : Fin k → Fin N} (hmono : Monotone idx) :
    ‖blockMap k R
        (compressedSeparator Φ O R₀ (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)))) -
      WithLp.toLp 2 (x ∘ idx)‖ < Real.sqrt (k : ℝ) * ε :=
  norm_blockMap_sub_lt_sqrt_mul_of_isCanonicalSeparator hk₁ hhom
    (isCanonicalSeparator_compressedSeparator hk₁ hkN hhom hO hR₀) hR hmono

/-- Up-to-permutation blockwise reconstruction error bound: if $k \ge 1$, $\Phi$ is a $k$-fold
sensing homomorphism, $\hat{\mathcal{O}}$ is a permutation-invariant compressed separator for
$i \mapsto \Phi x_i$, and $R$ reconstructs each source signal $x_i$ within Euclidean error
$\varepsilon$, then for every (not necessarily monotone) index tuple `idx` there exists a block
permutation $\sigma \in \mathfrak{S}_k$ within stacked Euclidean error $\sqrt{k}\,\varepsilon$. -/
theorem exists_perm_norm_blockMap_sub_lt_sqrt_mul_of_isPermSeparator {d D N k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O_hat : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO_hat : IsPermSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k O_hat)
    (hR : ∀ i : Fin N, ‖x i - R (Matrix.toEuclideanLin Φ (x i))‖ < ε)
    (idx : Fin k → Fin N) :
    ∃ σ : Equiv.Perm (Fin k),
      ‖blockMap k R (O_hat (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)))) -
        WithLp.toLp 2 (x ∘ idx ∘ σ)‖ < Real.sqrt (k : ℝ) * ε := by
  obtain ⟨σ, hσ⟩ := hO_hat.apply idx
  refine ⟨σ, ?_⟩
  have hO_eq :
      O_hat (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx))) =
        WithLp.toLp 2 (fun j ↦ Matrix.toEuclideanLin Φ (x (idx (σ j)))) := by
    rw [hhom.apply idx]
    exact hσ
  rw [hO_eq, blockMap_toLp]
  refine norm_blockMap_toLp_sub_lt_sqrt_mul hk fun j ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, norm_sub_rev]
  exact hR (idx (σ j))

/-- Componentwise strict $\varepsilon$-bounds across $k \ge 1$ vectors in $\mathbb{R}^D$ imply a
strict $k^{1/p} \varepsilon$ bound in the $\ell^p$-block norm on
$\Pi_{L^p}(\mathrm{Fin}\, k, \mathbb{R}^D)$ for every finite exponent $1 \le p < \infty$. -/
theorem piLp_norm_sub_lt_rpow_mul {D k : ℕ} {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ε : ℝ}
    (hk : 1 ≤ k) {g u : Fin k → EuclideanSpace ℝ (Fin D)}
    (hgu : ∀ j : Fin k, ‖g j - u j‖ < ε) :
    ‖WithLp.toLp p g - WithLp.toLp p u‖ < (k : ℝ) ^ (1 / p.toReal) * ε := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hε : 0 < ε := (norm_nonneg _).trans_lt (hgu ⟨0, hk⟩)
  rw [PiLp.norm_eq_sum hp_pos]
  have hsum_nonneg : 0 ≤ ∑ j : Fin k, ‖(WithLp.toLp p g - WithLp.toLp p u) j‖ ^ p.toReal :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsum_lt : ∑ j : Fin k, ‖(WithLp.toLp p g - WithLp.toLp p u) j‖ ^ p.toReal <
      (k : ℝ) * ε ^ p.toReal := by
    have hlt : ∑ j : Fin k, ‖(WithLp.toLp p g - WithLp.toLp p u) j‖ ^ p.toReal <
        ∑ _j : Fin k, ε ^ p.toReal := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
      exact Real.rpow_lt_rpow (norm_nonneg _) (hgu j) hp_pos
    simpa using hlt
  calc
    (∑ j : Fin k, ‖(WithLp.toLp p g - WithLp.toLp p u) j‖ ^ p.toReal) ^ (1 / p.toReal)
      < ((k : ℝ) * ε ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_lt_rpow hsum_nonneg hsum_lt (one_div_pos.mpr hp_pos)
    _ = (k : ℝ) ^ (1 / p.toReal) * (ε ^ p.toReal) ^ (1 / p.toReal) :=
        Real.mul_rpow (Nat.cast_nonneg k) (Real.rpow_nonneg hε.le _)
    _ = (k : ℝ) ^ (1 / p.toReal) * ε := by
        rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Componentwise strict $\varepsilon$-bounds across $k \ge 1$ vectors in $\mathbb{R}^D$ imply a
strict $\varepsilon$ bound in the $\ell^\infty$-block norm on
$\Pi_{L^\infty}(\mathrm{Fin}\, k, \mathbb{R}^D)$. -/
theorem piLp_infty_norm_sub_lt {D k : ℕ} {ε : ℝ} (hk : 1 ≤ k)
    {g u : Fin k → EuclideanSpace ℝ (Fin D)} (hgu : ∀ j : Fin k, ‖g j - u j‖ < ε) :
    ‖WithLp.toLp ⊤ g - WithLp.toLp ⊤ u‖ < ε := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt (hgu ⟨0, hk⟩)
  change ‖WithLp.toLp ⊤ (fun j ↦ g j - u j)‖ < ε
  rw [PiLp.norm_toLp]
  exact (pi_norm_lt_iff hε).mpr hgu

/-- Finite-exponent $\ell^p$-block norm ($1 \le p < \infty$) reconstruction error bound
$k^{1/p} \varepsilon$ for any canonical compressed separator $\hat{\mathcal{O}}$ under homomorphic
sensing and componentwise reconstruction error $\varepsilon$. -/
theorem piLp_norm_blockMap_sub_lt_of_isCanonicalSeparator {d D N k : ℕ} {p : ENNReal}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ε : ℝ} (hk : 1 ≤ k) {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O_hat : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO_hat : IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k O_hat)
    (hR : ∀ i : Fin N, ‖x i - R (Matrix.toEuclideanLin Φ (x i))‖ < ε)
    {idx : Fin k → Fin N} (hmono : Monotone idx) :
    ‖WithLp.toLp p
        (blockMap k R (O_hat (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx))))).ofLp -
      WithLp.toLp p (x ∘ idx)‖ < (k : ℝ) ^ (1 / p.toReal) * ε := by
  rw [blockMap_apply_of_isCanonicalSeparator hhom hO_hat hmono]
  refine piLp_norm_sub_lt_rpow_mul hp hk fun j ↦ ?_
  rw [Function.comp_apply, norm_sub_rev]
  exact hR (idx j)

/-- $\ell^\infty$-block norm reconstruction error bound $\varepsilon$ for any canonical compressed
separator $\hat{\mathcal{O}}$ under homomorphic sensing and componentwise reconstruction error
$\varepsilon$. -/
theorem piLp_infty_norm_blockMap_sub_lt_of_isCanonicalSeparator {d D N k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O_hat : EuclideanSpace ℝ (Fin d) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x k)
    (hO_hat : IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k O_hat)
    (hR : ∀ i : Fin N, ‖x i - R (Matrix.toEuclideanLin Φ (x i))‖ < ε)
    {idx : Fin k → Fin N} (hmono : Monotone idx) :
    ‖WithLp.toLp ⊤
        (blockMap k R (O_hat (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx))))).ofLp -
      WithLp.toLp ⊤ (x ∘ idx)‖ < ε := by
  rw [blockMap_apply_of_isCanonicalSeparator hhom hO_hat hmono]
  refine piLp_infty_norm_sub_lt hk fun j ↦ ?_
  rw [Function.comp_apply, norm_sub_rev]
  exact hR (idx j)

/-- Applying a $K$-Lipschitz map $f : E \to F$ componentwise via `EuclideanSpace.blockMap` preserves
the Lipschitz constant $K$ with respect to the $\ell^2$ product metric on `PiLp 2`. -/
theorem lipschitzWith_blockMap (k : ℕ) {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {K : NNReal} {f : E → F} (hf : LipschitzWith K f) :
    LipschitzWith K (blockMap k f) := by
  intro u v
  rw [PiLp.edist_eq_sum (by norm_num), PiLp.edist_eq_sum (by norm_num), ENNReal.toReal_ofNat]
  have hsum : ∑ j : Fin k, edist ((blockMap k f u) j) ((blockMap k f v) j) ^ (2 : ℝ) ≤
      (K : ENNReal) ^ (2 : ℝ) * ∑ j : Fin k, edist (u j) (v j) ^ (2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      edist ((blockMap k f u) j) ((blockMap k f v) j) ^ (2 : ℝ)
        = edist (f (u.ofLp j)) (f (v.ofLp j)) ^ (2 : ℝ) := rfl
      _ ≤ ((K : ENNReal) * edist (u.ofLp j) (v.ofLp j)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (hf (u.ofLp j) (v.ofLp j)) (by norm_num)
      _ = (K : ENNReal) ^ (2 : ℝ) * edist (u j) (v j) ^ (2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  calc
    (∑ j : Fin k, edist ((blockMap k f u) j) ((blockMap k f v) j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ((K : ENNReal) ^ (2 : ℝ) * ∑ j : Fin k, edist (u j) (v j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsum (by norm_num)
    _ = ((K : ENNReal) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∑ j : Fin k, edist (u j) (v j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = (K : ENNReal) * (∑ j : Fin k, edist (u j) (v j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]

/-- End-to-end reconstruction error bound when the same approximate reconstructor $R$ is used both
inside `compressedSeparator Φ O R` and for blockwise output reconstruction: if $k \ge 1$,
$\mathcal{O}$ is a $L_{\mathcal{O}}$-Lipschitz canonical uncompressed separator,
$R \circ \Phi$ is $L_{R\Phi}$-Lipschitz, $\|x_i - R(\Phi x_i)\|_2 < \varepsilon$ for every source
signal $x_i$, and $\|z - R(\Phi z)\|_2 \le \varepsilon$ on `mixedSignals opD x k`, then the stacked
Euclidean error is strictly bounded by $(L_{R\Phi} L_{\mathcal{O}} + \sqrt{k}) \varepsilon$ for
every monotone index tuple `idx`. -/
theorem norm_blockMap_compressedSeparator_self_sub_lt {d D N k : ℕ} {ε : ℝ}
    {L_O L_RPhi : NNReal} (hk : 1 ≤ k)
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hO : IsCanonicalSeparator opD x k O)
    (hLO : LipschitzWith L_O O)
    (hLRPhi : LipschitzWith L_RPhi (R ∘ Matrix.toEuclideanLin Φ))
    (hR_sig : ∀ i : Fin N, ‖x i - R (Matrix.toEuclideanLin Φ (x i))‖ < ε)
    (hR_mix : ∀ z ∈ mixedSignals opD x k, ‖z - R (Matrix.toEuclideanLin Φ z)‖ ≤ ε)
    {idx : Fin k → Fin N} (hmono : Monotone idx) :
    ‖blockMap k R
        (compressedSeparator Φ O R (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)))) -
      WithLp.toLp 2 (x ∘ idx)‖ <
      ((L_RPhi : ℝ) * (L_O : ℝ) + Real.sqrt (k : ℝ)) * ε := by
  set z := iteratedMix opD (x ∘ idx)
  set G : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) := R ∘ Matrix.toEuclideanLin Φ
  have hrew :
      blockMap k R (compressedSeparator Φ O R (Matrix.toEuclideanLin Φ z)) =
        blockMap k G (O (G z)) := by
    rw [compressedSeparator_apply, kroneckerLift_apply_eq_blockMap, blockMap_comp]
    rfl
  rw [hrew]
  have hlip : LipschitzWith (L_RPhi * L_O) (fun w ↦ blockMap k G (O w)) :=
    (lipschitzWith_blockMap k hLRPhi).comp hLO
  have hfirst :
      ‖blockMap k G (O (G z)) - blockMap k G (O z)‖ ≤
        (L_RPhi : ℝ) * (L_O : ℝ) * ε := by
    have hdist := hlip.dist_le_mul (G z) z
    rw [dist_eq_norm, dist_comm (G z) z, dist_eq_norm, NNReal.coe_mul] at hdist
    have hz_mem : z ∈ mixedSignals opD x k := iteratedMix_mem_mixedSignals opD x idx
    exact hdist.trans (mul_le_mul_of_nonneg_left (hR_mix z hz_mem) (by positivity))
  have hsecond :
      ‖blockMap k G (O z) - WithLp.toLp 2 (x ∘ idx)‖ < Real.sqrt (k : ℝ) * ε := by
    rw [hO.apply hmono, blockMap_toLp]
    refine norm_blockMap_toLp_sub_lt_sqrt_mul hk fun j ↦ ?_
    change ‖R (Matrix.toEuclideanLin Φ (x (idx j))) - x (idx j)‖ < ε
    rw [norm_sub_rev]
    exact hR_sig (idx j)
  calc
    ‖blockMap k G (O (G z)) - WithLp.toLp 2 (x ∘ idx)‖
      ≤ ‖blockMap k G (O (G z)) - blockMap k G (O z)‖ +
          ‖blockMap k G (O z) - WithLp.toLp 2 (x ∘ idx)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < (L_RPhi : ℝ) * (L_O : ℝ) * ε + Real.sqrt (k : ℝ) * ε :=
        add_lt_add_of_le_of_lt hfirst hsecond
    _ = ((L_RPhi : ℝ) * (L_O : ℝ) + Real.sqrt (k : ℝ)) * ε := by ring

end ReconstructionErrorBounds

/-! ### Section III: Two-Source Compressive Separation via Autoencoder -/

section TwoBranchAutoencoder

/-- Explicit branch-decoder characterization of when `EuclideanSpace.twoBranchAutoencoder` is a
canonical monotone-index $2$-source separator for the compressed signal family
$i \mapsto \Phi x_i$: for every ordered pair of indices $i_0 \le i_1$ in $\mathrm{Fin}\, N$, the
first decoder branch recovers $\Phi x_{i_0}$ and the second decoder branch recovers $\Phi x_{i_1}$
from the compressed mixture $\Phi x_{i_0} \circledast \Phi x_{i_1}$. -/
theorem isCanonicalSeparator_twoBranchAutoencoder_iff {d D l N : ℕ}
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin l)}
    {dec₁ dec₂ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)} :
    IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) 2
        (twoBranchAutoencoder enc dec₁ dec₂) ↔
      ∀ i₀ i₁ : Fin N, i₀ ≤ i₁ →
        dec₁ (enc (opd (Matrix.toEuclideanLin Φ (x i₀)) (Matrix.toEuclideanLin Φ (x i₁)))).1 =
            Matrix.toEuclideanLin Φ (x i₀) ∧
          dec₂ (enc (opd (Matrix.toEuclideanLin Φ (x i₀)) (Matrix.toEuclideanLin Φ (x i₁)))).2 =
            Matrix.toEuclideanLin Φ (x i₁) := by
  rw [isCanonicalSeparator_iff]
  refine ⟨fun h i₀ i₁ hi ↦ ?_, fun h idx hmono ↦ ?_⟩
  · let idx : Fin 2 → Fin N := Fin.cases i₀ (fun _ ↦ i₁)
    have hmono : Monotone idx := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact hi
      · exact absurd hab (by decide)
      · exact le_rfl
    have hsep := h idx hmono
    have hmix :
        iteratedMix opd ((fun i ↦ Matrix.toEuclideanLin Φ (x i)) ∘ idx) =
          opd (Matrix.toEuclideanLin Φ (x i₀)) (Matrix.toEuclideanLin Φ (x i₁)) := rfl
    rw [hmix] at hsep
    refine ⟨congrArg (fun v ↦ v.ofLp 0) hsep, congrArg (fun v ↦ v.ofLp 1) hsep⟩
  · obtain ⟨h₀, h₁⟩ := h (idx 0) (idx 1) (hmono (by decide))
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    · rw [Fin.zero_eta, ofLp_twoBranchAutoencoder_zero, iteratedMix_two]
      exact h₀
    · rw [Fin.mk_one, ofLp_twoBranchAutoencoder_one, iteratedMix_two]
      exact h₁

/-- When `EuclideanSpace.twoBranchAutoencoder` is a canonical $2$-source separator for the
compressed signal family $i \mapsto \Phi x_i$ under $2$-fold homomorphic sensing and an approximate
reconstructor $R$ satisfying $\|x_i - R(\Phi x_i)\|_2 < \varepsilon$ for all $i \in \mathrm{Fin}\,
N$, applying `blockMap 2 R` to the autoencoder output recovers $(x_{i_0}, x_{i_1})$ within stacked
Euclidean error $\sqrt{2}\,\varepsilon$ for every monotone pair `idx`. -/
theorem norm_blockMap_twoBranchAutoencoder_sub_lt_sqrt_two_mul {d D l N : ℕ} {ε : ℝ}
    {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)}
    {enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin l)}
    {dec₁ dec₂ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    (hhom : IsSensingHom Φ opD opd x 2)
    (hAE : IsCanonicalSeparator opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) 2
      (twoBranchAutoencoder enc dec₁ dec₂))
    (hR : ∀ i : Fin N, ‖x i - R (Matrix.toEuclideanLin Φ (x i))‖ < ε)
    {idx : Fin 2 → Fin N} (hmono : Monotone idx) :
    ‖blockMap 2 R
        (twoBranchAutoencoder enc dec₁ dec₂
          (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)))) -
      WithLp.toLp 2 (x ∘ idx)‖ < Real.sqrt 2 * ε := by
  simpa using norm_blockMap_sub_lt_sqrt_mul_of_isCanonicalSeparator (by decide : 1 ≤ 2) hhom hAE hR
    hmono

end TwoBranchAutoencoder

end Papers.arxiv_2406_15623
