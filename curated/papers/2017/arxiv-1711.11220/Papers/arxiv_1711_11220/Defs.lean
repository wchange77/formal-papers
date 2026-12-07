module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Jue Wang, "RANSAC
   Algorithms for Subspace Recovery and Subspace Clustering", arXiv:1711.11220v5,
   https://arxiv.org/abs/1711.11220. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Definitions for RANSAC Subspace Recovery and Subspace Clustering

Core mathematical settings, general-position assumptions, algorithm output maps, spectral
curvature affinity matrices, and iteration-count distributions for Arias-Castro and Wang,
*RANSAC Algorithms for Subspace Recovery and Subspace Clustering* (`arXiv:1711.11220v5`).

## Main declarations

- `IsSubspaceRecoverySetting`: General-position assumption (Assumption 1) for single
  subspace recovery with `m` inliers on a `d`-dimensional linear subspace `L` in `ℝ^p`.
- `IsSubspaceClusteringSetting`: General-position assumption (Assumption 2)
  for `K`-subspace clustering with `m_k` inliers on each `d_k`-dimensional subspace `L_k`.
- `affineOfLinear`: Translation correspondence between linear and affine subspaces of `ℝ^p`.
- `IsTupleLinearlyDependent`, `IsMinimalDependentTuple`, `IsMinCardDependentSubset`, `tupleSpan`:
  Stopping predicates and subspace output maps for Algorithms 1–4.
- `ransacRecoveryProb`, `hardtMoitraRecoveryProb`, `ransacClusteringStageProb`,
  `posGeometricMeasure`: Per-iteration success probabilities `θ₁`, `θ₂`, `p_j` and the
  positive-integer-supported geometric iteration distribution.
- `sccSimilarity`, `noiselessSccAffinity`: Affinity function and similarity matrix
  for Chen–Lerman Spectral Curvature Clustering.

## Source correspondence

- Section 1.1 (`paper-v5.tex:75-85`, Assumption 1): `IsSubspaceRecoverySetting`.
- Section 1.2 (`paper-v5.tex:117-128`, Assumption 2): `IsSubspaceClusteringSetting`.
- Section 1.3 (`paper-v5.tex:143-145`, Remark 1): `affineOfLinear`.
- Section 2.1 (`paper-v5.tex:159-174`, Algorithm 1, Proposition 1):
  `IsTupleLinearlyDependent`, `tupleSpan`, `ransacRecoveryProb`, `posGeometricMeasure`.
- Section 2.2 (`paper-v5.tex:201-213`, Algorithm 2, Proposition 2):
  `IsMinimalDependentTuple`, `hardtMoitraRecoveryProb`.
- Section 3.1 (`paper-v5.tex:296-313`, Algorithm 3, Proposition 3):
  `ransacClusteringStageProb`.
- Section 3.2 (`paper-v5.tex:329-342`, Algorithm 4): `IsMinCardDependentSubset`.
- Section 3.3 (`paper-v5.tex:351-357`): `sccSimilarity`, `noiselessSccAffinity`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for clarified hypotheses and statement notes across
Sections 2 and 3 of `paper-v5.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_1711_11220

open MeasureTheory ProbabilityTheory

/-- General-position setting for single subspace recovery (Assumption 1,
`paper-v5.tex:77-79`): among `n` data points `x : Fin n → EuclideanSpace ℝ (Fin p)`,
exactly `m` points (`inliers`) lie on a `d`-dimensional linear subspace `L`, and any `q`-tuple
of data points with `q ≤ p` is linearly independent unless it includes at least `d + 1` points
from `L`. -/
def IsSubspaceRecoverySetting {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (inliers : Finset (Fin n)) (d m : ℕ) : Prop :=
  Module.finrank ℝ L = d ∧
  inliers.card = m ∧
  (∀ i, i ∈ inliers ↔ x i ∈ L) ∧
  ∀ s : Finset (Fin n), s.card ≤ p → (s ∩ inliers).card ≤ d →
    LinearIndependent ℝ (fun i : s ↦ x i)

/-- Unfolding characterization of `IsSubspaceRecoverySetting`. -/
@[simp]
theorem isSubspaceRecoverySetting_iff {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (inliers : Finset (Fin n)) (d m : ℕ) :
    IsSubspaceRecoverySetting x L inliers d m ↔
      Module.finrank ℝ L = d ∧
      inliers.card = m ∧
      (∀ i, i ∈ inliers ↔ x i ∈ L) ∧
      ∀ s : Finset (Fin n), s.card ≤ p → (s ∩ inliers).card ≤ d →
        LinearIndependent ℝ (fun i : s ↦ x i) :=
  Iff.rfl

/-- Subspace dimension extracted from `IsSubspaceRecoverySetting`. -/
theorem IsSubspaceRecoverySetting.finrank_eq {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m) :
    Module.finrank ℝ L = d :=
  h.1

/-- Inlier cardinality extracted from `IsSubspaceRecoverySetting`. -/
theorem IsSubspaceRecoverySetting.card_inliers {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m) :
    inliers.card = m :=
  h.2.1

/-- Membership in `inliers` is equivalent to lying on `L`. -/
theorem IsSubspaceRecoverySetting.mem_inliers_iff {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m) (i : Fin n) :
    i ∈ inliers ↔ x i ∈ L :=
  h.2.2.1 i

/-- General-position linear independence for tuples of size at most `p` containing at most `d`
inliers. -/
theorem IsSubspaceRecoverySetting.linearIndependent_of_card_inter_le {n p d m : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} {L : Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Finset (Fin n)} (h : IsSubspaceRecoverySetting x L inliers d m)
    {s : Finset (Fin n)} (hsp : s.card ≤ p) (hsd : (s ∩ inliers).card ≤ d) :
    LinearIndependent ℝ (fun i : s ↦ x i) :=
  h.2.2.2 s hsp hsd

/-- General-position setting for `K`-subspace clustering (Assumption 2,
`paper-v5.tex:120-122`): among `n` points in `EuclideanSpace ℝ (Fin p)`, each cluster `k : Fin K`
consists of `m k` points (`inliers k`) lying on a linear subspace `L k` of dimension `d k`, the
inlier index sets are pairwise disjoint, and any `q`-tuple (`q ≤ p`) is linearly independent
unless it contains at least `d k + 1` points from `L k` for some `k`. -/
def IsSubspaceClusteringSetting {n p K : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (inliers : Fin K → Finset (Fin n)) (d m : Fin K → ℕ) : Prop :=
  (∀ k, Module.finrank ℝ (L k) = d k) ∧
  (∀ k, (inliers k).card = m k) ∧
  (∀ k i, i ∈ inliers k ↔ x i ∈ L k) ∧
  Pairwise (Function.onFun Disjoint inliers) ∧
  ∀ s : Finset (Fin n), s.card ≤ p → (∀ k, (s ∩ inliers k).card ≤ d k) →
    LinearIndependent ℝ (fun i : s ↦ x i)

/-- Unfolding characterization of `IsSubspaceClusteringSetting`. -/
@[simp]
theorem isSubspaceClusteringSetting_iff {n p K : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    (inliers : Fin K → Finset (Fin n)) (d m : Fin K → ℕ) :
    IsSubspaceClusteringSetting x L inliers d m ↔
      (∀ k, Module.finrank ℝ (L k) = d k) ∧
      (∀ k, (inliers k).card = m k) ∧
      (∀ k i, i ∈ inliers k ↔ x i ∈ L k) ∧
      Pairwise (Function.onFun Disjoint inliers) ∧
      ∀ s : Finset (Fin n), s.card ≤ p → (∀ k, (s ∩ inliers k).card ≤ d k) →
        LinearIndependent ℝ (fun i : s ↦ x i) :=
  Iff.rfl

/-- Cluster subspace dimension extracted from `IsSubspaceClusteringSetting`. -/
theorem IsSubspaceClusteringSetting.finrank_eq {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (h : IsSubspaceClusteringSetting x L inliers d m) (k : Fin K) :
    Module.finrank ℝ (L k) = d k :=
  h.1 k

/-- Cluster inlier cardinality extracted from `IsSubspaceClusteringSetting`. -/
theorem IsSubspaceClusteringSetting.card_inliers {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (h : IsSubspaceClusteringSetting x L inliers d m) (k : Fin K) :
    (inliers k).card = m k :=
  h.2.1 k

/-- Membership in `inliers k` is equivalent to lying on `L k`. -/
theorem IsSubspaceClusteringSetting.mem_inliers_iff {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (h : IsSubspaceClusteringSetting x L inliers d m) (k : Fin K) (i : Fin n) :
    i ∈ inliers k ↔ x i ∈ L k :=
  h.2.2.1 k i

/-- Pairwise disjointness of cluster inlier sets. -/
theorem IsSubspaceClusteringSetting.pairwise_disjoint {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (h : IsSubspaceClusteringSetting x L inliers d m) :
    Pairwise (Function.onFun Disjoint inliers) :=
  h.2.2.2.1

/-- General-position linear independence across all clusters for tuples of size at most `p`. -/
theorem IsSubspaceClusteringSetting.linearIndependent_of_forall_card_inter_le {n p K : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p))}
    {inliers : Fin K → Finset (Fin n)} {d m : Fin K → ℕ}
    (h : IsSubspaceClusteringSetting x L inliers d m) {s : Finset (Fin n)} (hsp : s.card ≤ p)
    (hsd : ∀ k, (s ∩ inliers k).card ≤ d k) :
    LinearIndependent ℝ (fun i : s ↦ x i) :=
  h.2.2.2.2 s hsp hsd

/-- Affine subspace through `x₀` with direction `L` (`paper-v5.tex:143-145`). -/
def affineOfLinear {p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin p)) :=
  AffineSubspace.mk' x₀ L

/-- The direction submodule of `affineOfLinear x₀ L` is `L`. -/
@[simp]
theorem direction_affineOfLinear {p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) :
    (affineOfLinear x₀ L).direction = L := by
  unfold affineOfLinear
  exact AffineSubspace.direction_mk' x₀ L

/-- A point `y` lies in `affineOfLinear x₀ L` iff `y - x₀ ∈ L`. -/
@[simp]
theorem mem_affineOfLinear_iff {p : ℕ} (x₀ y : EuclideanSpace ℝ (Fin p))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) :
    y ∈ affineOfLinear x₀ L ↔ y - x₀ ∈ L := by
  unfold affineOfLinear
  simp [AffineSubspace.mem_mk', vsub_eq_sub]

/-- Linear dependence of the tuple of vectors indexed by `s : Finset (Fin n)`
(`paper-v5.tex:80, 165, 207`). -/
def IsTupleLinearlyDependent {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (s : Finset (Fin n)) : Prop :=
  ¬ LinearIndependent ℝ (fun i : s ↦ x i)

/-- Unfolding characterization of `IsTupleLinearlyDependent`. -/
@[simp]
theorem isTupleLinearlyDependent_iff {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (s : Finset (Fin n)) :
    IsTupleLinearlyDependent x s ↔ ¬ LinearIndependent ℝ (fun i : s ↦ x i) :=
  Iff.rfl

/-- A minimal linearly dependent subset (circuit) `t` of data points (`paper-v5.tex:208, 218`). -/
def IsMinimalDependentTuple {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (t : Finset (Fin n)) : Prop :=
  IsTupleLinearlyDependent x t ∧ ∀ t' ⊂ t, ¬ IsTupleLinearlyDependent x t'

/-- Unfolding characterization of `IsMinimalDependentTuple`. -/
@[simp]
theorem isMinimalDependentTuple_iff {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (t : Finset (Fin n)) :
    IsMinimalDependentTuple x t ↔
      IsTupleLinearlyDependent x t ∧ ∀ t' ⊂ t, ¬ IsTupleLinearlyDependent x t' :=
  Iff.rfl

/-- A minimum-cardinality linearly dependent subset `t` of a tuple `s`
(`paper-v5.tex:338`, Algorithm 4). -/
def IsMinCardDependentSubset {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (s t : Finset (Fin n)) : Prop :=
  t ⊆ s ∧ IsTupleLinearlyDependent x t ∧
    ∀ t' ⊆ s, IsTupleLinearlyDependent x t' → t.card ≤ t'.card

/-- Unfolding characterization of `IsMinCardDependentSubset`. -/
@[simp]
theorem isMinCardDependentSubset_iff {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (s t : Finset (Fin n)) :
    IsMinCardDependentSubset x s t ↔
      t ⊆ s ∧ IsTupleLinearlyDependent x t ∧
        ∀ t' ⊆ s, IsTupleLinearlyDependent x t' → t.card ≤ t'.card :=
  Iff.rfl

/-- Linear subspace spanned by the data points indexed by `s` (`paper-v5.tex:166, 208, 304`). -/
def tupleSpan {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (s : Finset (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
  Submodule.span ℝ (x '' (s : Set (Fin n)))

/-- Definition equation for `tupleSpan`. -/
theorem tupleSpan_def {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (s : Finset (Fin n)) :
    tupleSpan x s = Submodule.span ℝ (x '' (s : Set (Fin n))) := by
  unfold tupleSpan
  rfl

/-- For every `i ∈ s`, `x i` belongs to `tupleSpan x s`. -/
@[simp]
theorem apply_mem_tupleSpan {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    x i ∈ tupleSpan x s := by
  unfold tupleSpan
  exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- `tupleSpan x s ≤ L` iff `x i ∈ L` for all `i ∈ s`. -/
@[simp]
theorem tupleSpan_le_iff {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (s : Finset (Fin n)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) :
    tupleSpan x s ≤ L ↔ ∀ i ∈ s, x i ∈ L := by
  unfold tupleSpan
  simp [Submodule.span_le, Set.subset_def]

/-- Monotonicity of `tupleSpan` in the index set. -/
theorem tupleSpan_mono {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    {s t : Finset (Fin n)} (hst : s ⊆ t) :
    tupleSpan x s ≤ tupleSpan x t := by
  unfold tupleSpan
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hst))

/-- Per-iteration success probability $\theta_1 = \binom{m}{d+1} / \binom{n}{d+1}$ for RANSAC
subspace recovery (Proposition 1, `paper-v5.tex:173`). -/
def ransacRecoveryProb (n m d : ℕ) : ℝ :=
  (m.choose (d + 1) : ℝ) / (n.choose (d + 1) : ℝ)

/-- Definition equation for `ransacRecoveryProb`. -/
theorem ransacRecoveryProb_def (n m d : ℕ) :
    ransacRecoveryProb n m d = (m.choose (d + 1) : ℝ) / (n.choose (d + 1) : ℝ) := by
  unfold ransacRecoveryProb
  rfl

/-- Per-iteration success probability
$\theta_2 = \mathbb{P}(\mathrm{Hypergeom}(n, m, p) \ge d + 1)$ for the Hardt–Moitra subspace
recovery algorithm (Proposition 2, `paper-v5.tex:212`). -/
def hardtMoitraRecoveryProb (n m p d : ℕ) : ℝ :=
  (TauCeti.Probability.hypergeometricMeasure n m p).real {k | d + 1 ≤ k}

/-- Definition equation for `hardtMoitraRecoveryProb`. -/
theorem hardtMoitraRecoveryProb_def (n m p d : ℕ) :
    hardtMoitraRecoveryProb n m p d =
      (TauCeti.Probability.hypergeometricMeasure n m p).real {k | d + 1 ≤ k} := by
  unfold hardtMoitraRecoveryProb
  rfl

/-- Stage-`j` success probability
$(K - j + 1)\binom{m}{d+1} / \binom{n - (j-1)m}{d+1}$ for RANSAC subspace clustering
(Proposition 3, `paper-v5.tex:312`, indexed by `1 ≤ j ≤ K`). -/
def ransacClusteringStageProb (n m d K j : ℕ) : ℝ :=
  ((K - j + 1 : ℕ) : ℝ) * (m.choose (d + 1) : ℝ) / ((n - (j - 1) * m).choose (d + 1) : ℝ)

/-- Definition equation for `ransacClusteringStageProb`. -/
theorem ransacClusteringStageProb_def (n m d K j : ℕ) :
    ransacClusteringStageProb n m d K j =
      ((K - j + 1 : ℕ) : ℝ) * (m.choose (d + 1) : ℝ) / ((n - (j - 1) * m).choose (d + 1) : ℝ) := by
  unfold ransacClusteringStageProb
  rfl

/-- Positive-integer-supported geometric distribution with success probability `θ`
(`paper-v5.tex:173`, Footnote 1), obtained by shifting `ProbabilityTheory.geometricMeasure θ`
by `+ 1`. -/
def posGeometricMeasure (θ : unitInterval) : Measure ℕ :=
  (ProbabilityTheory.geometricMeasure θ).map (· + 1)

/-- Definition equation for `posGeometricMeasure`. -/
theorem posGeometricMeasure_def (θ : unitInterval) :
    posGeometricMeasure θ = (ProbabilityTheory.geometricMeasure θ).map (· + 1) := by
  unfold posGeometricMeasure
  rfl

/-- `posGeometricMeasure θ` is a probability measure. -/
instance isProbabilityMeasure_posGeometricMeasure (θ : unitInterval) :
    IsProbabilityMeasure (posGeometricMeasure θ) := by
  unfold posGeometricMeasure
  exact ⟨by simp [Measure.map_apply (measurable_add_const 1) MeasurableSet.univ]⟩

/-- `posGeometricMeasure θ` assigns zero measure to `{0}`. -/
@[simp]
theorem posGeometricMeasure_singleton_zero (θ : unitInterval) :
    posGeometricMeasure θ {0} = 0 := by
  unfold posGeometricMeasure
  rw [Measure.map_apply (measurable_add_const 1) (measurableSet_singleton 0)]
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' ({0} : Set ℕ) = ∅ := by
    ext n
    simp
  rw [hpre, measure_empty]

/-- For `k ≥ 1`, `posGeometricMeasure θ` assigns `(1 - θ) ^ (k - 1) * θ` to `{k}`. -/
@[simp]
theorem posGeometricMeasure_real_singleton_succ (θ : unitInterval) (hθ : θ ≠ 0) (k : ℕ) :
    (posGeometricMeasure θ).real {k + 1} = (1 - (θ : ℝ)) ^ k * (θ : ℝ) := by
  unfold posGeometricMeasure
  rw [Measure.real, Measure.map_apply (measurable_add_const 1) (measurableSet_singleton (k + 1))]
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' ({k + 1} : Set ℕ) = {k} := by
    ext n
    simp
  rw [hpre, ← Measure.real, geometricMeasure_real_singleton hθ k]

/-- Similarity matrix $W_{ij} = \sum_{s=1}^c \mathcal{A}(x_i, x_{1,s}, \dots, x_{d,s})
\mathcal{A}(x_j, x_{1,s}, \dots, x_{d,s})$ in Chen–Lerman Spectral Curvature Clustering
(`paper-v5.tex:353`). -/
def sccSimilarity {n p d c : ℕ} (A : (Fin (d + 1) → EuclideanSpace ℝ (Fin p)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (tuples : Fin c → Fin d → EuclideanSpace ℝ (Fin p)) (i j : Fin n) : ℝ :=
  ∑ s : Fin c, A (Fin.cons (x i) (tuples s)) * A (Fin.cons (x j) (tuples s))

/-- Evaluation equation for `sccSimilarity`. -/
@[simp]
theorem sccSimilarity_apply {n p d c : ℕ} (A : (Fin (d + 1) → EuclideanSpace ℝ (Fin p)) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (tuples : Fin c → Fin d → EuclideanSpace ℝ (Fin p)) (i j : Fin n) :
    sccSimilarity A x tuples i j =
      ∑ s : Fin c, A (Fin.cons (x i) (tuples s)) * A (Fin.cons (x j) (tuples s)) := by
  unfold sccSimilarity
  rfl

/-- Noiseless specialization of the Chen–Lerman affinity function $\mathcal{A}$ returning `1` when
a `(d + 1)`-tuple is linearly dependent and `0` otherwise (`paper-v5.tex:357`). -/
def noiselessSccAffinity (d p : ℕ)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin p)) : ℝ := by
  classical
  exact if LinearIndependent ℝ v then 0 else 1

/-- In the noiseless setting, linearly independent `(d + 1)`-tuples have affinity `0`
(`paper-v5.tex:357`). -/
@[simp]
theorem noiselessSccAffinity_of_linearIndependent (d p : ℕ)
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin p)} (hv : LinearIndependent ℝ v) :
    noiselessSccAffinity d p v = 0 := by
  unfold noiselessSccAffinity
  classical
  simp [hv]

/-- In the noiseless setting, linearly dependent `(d + 1)`-tuples have affinity `1`
(`paper-v5.tex:357`). -/
@[simp]
theorem noiselessSccAffinity_of_not_linearIndependent (d p : ℕ)
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin p)} (hv : ¬ LinearIndependent ℝ v) :
    noiselessSccAffinity d p v = 1 := by
  unfold noiselessSccAffinity
  classical
  simp [hv]

end Papers.arxiv_1711_11220
