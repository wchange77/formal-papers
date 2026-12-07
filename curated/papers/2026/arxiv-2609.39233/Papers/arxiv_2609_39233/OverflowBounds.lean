module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Petkus, "MultiTable: A Faster Hash
   Table at any Physical Load Factor up to and Including One", arXiv:2609.39233 (v1),
   https://arxiv.org/abs/2609.39233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.MultinomialNegativeAssociation
public import Papers.arxiv_2609_39233.MeanOverflow

/-!
# Negative Association, Tilted Chernoff Quantiles, and Composite Per-Level Overflow Bounds

Formalizes negative association of single-level bucket occupancies and the pathwise stored-keys and
unused-slots identities, exponentially tilted Chernoff
quantile certificates for overflow and unused slots, and the five-branch per-level overflow
bound and its single-bucket
degeneration of Maksym Petkus, *MultiTable: A Faster Hash Table at any Physical Load
Factor up to and Including One* (`arXiv:2609.39233v1`).

## Main declarations

- `isNegAssociated_bucketOccupancy`, `isNegAssociated_cast_bucketOccupancy`,
  `isNegAssociated_comp_disjoint_monotone_bucketOccupancy`,
  `isNegAssociated_comp_disjoint_antitone_bucketOccupancy`,
  `isNegAssociated_posPart_bucketOccupancy_sub`, `isNegAssociated_posPart_sub_bucketOccupancy`,
  `singleLevelOverflow_eq_sub_sum_min`, `cast_singleLevelOverflow_eq_sub_sum_min`,
  `cast_singleLevelOverflow_eq_add_unusedSlots`, `integral_singleLevelUnusedSlots_eq`
- `tiltedOverflowObjective`, `tiltedOverflowQuantile`, `tiltedUnusedObjective`,
  `tiltedUnusedQuantile`, `bddBelow_image_tiltedOverflowObjective`,
  `bddBelow_image_tiltedUnusedObjective`, `expectedOverflow_le_tiltedOverflowQuantile`,
  `expectedOverflow_le_sub_add_tiltedUnusedQuantile`, `tiltedOverflowQuantile_le_of_pos`,
  `tiltedUnusedQuantile_le_of_pos`, `measureReal_gt_tiltedOverflowQuantile_le`,
  `measureReal_gt_tiltedUnusedQuantile_le`
- `levelBoundB1`, `levelBoundB2`, `levelBoundB3`, `levelBoundB4`, `levelBound`,
  `le_levelBound_iff`, `expectedOverflow_le_levelBound`, `levelBound_nonneg`,
  `measureReal_gt_levelBound_le`, `tiltedOverflowQuantile_one_bucket`,
  `tiltedUnusedQuantile_one_bucket`, `levelBound_one_bucket`,
  `cast_singleLevelOverflow_eq_levelBound_one_bucket`

## Source correspondence

- `Multitable.tex` (`arXiv:2609.39233v1`):
  - , , : `isNegAssociated_bucketOccupancy`,
    `isNegAssociated_cast_bucketOccupancy`,
    `isNegAssociated_comp_disjoint_monotone_bucketOccupancy`,
    `isNegAssociated_comp_disjoint_antitone_bucketOccupancy`,
    `isNegAssociated_posPart_bucketOccupancy_sub`, `isNegAssociated_posPart_sub_bucketOccupancy`,
    `singleLevelOverflow_eq_sub_sum_min`, `cast_singleLevelOverflow_eq_sub_sum_min`,
    `cast_singleLevelOverflow_eq_add_unusedSlots`.
  - , , : `tiltedOverflowObjective`,
    `tiltedOverflowQuantile`, `tiltedUnusedObjective`, `tiltedUnusedQuantile`,
    `expectedOverflow_le_tiltedOverflowQuantile`,
    `expectedOverflow_le_sub_add_tiltedUnusedQuantile`, `tiltedOverflowQuantile_le_of_pos`,
    `tiltedUnusedQuantile_le_of_pos`, `measureReal_gt_tiltedOverflowQuantile_le`,
    `measureReal_gt_tiltedUnusedQuantile_le`.
  - , , , ,
    , : `levelBoundB1`, `levelBoundB2`,
    `levelBoundB3`, `levelBoundB4`, `levelBound`, `expectedOverflow_le_levelBound`,
    `levelBound_nonneg`, `measureReal_gt_levelBound_le`, `tiltedOverflowQuantile_one_bucket`,
    `tiltedUnusedQuantile_one_bucket`, `levelBound_one_bucket`,
    `cast_singleLevelOverflow_eq_levelBound_one_bucket`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39233

open Convexity Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Negative Association of Bucket Occupancies and Stored-Key Identities -/

private lemma measurable_posPart_sub_const (c : ℝ) :
    Measurable (fun x : ℝ ↦ posPart (x - c)) := by
  have heq : (fun x : ℝ ↦ posPart (x - c)) = fun x : ℝ ↦ max (x - c) 0 :=
    funext fun x ↦ posPart_def (x - c)
  rw [heq]; exact ((continuous_id.sub continuous_const).max continuous_const).measurable

private lemma monotone_posPart_sub_const (c : ℝ) :
    Monotone (fun x : ℝ ↦ posPart (x - c)) := fun _ _ hxy ↦ by
  dsimp only; rw [posPart_def, posPart_def]
  exact max_le_max (sub_le_sub_right hxy c) (le_refl 0)

private lemma measurable_posPart_const_sub (c : ℝ) :
    Measurable (fun x : ℝ ↦ posPart (c - x)) := by
  have heq : (fun x : ℝ ↦ posPart (c - x)) = fun x : ℝ ↦ max (c - x) 0 :=
    funext fun x ↦ posPart_def (c - x)
  rw [heq]; exact ((continuous_const.sub continuous_id).max continuous_const).measurable

private lemma antitone_posPart_const_sub (c : ℝ) :
    Antitone (fun x : ℝ ↦ posPart (c - x)) := fun _ _ hxy ↦ by
  dsimp only; rw [posPart_def, posPart_def]
  exact max_le_max (sub_le_sub_left hxy c) (le_refl 0)

section NegativeAssociationAndStoredKeys

variable {Ω : Type*} [MeasurableSpace Ω] {q n : ℕ} {h : Fin q → Ω → Fin n} {P : Measure Ω}

/-- **Negative association of bucket occupancies**: under independent uniform placement of $q$ keys
into $n$ buckets, the occupancy vector $(X_1, \dots, X_n)$ is negatively associated. -/
theorem isNegAssociated_bucketOccupancy (hh : IsUniformHashFamily h P) :
    IsNegAssociated (fun b ω ↦ bucketOccupancy h b ω) P := by
  let _ : NeZero n := hh.neZero
  exact (hasLaw_bucketOccupancy_multinomial hh).isNegAssociated_multinomialMeasure

/-- Negative association of the real-cast bucket occupancy vector $(X_1, \dots, X_n)$. -/
theorem isNegAssociated_cast_bucketOccupancy (hh : IsUniformHashFamily h P) :
    IsNegAssociated (fun b ω ↦ (bucketOccupancy h b ω : ℝ)) P := by
  let _ : NeZero n := hh.neZero
  exact (hasLaw_bucketOccupancy_multinomial hh).isNegAssociated_cast_multinomialMeasure

/-- Coordinatewise nondecreasing measurable maps applied to disjoint subsets of bucket occupancies
preserve negative association. -/
theorem isNegAssociated_comp_disjoint_monotone_bucketOccupancy {κ : Type*} {β : κ → Type*}
    [∀ k, Preorder (β k)] [∀ k, MeasurableSpace (β k)] (hh : IsUniformHashFamily h P)
    {S : κ → Finset (Fin n)} (hS : Pairwise (Disjoint on S)) (g : ∀ k, ((b : S k) → ℕ) → β k)
    (hg_mono : ∀ k, Monotone (g k)) (hg_meas : ∀ k, Measurable (g k)) :
    IsNegAssociated (fun k ω ↦ g k (fun b ↦ bucketOccupancy h b.1 ω)) P :=
  (isNegAssociated_bucketOccupancy hh).comp_disjoint_monotone hS g hg_mono hg_meas

/-- Coordinatewise nonincreasing measurable maps applied to disjoint subsets of bucket occupancies
preserve negative association. -/
theorem isNegAssociated_comp_disjoint_antitone_bucketOccupancy {κ : Type*} {β : κ → Type*}
    [∀ k, Preorder (β k)] [∀ k, MeasurableSpace (β k)] (hh : IsUniformHashFamily h P)
    {S : κ → Finset (Fin n)} (hS : Pairwise (Disjoint on S)) (g : ∀ k, ((b : S k) → ℕ) → β k)
    (hg_anti : ∀ k, Antitone (g k)) (hg_meas : ∀ k, Measurable (g k)) :
    IsNegAssociated (fun k ω ↦ g k (fun b ↦ bucketOccupancy h b.1 ω)) P :=
  (isNegAssociated_bucketOccupancy hh).comp_disjoint_antitone hS g hg_anti hg_meas

/-- Per-bucket overflows $((X_b - s)_+)_{b \in \mathrm{Fin}\,n}$ form a negatively associated
family under any uniform hash family. -/
theorem isNegAssociated_posPart_bucketOccupancy_sub (hh : IsUniformHashFamily h P) (s : ℕ) :
    IsNegAssociated (fun b ω ↦ posPart ((bucketOccupancy h b ω : ℝ) - (s : ℝ))) P :=
  (isNegAssociated_cast_bucketOccupancy hh).comp_monotone_coord (fun _ x ↦ posPart (x - (s : ℝ)))
    (fun _ ↦ monotone_posPart_sub_const (s : ℝ)) (fun _ ↦ measurable_posPart_sub_const (s : ℝ))

/-- Per-bucket unused slots $((s - X_b)_+)_{b \in \mathrm{Fin}\,n}$ form a negatively associated
family under any uniform hash family. -/
theorem isNegAssociated_posPart_sub_bucketOccupancy (hh : IsUniformHashFamily h P) (s : ℕ) :
    IsNegAssociated (fun b ω ↦ posPart ((s : ℝ) - (bucketOccupancy h b ω : ℝ))) P :=
  (isNegAssociated_cast_bucketOccupancy hh).comp_antitone_coord (fun _ x ↦ posPart ((s : ℝ) - x))
    (fun _ ↦ antitone_posPart_const_sub (s : ℝ)) (fun _ ↦ measurable_posPart_const_sub (s : ℝ))

end NegativeAssociationAndStoredKeys

/-- Stored keys plus overflow keys equal the total key count $q$ pathwise. -/
theorem sum_min_bucketOccupancy_add_singleLevelOverflow {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    (∑ b : Fin n, min (bucketOccupancy h b ω) s) + singleLevelOverflow s h ω = q := by
  rw [singleLevelOverflow_def, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun b _ ↦ by omega).trans (sum_bucketOccupancy_eq h ω)

/-- **Pathwise stored-keys identity**: $O(\omega) = q - \sum_{b=1}^{n} \min(X_b(\omega), s)$. -/
theorem singleLevelOverflow_eq_sub_sum_min {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    singleLevelOverflow s h ω = q - ∑ b : Fin n, min (bucketOccupancy h b ω) s := by
  have hsum := sum_min_bucketOccupancy_add_singleLevelOverflow s h ω; omega

/-- Real-cast pathwise stored-keys identity:
$(O(\omega) : \mathbb{R}) = q - \sum_{b=1}^{n} \min(X_b(\omega), s)$. -/
theorem cast_singleLevelOverflow_eq_sub_sum_min {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    (singleLevelOverflow s h ω : ℝ) =
      (q : ℝ) - ∑ b : Fin n, min (bucketOccupancy h b ω : ℝ) (s : ℝ) := by
  have hsum : ((∑ b : Fin n, min (bucketOccupancy h b ω) s : ℕ) : ℝ) +
      (singleLevelOverflow s h ω : ℝ) = (q : ℝ) := by
    exact_mod_cast sum_min_bucketOccupancy_add_singleLevelOverflow s h ω
  rw [Nat.cast_sum] at hsum; simp_rw [Nat.cast_min] at hsum; linarith

/-- Stored keys plus unused slots equal total table capacity $s \cdot n$ pathwise. -/
theorem sum_min_bucketOccupancy_add_singleLevelUnusedSlots {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    (∑ b : Fin n, min (bucketOccupancy h b ω) s) + singleLevelUnusedSlots s h ω = s * n := by
  rw [singleLevelUnusedSlots_def, ← Finset.sum_add_distrib]
  have hterm : ∀ b : Fin n, min (bucketOccupancy h b ω) s + (s - bucketOccupancy h b ω) = s :=
    fun _ ↦ by omega
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Pathwise overflow–unused-slots relation**:
$(O(\omega) : \mathbb{R}) = q - s n + (W(\omega) : \mathbb{R})$. -/
theorem cast_singleLevelOverflow_eq_add_unusedSlots {Ω : Type*} {q n : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin n) (ω : Ω) :
    (singleLevelOverflow s h ω : ℝ) =
      (q : ℝ) - (s : ℝ) * (n : ℝ) + (singleLevelUnusedSlots s h ω : ℝ) := by
  have h1 : ((∑ b : Fin n, min (bucketOccupancy h b ω) s : ℕ) : ℝ) +
      (singleLevelOverflow s h ω : ℝ) = (q : ℝ) := by
    exact_mod_cast sum_min_bucketOccupancy_add_singleLevelOverflow s h ω
  have h2 : ((∑ b : Fin n, min (bucketOccupancy h b ω) s : ℕ) : ℝ) +
      (singleLevelUnusedSlots s h ω : ℝ) = (s : ℝ) * (n : ℝ) := by
    exact_mod_cast sum_min_bucketOccupancy_add_singleLevelUnusedSlots s h ω
  linarith

/-- Expected unused slot count under any uniform hash family into $n$ buckets of capacity $s$:
$\mathbb{E}[W] = \mathbb{E}[O] + s n - q$. -/
theorem integral_singleLevelUnusedSlots_eq {Ω : Type*} [MeasurableSpace Ω] {s q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) :
    ∫ ω, (singleLevelUnusedSlots s h ω : ℝ) ∂P =
      expectedOverflow s q n + (s : ℝ) * (n : ℝ) - (q : ℝ) := by
  let _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  have hfun : (fun ω ↦ (singleLevelUnusedSlots s h ω : ℝ)) =
      fun ω ↦ (singleLevelOverflow s h ω : ℝ) + ((s : ℝ) * (n : ℝ) - (q : ℝ)) := by
    ext ω; linarith [cast_singleLevelOverflow_eq_add_unusedSlots s h ω]
  have hint_O : Integrable (fun ω ↦ (singleLevelOverflow s h ω : ℝ)) P := by
    refine (integrable_const (q : ℝ)).mono'
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp_aemeasurable
        (aemeasurable_singleLevelOverflow s hh.aemeasurable)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (singleLevelOverflow_le_sub s h ω).trans (Nat.sub_le q s)
  rw [hfun, integral_add hint_O (integrable_const _), integral_singleLevelOverflow_eq hh,
    integral_const, probReal_univ, one_smul]
  ring

/-! ### 2. Exponentially Tilted Chernoff Quantiles -/

/-- Exponentially tilted Chernoff objective for single-level overflow at tilt $\theta$:
$\bigl(n \ln \mathbb{E}[e^{\theta (X - s)_+}] + \ln(1/\delta)\bigr) / \theta$ for
$X \sim \mathrm{Bin}(q, 1/n)$. -/
def tiltedOverflowObjective (s q n : ℕ) (δ θ : ℝ) : ℝ :=
  ((n : ℝ) * Real.log (∫ m : ℕ, Real.exp (θ * posPart ((m : ℝ) - (s : ℝ))) ∂Bin(q, invProb n)) +
    Real.log (1 / δ)) / θ
theorem tiltedOverflowObjective_def (s q n : ℕ) (δ θ : ℝ) :
    tiltedOverflowObjective s q n δ θ =
      ((n : ℝ) *
        Real.log (∫ m : ℕ, Real.exp (θ * posPart ((m : ℝ) - (s : ℝ))) ∂Bin(q, invProb n)) +
          Real.log (1 / δ)) / θ := (rfl)

/-- Tilted Chernoff overflow quantile $o^*(n) := \inf_{\theta > 0}
\mathrm{tiltedOverflowObjective}(s, q, n, \delta, \theta)$. -/
def tiltedOverflowQuantile (s q n : ℕ) (δ : ℝ) : ℝ :=
  sInf (tiltedOverflowObjective s q n δ '' Set.Ioi 0)
theorem tiltedOverflowQuantile_def (s q n : ℕ) (δ : ℝ) :
    tiltedOverflowQuantile s q n δ = sInf (tiltedOverflowObjective s q n δ '' Set.Ioi 0) := (rfl)

/-- Exponentially tilted Chernoff objective for unused slots at tilt $\theta$:
$\bigl(n \ln \mathbb{E}[e^{\theta (s - X)_+}] + \ln(1/\delta)\bigr) / \theta$ for
$X \sim \mathrm{Bin}(q, 1/n)$. -/
def tiltedUnusedObjective (s q n : ℕ) (δ θ : ℝ) : ℝ :=
  ((n : ℝ) * Real.log (∫ m : ℕ, Real.exp (θ * posPart ((s : ℝ) - (m : ℝ))) ∂Bin(q, invProb n)) +
    Real.log (1 / δ)) / θ
theorem tiltedUnusedObjective_def (s q n : ℕ) (δ θ : ℝ) :
    tiltedUnusedObjective s q n δ θ =
      ((n : ℝ) *
        Real.log (∫ m : ℕ, Real.exp (θ * posPart ((s : ℝ) - (m : ℝ))) ∂Bin(q, invProb n)) +
          Real.log (1 / δ)) / θ := (rfl)

/-- Tilted Chernoff unused-slot quantile $w^*(n) := \inf_{\theta > 0}
\mathrm{tiltedUnusedObjective}(s, q, n, \delta, \theta)$. -/
def tiltedUnusedQuantile (s q n : ℕ) (δ : ℝ) : ℝ :=
  sInf (tiltedUnusedObjective s q n δ '' Set.Ioi 0)
theorem tiltedUnusedQuantile_def (s q n : ℕ) (δ : ℝ) :
    tiltedUnusedQuantile s q n δ = sInf (tiltedUnusedObjective s q n δ '' Set.Ioi 0) := (rfl)

private lemma exp_mul_integral_le_integral_exp_binomial (q n : ℕ) (g : ℕ → ℝ) (θ : ℝ) :
    Real.exp (θ * ∫ m : ℕ, g m ∂Bin(q, invProb n)) ≤
      ∫ m : ℕ, Real.exp (θ * g m) ∂Bin(q, invProb n) := by
  let μ := Bin(q, invProb n)
  let c : ℝ := ∫ m : ℕ, g m ∂μ
  have h1 : (1 : ℝ) ≤ ∫ m : ℕ, Real.exp (θ * (g m - c)) ∂μ := by
    have hpt : ∀ m : ℕ, 1 + θ * (g m - c) ≤ Real.exp (θ * (g m - c)) := fun m ↦ by
      linarith [Real.add_one_le_exp (θ * (g m - c))]
    have hint_lhs : ∫ m : ℕ, (1 + θ * (g m - c)) ∂μ = 1 := by
      rw [integral_add (integrable_const 1) (integrable_binomial _), integral_const_mul,
        integral_sub (integrable_binomial _) (integrable_const c)]
      simp [μ, c]
    exact hint_lhs.symm.trans_le (integral_mono (integrable_binomial _) (integrable_binomial _) hpt)
  have hsplit : (∫ m : ℕ, Real.exp (θ * (g m - c)) ∂μ) =
      (∫ m : ℕ, Real.exp (θ * g m) ∂μ) * Real.exp (-θ * c) := by
    have hfun : (fun m : ℕ ↦ Real.exp (θ * (g m - c))) =
        fun m : ℕ ↦ Real.exp (θ * g m) * Real.exp (-θ * c) := by
      ext m; rw [← Real.exp_add]; congr 1; ring
    rw [hfun, integral_mul_const]
  have hmul := mul_le_mul_of_nonneg_right (h1.trans_eq hsplit) (Real.exp_pos (θ * c)).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul

private lemma mul_integral_le_log_integral_exp_binomial (q n : ℕ) (g : ℕ → ℝ) (θ : ℝ) :
    θ * ∫ m : ℕ, g m ∂Bin(q, invProb n) ≤
      Real.log (∫ m : ℕ, Real.exp (θ * g m) ∂Bin(q, invProb n)) :=
  (Real.log_exp _).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) (exp_mul_integral_le_integral_exp_binomial q n g θ))

private lemma integral_exp_pos_binomial (q n : ℕ) (g : ℕ → ℝ) (θ : ℝ) :
    0 < ∫ m : ℕ, Real.exp (θ * g m) ∂Bin(q, invProb n) :=
  (Real.exp_pos _).trans_le (exp_mul_integral_le_integral_exp_binomial q n g θ)

private lemma mul_integral_binomial_eq_canonical_sum {q n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    (n : ℝ) * ∫ m : ℕ, g m ∂Bin(q, invProb n) =
      ∫ x, (∑ b : Fin n, g (bucketOccupancy (fun j y ↦ y j) b x))
        ∂canonicalSingleLevelMeasure q n := by
  have hhc := isUniformHashFamily_canonical q hn
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q n) := hhc.isProbabilityMeasure
  rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  have hb (b : Fin n) : ∫ x, g (bucketOccupancy (fun j y ↦ y j) b x)
      ∂canonicalSingleLevelMeasure q n = ∫ m : ℕ, g m ∂Bin(q, invProb n) := by
    have hlaw := hasLaw_bucketOccupancy_binomial hhc b
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [hb]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Jensen lower bound for `tiltedOverflowObjective` at every $\theta > 0$ when $n \ge 1$ and
$0 < \delta \le 1$. -/
theorem expectedOverflow_le_tiltedOverflowObjective {s q n : ℕ} {δ θ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) :
    expectedOverflow s q n ≤ tiltedOverflowObjective s q n δ θ := by
  rw [tiltedOverflowObjective_def, le_div_iff₀ hθ]
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hjensen := mul_le_mul_of_nonneg_left
    (mul_integral_le_log_integral_exp_binomial q n (fun m ↦ posPart ((m : ℝ) - (s : ℝ))) θ)
    (Nat.cast_nonneg n)
  have hmean : (n : ℝ) * ∫ m : ℕ, posPart ((m : ℝ) - (s : ℝ)) ∂Bin(q, invProb n) =
      expectedOverflow s q n := by
    rw [mul_integral_binomial_eq_canonical_sum hn]
    simp_rw [← cast_singleLevelOverflow_eq_sum_posPart]
    exact integral_singleLevelOverflow_eq (isUniformHashFamily_canonical q hn)
  have hmul : expectedOverflow s q n * θ =
      (n : ℝ) * (θ * ∫ m : ℕ, posPart ((m : ℝ) - (s : ℝ)) ∂Bin(q, invProb n)) := by
    rw [← hmean]; ring
  linarith

/-- Jensen lower bound for `tiltedUnusedObjective` at every $\theta > 0$ when $n \ge 1$ and
$0 < \delta \le 1$. -/
theorem expectedUnused_le_tiltedUnusedObjective {s q n : ℕ} {δ θ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) :
    expectedOverflow s q n + (s : ℝ) * (n : ℝ) - (q : ℝ) ≤ tiltedUnusedObjective s q n δ θ := by
  rw [tiltedUnusedObjective_def, le_div_iff₀ hθ]
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hjensen := mul_le_mul_of_nonneg_left
    (mul_integral_le_log_integral_exp_binomial q n (fun m ↦ posPart ((s : ℝ) - (m : ℝ))) θ)
    (Nat.cast_nonneg n)
  have hmean : (n : ℝ) * ∫ m : ℕ, posPart ((s : ℝ) - (m : ℝ)) ∂Bin(q, invProb n) =
      expectedOverflow s q n + (s : ℝ) * (n : ℝ) - (q : ℝ) := by
    rw [mul_integral_binomial_eq_canonical_sum hn]
    simp_rw [← cast_singleLevelUnusedSlots_eq_sum_posPart]
    exact integral_singleLevelUnusedSlots_eq (isUniformHashFamily_canonical q hn)
  have hmul : (expectedOverflow s q n + (s : ℝ) * (n : ℝ) - (q : ℝ)) * θ =
      (n : ℝ) * (θ * ∫ m : ℕ, posPart ((s : ℝ) - (m : ℝ)) ∂Bin(q, invProb n)) := by
    rw [← hmean]; ring
  linarith

/-- For $n \ge 1$ and $0 < \delta \le 1$, `tiltedOverflowObjective s q n δ` is bounded below on
$(0, \infty)$. -/
theorem bddBelow_image_tiltedOverflowObjective {s q n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    BddBelow (tiltedOverflowObjective s q n δ '' Set.Ioi 0) :=
  ⟨expectedOverflow s q n, by
    rintro _ ⟨θ, hθ, rfl⟩; exact expectedOverflow_le_tiltedOverflowObjective hn hδ0 hδ1 hθ⟩

/-- For $n \ge 1$ and $0 < \delta \le 1$, `tiltedUnusedObjective s q n δ` is bounded below on
$(0, \infty)$. -/
theorem bddBelow_image_tiltedUnusedObjective {s q n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    BddBelow (tiltedUnusedObjective s q n δ '' Set.Ioi 0) :=
  ⟨expectedOverflow s q n + (s : ℝ) * (n : ℝ) - (q : ℝ), by
    rintro _ ⟨θ, hθ, rfl⟩; exact expectedUnused_le_tiltedUnusedObjective hn hδ0 hδ1 hθ⟩

/-- The tilted overflow quantile $o^*(n)$ dominates the mean overflow $\mathbb{E}[O]$ ($n \ge 1$,
$0 < \delta \le 1$). -/
theorem expectedOverflow_le_tiltedOverflowQuantile {s q n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    expectedOverflow s q n ≤ tiltedOverflowQuantile s q n δ := by
  rw [tiltedOverflowQuantile_def]; refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩; exact expectedOverflow_le_tiltedOverflowObjective hn hδ0 hδ1 hθ

/-- The shifted unused-slot quantile $q - s n + w^*(n)$ dominates $\mathbb{E}[O]$ ($n \ge 1$,
$0 < \delta \le 1$). -/
theorem expectedOverflow_le_sub_add_tiltedUnusedQuantile {s q n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    expectedOverflow s q n ≤ (q : ℝ) - (s : ℝ) * (n : ℝ) + tiltedUnusedQuantile s q n δ := by
  have hle : expectedOverflow s q n + (s : ℝ) * (n : ℝ) - (q : ℝ) ≤
      tiltedUnusedQuantile s q n δ := by
    rw [tiltedUnusedQuantile_def]; refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩; exact expectedUnused_le_tiltedUnusedObjective hn hδ0 hδ1 hθ
  linarith

/-- Evaluating `tiltedOverflowObjective` at any $\theta > 0$ upper-bounds
`tiltedOverflowQuantile` ($n \ge 1$, $0 < \delta \le 1$). -/
theorem tiltedOverflowQuantile_le_of_pos {s q n : ℕ} {δ θ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) :
    tiltedOverflowQuantile s q n δ ≤ tiltedOverflowObjective s q n δ θ :=
  tiltedOverflowQuantile_def s q n δ ▸
    csInf_le (bddBelow_image_tiltedOverflowObjective hn hδ0 hδ1) ⟨θ, hθ, rfl⟩

/-- Evaluating `tiltedUnusedObjective` at any $\theta > 0$ upper-bounds
`tiltedUnusedQuantile` ($n \ge 1$, $0 < \delta \le 1$). -/
theorem tiltedUnusedQuantile_le_of_pos {s q n : ℕ} {δ θ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) :
    tiltedUnusedQuantile s q n δ ≤ tiltedUnusedObjective s q n δ θ :=
  tiltedUnusedQuantile_def s q n δ ▸
    csInf_le (bddBelow_image_tiltedUnusedObjective hn hδ0 hδ1) ⟨θ, hθ, rfl⟩

private lemma measureReal_gt_sInf_tilted_canonical_le {q n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ)
    {M : ℝ} (hg_bdd : ∀ m ≤ q, g m ∈ Set.Icc 0 M)
    (hNA : IsNegAssociated
      (fun (b : Fin n) (x : CanonicalSingleLevelSpace q n) ↦
        g (bucketOccupancy (fun j y ↦ y j) b x)) (canonicalSingleLevelMeasure q n))
    {δ : ℝ} (hδ0 : 0 < δ) :
    let obj : ℝ → ℝ := fun θ ↦
      ((n : ℝ) * Real.log (∫ m : ℕ, Real.exp (θ * g m) ∂Bin(q, invProb n)) + Real.log (1 / δ)) / θ
    (canonicalSingleLevelMeasure q n).real
      {x : CanonicalSingleLevelSpace q n |
        sInf (obj '' Set.Ioi 0) < ∑ b : Fin n, g (bucketOccupancy (fun j y ↦ y j) b x)} ≤ δ := by
  classical
  intro obj
  have hhc := isUniformHashFamily_canonical q hn
  let μ := canonicalSingleLevelMeasure q n
  let _ : IsProbabilityMeasure μ := hhc.isProbabilityMeasure
  let Y : Fin n → CanonicalSingleLevelSpace q n → ℝ :=
    fun b x ↦ g (bucketOccupancy (fun j y ↦ y j) b x)
  let S : CanonicalSingleLevelSpace q n → ℝ := fun x ↦ ∑ b : Fin n, Y b x
  have hstep : ∀ {θ u : ℝ}, 0 < θ → obj θ ≤ u → μ.real {x | u ≤ S x} ≤ δ := by
    intro θ u hθ hobj
    let F_exp : ℕ → ℝ := fun m ↦ Real.exp (θ * g m)
    let Iθ : ℝ := ∫ m : ℕ, F_exp m ∂Bin(q, invProb n)
    have hI_pos : 0 < Iθ := integral_exp_pos_binomial q n g θ
    have hY_bdd : ∀ b ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ x ∂μ, Y b x ∈ Set.Icc 0 M :=
      fun b _ ↦ ae_of_all μ fun x ↦ hg_bdd _ <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)).trans_eq
          (sum_bucketOccupancy_eq _ x)
    have hmgf : ∫ x, Real.exp (θ * S x) ∂μ ≤ Iθ ^ n := by
      refine (hNA.integral_exp_mul_sum_le_prod (s := Finset.univ)
        (fun _ _ ↦ Measurable.of_discrete.aemeasurable) hY_bdd θ).trans_eq ?_
      refine (Finset.prod_congr (g := fun _ ↦ Iθ) rfl fun b _ ↦ ?_).trans
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      have hlaw := hasLaw_bucketOccupancy_binomial hhc b
      change ∫ x, F_exp (bucketOccupancy (fun j y ↦ y j) b x) ∂μ = ∫ m, F_exp m ∂Bin(q, invProb n)
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    let A : Set (CanonicalSingleLevelSpace q n) := {x | u ≤ S x}
    have hmarkov : Real.exp (θ * u) * μ.real A ≤ Iθ ^ n := by
      have hpt : ∀ x, Real.exp (θ * u) * A.indicator 1 x ≤ Real.exp (θ * S x) := fun x ↦ by
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; rw [Set.mem_ofPred_eq] at hx
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hθ.le)
        · rw [Set.indicator_of_notMem hx, mul_zero]; exact (Real.exp_pos _).le
      have hint : ∫ x, Real.exp (θ * u) * A.indicator 1 x ∂μ = Real.exp (θ * u) * μ.real A := by
        rw [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete]
      exact (hint.symm.trans_le (integral_mono Integrable.of_finite Integrable.of_finite hpt)).trans
        hmgf
    have hexp_ge : Iθ ^ n * (1 / δ) ≤ Real.exp (θ * u) := by
      have hlin : (n : ℝ) * Real.log Iθ + Real.log (1 / δ) ≤ θ * u := by
        have hd := (div_le_iff₀ hθ).mp hobj; dsimp [Iθ, F_exp]; linarith
      have hid : Iθ ^ n * (1 / δ) = Real.exp ((n : ℝ) * Real.log Iθ + Real.log (1 / δ)) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hI_pos,
          Real.exp_log (one_div_pos.mpr hδ0)]
      exact hid.trans_le (Real.exp_le_exp.mpr hlin)
    have hchain : Iθ ^ n * ((1 / δ) * μ.real A) ≤ Iθ ^ n * 1 := by
      calc Iθ ^ n * ((1 / δ) * μ.real A) = (Iθ ^ n * (1 / δ)) * μ.real A := (mul_assoc _ _ _).symm
        _ ≤ Real.exp (θ * u) * μ.real A := mul_le_mul_of_nonneg_right hexp_ge measureReal_nonneg
        _ ≤ Iθ ^ n * 1 := hmarkov.trans_eq (mul_one _).symm
    have hmul := mul_le_mul_of_nonneg_left
      (le_of_mul_le_mul_left hchain (pow_pos hI_pos n)) hδ0.le
    rwa [← mul_assoc, mul_one_div_cancel hδ0.ne', one_mul, mul_one] at hmul
  let q_star : ℝ := sInf (obj '' Set.Ioi 0)
  let F : Finset (CanonicalSingleLevelSpace q n) := Finset.univ.filter fun x ↦ q_star < S x
  rcases F.eq_empty_or_nonempty with hF_emp | hF_ne
  · have hemp : {x : CanonicalSingleLevelSpace q n | q_star < S x} = ∅ := by
      ext x; have hx : x ∉ F := by simp [hF_emp]
      simpa [F, Set.mem_ofPred_eq] using hx
    change μ.real {x | q_star < S x} ≤ δ; rw [hemp]; simp [hδ0.le]
  · let u : ℝ := (F.image S).min' (hF_ne.image S)
    rcases Finset.mem_image.mp (Finset.min'_mem (F.image S) (hF_ne.image S)) with ⟨x₀, hx₀, hx₀u⟩
    have hu_gt : q_star < u := by dsimp [u]; rw [← hx₀u]; exact (Finset.mem_filter.mp hx₀).2
    rcases exists_lt_of_csInf_lt ((Set.nonempty_Ioi (a := (0 : ℝ))).image obj) hu_gt with
      ⟨_, ⟨θ, hθ, rfl⟩, hθu⟩
    have hsub : {x : CanonicalSingleLevelSpace q n | q_star < S x} ⊆ {x | u ≤ S x} :=
      Set.ofPred_subset_ofPred.mpr fun x hx ↦ Finset.min'_le (F.image S) (S x)
        (Finset.mem_image_of_mem S (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
    exact (measureReal_mono hsub).trans (hstep hθ hθu.le)

/-- **Tilted Chernoff quantile tail bound for single-level overflow**: under any uniform hash family
into $n$ buckets of capacity $s$, for every $\delta > 0$,
$\mathbb{P}[O > o^*(n)] \le \delta$. -/
theorem measureReal_gt_tiltedOverflowQuantile_le {Ω : Type*} [MeasurableSpace Ω] {s q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) {δ : ℝ} (hδ0 : 0 < δ) :
    P.real {ω | tiltedOverflowQuantile s q n δ < (singleLevelOverflow s h ω : ℝ)} ≤ δ := by
  have hlaw : P.real {ω | tiltedOverflowQuantile s q n δ < (singleLevelOverflow s h ω : ℝ)} =
      (canonicalSingleLevelMeasure q n).real {x | tiltedOverflowQuantile s q n δ <
        ∑ b : Fin n, posPart ((bucketOccupancy (fun j y ↦ y j) b x : ℝ) - (s : ℝ))} := by
    simp_rw [singleLevelOverflow_eq_canonical s h]
    refine (hh.hasLaw_canonical.measureReal_eq (p := fun x ↦ tiltedOverflowQuantile s q n δ <
      (singleLevelOverflow s (fun j y ↦ y j) x : ℝ)) MeasurableSet.of_discrete).trans ?_
    simp_rw [cast_singleLevelOverflow_eq_sum_posPart]
  rw [hlaw, tiltedOverflowQuantile_def]
  exact measureReal_gt_sInf_tilted_canonical_le hh.one_le
    (fun m ↦ posPart ((m : ℝ) - (s : ℝ))) (M := (q : ℝ))
    (fun m hm ↦ ⟨posPart_nonneg _, by
      rw [posPart_sub_natCast]; exact_mod_cast (Nat.sub_le m s).trans hm⟩)
    (isNegAssociated_posPart_bucketOccupancy_sub (isUniformHashFamily_canonical q hh.one_le) s) hδ0

/-- **Tilted Chernoff quantile tail bound for unused slots**: under any uniform hash family into $n$
buckets of capacity $s$, for every $\delta > 0$,
$\mathbb{P}[W > w^*(n)] \le \delta$. -/
theorem measureReal_gt_tiltedUnusedQuantile_le {Ω : Type*} [MeasurableSpace Ω] {s q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P) {δ : ℝ} (hδ0 : 0 < δ) :
    P.real {ω | tiltedUnusedQuantile s q n δ < (singleLevelUnusedSlots s h ω : ℝ)} ≤ δ := by
  have hlaw : P.real {ω | tiltedUnusedQuantile s q n δ < (singleLevelUnusedSlots s h ω : ℝ)} =
      (canonicalSingleLevelMeasure q n).real {x | tiltedUnusedQuantile s q n δ <
        ∑ b : Fin n, posPart ((s : ℝ) - (bucketOccupancy (fun j y ↦ y j) b x : ℝ))} := by
    simp_rw [singleLevelUnusedSlots_eq_canonical s h]
    refine (hh.hasLaw_canonical.measureReal_eq (p := fun x ↦ tiltedUnusedQuantile s q n δ <
      (singleLevelUnusedSlots s (fun j y ↦ y j) x : ℝ)) MeasurableSet.of_discrete).trans ?_
    simp_rw [cast_singleLevelUnusedSlots_eq_sum_posPart]
  rw [hlaw, tiltedUnusedQuantile_def]
  exact measureReal_gt_sInf_tilted_canonical_le hh.one_le
    (fun m ↦ posPart ((s : ℝ) - (m : ℝ))) (M := (s : ℝ))
    (fun m _ ↦ ⟨posPart_nonneg _, by rw [posPart_sub_natCast]; exact_mod_cast Nat.sub_le s m⟩)
    (isNegAssociated_posPart_sub_bucketOccupancy (isUniformHashFamily_canonical q hh.one_le) s) hδ0

/-! ### 3. Five-Branch Per-Level Overflow Bound and Single-Bucket Degeneration -/

/-- McDiarmid candidate bound $B_1(q, n, \delta) := \mathbb{E}[O] + \sqrt{(q/2)\ln(1/\delta)}$. -/
def levelBoundB1 (s q n : ℕ) (δ : ℝ) : ℝ :=
  expectedOverflow s q n + Real.sqrt ((q : ℝ) / 2 * Real.log (1 / δ))
theorem levelBoundB1_def (s q n : ℕ) (δ : ℝ) :
    levelBoundB1 s q n δ =
      expectedOverflow s q n + Real.sqrt ((q : ℝ) / 2 * Real.log (1 / δ)) := (rfl)

/-- Markov candidate bound $B_2(q, n, \delta) := \mathbb{E}[O] / \delta$. -/
def levelBoundB2 (s q n : ℕ) (δ : ℝ) : ℝ := expectedOverflow s q n / δ
theorem levelBoundB2_def (s q n : ℕ) (δ : ℝ) :
    levelBoundB2 s q n δ = expectedOverflow s q n / δ := (rfl)

/-- Direct tilted overflow quantile candidate $B_3(q, n, \delta) := o^*(n)$. -/
def levelBoundB3 (s q n : ℕ) (δ : ℝ) : ℝ := tiltedOverflowQuantile s q n δ
theorem levelBoundB3_def (s q n : ℕ) (δ : ℝ) :
    levelBoundB3 s q n δ = tiltedOverflowQuantile s q n δ := (rfl)

/-- Unused-slots tilted quantile candidate $B_4(q, n, \delta) := q - s n + w^*(n)$. -/
def levelBoundB4 (s q n : ℕ) (δ : ℝ) : ℝ :=
  (q : ℝ) - (s : ℝ) * (n : ℝ) + tiltedUnusedQuantile s q n δ
theorem levelBoundB4_def (s q n : ℕ) (δ : ℝ) :
    levelBoundB4 s q n δ = (q : ℝ) - (s : ℝ) * (n : ℝ) + tiltedUnusedQuantile s q n δ := (rfl)

/-- Composite per-level overflow bound
$B(q, n, \delta) := \min\{B_1, B_2, B_3, B_4, (q - s)_+\}$. -/
def levelBound (s q n : ℕ) (δ : ℝ) : ℝ :=
  min (levelBoundB1 s q n δ) (min (levelBoundB2 s q n δ)
    (min (levelBoundB3 s q n δ) (min (levelBoundB4 s q n δ) (posPart ((q : ℝ) - (s : ℝ))))))
theorem levelBound_def (s q n : ℕ) (δ : ℝ) :
    levelBound s q n δ = min (levelBoundB1 s q n δ) (min (levelBoundB2 s q n δ)
      (min (levelBoundB3 s q n δ)
        (min (levelBoundB4 s q n δ) (posPart ((q : ℝ) - (s : ℝ)))))) := (rfl)

theorem levelBound_le_B1 (s q n : ℕ) (δ : ℝ) : levelBound s q n δ ≤ levelBoundB1 s q n δ :=
  min_le_left _ _
theorem levelBound_le_B2 (s q n : ℕ) (δ : ℝ) : levelBound s q n δ ≤ levelBoundB2 s q n δ :=
  (min_le_right _ _).trans (min_le_left _ _)
theorem levelBound_le_B3 (s q n : ℕ) (δ : ℝ) : levelBound s q n δ ≤ levelBoundB3 s q n δ :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
theorem levelBound_le_B4 (s q n : ℕ) (δ : ℝ) : levelBound s q n δ ≤ levelBoundB4 s q n δ :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
theorem levelBound_le_posPart_sub (s q n : ℕ) (δ : ℝ) :
    levelBound s q n δ ≤ posPart ((q : ℝ) - (s : ℝ)) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- Characterization of lower bounds on `levelBound s q n δ`. -/
theorem le_levelBound_iff {x : ℝ} {s q n : ℕ} {δ : ℝ} :
    x ≤ levelBound s q n δ ↔
      x ≤ levelBoundB1 s q n δ ∧ x ≤ levelBoundB2 s q n δ ∧ x ≤ levelBoundB3 s q n δ ∧
        x ≤ levelBoundB4 s q n δ ∧ x ≤ posPart ((q : ℝ) - (s : ℝ)) := by
  simp only [levelBound_def, le_min_iff]

/-- Each of the five branches of `levelBound` dominates `expectedOverflow s q n` when $n \ge 1$ and
$\delta \in (0, 1)$, so $\mathbb{E}[O] \le B(q, n, \delta)$. -/
theorem expectedOverflow_le_levelBound {s q n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    expectedOverflow s q n ≤ levelBound s q n δ := by
  rw [le_levelBound_iff]
  refine ⟨?_, ?_, ?_, ?_, expectedOverflow_le_posPart_sub hn⟩
  · rw [levelBoundB1_def]; linarith [Real.sqrt_nonneg ((q : ℝ) / 2 * Real.log (1 / δ))]
  · rw [levelBoundB2_def]; exact le_div_self (expectedOverflow_nonneg hn) hδ0 hδ1.le
  · rw [levelBoundB3_def]; exact expectedOverflow_le_tiltedOverflowQuantile hn hδ0 hδ1.le
  · rw [levelBoundB4_def]; exact expectedOverflow_le_sub_add_tiltedUnusedQuantile hn hδ0 hδ1.le

/-- Nonnegativity of `levelBound s q n δ` for $n \ge 1$ and $\delta \in (0, 1)$. -/
theorem levelBound_nonneg {s q n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ levelBound s q n δ :=
  (expectedOverflow_nonneg hn).trans (expectedOverflow_le_levelBound hn hδ0 hδ1)

/-- **Composite per-level overflow tail bound**: under independent uniform placement of $q$ keys
into $n$ buckets of capacity $s$, for every $\delta \in (0, 1)$,
$\mathbb{P}[O > B(q, n, \delta)] \le \delta$. -/
theorem measureReal_gt_levelBound_le {Ω : Type*} [MeasurableSpace Ω] {s q n : ℕ}
    {h : Fin q → Ω → Fin n} {P : Measure Ω} (hh : IsUniformHashFamily h P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | levelBound s q n δ < (singleLevelOverflow s h ω : ℝ)} ≤ δ := by
  let _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  have hB1 : P.real {ω | levelBoundB1 s q n δ < (singleLevelOverflow s h ω : ℝ)} ≤ δ := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have hemp : {ω | levelBoundB1 s 0 n δ < (singleLevelOverflow s h ω : ℝ)} = ∅ := by
        ext ω; simp [levelBoundB1_def]
      rw [hemp]; simp [hδ0.le]
    · let t : ℝ := Real.sqrt ((q : ℝ) / 2 * Real.log (1 / δ))
      have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
      have harg : 0 ≤ (q : ℝ) / 2 * Real.log (1 / δ) := by positivity
      have hsub : {ω | levelBoundB1 s q n δ < (singleLevelOverflow s h ω : ℝ)} ⊆
          {ω | expectedOverflow s q n + t ≤ (singleLevelOverflow s h ω : ℝ)} :=
        Set.ofPred_subset_ofPred.mpr fun _ hx ↦ le_of_lt (by rwa [levelBoundB1_def] at hx)
      refine (measureReal_mono hsub).trans
        ((measureReal_singleLevelOverflow_ge_expectedOverflow_add_le hh hq
          (Real.sqrt_nonneg _)).trans_eq ?_)
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have hexp_eq : -2 * t ^ 2 / (q : ℝ) = Real.log δ := by
        dsimp [t]; rw [Real.sq_sqrt harg, one_div, Real.log_inv]; field_simp [hq0]
      rw [hexp_eq, Real.exp_log hδ0]
  have hB2 : P.real {ω | levelBoundB2 s q n δ < (singleLevelOverflow s h ω : ℝ)} ≤ δ := by
    have hhc := isUniformHashFamily_canonical q hh.one_le
    let μ := canonicalSingleLevelMeasure q n
    let _ : IsProbabilityMeasure μ := hhc.isProbabilityMeasure
    let b₂ : ℝ := levelBoundB2 s q n δ
    have hlaw : P.real {ω | b₂ < (singleLevelOverflow s h ω : ℝ)} =
        μ.real {x | b₂ < (singleLevelOverflow s (fun j y ↦ y j) x : ℝ)} := by
      simp_rw [singleLevelOverflow_eq_canonical s h]
      exact hh.hasLaw_canonical.measureReal_eq
        (p := fun x ↦ b₂ < (singleLevelOverflow s (fun j y ↦ y j) x : ℝ)) MeasurableSet.of_discrete
    rw [hlaw]
    let A : Set (CanonicalSingleLevelSpace q n) :=
      {x | b₂ < (singleLevelOverflow s (fun j y ↦ y j) x : ℝ)}
    have hb₂_nn : 0 ≤ b₂ := div_nonneg (expectedOverflow_nonneg hh.one_le) hδ0.le
    rcases eq_or_lt_of_le hb₂_nn with hb₂0 | hb₂_pos
    · have hE0 : expectedOverflow s q n = 0 :=
        (div_eq_zero_iff.mp ((levelBoundB2_def s q n δ).symm.trans hb₂0.symm)).resolve_right
          hδ0.ne'
      have hpt : ∀ x, A.indicator 1 x ≤ (singleLevelOverflow s (fun j y ↦ y j) x : ℝ) := fun x ↦ by
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          have hpos : (0 : ℝ) < (singleLevelOverflow s (fun j y ↦ y j) x : ℝ) := by
            change b₂ < _ at hx; rwa [← hb₂0] at hx
          have h0 : 0 < singleLevelOverflow s (fun j y ↦ y j) x := by exact_mod_cast hpos
          exact_mod_cast (by omega : 1 ≤ singleLevelOverflow s (fun j y ↦ y j) x)
        · rw [Set.indicator_of_notMem hx]; exact Nat.cast_nonneg _
      exact ((integral_indicator_one MeasurableSet.of_discrete).symm.trans_le
        ((integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq
          ((integral_singleLevelOverflow_eq hhc).trans hE0))).trans hδ0.le
    · have hpt : ∀ x, b₂ * A.indicator 1 x ≤
          (singleLevelOverflow s (fun j y ↦ y j) x : ℝ) := fun x ↦ by
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]; exact le_of_lt hx
        · rw [Set.indicator_of_notMem hx, mul_zero]; exact Nat.cast_nonneg _
      have hint : b₂ * μ.real A = ∫ x, b₂ * A.indicator 1 x ∂μ := by
        rw [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete]
      have heq_prod : expectedOverflow s q n = b₂ * δ := by
        dsimp [b₂]; rw [levelBoundB2_def, div_mul_cancel₀ _ hδ0.ne']
      exact le_of_mul_le_mul_left (hint.trans_le
        ((integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq
          ((integral_singleLevelOverflow_eq hhc).trans heq_prod))) hb₂_pos
  have hB3 : P.real {ω | levelBoundB3 s q n δ < (singleLevelOverflow s h ω : ℝ)} ≤ δ :=
    levelBoundB3_def s q n δ ▸ measureReal_gt_tiltedOverflowQuantile_le hh hδ0
  have hB4 : P.real {ω | levelBoundB4 s q n δ < (singleLevelOverflow s h ω : ℝ)} ≤ δ := by
    have hset : {ω | levelBoundB4 s q n δ < (singleLevelOverflow s h ω : ℝ)} =
        {ω | tiltedUnusedQuantile s q n δ < (singleLevelUnusedSlots s h ω : ℝ)} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, levelBoundB4_def,
        cast_singleLevelOverflow_eq_add_unusedSlots]
      exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩
    rw [hset]; exact measureReal_gt_tiltedUnusedQuantile_le hh hδ0
  have hcap : P.real {ω | posPart ((q : ℝ) - (s : ℝ)) < (singleLevelOverflow s h ω : ℝ)} ≤ δ := by
    have hemp : {ω | posPart ((q : ℝ) - (s : ℝ)) < (singleLevelOverflow s h ω : ℝ)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact cast_singleLevelOverflow_le_posPart_sub s h ω
    rw [hemp]; simp [hδ0.le]
  rw [levelBound_def]
  rcases min_choice (levelBoundB1 s q n δ) _ with h | h; · rwa [h]
  rw [h]; rcases min_choice (levelBoundB2 s q n δ) _ with h | h; · rwa [h]
  rw [h]; rcases min_choice (levelBoundB3 s q n δ) _ with h | h; · rwa [h]
  rw [h]; rcases min_choice (levelBoundB4 s q n δ) _ with h | h <;> rwa [h]

private lemma integral_binomial_one_bucket (q : ℕ) (g : ℕ → ℝ) :
    ∫ m : ℕ, g m ∂Bin(q, invProb 1) = g q := by
  have h := mul_integral_binomial_eq_canonical_sum (q := q) (le_refl 1) g
  have hhc := isUniformHashFamily_canonical q (le_refl 1)
  let _ : IsProbabilityMeasure (canonicalSingleLevelMeasure q 1) := hhc.isProbabilityMeasure
  have hpt : ∀ x : CanonicalSingleLevelSpace q 1,
      (∑ b : Fin 1, g (bucketOccupancy (fun j y ↦ y j) b x)) = g q := fun x ↦ by
    have hsum := sum_bucketOccupancy_eq (fun j (y : CanonicalSingleLevelSpace q 1) ↦ y j) x
    rw [Fin.sum_univ_one] at hsum ⊢; rw [hsum]
  simp_rw [hpt] at h; simpa using h

private lemma csInf_const_add_div_Ioi {c L : ℝ} (hL : 0 ≤ L) :
    sInf ((fun θ : ℝ ↦ (c * θ + L) / θ) '' Set.Ioi 0) = c := by
  have hrew : ∀ {θ : ℝ}, 0 < θ → (c * θ + L) / θ = c + L / θ := fun hθ ↦ by field_simp [hθ.ne']
  have hbdd : BddBelow ((fun θ : ℝ ↦ (c * θ + L) / θ) '' Set.Ioi 0) := by
    refine ⟨c, ?_⟩; rintro _ ⟨θ, hθ, rfl⟩; dsimp only; rw [hrew hθ]
    linarith [div_nonneg hL hθ.le]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · let θ₀ : ℝ := (L + 1) / ε
    have hθ₀ : 0 < θ₀ := div_pos (by linarith) hε
    refine (csInf_le hbdd ⟨θ₀, hθ₀, rfl⟩).trans ?_
    dsimp only; rw [hrew hθ₀]
    have hquot : L / θ₀ ≤ ε := by
      dsimp [θ₀]; rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    linarith
  · refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩; dsimp only; rw [hrew hθ]; linarith [div_nonneg hL hθ.le]

/-- Single-bucket degeneration of the tilted overflow quantile ($\delta \in (0, 1]$):
$o^*(1) = (q - s)_+$. -/
@[simp]
theorem tiltedOverflowQuantile_one_bucket {δ : ℝ} (s q : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    tiltedOverflowQuantile s q 1 δ = posPart ((q : ℝ) - (s : ℝ)) := by
  rw [tiltedOverflowQuantile_def]
  have himg : tiltedOverflowObjective s q 1 δ '' Set.Ioi 0 =
      (fun θ : ℝ ↦ (posPart ((q : ℝ) - (s : ℝ)) * θ + Real.log (1 / δ)) / θ) '' Set.Ioi 0 := by
    refine Set.image_congr fun θ _ ↦ ?_
    rw [tiltedOverflowObjective_def, integral_binomial_one_bucket, Real.log_exp]; ring
  rw [himg]; exact csInf_const_add_div_Ioi (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))

/-- Single-bucket degeneration of the tilted unused-slot quantile ($\delta \in (0, 1]$):
$w^*(1) = (s - q)_+$. -/
@[simp]
theorem tiltedUnusedQuantile_one_bucket {δ : ℝ} (s q : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    tiltedUnusedQuantile s q 1 δ = posPart ((s : ℝ) - (q : ℝ)) := by
  rw [tiltedUnusedQuantile_def]
  have himg : tiltedUnusedObjective s q 1 δ '' Set.Ioi 0 =
      (fun θ : ℝ ↦ (posPart ((s : ℝ) - (q : ℝ)) * θ + Real.log (1 / δ)) / θ) '' Set.Ioi 0 := by
    refine Set.image_congr fun θ _ ↦ ?_
    rw [tiltedUnusedObjective_def, integral_binomial_one_bucket, Real.log_exp]; ring
  rw [himg]; exact csInf_const_add_div_Ioi (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))

/-- **Single-bucket degeneration of `levelBound`**: for $n = 1$ and $\delta \in (0, 1)$,
$B(q, 1, \delta) = (q - s)_+$. -/
@[simp]
theorem levelBound_one_bucket {δ : ℝ} (s q : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    levelBound s q 1 δ = posPart ((q : ℝ) - (s : ℝ)) :=
  le_antisymm (levelBound_le_posPart_sub s q 1 δ)
    ((expectedOverflow_one_bucket s q).symm.trans_le
      (expectedOverflow_le_levelBound (le_refl 1) hδ0 hδ1))

/-- On a single bucket ($n = 1$), `singleLevelOverflow` deterministically attains
`levelBound s q 1 δ` ($\delta \in (0, 1)$). -/
theorem cast_singleLevelOverflow_eq_levelBound_one_bucket {Ω : Type*} {q : ℕ} (s : ℕ)
    (h : Fin q → Ω → Fin 1) (ω : Ω) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (singleLevelOverflow s h ω : ℝ) = levelBound s q 1 δ := by
  rw [cast_singleLevelOverflow_one_bucket, levelBound_one_bucket s q hδ0 hδ1]

end Papers.arxiv_2609_39233

end
