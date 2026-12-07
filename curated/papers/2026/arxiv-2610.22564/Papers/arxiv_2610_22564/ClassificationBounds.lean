module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Jakob Gawlikowski,
   Michele Caprio, "Deterministic Bounds on Accuracy and Stability of Metric-Space Regression
   and Classification", arXiv:2610.22564 (v1), https://arxiv.org/abs/2610.22564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2610_22564.ClassificationDefs
public import Papers.arxiv_2610_22564.DeterministicBounds

/-!
# Convex Single-Valued Attainment and Classification Accuracy Bounds

Formalizes the single-valued continuous and Lipschitz attainment corollaries on convex normed and
scalar target spaces, the deterministic classification accuracy bounds on one-hot and probability
simplex targets (Corollary `\ref{thm:lowerboundapprxclass}` and its simplex extension remark), and
a concrete multi-anchor non-vacuity witness dataset under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_22564.convexBumpExtension`,
  `Papers.arxiv_2610_22564.exists_lipschitzWith_convexBumpExtension`,
  `Papers.arxiv_2610_22564.continuous_convex_attainment`: explicit Lipschitz/continuous
  single-valued bump-function extension into convex normed target subsets attaining the
  unrestricted empirical minimum.
- `Papers.arxiv_2610_22564.scalar_lipschitz_attainment`: McShane Lipschitz extension with
  interval clamping attaining the unrestricted empirical minimum on convex scalar target sets.
- `Papers.arxiv_2610_22564.classification_accuracy_upper_bound`,
  `Papers.arxiv_2610_22564.classification_accuracy_bounds`: universal classification accuracy
  upper bound and two-sided optimal accuracy bounds on `OneHotTarget`.
- `Papers.arxiv_2610_22564.simplex_accuracy_upper_bound`: deterministic accuracy upper bound on
  the probability simplex `SimplexTarget`.
- `Papers.arxiv_2610_22564.witnessDataset`,
  `Papers.arxiv_2610_22564.witnessDataset_bounds_nonvacuous`: explicit two-anchor noisy
  regression dataset witnessing joint satisfiability and strict positivity of the bounds.

## Source correspondence

- `arXiv:2610.22564v1`, `arxiv_draft.tex`:
  - Corollary (`Continuous attainment under linear extension assumptions`, lines 1485-1487) and
    scalar Lipschitz attainment remark (line 1489): `convexBumpExtension`,
    `exists_lipschitzWith_convexBumpExtension`, `continuous_convex_attainment`,
    `scalar_lipschitz_attainment`
  - Corollary `\label{thm:lowerboundapprxclass}` (lines 1491-1513):
    `classification_accuracy_upper_bound`, `classification_accuracy_bounds`
  - Remark (`Classification target set extension`, lines 1515-1527):
    `simplex_accuracy_upper_bound`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22564

open scoped ENNReal NNReal Topology
open Metric Filter Set

/-! ### Continuous and Lipschitz single-valued attainment on convex and scalar target spaces -/

private noncomputable def anchorBump {X Y : Type*} [PseudoMetricSpace X]
    {M₁ : Set Y} {M₂ : Set X} {K : ℕ} (C : ConstructedDataset M₁ M₂ K)
    (k : Fin K) (x : M₂) : ℝ :=
  max 0 (1 - dist x (C.anchor k) / anchorSepRadius C)

private theorem anchorBump_nonneg {X Y : Type*} [PseudoMetricSpace X]
    {M₁ : Set Y} {M₂ : Set X} {K : ℕ} (C : ConstructedDataset M₁ M₂ K)
    (k : Fin K) (x : M₂) :
    0 ≤ anchorBump C k x :=
  le_max_left 0 _

private theorem anchorBump_eq_zero_of_le {X Y : Type*} [PseudoMetricSpace X]
    {M₁ : Set Y} {M₂ : Set X} {K : ℕ} (C : ConstructedDataset M₁ M₂ K)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k'))
    {k : Fin K} {x : M₂} (hd : anchorSepRadius C ≤ dist x (C.anchor k)) :
    anchorBump C k x = 0 := by
  have hr : 0 < anchorSepRadius C := anchorSepRadius_pos C hsep
  have hdiv : 1 ≤ dist x (C.anchor k) / anchorSepRadius C := (one_le_div hr).mpr hd
  exact max_eq_left (by linarith)

private theorem sum_anchorBump_le_one {X Y : Type*} [PseudoMetricSpace X]
    {M₁ : Set Y} {M₂ : Set X} {K : ℕ} (C : ConstructedDataset M₁ M₂ K)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (x : M₂) :
    ∑ k : Fin K, anchorBump C k x ≤ 1 := by
  by_cases hne : ∃ k₀ : Fin K, dist x (C.anchor k₀) < anchorSepRadius C
  · rcases hne with ⟨k₀, hk₀⟩
    rw [Finset.sum_eq_single k₀]
    · have hnn : 0 ≤ dist x (C.anchor k₀) / anchorSepRadius C :=
        div_nonneg dist_nonneg (anchorSepRadius_pos C hsep).le
      exact max_le zero_le_one (by linarith)
    · intro k _ hkk₀
      apply anchorBump_eq_zero_of_le C hsep
      by_contra hlt
      push Not at hlt
      exact Set.disjoint_left.mp (disjoint_anchorClosedBall C hsep hkk₀)
        (Metric.mem_closedBall.mpr hlt.le) (Metric.mem_closedBall.mpr hk₀.le)
    · exact fun hk₀_abs ↦ absurd (Finset.mem_univ k₀) hk₀_abs
  · push Not at hne
    have hz : ∑ k : Fin K, anchorBump C k x = 0 :=
      Finset.sum_eq_zero fun k _ ↦ anchorBump_eq_zero_of_le C hsep (hne k)
    linarith

/-- Explicit continuous/Lipschitz bump-function extension `\theta : M₂ \to Y_set` of the finite
assignment `x_k \mapsto z_k` into a convex subset `Y_set` of a real normed space `E`. -/
noncomputable def convexBumpExtension {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y_set : Set E} (hconv : Convex ℝ Y_set)
    [ProperSpace Y_set] {M₁ : Set Y_set} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ) (x : M₂) : Y_set :=
  let z₀ : Y_set := C.target ⟨0, NeZero.pos K⟩ ⟨0, hN _⟩
  let z : Fin K → Y_set := fun k ↦ optimalAnchorTarget C p k (hN k)
  let w : Option (Fin K) → ℝ := fun o ↦
    Option.casesOn o (1 - ∑ k : Fin K, anchorBump C k x) (fun k ↦ anchorBump C k x)
  let v : Option (Fin K) → E := fun o ↦
    Option.casesOn o (z₀ : E) (fun k ↦ (z k : E))
  ⟨∑ o : Option (Fin K), w o • v o, by
    refine hconv.sum_mem (fun o _ ↦ ?_) ?_ (fun o _ ↦ ?_)
    · cases o with
      | none => linarith [sum_anchorBump_le_one C hsep x]
      | some k => exact anchorBump_nonneg C k x
    · rw [Fintype.sum_option]
      exact sub_add_cancel 1 _
    · cases o with
      | none => exact z₀.2
      | some k => exact (z k).2⟩

private theorem convexBumpExtension_coe {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y_set : Set E} (hconv : Convex ℝ Y_set)
    [ProperSpace Y_set] {M₁ : Set Y_set} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ) (x : M₂) :
    ((convexBumpExtension hconv C hN hsep p x : Y_set) : E) =
      (1 - ∑ k : Fin K, anchorBump C k x) •
          ((C.target ⟨0, NeZero.pos K⟩ ⟨0, hN _⟩ : Y_set) : E) +
        ∑ k : Fin K, anchorBump C k x • ((optimalAnchorTarget C p k (hN k) : Y_set) : E) := by
  simp only [convexBumpExtension, Fintype.sum_option]

theorem convexBumpExtension_anchor {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y_set : Set E} (hconv : Convex ℝ Y_set)
    [ProperSpace Y_set] {M₁ : Set Y_set} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ) (k : Fin K) :
    convexBumpExtension hconv C hN hsep p (C.anchor k) = optimalAnchorTarget C p k (hN k) := by
  have hr : 0 < anchorSepRadius C := anchorSepRadius_pos C hsep
  have hself : anchorBump C k (C.anchor k) = 1 := by simp [anchorBump]
  have hother : ∀ j : Fin K, j ≠ k → anchorBump C j (C.anchor k) = 0 := by
    intro j hjk
    apply anchorBump_eq_zero_of_le C hsep
    by_contra hlt
    push Not at hlt
    exact Set.disjoint_left.mp (disjoint_anchorClosedBall C hsep hjk.symm)
      (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr hlt.le)
  apply Subtype.ext
  rw [convexBumpExtension_coe]
  have hsum1 : ∑ j : Fin K, anchorBump C j (C.anchor k) = 1 := by
    rw [Finset.sum_eq_single k (fun j _ hj ↦ hother j hj)
      (fun hk ↦ absurd (Finset.mem_univ k) hk), hself]
  have hsum2 : ∑ j : Fin K,
      anchorBump C j (C.anchor k) • ((optimalAnchorTarget C p j (hN j) : Y_set) : E) =
      ((optimalAnchorTarget C p k (hN k) : Y_set) : E) := by
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hother j hj])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), hself, one_smul]
  rw [hsum1, sub_self, zero_smul, zero_add, hsum2]

theorem exists_lipschitzWith_convexBumpExtension {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y_set : Set E} (hconv : Convex ℝ Y_set)
    [ProperSpace Y_set] {M₁ : Set Y_set} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) (p : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (convexBumpExtension hconv C hN hsep p) := by
  have hr : 0 < anchorSepRadius C := anchorSepRadius_pos C hsep
  let z₀ : Y_set := C.target ⟨0, NeZero.pos K⟩ ⟨0, hN _⟩
  let z : Fin K → Y_set := fun k ↦ optimalAnchorTarget C p k (hN k)
  let C_lip : ℝ := ∑ k : Fin K, (anchorSepRadius C)⁻¹ * ‖(z k : E) - (z₀ : E)‖
  refine ⟨Real.toNNReal C_lip, LipschitzWith.of_dist_le' fun x y ↦ ?_⟩
  have hval : ∀ u : M₂, ((convexBumpExtension hconv C hN hsep p u : Y_set) : E) =
      (z₀ : E) + ∑ k : Fin K, anchorBump C k u • ((z k : E) - (z₀ : E)) := by
    intro u
    rw [convexBumpExtension_coe, sub_smul, one_smul, Finset.sum_smul]
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    abel
  change dist ((convexBumpExtension hconv C hN hsep p x : Y_set) : E)
    ((convexBumpExtension hconv C hN hsep p y : Y_set) : E) ≤ C_lip * dist x y
  rw [dist_eq_norm, hval x, hval y, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hsub : (∑ k : Fin K,
      (anchorBump C k x • ((z k : E) - (z₀ : E)) -
        anchorBump C k y • ((z k : E) - (z₀ : E)))) =
      ∑ k : Fin K, (anchorBump C k x - anchorBump C k y) • ((z k : E) - (z₀ : E)) :=
    Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm
  rw [hsub]
  calc
    ‖∑ k : Fin K, (anchorBump C k x - anchorBump C k y) • ((z k : E) - (z₀ : E))‖
      ≤ ∑ k : Fin K, ‖(anchorBump C k x - anchorBump C k y) • ((z k : E) - (z₀ : E))‖ :=
        norm_sum_le _ _
    _ = ∑ k : Fin K, |anchorBump C k x - anchorBump C k y| * ‖(z k : E) - (z₀ : E)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin K, ((anchorSepRadius C)⁻¹ * dist x y) * ‖(z k : E) - (z₀ : E)‖ := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        set a := 1 - dist x (C.anchor k) / anchorSepRadius C
        set b := 1 - dist y (C.anchor k) / anchorSepRadius C
        have hmax : |anchorBump C k x - anchorBump C k y| ≤ |a - b| := by
          have hlip := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul a b
          rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
        have hdiff : |a - b| =
            (anchorSepRadius C)⁻¹ * |dist y (C.anchor k) - dist x (C.anchor k)| := by
          have hab_eq : a - b =
              (anchorSepRadius C)⁻¹ * (dist y (C.anchor k) - dist x (C.anchor k)) := by
            dsimp only [a, b]; ring
          rw [hab_eq, abs_mul, abs_of_pos (inv_pos.mpr hr)]
        refine hmax.trans (hdiff.le.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le)))
        rw [abs_sub_comm]
        exact abs_dist_sub_le x y (C.anchor k)
    _ = C_lip * dist x y := by
        dsimp only [C_lip]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuous single-valued attainment under linear extension assumptions: when the target space
`Y_set` is a convex subset of a real normed space with norm metric satisfying `ProperSpace`, the
finite optimal assignment `x_k \mapsto z_k` extends to a continuous single-valued map
`\theta : M₂ \to Y_set` attaining the unrestricted empirical minimum. -/
theorem continuous_convex_attainment {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y_set : Set E} (hconv : Convex ℝ Y_set)
    [ProperSpace Y_set] {M₁ : Set Y_set} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) :
    ∃ θ : M₂ → Y_set,
      Continuous θ ∧
      (∀ k : Fin K, θ (C.anchor k) = optimalAnchorTarget C p k (hN k)) ∧
      singletonPred θ ∈ uhcCompactClass M₂ Y_set ∧
      empiricalError C.toMultiset (singletonPred θ) p =
        sInf ((empiricalError C.toMultiset · p) '' nonemptyBoundedClass M₂ Y_set) := by
  set θ := convexBumpExtension hconv C hN hsep p
  obtain ⟨L, hL⟩ := exists_lipschitzWith_convexBumpExtension hconv C hN hsep p
  have hcont : Continuous θ := hL.continuous
  have hθ_anc : ∀ k : Fin K, θ (C.anchor k) = optimalAnchorTarget C p k (hN k) :=
    convexBumpExtension_anchor hconv C hN hsep p
  have hbounds := deterministic_accuracy_bounds C hN hp hsep
  refine ⟨θ, hcont, hθ_anc, singletonPred_mem_uhcCompactClass hcont, ?_⟩
  rw [← hbounds.2.2.2.2.1, empiricalError_optimalUHCRegressor C hN hsep p, C.empiricalError_eq]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [singletonPred_apply, hθ_anc k]
  have hd : Metric.hausdorffDist {(C.target k n : Y_set)} {optimalAnchorTarget C p k (hN k)} =
      dist (C.target k n : Y_set) (optimalAnchorTarget C p k (hN k)) := by
    rw [hausdorffDist_singleton_left_eq_ciSup (Set.singleton_nonempty _)
      Bornology.isBounded_singleton]
    exact ciSup_unique
  rw [hd]

/-- Scalar Lipschitz single-valued attainment: for scalar convex target spaces
`Y_set \subseteq \mathbb{R}` satisfying `ProperSpace`, McShane's extension theorem
(`LipschitzOnWith.extend_real`) together with interval clamping yields a Lipschitz-continuous
single-valued map `\theta : M₂ \to Y_set` extending `x_k \mapsto z_k` and attaining the
unrestricted empirical minimum. -/
theorem scalar_lipschitz_attainment {X : Type*} [PseudoMetricSpace X]
    {Y_set : Set ℝ} (hconv : Convex ℝ Y_set) [ProperSpace Y_set]
    {M₁ : Set Y_set} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k) {p : ℝ} (hp : 1 ≤ p)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) :
    ∃ (θ : M₂ → Y_set) (L : ℝ≥0),
      LipschitzWith L θ ∧
      (∀ k : Fin K, θ (C.anchor k) = optimalAnchorTarget C p k (hN k)) ∧
      singletonPred θ ∈ uhcCompactClass M₂ Y_set ∧
      empiricalError C.toMultiset (singletonPred θ) p =
        sInf ((empiricalError C.toMultiset · p) '' nonemptyBoundedClass M₂ Y_set) := by
  let z : Fin K → Y_set := fun k ↦ optimalAnchorTarget C p k (hN k)
  have hinj : Function.Injective C.anchor := by
    intro k k' heq
    by_contra hne
    have hpos := hsep k k' hne
    simp [heq] at hpos
  let S : Set M₂ := Set.range C.anchor
  let f₀ : M₂ → ℝ := fun x ↦
    @dite _ (x ∈ S) (Classical.propDecidable _) (fun hx ↦ (z hx.choose : ℝ)) (fun _ ↦ 0)
  have hf₀_anchor : ∀ k : Fin K, f₀ (C.anchor k) = (z k : ℝ) := by
    intro k
    have hx : C.anchor k ∈ S := ⟨k, rfl⟩
    dsimp only [f₀]
    rw [dite_eq_left_of_eq_true (eq_true hx), hinj hx.choose_spec]
  let L_fin : ℝ := ∑ q ∈ (Finset.univ.offDiag : Finset (Fin K × Fin K)),
    |(z q.1 : ℝ) - (z q.2 : ℝ)| / dist (C.anchor q.1) (C.anchor q.2)
  have hlip_S : LipschitzOnWith (Real.toNNReal L_fin) f₀ S := by
    refine LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_
    rcases hx with ⟨k, rfl⟩
    rcases hy with ⟨k', rfl⟩
    rw [hf₀_anchor k, hf₀_anchor k', Real.dist_eq]
    by_cases hkk' : k = k'
    · subst hkk'; simp
    · have hmem : (k, k') ∈ (Finset.univ.offDiag : Finset (Fin K × Fin K)) :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ k, Finset.mem_univ k', hkk'⟩
      have hd_pos : 0 < dist (C.anchor k) (C.anchor k') := hsep k k' hkk'
      have hle_sum : |(z k : ℝ) - (z k' : ℝ)| / dist (C.anchor k) (C.anchor k') ≤ L_fin :=
        Finset.single_le_sum
          (f := fun q : Fin K × Fin K ↦
            |(z q.1 : ℝ) - (z q.2 : ℝ)| / dist (C.anchor q.1) (C.anchor q.2))
          (fun _ _ ↦ div_nonneg (abs_nonneg _) dist_nonneg) hmem
      exact (div_le_iff₀ hd_pos).mp hle_sum
  obtain ⟨g, hg_lip, hg_eq⟩ := hlip_S.extend_real
  have hne_fin : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, NeZero.pos K⟩, Finset.mem_univ _⟩
  let a : ℝ := Finset.univ.inf' hne_fin fun k ↦ (z k : ℝ)
  let b : ℝ := Finset.univ.sup' hne_fin fun k ↦ (z k : ℝ)
  obtain ⟨k_min, _, hk_min⟩ := Finset.exists_mem_eq_inf' hne_fin fun k : Fin K ↦ (z k : ℝ)
  obtain ⟨k_max, _, hk_max⟩ := Finset.exists_mem_eq_sup' hne_fin fun k : Fin K ↦ (z k : ℝ)
  have hab : a ≤ b :=
    (Finset.inf'_le _ (Finset.mem_univ ⟨0, NeZero.pos K⟩)).trans
      (Finset.le_sup' (fun k : Fin K ↦ (z k : ℝ)) (Finset.mem_univ _))
  have hIcc_sub : Set.Icc a b ⊆ Y_set := by
    intro v hv
    by_cases heq : a = b
    · have hva : v = (z k_min : ℝ) := by linarith [hv.1, hv.2, hk_min]
      exact hva ▸ (z k_min).2
    · have hlt : a < b := lt_of_le_of_ne hab heq
      let t : ℝ := (v - a) / (b - a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith [hv.1]) (by linarith)
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hv.2])
        linarith
      have hmem := hconv (z k_min).2 (z k_max).2 ht1 ht0 (by ring)
      have hcomb : (1 - t) • (z k_min : ℝ) + t • (z k_max : ℝ) = v := by
        rw [← hk_min, ← hk_max]
        dsimp only [t, smul_eq_mul]
        field_simp [sub_ne_zero.mpr hlt.ne']
        ring
      rwa [hcomb] at hmem
  let θ : M₂ → Y_set := fun x ↦
    ⟨(Set.projIcc a b hab (g x) : ℝ), hIcc_sub (Set.projIcc a b hab (g x)).2⟩
  have hθ_lip : LipschitzWith (1 * Real.toNNReal L_fin) θ := by
    have hcomp := (LipschitzWith.projIcc hab).comp hg_lip
    exact lipschitzWith_iff_dist_le_mul.mpr fun x y ↦
      lipschitzWith_iff_dist_le_mul.mp hcomp x y
  have hθ_anchor : ∀ k : Fin K, θ (C.anchor k) = optimalAnchorTarget C p k (hN k) := by
    intro k
    ext
    have hgk : g (C.anchor k) = (z k : ℝ) :=
      (hg_eq ⟨k, rfl⟩).symm.trans (hf₀_anchor k)
    have hzk_mem : (z k : ℝ) ∈ Set.Icc a b :=
      ⟨Finset.inf'_le _ (Finset.mem_univ k),
        Finset.le_sup' (fun j : Fin K ↦ (z j : ℝ)) (Finset.mem_univ k)⟩
    change (Set.projIcc a b hab (g (C.anchor k)) : ℝ) = (z k : ℝ)
    rw [hgk, Set.projIcc_of_mem hab hzk_mem]
  have hbounds := deterministic_accuracy_bounds C hN hp hsep
  refine ⟨θ, 1 * Real.toNNReal L_fin, hθ_lip, hθ_anchor,
    singletonPred_mem_uhcCompactClass hθ_lip.continuous, ?_⟩
  rw [← hbounds.2.2.2.2.1, empiricalError_optimalUHCRegressor C hN hsep p, C.empiricalError_eq]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [singletonPred_apply, hθ_anchor k]
  have hd : Metric.hausdorffDist {(C.target k n : Y_set)} {optimalAnchorTarget C p k (hN k)} =
      dist (C.target k n : Y_set) (optimalAnchorTarget C p k (hN k)) := by
    rw [hausdorffDist_singleton_left_eq_ciSup (Set.singleton_nonempty _)
      Bornology.isBounded_singleton]
    exact ciSup_unique
  rw [hd]

/-! ### Classification accuracy corollaries and probability-simplex extension -/

/-- Universal empirical classification accuracy upper bound: every classifier
`\phi : M₂ \to Set (OneHotTarget C_cls)` with nonempty values satisfies
`\mathrm{Acc}(\mathcal{D}_{M'}, \phi) \le 1 - \frac{1}{2} \mathrm{Kersize}(1)`. -/
theorem classification_accuracy_upper_bound {X : Type*} {C_cls : ℕ}
    {M₁ : Set (OneHotTarget C_cls)} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k)
    {φ : M₂ → Set (OneHotTarget C_cls)} (hne : ∀ x, (φ x).Nonempty) :
    empiricalAccuracy C.toMultiset φ ≤ 1 - (1 / 2 : ℝ) * averageKernelSize C 1 := by
  have hφ : φ ∈ nonemptyBoundedClass M₂ (OneHotTarget C_cls) :=
    mem_nonemptyBoundedClass_iff.mpr fun x ↦ ⟨hne x, (Set.toFinite (φ x)).isCompact.isBounded⟩
  have hlb := half_averageKernelSize_le_empiricalError C hN le_rfl hφ
  rw [empiricalAccuracy_eq_one_sub_empiricalError]
  linarith

/-- Two-sided deterministic classification accuracy bounds: under pairwise positive anchor
separation, the supremum of empirical classification accuracy over upper hemicontinuous nonempty
compact-valued classifiers equals the supremum over all nonempty-valued classifiers, lies in
`[1 - \mathrm{Kersize}(1), 1 - \frac{1}{2} \mathrm{Kersize}(1)]`, and is attained by an upper
hemicontinuous classifier with nonempty finite values. -/
theorem classification_accuracy_bounds {X : Type*} [PseudoMetricSpace X] {C_cls : ℕ}
    {M₁ : Set (OneHotTarget C_cls)} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k)
    (hsep : ∀ k k', k ≠ k' → 0 < dist (C.anchor k) (C.anchor k')) :
    let A_uhc := sSup (empiricalAccuracy C.toMultiset '' uhcCompactClass M₂ (OneHotTarget C_cls))
    let A_all := sSup (empiricalAccuracy C.toMultiset ''
      {φ : M₂ → Set (OneHotTarget C_cls) | ∀ x, (φ x).Nonempty})
    let Φ := optimalUHCRegressor C hN 1
    1 - averageKernelSize C 1 ≤ A_uhc ∧
      A_uhc = A_all ∧
      A_all ≤ 1 - (1 / 2 : ℝ) * averageKernelSize C 1 ∧
      UpperHemicontinuous Φ ∧
      (∀ x, (Φ x).Nonempty ∧ (Φ x).Finite) ∧
      empiricalAccuracy C.toMultiset Φ = A_all := by
  dsimp only
  set Φ := optimalUHCRegressor C hN 1
  set Cls_uhc := uhcCompactClass M₂ (OneHotTarget C_cls)
  set Cls_all : Set (M₂ → Set (OneHotTarget C_cls)) := {φ | ∀ x, (φ x).Nonempty}
  have hcls_eq : Cls_all = nonemptyBoundedClass M₂ (OneHotTarget C_cls) := by
    ext φ
    simp only [Cls_all, Set.mem_ofPred, mem_nonemptyBoundedClass_iff]
    exact ⟨fun h x ↦ ⟨h x, (Set.toFinite (φ x)).isCompact.isBounded⟩, fun h x ↦ (h x).1⟩
  have hbounds := deterministic_accuracy_bounds C hN (p := 1) le_rfl hsep
  have hΦ_uhc : Φ ∈ Cls_uhc := hbounds.2.2.2.1
  have hΦ_uhc_prop := mem_uhcCompactClass_iff.mp hΦ_uhc
  have hΦ_all : Φ ∈ Cls_all := fun x ↦ (hΦ_uhc_prop.2 x).1
  have hsub : Cls_uhc ⊆ Cls_all := fun φ hφ x ↦ ((mem_uhcCompactClass_iff.mp hφ).2 x).1
  have hΦ_max : ∀ φ ∈ Cls_all,
      empiricalAccuracy C.toMultiset φ ≤ empiricalAccuracy C.toMultiset Φ := by
    intro φ hφ
    rw [empiricalAccuracy_eq_one_sub_empiricalError, empiricalAccuracy_eq_one_sub_empiricalError]
    have hφ_bdd : φ ∈ nonemptyBoundedClass M₂ (OneHotTarget C_cls) := hcls_eq ▸ hφ
    have hbdd_inf : BddBelow ((empiricalError C.toMultiset · 1) ''
        nonemptyBoundedClass M₂ (OneHotTarget C_cls)) :=
      ⟨0, by rintro _ ⟨ψ, _, rfl⟩; exact empiricalError_nonneg C.toMultiset ψ 1⟩
    have hle : empiricalError C.toMultiset Φ 1 ≤ empiricalError C.toMultiset φ 1 := by
      rw [hbounds.2.2.2.2.1]
      exact csInf_le hbdd_inf ⟨φ, hφ_bdd, rfl⟩
    linarith
  have hbdd_all : BddAbove (empiricalAccuracy C.toMultiset '' Cls_all) :=
    ⟨empiricalAccuracy C.toMultiset Φ, by rintro _ ⟨φ, hφ, rfl⟩; exact hΦ_max φ hφ⟩
  have hbdd_uhc : BddAbove (empiricalAccuracy C.toMultiset '' Cls_uhc) :=
    hbdd_all.mono (Set.image_mono hsub)
  have hall_le_Φ : sSup (empiricalAccuracy C.toMultiset '' Cls_all) ≤
      empiricalAccuracy C.toMultiset Φ :=
    csSup_le ⟨empiricalAccuracy C.toMultiset Φ, Φ, hΦ_all, rfl⟩
      (by rintro _ ⟨φ, hφ, rfl⟩; exact hΦ_max φ hφ)
  have hΦ_le_uhc : empiricalAccuracy C.toMultiset Φ ≤
      sSup (empiricalAccuracy C.toMultiset '' Cls_uhc) :=
    le_csSup hbdd_uhc ⟨Φ, hΦ_uhc, rfl⟩
  have huhc_le_all : sSup (empiricalAccuracy C.toMultiset '' Cls_uhc) ≤
      sSup (empiricalAccuracy C.toMultiset '' Cls_all) :=
    csSup_le_csSup hbdd_all ⟨empiricalAccuracy C.toMultiset Φ, Φ, hΦ_uhc, rfl⟩
      (Set.image_mono hsub)
  have heq_sup : sSup (empiricalAccuracy C.toMultiset '' Cls_uhc) =
      sSup (empiricalAccuracy C.toMultiset '' Cls_all) :=
    le_antisymm huhc_le_all (hall_le_Φ.trans hΦ_le_uhc)
  have hatt : empiricalAccuracy C.toMultiset Φ =
      sSup (empiricalAccuracy C.toMultiset '' Cls_all) :=
    le_antisymm (hΦ_le_uhc.trans huhc_le_all) hall_le_Φ
  have hlb : 1 - averageKernelSize C 1 ≤ sSup (empiricalAccuracy C.toMultiset '' Cls_uhc) := by
    have herr_ub : empiricalError C.toMultiset Φ 1 ≤ averageKernelSize C 1 :=
      hbounds.2.2.2.2.1.trans_le hbounds.2.2.1
    have hacc_lb : 1 - averageKernelSize C 1 ≤ empiricalAccuracy C.toMultiset Φ := by
      rw [empiricalAccuracy_eq_one_sub_empiricalError]; linarith
    exact hacc_lb.trans hΦ_le_uhc
  have hub : sSup (empiricalAccuracy C.toMultiset '' Cls_all) ≤
      1 - (1 / 2 : ℝ) * averageKernelSize C 1 := by
    rw [← hatt]
    exact classification_accuracy_upper_bound C hN hΦ_all
  exact ⟨hlb, heq_sup, hub, hΦ_uhc_prop.1,
    fun x ↦ ⟨optimalUHCRegressor_nonempty C hN 1 x, optimalUHCRegressor_finite C hN 1 x⟩, hatt⟩

/-- Probability-simplex classification accuracy upper bound: on `\Delta^{C-1}`
(`SimplexTarget C_cls`) equipped with half the `\ell_1` metric, every predictor
`\phi : M₂ \to Set (SimplexTarget C_cls)` with nonempty values satisfies the deterministic accuracy
upper bound `1 - \frac{1}{2} \mathrm{Kersize}(\mathcal{D}_{M'}, 1)_K`. -/
theorem simplex_accuracy_upper_bound {X : Type*} {C_cls : ℕ}
    {M₁ : Set (SimplexTarget C_cls)} {M₂ : Set X} {K : ℕ} [NeZero K]
    (C : ConstructedDataset M₁ M₂ K) (hN : ∀ k, 1 ≤ C.cardFeasible k)
    {φ : M₂ → Set (SimplexTarget C_cls)} (hne : ∀ x, (φ x).Nonempty) :
    empiricalAccuracy C.toMultiset φ ≤ 1 - (1 / 2 : ℝ) * averageKernelSize C 1 := by
  have hφ : φ ∈ nonemptyBoundedClass M₂ (SimplexTarget C_cls) :=
    mem_nonemptyBoundedClass_iff.mpr fun x ↦
      ⟨hne x, isCompact_univ.isBounded.subset (Set.subset_univ (φ x))⟩
  have hlb := half_averageKernelSize_le_empiricalError C hN le_rfl hφ
  rw [empiricalAccuracy_eq_one_sub_empiricalError]
  linarith

/-! ### Concrete non-vacuity witness -/

/-- Explicit two-anchor noisy regression dataset on `X = ℝ`, `Y = ℝ` with separated anchors `0`
and `2`, ambiguous feasible targets `{0, 2}` at anchor `0`, and singleton target `{1}` at anchor
`2`. -/
def witnessDataset : ConstructedDataset (Set.univ : Set ℝ) (Set.univ : Set ℝ) 2 where
  anchor k := if k = 0 then ⟨0, trivial⟩ else ⟨2, trivial⟩
  cardFeasible k := if k = 0 then 2 else 1
  target k n :=
    if k = 0 then (if n.val = 0 then ⟨0, trivial⟩ else ⟨2, trivial⟩) else ⟨1, trivial⟩

/-- Joint non-vacuity verification: `witnessDataset` simultaneously satisfies all hypotheses of
the deterministic accuracy bounds theorem at `p = 2` with strictly positive average kernel size,
establishing non-trivial positive lower and upper bounds on empirical regression error. -/
theorem witnessDataset_bounds_nonvacuous :
    (∀ k : Fin 2, 1 ≤ witnessDataset.cardFeasible k) ∧
      (∀ k k' : Fin 2, k ≠ k' → 0 < dist (witnessDataset.anchor k) (witnessDataset.anchor k')) ∧
      0 < averageKernelSize witnessDataset 2 ∧
      (1 / 2 : ℝ) * averageKernelSize witnessDataset 2 ≤
        sInf ((empiricalError witnessDataset.toMultiset · 2) ''
          uhcCompactClass (Set.univ : Set ℝ) ℝ) ∧
      sInf ((empiricalError witnessDataset.toMultiset · 2) ''
          uhcCompactClass (Set.univ : Set ℝ) ℝ) ≤
        averageKernelSize witnessDataset 2 := by
  have hN : ∀ k : Fin 2, 1 ≤ witnessDataset.cardFeasible k := by
    intro k; fin_cases k <;> simp [witnessDataset]
  have hsep : ∀ k k' : Fin 2, k ≠ k' →
      0 < dist (witnessDataset.anchor k) (witnessDataset.anchor k') := by
    intro k k' hne
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hne
    · simp [witnessDataset, Subtype.dist_eq]
    · simp [witnessDataset, Subtype.dist_eq]
    · exact absurd rfl hne
  have hamb : ∃ (k : Fin 2) (n n' : Fin (witnessDataset.cardFeasible k)),
      witnessDataset.target k n ≠ witnessDataset.target k n' := by
    have h0 : 0 < witnessDataset.cardFeasible 0 := by simp [witnessDataset]
    have h1 : 1 < witnessDataset.cardFeasible 0 := by simp [witnessDataset]
    refine ⟨0, ⟨0, h0⟩, ⟨1, h1⟩, fun h ↦ ?_⟩
    have hv := congrArg Subtype.val h
    simp [witnessDataset] at hv
  have hp : (1 : ℝ) ≤ 2 := by norm_num
  have hpos := averageKernelSize_pos_of_ambiguous witnessDataset hN hp hamb
  have hb := deterministic_accuracy_bounds witnessDataset hN hp hsep
  exact ⟨hN, hsep, hpos, hb.1, hb.2.1.trans_le hb.2.2.1⟩

end Papers.arxiv_2610_22564
