module

/- Source paper attribution (adapted work):
Title: Graph Laplacian for image deblurring
Authors: Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
Source: arXiv:2102.10327 (v1), https://arxiv.org/abs/2102.10327
Copyright: Copyright (c) 2021 Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2102_10327.ADMMSubproblems

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# KKT / Lagrange Multiplier Duality for the Constrained $\ell^2$-$\ell^1$ Deblurring Model

Existence of Karush-Kuhn-Tucker (KKT) / Lagrange multipliers $(\boldsymbol{\lambda}_1^*,
\boldsymbol{\lambda}_2^*, \boldsymbol{\lambda}_3^*)$ at any global minimizer $\mathbf{x}^*$ of the
nonnegatively constrained $\ell^2$-$\ell^1$ variational image deblurring model (``)
from Section 3 (``) of Bianchi, Buccini, Donatelli, and Randazzo, *Graph
Laplacian for image deblurring* (`arXiv:2102.10327v1`).

All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_10327.exists_deblurKKT_multipliers_of_isDeblurModelMin`:
  Every global minimizer `xStar` of `deblurModelObj A bDelta L μ` over `nonnegCone N` (`0 ≤ μ`)
  admits KKT multipliers `(lam1Star, lam2Star, lam3Star)` satisfying dual feasibility, stationarity,
  `ℓ¹`-subgradient complementarity, and nonnegative-orthant complementarity.
- `Papers.arxiv_2102_10327.exists_nontrivial_deblurKKT_witness`:
  Non-degenerate `2 × 2` witness instantiating `exists_deblurKKT_multipliers_of_isDeblurModelMin`
  with the two-vertex graph Laplacian, an active box constraint, and nonzero data.
-/

public section

namespace Papers.arxiv_2102_10327

open scoped BigOperators Matrix InnerProductSpace Pointwise

private lemma isClosed_add_of_isCompact_of_isClosed {E : Type*} [MetricSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] {K Q : Set E} (hK : IsCompact K) (hQ : IsClosed Q) :
    IsClosed (K + Q) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hz
  have hex : ∀ n, ∃ a ∈ K, ∃ b ∈ Q, a + b = u n := fun n ↦ Set.mem_add.mp (hu n)
  choose a haK b hbQ hab using hex
  obtain ⟨a₀, ha₀K, φ, hφ, haφ⟩ := hK.isSeqCompact haK
  have hbφ : Filter.Tendsto (b ∘ φ) Filter.atTop (nhds (z - a₀)) := by
    have hsub : b ∘ φ = fun n ↦ u (φ n) - a (φ n) := by
      ext n
      simp only [Function.comp_apply, ← hab (φ n), add_sub_cancel_left]
    rw [hsub]
    exact (hz.comp hφ.tendsto_atTop).sub haφ
  have hb₀Q : z - a₀ ∈ Q := hQ.isSeqClosed (fun n ↦ hbQ (φ n)) hbφ
  refine ⟨a₀, ha₀K, z - a₀, hb₀Q, ?_⟩
  abel

private lemma continuous_mulVec_real {P Q : ℕ} (B : Matrix (Fin P) (Fin Q) ℝ) :
    Continuous (fun x : Fin Q → ℝ ↦ B *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma dotProduct_mulVec_transpose {P Q : ℕ} (B : Matrix (Fin P) (Fin Q) ℝ)
    (v : Fin Q → ℝ) (q : Fin P → ℝ) :
    dotProduct v (Bᵀ *ᵥ q) = dotProduct q (B *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma isCompact_and_convex_l1Subgrad {N : ℕ} (z : Fin N → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    let Cz : Set (Fin N → ℝ) := {q | ∀ i, |q i| ≤ μ ∧ q i * z i = μ * |z i|}
    IsCompact Cz ∧ Convex ℝ Cz ∧ Cz.Nonempty := by
  intro Cz
  let f : Fin N → Set ℝ := fun i ↦
    if 0 < z i then {μ} else if z i < 0 then {-μ} else Set.Icc (-μ) μ
  have hCz_eq : Cz = Set.pi Set.univ f := by
    ext q
    simp only [Cz, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, f]
    refine forall_congr' fun i ↦ ?_
    split_ifs with hpos hneg
    · simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hmul⟩
        rw [abs_of_pos hpos] at hmul
        exact mul_right_cancel₀ (ne_of_gt hpos) hmul
      · intro hq
        rw [hq]
        exact ⟨by rw [abs_of_nonneg hμ], by rw [abs_of_pos hpos]⟩
    · simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hmul⟩
        rw [abs_of_neg hneg] at hmul
        have hmul' : q i * z i = (-μ) * z i := by linarith
        exact mul_right_cancel₀ (ne_of_lt hneg) hmul'
      · intro hq
        rw [hq]
        exact ⟨by rw [abs_neg, abs_of_nonneg hμ], by rw [abs_of_neg hneg]; ring⟩
    · have hz0 : z i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      simp only [hz0, mul_zero, abs_zero, and_true, abs_le, Set.mem_Icc]
  have hcomp : IsCompact Cz := by
    rw [hCz_eq]
    refine isCompact_univ_pi fun i ↦ ?_
    dsimp only [f]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact isCompact_Icc
  have hconv : Convex ℝ Cz := by
    rw [hCz_eq]
    refine convex_pi fun i _ ↦ ?_
    dsimp only [f]
    split_ifs
    · exact convex_singleton μ
    · exact convex_singleton (-μ)
    · exact convex_Icc (-μ) μ
  have hne : Cz.Nonempty := by
    refine ⟨fun i ↦ if 0 < z i then μ else if z i < 0 then -μ else 0, fun i ↦ ?_⟩
    dsimp only
    split_ifs with hpos hneg
    · exact ⟨by rw [abs_of_nonneg hμ], by rw [abs_of_pos hpos]⟩
    · exact ⟨by rw [abs_neg, abs_of_nonneg hμ], by rw [abs_of_neg hneg]; ring⟩
    · have hz0 : z i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      simp [hz0, hμ]
  exact ⟨hcomp, hconv, hne⟩

private lemma isClosed_and_convex_compCone {N : ℕ} (x : Fin N → ℝ) :
    let Kw : Set (Fin N → ℝ) := {s | ∀ i, 0 ≤ s i ∧ s i * x i = 0}
    IsClosed Kw ∧ Convex ℝ Kw ∧ (0 : Fin N → ℝ) ∈ Kw ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s ∈ Kw, t • s ∈ Kw) := by
  intro Kw
  have hclosed : IsClosed Kw := by
    have heq : Kw = ⋂ i : Fin N, ({s : Fin N → ℝ | 0 ≤ s i} ∩ {s : Fin N → ℝ | s i * x i = 0}) := by
      ext s
      simp [Kw]
    rw [heq]
    refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq ((continuous_apply i).mul continuous_const) continuous_const
  have hconv : Convex ℝ Kw := by
    intro s₁ hs₁ s₂ hs₂ a b ha hb _ i
    refine ⟨add_nonneg (mul_nonneg ha (hs₁ i).1) (mul_nonneg hb (hs₂ i).1), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (a * s₁ i + b * s₂ i) * x i
        = a * (s₁ i * x i) + b * (s₂ i * x i) := by ring
      _ = 0 := by rw [(hs₁ i).2, (hs₂ i).2]; ring
  have hzero : (0 : Fin N → ℝ) ∈ Kw := fun _ ↦ ⟨le_rfl, zero_mul _⟩
  have hcone : ∀ t : ℝ, 0 ≤ t → ∀ s ∈ Kw, t • s ∈ Kw := by
    intro t ht s hs i
    refine ⟨mul_nonneg ht (hs i).1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, (hs i).2, mul_zero]
  exact ⟨hclosed, hconv, hzero, hcone⟩

private lemma deblurModelObj_quad_expansion {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (x v : Fin N → ℝ) (ε : ℝ) :
    (1 / 2 : ℝ) * euclidNormSq (A *ᵥ (x + ε • v) - bDelta) -
      (1 / 2 : ℝ) * euclidNormSq (A *ᵥ x - bDelta) =
    ε * dotProduct (Aᵀ *ᵥ (A *ᵥ x - bDelta)) v +
      (ε ^ 2 / 2) * euclidNormSq (A *ᵥ v) := by
  have hlin : A *ᵥ (x + ε • v) - bDelta = (A *ᵥ x - bDelta) + ε • (A *ᵥ v) := by
    ext j
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin, euclidNormSq_apply, euclidNormSq_apply, euclidNormSq_apply]
  have hdot : dotProduct (Aᵀ *ᵥ (A *ᵥ x - bDelta)) v = dotProduct (A *ᵥ x - bDelta) (A *ᵥ v) := by
    rw [dotProduct_comm, dotProduct_mulVec_transpose]
  rw [hdot, dotProduct]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Existence of KKT / Lagrangian multipliers `(λ₁*, λ₂*, λ₃*)` at any global minimizer `xStar`
of the constrained `ℓ²-ℓ¹` deblurring model (``) for `0 ≤ μ`. -/
theorem exists_deblurKKT_multipliers_of_isDeblurModelMin {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) {xStar : Fin N → ℝ} (hmin : IsDeblurModelMin A bDelta L μ xStar) :
    ∃ lam1Star lam2Star lam3Star : Fin N → ℝ,
      lam1Star + Lᵀ *ᵥ lam2Star = 0 ∧
      Aᵀ *ᵥ (A *ᵥ xStar - bDelta) + lam1Star + lam3Star = 0 ∧
      (∀ i : Fin N, |lam2Star i| ≤ μ ∧ lam2Star i * (L *ᵥ xStar) i = -(μ * |(L *ᵥ xStar) i|)) ∧
      (∀ i : Fin N, lam3Star i ≤ 0 ∧ lam3Star i * xStar i = 0) := by
  let g0 : Fin N → ℝ := Aᵀ *ᵥ (A *ᵥ xStar - bDelta)
  let Cz : Set (Fin N → ℝ) := {q | ∀ i, |q i| ≤ μ ∧ q i * (L *ᵥ xStar) i = μ * |(L *ᵥ xStar) i|}
  let Kw : Set (Fin N → ℝ) := {s | ∀ i, 0 ≤ s i ∧ s i * xStar i = 0}
  obtain ⟨hCz_comp, hCz_conv, hCz_ne⟩ := isCompact_and_convex_l1Subgrad (L *ᵥ xStar) hμ
  obtain ⟨hKw_closed, hKw_conv, hKw_zero, hKw_cone⟩ := isClosed_and_convex_compCone xStar
  let toE : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm
  let K₁ : Set (EuclideanSpace ℝ (Fin N)) := (fun q ↦ toE (Lᵀ *ᵥ q)) '' Cz
  let K₂ : Set (EuclideanSpace ℝ (Fin N)) := (fun s ↦ toE (-s)) '' Kw
  let S : Set (EuclideanSpace ℝ (Fin N)) := K₁ + K₂
  have hK₁_comp : IsCompact K₁ :=
    hCz_comp.image (toE.continuous.comp (continuous_mulVec_real Lᵀ))
  have hK₁_conv : Convex ℝ K₁ := by
    let T₁ : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
      { toFun := fun q ↦ toE (Lᵀ *ᵥ q)
        map_add' := fun x y ↦ by rw [Matrix.mulVec_add, map_add]
        map_smul' := fun c x ↦ by rw [Matrix.mulVec_smul, map_smul]; rfl }
    exact hCz_conv.linear_image T₁
  have hK₂_closed : IsClosed K₂ := by
    let eNeg : (Fin N → ℝ) ≃ₜ EuclideanSpace ℝ (Fin N) :=
      (Homeomorph.neg (Fin N → ℝ)).trans toE.toHomeomorph
    have hK₂_eq : K₂ = eNeg '' Kw := by
      ext y; simp [K₂, eNeg]
    rw [hK₂_eq]
    exact eNeg.isClosed_image.mpr hKw_closed
  have hK₂_conv : Convex ℝ K₂ := by
    let T₂ : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
      { toFun := fun s ↦ toE (-s)
        map_add' := fun x y ↦ by rw [neg_add, map_add]
        map_smul' := fun c x ↦ by rw [← smul_neg, map_smul]; rfl }
    exact hKw_conv.linear_image T₂
  have hS_closed : IsClosed S := isClosed_add_of_isCompact_of_isClosed hK₁_comp hK₂_closed
  have hS_conv : Convex ℝ S := hK₁_conv.add hK₂_conv
  have hmem : toE (-g0) ∈ S := by
    by_contra hnotmem
    obtain ⟨φ, u, hφ_lt, hu_lt⟩ := geometric_hahn_banach_point_closed hS_conv hS_closed hnotmem
    let w : EuclideanSpace ℝ (Fin N) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm φ
    let v : Fin N → ℝ := fun i ↦ -(WithLp.ofLp w i)
    have hφ_eq : ∀ z : Fin N → ℝ, φ (toE z) = -dotProduct v z := by
      intro z
      have h1 : φ (toE z) = ⟪w, toE z⟫_ℝ := by
        have htw : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))) w = φ :=
          LinearIsometryEquiv.apply_symm_apply _ φ
        rw [← htw, InnerProductSpace.toDual_apply_apply]
      rw [h1, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct, v, neg_mul, Finset.sum_neg_distrib,
        neg_neg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htoe : (toE z).ofLp i = z i := rfl
      rw [htoe, mul_comm]
    have hneg_g0 : dotProduct v g0 < u := by
      have := hφ_lt
      rw [hφ_eq (-g0), dotProduct_neg, neg_neg] at this
      exact this
    have hsep : ∀ q ∈ Cz, ∀ s ∈ Kw, u < -dotProduct v (Lᵀ *ᵥ q) + dotProduct v s := by
      intro q hq s hs
      have hmemS : toE (Lᵀ *ᵥ q) + toE (-s) ∈ S :=
        Set.add_mem_add ⟨q, hq, rfl⟩ ⟨s, hs, rfl⟩
      have hlt := hu_lt _ hmemS
      rw [← map_add, hφ_eq] at hlt
      have hdot : -dotProduct v (Lᵀ *ᵥ q + -s) = -dotProduct v (Lᵀ *ᵥ q) + dotProduct v s := by
        rw [dotProduct_add, dotProduct_neg]
        ring
      linarith
    have hv_cone : ∀ s ∈ Kw, 0 ≤ dotProduct v s := by
      intro s hs
      by_contra hneg
      push Not at hneg
      obtain ⟨q₀, hq₀⟩ := hCz_ne
      have hden_pos : 0 < -dotProduct v s := neg_pos.mpr hneg
      let t : ℝ := (|u| + |dotProduct v (Lᵀ *ᵥ q₀)| + 1) / (-dotProduct v s)
      have ht_pos : 0 < t := div_pos (by positivity) hden_pos
      have hts : t • s ∈ Kw := hKw_cone t (le_of_lt ht_pos) s hs
      have hlt := hsep q₀ hq₀ (t • s) hts
      rw [dotProduct_smul, smul_eq_mul] at hlt
      have hprod : t * dotProduct v s = -(|u| + |dotProduct v (Lᵀ *ᵥ q₀)| + 1) := by
        dsimp only [t]
        have hne : -dotProduct v s ≠ 0 := hden_pos.ne'
        rw [div_eq_mul_inv, mul_assoc, ← neg_inv, neg_mul, inv_mul_cancel₀ (neg_ne_zero.mp hne),
          mul_neg_one]
      have habs1 : -dotProduct v (Lᵀ *ᵥ q₀) ≤ |dotProduct v (Lᵀ *ᵥ q₀)| := neg_le_abs _
      have habs2 : -|u| ≤ u := neg_abs_le _
      linarith
    have hv_nonneg : ∀ i : Fin N, xStar i = 0 → 0 ≤ v i := by
      intro i hxi
      let ei : Fin N → ℝ := Pi.single i (1 : ℝ)
      have hei : ei ∈ Kw := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [ei, hxi]
        · simp [ei, Pi.single_eq_of_ne hj]
      have h0 := hv_cone ei hei
      simpa [ei, dotProduct_single] using h0
    let q : Fin N → ℝ := fun i ↦
      if 0 < (L *ᵥ xStar) i then μ
      else if (L *ᵥ xStar) i < 0 then -μ
      else if 0 ≤ (L *ᵥ v) i then μ
      else -μ
    have hq_mem : q ∈ Cz := by
      intro i
      dsimp only [q]
      split_ifs with hpos hneg hlv
      · exact ⟨by rw [abs_of_nonneg hμ], by rw [abs_of_pos hpos]⟩
      · exact ⟨by rw [abs_neg, abs_of_nonneg hμ], by rw [abs_of_neg hneg]; ring⟩
      · have hz0 : (L *ᵥ xStar) i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        exact ⟨by rw [abs_of_nonneg hμ], by simp [hz0]⟩
      · have hz0 : (L *ᵥ xStar) i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        exact ⟨by rw [abs_neg, abs_of_nonneg hμ], by simp [hz0]⟩
    have hdir_lt : dotProduct g0 v + dotProduct q (L *ᵥ v) < 0 := by
      have hlt := hsep q hq_mem 0 hKw_zero
      rw [dotProduct_zero, add_zero, dotProduct_mulVec_transpose] at hlt
      rw [dotProduct_comm] at hneg_g0
      linarith
    let δ : ℝ := -(dotProduct g0 v + dotProduct q (L *ᵥ v))
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    let f₁ : Fin N → ℝ := fun j ↦ if 0 < xStar j then (|v j| + 1) / xStar j else 0
    let f₂ : Fin N → ℝ := fun j ↦
      if (L *ᵥ xStar) j ≠ 0 then (|(L *ᵥ v) j| + 1) / |(L *ᵥ xStar) j| else 0
    let M₁ : ℝ := ∑ j : Fin N, f₁ j
    let M₂ : ℝ := ∑ j : Fin N, f₂ j
    let M₃ : ℝ := euclidNormSq (A *ᵥ v) / δ
    have hf₁_nonneg : ∀ j : Fin N, 0 ≤ f₁ j := fun j ↦ by
      dsimp only [f₁]
      split_ifs with hpos
      · positivity
      · exact le_rfl
    have hf₂_nonneg : ∀ j : Fin N, 0 ≤ f₂ j := fun j ↦ by
      dsimp only [f₂]
      split_ifs with hne
      · have : 0 < |(L *ᵥ xStar) j| := abs_pos.mpr hne
        positivity
      · exact le_rfl
    have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun j _ ↦ hf₁_nonneg j
    have hM₂ : 0 ≤ M₂ := Finset.sum_nonneg fun j _ ↦ hf₂_nonneg j
    have hM₃ : 0 ≤ M₃ := div_nonneg (euclidNormSq_nonneg _) (le_of_lt hδ_pos)
    let B : ℝ := M₁ + M₂ + M₃ + 1
    have hB_pos : 0 < B := by dsimp only [B]; linarith
    let ε : ℝ := 1 / (2 * B)
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hx_feas : xStar + ε • v ∈ nonnegCone N := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le (hmin.1 i) with hpos | hzero
      · have hle : (|v i| + 1) / xStar i ≤ M₁ := by
          have hterm := Finset.single_le_sum (f := f₁)
            (fun j _ ↦ hf₁_nonneg j) (Finset.mem_univ i)
          simpa [f₁, hpos] using hterm
        have hltB : (|v i| + 1) / xStar i < 2 * B := by dsimp only [B]; linarith
        have hmul : |v i| + 1 < 2 * B * xStar i := (div_lt_iff₀ hpos).mp hltB
        have hev : ε * |v i| < xStar i := by
          dsimp only [ε]
          rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * B)]
          linarith
        have hvabs : -|v i| ≤ v i := neg_abs_le _
        nlinarith
      · have hv0 : 0 ≤ v i := hv_nonneg i hzero.symm
        rw [← hzero]
        positivity
    have hl1_eq : μ * l1NormVec (L *ᵥ (xStar + ε • v)) - μ * l1NormVec (L *ᵥ xStar) =
        ε * dotProduct q (L *ᵥ v) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, l1NormVec_apply, l1NormVec_apply, dotProduct,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hbound_nz : (L *ᵥ xStar) i ≠ 0 → ε * |(L *ᵥ v) i| < |(L *ᵥ xStar) i| := by
        intro hne
        have habs_pos : 0 < |(L *ᵥ xStar) i| := abs_pos.mpr hne
        have hle : (|(L *ᵥ v) i| + 1) / |(L *ᵥ xStar) i| ≤ M₂ := by
          have hterm := Finset.single_le_sum (f := f₂)
            (fun j _ ↦ hf₂_nonneg j) (Finset.mem_univ i)
          have hfi : f₂ i = (|(L *ᵥ v) i| + 1) / |(L *ᵥ xStar) i| :=
            ite_eq_left_iff.mpr fun h ↦ absurd hne h
          exact hfi ▸ hterm
        have hltB : (|(L *ᵥ v) i| + 1) / |(L *ᵥ xStar) i| < 2 * B := by dsimp only [B]; linarith
        have hmul : |(L *ᵥ v) i| + 1 < 2 * B * |(L *ᵥ xStar) i| :=
          (div_lt_iff₀ habs_pos).mp hltB
        dsimp only [ε]
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * B)]
        linarith
      dsimp only [q]
      split_ifs with hpos hneg hlv
      · have hbd := hbound_nz (ne_of_gt hpos)
        rw [abs_of_pos hpos] at hbd
        have hsum_pos : 0 < (L *ᵥ xStar) i + ε * (L *ᵥ v) i := by
          have := neg_abs_le ((L *ᵥ v) i)
          nlinarith
        rw [abs_of_pos hsum_pos, abs_of_pos hpos]
        ring
      · have hbd := hbound_nz (ne_of_lt hneg)
        rw [abs_of_neg hneg] at hbd
        have hsum_neg : (L *ᵥ xStar) i + ε * (L *ᵥ v) i < 0 := by
          have := le_abs_self ((L *ᵥ v) i)
          nlinarith
        rw [abs_of_neg hsum_neg, abs_of_neg hneg]
        ring
      · have hz0 : (L *ᵥ xStar) i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        rw [hz0, zero_add, abs_zero, abs_mul, abs_of_pos hε_pos, abs_of_nonneg hlv]
        ring
      · have hz0 : (L *ᵥ xStar) i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        have hlv_neg : (L *ᵥ v) i < 0 := not_le.mp hlv
        rw [hz0, zero_add, abs_zero, abs_mul, abs_of_pos hε_pos, abs_of_neg hlv_neg]
        ring
    have hdiff : deblurModelObj A bDelta L μ (xStar + ε • v) -
        deblurModelObj A bDelta L μ xStar =
        ε * (-δ + (ε / 2) * euclidNormSq (A *ᵥ v)) := by
      have hquad := deblurModelObj_quad_expansion A bDelta xStar v ε
      simp only [deblurModelObj_def]
      have hδ_eq : dotProduct g0 v + dotProduct q (L *ᵥ v) = -δ := by dsimp only [δ]; ring
      calc ((1 / 2 : ℝ) * euclidNormSq (A *ᵥ (xStar + ε • v) - bDelta) +
              μ * l1NormVec (L *ᵥ (xStar + ε • v))) -
            ((1 / 2 : ℝ) * euclidNormSq (A *ᵥ xStar - bDelta) +
              μ * l1NormVec (L *ᵥ xStar))
          = ((1 / 2 : ℝ) * euclidNormSq (A *ᵥ (xStar + ε • v) - bDelta) -
              (1 / 2 : ℝ) * euclidNormSq (A *ᵥ xStar - bDelta)) +
            (μ * l1NormVec (L *ᵥ (xStar + ε • v)) - μ * l1NormVec (L *ᵥ xStar)) := by ring
        _ = (ε * dotProduct g0 v + (ε ^ 2 / 2) * euclidNormSq (A *ᵥ v)) +
              ε * dotProduct q (L *ᵥ v) := by rw [hquad, hl1_eq]
        _ = ε * (dotProduct g0 v + dotProduct q (L *ᵥ v)) +
              (ε ^ 2 / 2) * euclidNormSq (A *ᵥ v) := by ring
        _ = ε * (-δ + (ε / 2) * euclidNormSq (A *ᵥ v)) := by rw [hδ_eq]; ring
    have hquad_small : (ε / 2) * euclidNormSq (A *ᵥ v) < δ := by
      have hltB : euclidNormSq (A *ᵥ v) / δ < B := by dsimp only [B, M₃]; linarith
      have hmul : euclidNormSq (A *ᵥ v) < B * δ := (div_lt_iff₀ hδ_pos).mp hltB
      have h1 : (ε / 2) * euclidNormSq (A *ᵥ v) = euclidNormSq (A *ᵥ v) / (4 * B) := by
        dsimp only [ε]; ring
      rw [h1, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * B)]
      nlinarith
    have hstrict : deblurModelObj A bDelta L μ (xStar + ε • v) <
        deblurModelObj A bDelta L μ xStar := by
      have hneg : ε * (-δ + (ε / 2) * euclidNormSq (A *ᵥ v)) < 0 :=
        mul_neg_of_pos_of_neg hε_pos (by linarith)
      linarith
    have hle := hmin.2 (xStar + ε • v) hx_feas
    linarith
  obtain ⟨y₁, ⟨q, hq, rfl⟩, y₂, ⟨s, hs, rfl⟩, hy⟩ := Set.mem_add.mp hmem
  have hsum : Lᵀ *ᵥ q + -s = -g0 := by
    apply toE.injective
    rw [map_add]
    exact hy
  refine ⟨Lᵀ *ᵥ q, -q, -s, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_neg, add_neg_cancel]
  · ext i
    have hi := congr_fun hsum i
    change (Lᵀ *ᵥ q) i + -s i = -g0 i at hi
    change g0 i + (Lᵀ *ᵥ q) i + -s i = 0
    linarith
  · intro i
    obtain ⟨habs, hmul⟩ := hq i
    refine ⟨by simpa using habs, ?_⟩
    simp only [Pi.neg_apply, neg_mul, hmul]
  · intro i
    obtain ⟨hnonneg, hmul⟩ := hs i
    refine ⟨by simp [hnonneg], ?_⟩
    simp only [Pi.neg_apply, neg_mul, hmul, neg_zero]

/-- Non-degenerate `2 × 2` witness instantiating
`exists_deblurKKT_multipliers_of_isDeblurModelMin` with the two-vertex graph Laplacian,
nonzero data, and an active nonnegative-orthant boundary coordinate. -/
theorem exists_nontrivial_deblurKKT_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (bDelta : Fin 2 → ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ)
      (μ : ℝ) (xStar lam1Star lam2Star lam3Star : Fin 2 → ℝ),
      A ≠ 0 ∧ L ≠ 0 ∧ bDelta ≠ 0 ∧ 0 < μ ∧ xStar ≠ 0 ∧
      IsDeblurModelMin A bDelta L μ xStar ∧
      lam1Star + Lᵀ *ᵥ lam2Star = 0 ∧
      Aᵀ *ᵥ (A *ᵥ xStar - bDelta) + lam1Star + lam3Star = 0 ∧
      (∀ i : Fin 2, |lam2Star i| ≤ μ ∧ lam2Star i * (L *ᵥ xStar) i = -(μ * |(L *ᵥ xStar) i|)) ∧
      (∀ i : Fin 2, lam3Star i ≤ 0 ∧ lam3Star i * xStar i = 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  let bDelta : Fin 2 → ℝ := ![5, -2]
  let xStar : Fin 2 → ℝ := ![3, 0]
  have hmin : IsDeblurModelMin A bDelta L 1 xStar := by
    refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
    · fin_cases i <;> simp [xStar]
    · have hx0 : 0 ≤ x 0 := hx 0
      have hx1 : 0 ≤ x 1 := hx 1
      have hdiff_abs : x 0 - x 1 ≤ |x 0 - x 1| := le_abs_self _
      have hdiff_abs' : x 1 - x 0 ≤ |x 1 - x 0| := le_abs_self _
      simp only [deblurModelObj_def, euclidNormSq_apply, l1NormVec_apply, Fin.sum_univ_two,
        Matrix.mulVec,
        dotProduct, A, L, bDelta, xStar, Matrix.one_apply, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply]
      norm_num
      have hsub1 : x 0 + -x 1 = x 0 - x 1 := by ring
      have hsub2 : -x 0 + x 1 = x 1 - x 0 := by ring
      rw [hsub1, hsub2]
      have hsq : 0 ≤ (x 0 - 3) ^ 2 + (x 1) ^ 2 := by positivity
      calc (10 : ℝ)
          ≤ 10 + (1 / 2 : ℝ) * ((x 0 - 3) ^ 2 + (x 1) ^ 2) := by linarith
        _ = (1 / 2 : ℝ) * ((x 0 - 5) ^ 2 + (x 1 + 2) ^ 2) + ((x 0 - x 1) + (x 0 - x 1)) := by
            ring
        _ ≤ (1 / 2 : ℝ) * ((x 0 - 5) ^ 2 + (x 1 + 2) ^ 2) + (|x 0 - x 1| + |x 1 - x 0|) := by
            linarith [neg_le_abs (x 1 - x 0)]
  obtain ⟨lam1Star, lam2Star, lam3Star, h1, h2, h3, h4⟩ :=
    exists_deblurKKT_multipliers_of_isDeblurModelMin A bDelta L (by norm_num : (0 : ℝ) ≤ 1) hmin
  refine ⟨A, bDelta, L, 1, xStar, lam1Star, lam2Star, lam3Star, ?_, ?_, ?_, by norm_num, ?_,
    hmin, h1, h2, h3, h4⟩
  · intro hA
    have := congr_fun (congr_fun hA 0) 0
    simp [A] at this
  · intro hL
    have := congr_fun (congr_fun hL 0) 0
    simp [L] at this
  · intro hb
    have := congr_fun hb 0
    norm_num [bDelta] at this
  · intro hx
    have := congr_fun hx 0
    norm_num [xStar] at this

end Papers.arxiv_2102_10327
