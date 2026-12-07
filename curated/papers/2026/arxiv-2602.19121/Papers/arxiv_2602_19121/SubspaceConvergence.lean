module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Függer, Thomas Nowak, "Asymptotic
   Subspace Consensus in Dynamic Networks", arXiv:2602.19121, https://arxiv.org/abs/2602.19121.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19121.Impossibility
public import Papers.arxiv_2602_19121.RootedToBroadcastable

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence to Lower-Dimensional Subspace and Complete Characterization

Formalization of Section 5.3 (`lem:xi_xip`, `lem:differences`, `def:thickness`,
`lem:accumulation_point`, `lem:continuity`, `lem:Delta-contraction`, `thm:solving`, and the
Characterization Corollary, `main.tex:1103-1386`) of Függer and Nowak, "Asymptotic Subspace
Consensus in Dynamic Networks" (`arXiv:2602.19121`).

## Main definitions

* `Papers.arxiv_2602_19121.dirSpace`: the linear direction space
  `dir(X) = span {x - y | x, y ∈ X}` (`main.tex:1179`).
* `Papers.arxiv_2602_19121.orthoProjections`: the compact set `𝒫` of orthogonal projections
  in `ℝ^d` (`main.tex:1221`).
* `Papers.arxiv_2602_19121.broadcastProj`: the orthogonal projection `Π_t` onto
  `dir(X_{M(t)}(t))ᗮ` (`def:thickness`, `main.tex:1200-1204`).
* `Papers.arxiv_2602_19121.thickness`: the projected thickness
  `Δ_Π(X) = sup_{x, y ∈ X} ‖Π (x - y)‖` (`def:thickness`, `main.tex:1208-1211`).

## Main results

* `Papers.arxiv_2602_19121.val_succ_decomp`: Lemma (`lem:xi_xip`, `main.tex:1134-1175`).
* `Papers.arxiv_2602_19121.val_succ_sub_decomp`: Lemma (`lem:differences`,
  `main.tex:1186-1196`).
* `Papers.arxiv_2602_19121.broadcastProj_has_accumulation_point`: Lemma
  (`lem:accumulation_point`, `main.tex:1216-1228`).
* `Papers.arxiv_2602_19121.thickness_lipschitz`: Lemma (`lem:continuity`,
  `main.tex:1232-1246`).
* `Papers.arxiv_2602_19121.thickness_contraction`: Lemma (`lem:Delta-contraction`,
  `main.tex:1249-1368`).
* `Papers.arxiv_2602_19121.solves_subspace_consensus_of_broadcastable`: Theorem 13
  (`thm:solving`, `main.tex:1109-1112`).
* `Papers.arxiv_2602_19121.solvable_subspace_consensus_iff_rooted`,
  `Papers.arxiv_2602_19121.solves_subspace_consensus_alphaSafe_rooted`,
  `Papers.arxiv_2602_19121.solves_subspace_consensus_relayAlgorithm_rooted`, and
  `Papers.arxiv_2602_19121.solves_subspace_consensus_equalNeighbor_rooted`: Corollary 20
  (Characterization of Asymptotic Subspace Consensus, `main.tex:1382-1386`).
-/

namespace Papers.arxiv_2602_19121

public section

/-! ### Lemmas `lem:xi_xip` and `lem:differences` (`main.tex:1134-1196`) -/

/-- **Lemma (`lem:xi_xip`, `main.tex:1134-1175`)**:
At any round `t` where total averaging weight on `M` is at least `α > 0` for every process,
each next-round value `x_i(t + 1)` decomposes as `α • ξ + (1 - α) • ξ'` with `ξ ∈ P_M(t)` and
`ξ' ∈ P(t)`. -/
theorem val_succ_decomp {n d : ℕ} (E : AveragingExec n d) (t : ℕ) (M : Finset (Fin n))
    {α : ℝ} (hα : 0 < α) (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j) (i : Fin n) :
    ∃ ξ ∈ E.subsetPoly M t, ∃ ξ' ∈ E.poly t,
      E.val (t + 1) i = α • ξ + (1 - α) • ξ' := by
  classical
  let wM : ℝ := ∑ j ∈ M, E.weight t i j
  have hwM_ge : α ≤ wM := hMwt i
  have hwM_pos : 0 < wM := lt_of_lt_of_le hα hwM_ge
  have hwM_le_one : wM ≤ 1 := by
    calc
      wM ≤ ∑ j : Fin n, E.weight t i j :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ E.weight_nonneg t i j
      _ = 1 := E.weight_sum_one t i
  let ξ : Vec d := wM⁻¹ • ∑ j ∈ M, E.weight t i j • E.val t j
  have hξ_mem : ξ ∈ E.subsetPoly M t := by
    have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (s := E.subsetValSet M t) M
      (w := E.weight t i) (z := E.val t)
      (fun j _ ↦ E.weight_nonneg t i j) hwM_pos (fun j hj ↦ ⟨j, hj, rfl⟩)
    rw [AveragingExec.subsetPoly_eq_convexHull]
    simpa [Finset.centerMass, ξ, wM] using hcm
  have hξ_poly : ξ ∈ E.poly t := E.subsetPoly_subset_poly M t hξ_mem
  have hsum_split : (∑ j ∈ M, E.weight t i j) + (∑ j ∈ Mᶜ, E.weight t i j) = 1 := by
    rw [Finset.sum_add_sum_compl, E.weight_sum_one t i]
  have hval_split : E.val (t + 1) i =
      (∑ j ∈ M, E.weight t i j • E.val t j) + (∑ j ∈ Mᶜ, E.weight t i j • E.val t j) := by
    rw [AveragingExec.val_succ, Finset.sum_add_sum_compl]
  have hwM_mul_ξ : wM • ξ = ∑ j ∈ M, E.weight t i j • E.val t j := by
    simp only [ξ, smul_smul, mul_inv_cancel₀ hwM_pos.ne', one_smul]
  rcases eq_or_lt_of_le hwM_le_one with hwM_eq | hwM_lt
  · -- Case `wM = 1`: all weights outside `M` vanish, so `x_i(t + 1) = ξ`.
    have hcompl_zero : ∑ j ∈ Mᶜ, E.weight t i j = 0 := by linarith
    have hvec_zero : ∑ j ∈ Mᶜ, E.weight t i j • E.val t j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 : E.weight t i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ E.weight_nonneg t i u)).mp hcompl_zero j hj
      rw [hj0, zero_smul]
    refine ⟨ξ, hξ_mem, ξ, hξ_poly, ?_⟩
    rw [hval_split, hvec_zero, add_zero, ← hwM_mul_ξ, hwM_eq, one_smul, ← add_smul]
    norm_num
  · -- Case `wM < 1`: form `ξ_hat ∈ P(t)` from `Mᶜ` and combine with `ξ`.
    have h1wM_pos : 0 < 1 - wM := by linarith
    have h1α_pos : 0 < 1 - α := by linarith
    have hcompl_sum : ∑ j ∈ Mᶜ, E.weight t i j = 1 - wM := by linarith
    let ξhat : Vec d := (1 - wM)⁻¹ • ∑ j ∈ Mᶜ, E.weight t i j • E.val t j
    have hξhat_poly : ξhat ∈ E.poly t := by
      have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (s := E.valSet t) Mᶜ
        (w := E.weight t i) (z := E.val t)
        (fun j _ ↦ E.weight_nonneg t i j) (by rwa [hcompl_sum])
        (fun j _ ↦ E.val_mem_valSet t j)
      rw [AveragingExec.poly_eq_convexHull_valSet]
      simpa [Finset.centerMass, hcompl_sum, ξhat] using hcm
    have h1wM_mul : (1 - wM) • ξhat = ∑ j ∈ Mᶜ, E.weight t i j • E.val t j := by
      simp only [ξhat, smul_smul, mul_inv_cancel₀ h1wM_pos.ne', one_smul]
    let c₁ : ℝ := (wM - α) / (1 - α)
    let c₂ : ℝ := (1 - wM) / (1 - α)
    have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) h1α_pos.le
    have hc₂ : 0 ≤ c₂ := div_nonneg h1wM_pos.le h1α_pos.le
    have hc12 : c₁ + c₂ = 1 := by
      dsimp only [c₁, c₂]
      field_simp [h1α_pos.ne']
      ring
    let ξ' : Vec d := c₁ • ξ + c₂ • ξhat
    have hξ'_poly : ξ' ∈ E.poly t := (E.poly_convex t) hξ_poly hξhat_poly hc₁ hc₂ hc12
    refine ⟨ξ, hξ_mem, ξ', hξ'_poly, ?_⟩
    rw [hval_split, ← hwM_mul_ξ, ← h1wM_mul]
    simp only [ξ', smul_add, smul_smul]
    have hcoef1 : α + (1 - α) * c₁ = wM := by
      dsimp only [c₁]
      field_simp [h1α_pos.ne']
      ring
    have hcoef2 : (1 - α) * c₂ = 1 - wM := by
      dsimp only [c₂]
      field_simp [h1α_pos.ne']
    rw [← add_assoc, ← add_smul, hcoef1, hcoef2]

/-- Direction space `dir(X) = span {x - y | x, y ∈ X}` (`main.tex:1179`). -/
@[expose] noncomputable def dirSpace {d : ℕ} (X : Set (Vec d)) : Submodule ℝ (Vec d) :=
  Submodule.span ℝ {v : Vec d | ∃ x ∈ X, ∃ y ∈ X, v = x - y}

/-- Differences of points in `convexHull ℝ X` lie in `dirSpace X`. -/
theorem sub_mem_dirSpace_of_mem_convexHull {d : ℕ} {X : Set (Vec d)} (hX : X.Nonempty)
    {x y : Vec d} (hx : x ∈ convexHull ℝ X) (hy : y ∈ convexHull ℝ X) :
    x - y ∈ dirSpace X := by
  obtain ⟨x₀, hx₀⟩ := hX
  let A : AffineSubspace ℝ (Vec d) := AffineSubspace.mk' x₀ (dirSpace X)
  have hXsub : X ⊆ (A : Set (Vec d)) := by
    intro p hp
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    exact Submodule.subset_span ⟨p, hp, x₀, hx₀, rfl⟩
  have hconv_sub : convexHull ℝ X ⊆ (A : Set (Vec d)) :=
    convexHull_min hXsub A.convex
  have hvsub : x -ᵥ y ∈ A.direction :=
    AffineSubspace.vsub_mem_direction (hconv_sub hx) (hconv_sub hy)
  simpa [A, vsub_eq_sub] using hvsub

/-- Dimension bound `dim(dir(X_M(t))) ≤ |M| - 1` (`main.tex:1180`). -/
theorem finrank_dirSpace_subsetValSet_le {n d : ℕ} (E : AveragingExec n d)
    (M : Finset (Fin n)) (t : ℕ) :
    Module.finrank ℝ (dirSpace (E.subsetValSet M t)) ≤ M.card - 1 := by
  classical
  by_cases hM : M = ∅
  · subst hM
    have hbot : dirSpace (E.subsetValSet ∅ t) = ⊥ := by
      unfold dirSpace
      rw [Submodule.span_eq_bot]
      rintro v ⟨x, hx, _, _, _⟩
      simp [AveragingExec.subsetValSet_empty] at hx
    rw [hbot, finrank_bot]
    exact Nat.zero_le _
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hM
    let S : Finset (Vec d) := (M.erase p₀).image fun j ↦ E.val t j - E.val t p₀
    have hle : dirSpace (E.subsetValSet M t) ≤ Submodule.span ℝ (S : Set (Vec d)) := by
      unfold dirSpace
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      have hmem : ∀ j ∈ M, E.val t j - E.val t p₀ ∈ Submodule.span ℝ (S : Set (Vec d)) := by
        intro j hj
        by_cases hjp : j = p₀
        · subst hjp; simp
        · exact Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjp, hj⟩, rfl⟩))
      have heq : E.val t a - E.val t b = (E.val t a - E.val t p₀) - (E.val t b - E.val t p₀) := by
        abel
      rw [heq]
      exact Submodule.sub_mem _ (hmem a ha) (hmem b hb)
    calc
      Module.finrank ℝ (dirSpace (E.subsetValSet M t))
          ≤ Module.finrank ℝ (Submodule.span ℝ (S : Set (Vec d))) := Submodule.finrank_mono hle
      _ ≤ S.card :=
        (finrank_span_le_card (R := ℝ) (S : Set (Vec d))).trans_eq (by simp)
      _ ≤ (M.erase p₀).card := Finset.card_image_le
      _ = M.card - 1 := Finset.card_erase_of_mem hp₀

/-- **Lemma (`lem:differences`, `main.tex:1186-1196`)**:
For any `i, j ∈ [n]` and round `t` with minimum broadcasting weight `α > 0` on non-empty `M`,
`x_i(t + 1) - x_j(t + 1) = α • u_‖ + (1 - α) • (x - y)` for some `u_‖ ∈ dir(X_M(t))` and
`x, y ∈ P(t)`. -/
theorem val_succ_sub_decomp {n d : ℕ} (E : AveragingExec n d) (t : ℕ) (M : Finset (Fin n))
    (hMne : M.Nonempty) {α : ℝ} (hα : 0 < α)
    (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j) (i j : Fin n) :
    ∃ u_par ∈ dirSpace (E.subsetValSet M t), ∃ x ∈ E.poly t, ∃ y ∈ E.poly t,
      E.val (t + 1) i - E.val (t + 1) j = α • u_par + (1 - α) • (x - y) := by
  obtain ⟨ξ₁, hξ₁, ξ₁', hξ₁', hi⟩ := val_succ_decomp E t M hα hMwt i
  obtain ⟨ξ₂, hξ₂, ξ₂', hξ₂', hj⟩ := val_succ_decomp E t M hα hMwt j
  have hXne : (E.subsetValSet M t).Nonempty := by
    obtain ⟨u, hu⟩ := hMne
    exact ⟨E.val t u, u, hu, rfl⟩
  refine ⟨ξ₁ - ξ₂, sub_mem_dirSpace_of_mem_convexHull hXne hξ₁ hξ₂, ξ₁', hξ₁', ξ₂', hξ₂', ?_⟩
  rw [hi, hj, smul_sub, smul_sub]
  abel

/-! ### Orthogonal Projections `𝒫`, `broadcastProj`, and Thickness `Δ_Π` (`def:thickness`) -/

/-- Set `𝒫` of orthogonal projections on `ℝ^d`: idempotent, symmetric continuous linear maps
(`main.tex:1221`). -/
@[expose] def orthoProjections (d : ℕ) : Set (Vec d →L[ℝ] Vec d) :=
  {P | P.comp P = P ∧ ∀ x y : Vec d, inner ℝ (P x) y = inner ℝ x (P y)}

/-- Every orthogonal projection `P ∈ 𝒫` is non-expansive: `‖P x‖ ≤ ‖x‖` (`main.tex:1214`). -/
theorem orthoProjections_norm_apply_le {d : ℕ} {P : Vec d →L[ℝ] Vec d}
    (hP : P ∈ orthoProjections d) (x : Vec d) : ‖P x‖ ≤ ‖x‖ := by
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    calc
      ‖P x‖ ^ 2 = inner ℝ (P x) (P x) := (real_inner_self_eq_norm_sq (P x)).symm
      _ = inner ℝ (P (P x)) x := (hP.2 (P x) x).symm
      _ = inner ℝ (P x) x := by
        have hcomp : P (P x) = P x := congrArg (fun f : Vec d →L[ℝ] Vec d ↦ f x) hP.1
        rw [hcomp]
      _ ≤ ‖P x‖ * ‖x‖ := real_inner_le_norm (P x) x
  by_cases h0 : ‖P x‖ = 0
  · rw [h0]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Every orthogonal projection `P ∈ 𝒫` has operator norm at most `1` (`main.tex:1222`). -/
theorem orthoProjections_opNorm_le_one {d : ℕ} {P : Vec d →L[ℝ] Vec d}
    (hP : P ∈ orthoProjections d) : ‖P‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound P zero_le_one fun x ↦ by
    simpa using orthoProjections_norm_apply_le hP x

/-- Closedness of the set `𝒫` of orthogonal projections (`main.tex:1224`). -/
theorem isClosed_orthoProjections (d : ℕ) : IsClosed (orthoProjections d) := by
  have h1 : IsClosed {P : Vec d →L[ℝ] Vec d | P.comp P = P} := by
    have hcont : Continuous fun P : Vec d →L[ℝ] Vec d ↦ P.comp P :=
      (ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec d)).continuous₂.comp
        (continuous_id.prodMk continuous_id)
    exact isClosed_eq hcont continuous_id
  have h2 : IsClosed
      {P : Vec d →L[ℝ] Vec d | ∀ x y : Vec d, inner ℝ (P x) y = inner ℝ x (P y)} := by
    have heq : {P : Vec d →L[ℝ] Vec d | ∀ x y : Vec d, inner ℝ (P x) y = inner ℝ x (P y)} =
        ⋂ x : Vec d, ⋂ y : Vec d,
          {P : Vec d →L[ℝ] Vec d | inner ℝ (P x) y = inner ℝ x (P y)} := by
      ext P; simp
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
    exact isClosed_eq
      ((ContinuousLinearMap.apply ℝ (Vec d) x).continuous.inner continuous_const)
      (continuous_const.inner (ContinuousLinearMap.apply ℝ (Vec d) y).continuous)
  exact h1.inter h2

/-- Compactness of the set `𝒫` of orthogonal projections (`main.tex:1225`). -/
theorem isCompact_orthoProjections (d : ℕ) : IsCompact (orthoProjections d) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_orthoProjections d) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun P hP ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact orthoProjections_opNorm_le_one hP

/-- Trace functional `tr(P) = ∑_i ⟪e_i, P e_i⟫` on continuous linear maps `ℝ^d →L[ℝ] ℝ^d`. -/
private noncomputable def projTrace {d : ℕ} (P : Vec d →L[ℝ] Vec d) : ℝ :=
  ∑ i : Fin d, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single i (1 : ℝ)))

private theorem continuous_projTrace (d : ℕ) : Continuous (projTrace (d := d)) := by
  unfold projTrace
  have hterm : ∀ i : Fin d, Continuous fun P : Vec d →L[ℝ] Vec d ↦
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (P (EuclideanSpace.single i (1 : ℝ))) := fun i ↦
    continuous_const.inner
      (ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single i (1 : ℝ))).continuous
  have hsum : ∀ s : Finset (Fin d), Continuous fun P : Vec d →L[ℝ] Vec d ↦
      ∑ i ∈ s, inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (P (EuclideanSpace.single i (1 : ℝ))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s' ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

private theorem projTrace_eq_sum_orthonormalBasis {d : ℕ} {P : Vec d →L[ℝ] Vec d}
    (hsym : ∀ x y : Vec d, inner ℝ (P x) y = inner ℝ x (P y))
    (b : OrthonormalBasis (Fin d) ℝ (Vec d)) :
    projTrace P = ∑ j : Fin d, inner ℝ (b j) (P (b j)) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have he_eq : ∀ i : Fin d, e i = EuclideanSpace.single i (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin d) ℝ
  calc
    projTrace P = ∑ i : Fin d, inner ℝ (e i) (P (e i)) := by
      simp [projTrace, he_eq]
    _ = ∑ i : Fin d, inner ℝ (∑ j : Fin d, inner ℝ (b j) (e i) • b j) (P (e i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [b.sum_repr' (e i)]
    _ = ∑ i : Fin d, ∑ j : Fin d, inner ℝ (b j) (e i) * inner ℝ (b j) (P (e i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sum_inner, inner_smul_left]
    _ = ∑ j : Fin d, ∑ i : Fin d, inner ℝ (b j) (e i) * inner ℝ (P (b j)) (e i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsym (b j) (e i)]
    _ = ∑ j : Fin d, inner ℝ (P (b j)) (∑ i : Fin d, inner ℝ (e i) (b j) • e i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm (e i) (b j)]
    _ = ∑ j : Fin d, inner ℝ (P (b j)) (b j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [e.sum_repr' (b j)]
    _ = ∑ j : Fin d, inner ℝ (b j) (P (b j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _

private theorem projTrace_of_orthoProjection {d : ℕ} {P : Vec d →L[ℝ] Vec d}
    (hP : P ∈ orthoProjections d) :
    projTrace P = (d : ℝ) - (Module.finrank ℝ (LinearMap.ker P.toLinearMap) : ℝ) := by
  cases d with
  | zero =>
    have h0 : Module.finrank ℝ (LinearMap.ker P.toLinearMap) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp))
    simp [projTrace, h0]
  | succ d' =>
  let K : Submodule ℝ (Vec (d' + 1)) := LinearMap.ker P.toLinearMap
  have hK_fin : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = d' + 1 := by
    have := Submodule.finrank_add_finrank_orthogonal K
    simpa [finrank_euclideanSpace_fin] using this
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let bP : OrthonormalBasis (Fin (Module.finrank ℝ Kᗮ)) ℝ Kᗮ := stdOrthonormalBasis ℝ Kᗮ
  let eIdx : Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ Kᗮ) ≃ Fin (d' + 1) :=
    finSumFinEquiv.trans (finCongr hK_fin)
  let v : Fin (d' + 1) → Vec (d' + 1) := fun i ↦
    match eIdx.symm i with
    | Sum.inl j => (bK j : Vec (d' + 1))
    | Sum.inr j => (bP j : Vec (d' + 1))
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    dsimp only [v]
    cases h1 : eIdx.symm i₁ with
    | inl j₁ =>
      cases h2 : eIdx.symm i₂ with
      | inl j₂ =>
        have hiff : i₁ = i₂ ↔ j₁ = j₂ := by
          constructor
          · intro h; subst h; rw [h1] at h2; exact Sum.inl.inj h2
          · intro h; subst h; exact eIdx.symm.injective (h1.trans h2.symm)
        have horth := (orthonormal_iff_ite.mp bK.orthonormal) j₁ j₂
        change inner ℝ (bK j₁) (bK j₂) = _
        rw [horth]
        by_cases h : j₁ = j₂
        · simp [h, hiff.mpr h]
        · have hi : i₁ ≠ i₂ := fun hi ↦ h (hiff.mp hi)
          simp [h, hi]
      | inr j₂ =>
        have hi : i₁ ≠ i₂ := fun h ↦ by subst h; rw [h1] at h2; cases h2
        simp only [hi, ↓reduceIte]
        exact Submodule.inner_right_of_mem_orthogonal (bK j₁).2 (bP j₂).2
    | inr j₁ =>
      cases h2 : eIdx.symm i₂ with
      | inl j₂ =>
        have hi : i₁ ≠ i₂ := fun h ↦ by subst h; rw [h1] at h2; cases h2
        simp only [hi, ↓reduceIte]
        exact Submodule.inner_left_of_mem_orthogonal (bK j₂).2 (bP j₁).2
      | inr j₂ =>
        have hiff : i₁ = i₂ ↔ j₁ = j₂ := by
          constructor
          · intro h; subst h; rw [h1] at h2; exact Sum.inr.inj h2
          · intro h; subst h; exact eIdx.symm.injective (h1.trans h2.symm)
        have horth := (orthonormal_iff_ite.mp bP.orthonormal) j₁ j₂
        change inner ℝ (bP j₁) (bP j₂) = _
        rw [horth]
        by_cases h : j₁ = j₂
        · simp [h, hiff.mpr h]
        · have hi : i₁ ≠ i₂ := fun hi ↦ h (hiff.mp hi)
          simp [h, hi]
  let b : OrthonormalBasis (Fin (d' + 1)) ℝ (Vec (d' + 1)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := v) hv_orth (by
      have hcard : Module.finrank ℝ (Vec (d' + 1)) = Fintype.card (Fin (d' + 1)) := by simp
      have htop := hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank hcard.symm
      rw [htop, eq_bot_iff]
      intro x hx
      exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal Submodule.mem_top hx))
  have hb_apply : ∀ i, b i = v i := fun i ↦ by
    simp [b]
  have hP_on_K : ∀ x ∈ K, P x = 0 := fun x hx ↦ hx
  have hP_on_P : ∀ x ∈ Kᗮ, P x = x := by
    intro x hx
    have hdiff_K : x - P x ∈ K := by
      change P (x - P x) = 0
      rw [map_sub]
      have hcomp : P (P x) = P x := congrArg (fun f : Vec (d' + 1) →L[ℝ] Vec (d' + 1) ↦ f x) hP.1
      rw [hcomp, sub_self]
    have hPx_P : P x ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [← hP.2 w x, hP_on_K w hw, inner_zero_left]
    have hdiff_P : x - P x ∈ Kᗮ := Submodule.sub_mem _ hx hPx_P
    have h0 : x - P x = 0 := by
      have hself : inner ℝ (x - P x) (x - P x) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hdiff_K hdiff_P
      exact inner_self_eq_zero.mp hself
    exact (sub_eq_zero.mp h0).symm
  rw [projTrace_eq_sum_orthonormalBasis hP.2 b]
  simp_rw [hb_apply]
  rw [← Equiv.sum_comp eIdx]
  simp only [v, Equiv.symm_apply_apply, Fintype.sum_sum_type]
  have hsumK : ∑ j : Fin (Module.finrank ℝ K),
      inner ℝ (bK j : Vec (d' + 1)) (P (bK j : Vec (d' + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hP_on_K _ (bK j).2, inner_zero_right]
  have hsumP : ∑ j : Fin (Module.finrank ℝ Kᗮ),
      inner ℝ (bP j : Vec (d' + 1)) (P (bP j : Vec (d' + 1))) =
      (Module.finrank ℝ Kᗮ : ℝ) := by
    calc
      ∑ j : Fin (Module.finrank ℝ Kᗮ),
          inner ℝ (bP j : Vec (d' + 1)) (P (bP j : Vec (d' + 1)))
          = ∑ _j : Fin (Module.finrank ℝ Kᗮ), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hP_on_P _ (bP j).2, real_inner_self_eq_norm_sq]
            have hnorm : ‖(bP j : Vec (d' + 1))‖ = 1 := bP.orthonormal.1 j
            rw [hnorm, one_pow]
      _ = (Module.finrank ℝ Kᗮ : ℝ) := by simp
  rw [hsumK, zero_add, hsumP]
  have hfin_r : (Module.finrank ℝ K : ℝ) + (Module.finrank ℝ Kᗮ : ℝ) = ((d' + 1 : ℕ) : ℝ) := by
    exact_mod_cast hK_fin
  linarith

/-- Compactness of `{P ∈ 𝒫 | dim(ker P) ≤ m}` (used in Lemma `lem:accumulation_point` and
Lemma `lem:Delta-contraction`, `main.tex:1216-1228, 1300`). -/
theorem isCompact_orthoProjections_ker_le (d m : ℕ) :
    IsCompact {P : Vec d →L[ℝ] Vec d |
      P ∈ orthoProjections d ∧ Module.finrank ℝ (LinearMap.ker P.toLinearMap) ≤ m} := by
  have heq : {P : Vec d →L[ℝ] Vec d |
      P ∈ orthoProjections d ∧ Module.finrank ℝ (LinearMap.ker P.toLinearMap) ≤ m} =
      orthoProjections d ∩ {P : Vec d →L[ℝ] Vec d | (d : ℝ) - (m : ℝ) ≤ projTrace P} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hP, hdim⟩
      refine ⟨hP, ?_⟩
      rw [projTrace_of_orthoProjection hP]
      have hdim_r : (Module.finrank ℝ (LinearMap.ker P.toLinearMap) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hdim
      linarith
    · rintro ⟨hP, htr⟩
      refine ⟨hP, ?_⟩
      rw [projTrace_of_orthoProjection hP] at htr
      have hdim_r : (Module.finrank ℝ (LinearMap.ker P.toLinearMap) : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast hdim_r
  rw [heq]
  exact (isCompact_orthoProjections d).inter_right
    (isClosed_le continuous_const (continuous_projTrace d))

/-- **Definition 16 (`def:thickness`, Part 1, `main.tex:1200-1204`)**:
The orthogonal projection `Π_t` onto `dir(X_{M(t)}(t))ᗮ`. -/
@[expose] noncomputable def broadcastProj {n d : ℕ} (E : AveragingExec n d)
    (M : Finset (Fin n)) (t : ℕ) : Vec d →L[ℝ] Vec d :=
  (dirSpace (E.subsetValSet M t))ᗮ.starProjection

/-- `broadcastProj E M t` belongs to `orthoProjections d`. -/
theorem broadcastProj_mem_orthoProjections {n d : ℕ} (E : AveragingExec n d)
    (M : Finset (Fin n)) (t : ℕ) : broadcastProj E M t ∈ orthoProjections d := by
  unfold broadcastProj orthoProjections
  exact ⟨Submodule.isIdempotentElem_starProjection (K := (dirSpace (E.subsetValSet M t))ᗮ),
    fun x y ↦ Submodule.starProjection_isSymmetric (K := (dirSpace (E.subsetValSet M t))ᗮ) x y⟩

/-- The kernel of `broadcastProj E M t` is `dir(X_M(t))`. -/
theorem ker_broadcastProj {n d : ℕ} (E : AveragingExec n d) (M : Finset (Fin n)) (t : ℕ) :
    LinearMap.ker (broadcastProj E M t).toLinearMap = dirSpace (E.subsetValSet M t) := by
  unfold broadcastProj
  rw [show ((dirSpace (E.subsetValSet M t))ᗮ.starProjection : Vec d →L[ℝ] Vec d).toLinearMap =
      ((dirSpace (E.subsetValSet M t))ᗮ.starProjection : Vec d →ₗ[ℝ] Vec d) from rfl,
    Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]

/-- Kernel dimension bound `dim(ker (broadcastProj E M t)) ≤ k - 1` whenever `|M| ≤ k`. -/
theorem finrank_ker_broadcastProj_le {n d k : ℕ} (E : AveragingExec n d) {M : Finset (Fin n)}
    (hMcard : M.card ≤ k) (t : ℕ) :
    Module.finrank ℝ (LinearMap.ker (broadcastProj E M t).toLinearMap) ≤ k - 1 := by
  rw [ker_broadcastProj]
  exact (finrank_dirSpace_subsetValSet_le E M t).trans (Nat.sub_le_sub_right hMcard 1)

/-- **Definition 16 (`def:thickness`, Part 2, `main.tex:1208-1211`)**:
The thickness `Δ_P(X) = sup_{x, y ∈ X} ‖P (x - y)‖` of a set `X ⊆ ℝ^d` under `P`. -/
@[expose] noncomputable def thickness {d : ℕ} (P : Vec d →L[ℝ] Vec d) (X : Set (Vec d)) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ X, ∃ y ∈ X, r = ‖P (x - y)‖}

/-- `thickness P X` is non-negative for any non-empty `X`. -/
theorem thickness_nonneg {d : ℕ} (P : Vec d →L[ℝ] Vec d) {X : Set (Vec d)} (hX : X.Nonempty) :
    0 ≤ thickness P X := by
  obtain ⟨_, _⟩ := hX
  apply Real.sSup_nonneg
  rintro _ ⟨a, _, b, _, rfl⟩
  exact norm_nonneg _

/-- For bounded `X`, `{‖P (x - y)‖ | x, y ∈ X}` is bounded above. -/
theorem bddAbove_thickness_set {d : ℕ} (P : Vec d →L[ℝ] Vec d) {X : Set (Vec d)}
    (hX : Bornology.IsBounded X) :
    BddAbove {r : ℝ | ∃ x ∈ X, ∃ y ∈ X, r = ‖P (x - y)‖} := by
  obtain ⟨R, hR⟩ := hX.subset_closedBall (0 : Vec d)
  refine ⟨‖P‖ * (2 * max R 0), ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hx' : ‖x‖ ≤ max R 0 := by
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left R 0)
  have hy' : ‖y‖ ≤ max R 0 := by
    have := hR hy
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left R 0)
  calc
    ‖P (x - y)‖ ≤ ‖P‖ * ‖x - y‖ := P.le_opNorm (x - y)
    _ ≤ ‖P‖ * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_sub_le x y) (norm_nonneg P)
    _ ≤ ‖P‖ * (2 * max R 0) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg P)

/-- Upper bound `‖P (x - y)‖ ≤ thickness P X` for `x, y ∈ X` in a bounded set `X`. -/
theorem norm_sub_le_thickness {d : ℕ} (P : Vec d →L[ℝ] Vec d) {X : Set (Vec d)}
    (hX : Bornology.IsBounded X) {x y : Vec d} (hx : x ∈ X) (hy : y ∈ X) :
    ‖P (x - y)‖ ≤ thickness P X :=
  le_csSup (bddAbove_thickness_set P hX) ⟨x, hx, y, hy, rfl⟩

/-- Upper bound `thickness P X ≤ c` from a uniform bound on `‖P (x - y)‖` over `x, y ∈ X`. -/
theorem thickness_le {d : ℕ} {P : Vec d →L[ℝ] Vec d} {X : Set (Vec d)} (hX : X.Nonempty)
    {c : ℝ} (h : ∀ x ∈ X, ∀ y ∈ X, ‖P (x - y)‖ ≤ c) : thickness P X ≤ c := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hne : {r : ℝ | ∃ x ∈ X, ∃ y ∈ X, r = ‖P (x - y)‖}.Nonempty :=
    ⟨‖P (x₀ - x₀)‖, x₀, hx₀, x₀, hx₀, rfl⟩
  apply csSup_le hne
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

/-- `thickness P` is monotone with respect to set inclusion on bounded non-empty sets. -/
theorem thickness_mono {d : ℕ} (P : Vec d →L[ℝ] Vec d) {A B : Set (Vec d)}
    (hAne : A.Nonempty) (hB : Bornology.IsBounded B) (hAB : A ⊆ B) :
    thickness P A ≤ thickness P B :=
  thickness_le hAne fun _ hx _ hy ↦ norm_sub_le_thickness P hB (hAB hx) (hAB hy)

/-- Corner-point maximization (`main.tex:1290-1292`):
`thickness P (E.poly t) = thickness P (E.valSet t)`. -/
theorem thickness_poly_eq_valSet {n d : ℕ} (hn : 0 < n) (P : Vec d →L[ℝ] Vec d)
    (E : AveragingExec n d) (t : ℕ) :
    thickness P (E.poly t) = thickness P (E.valSet t) := by
  have hXne : (E.valSet t).Nonempty := E.valSet_nonempty hn t
  have hXbd : Bornology.IsBounded (E.valSet t) := (Set.finite_range (E.val t)).isBounded
  have hPbd : Bornology.IsBounded (E.poly t) := (E.poly_isCompact t).isBounded
  apply le_antisymm
  · set D := thickness P (E.valSet t)
    apply thickness_le (E.poly_nonempty hn t)
    intro x hx y hy
    have hstep1 : ∀ v ∈ E.valSet t, ∀ u ∈ E.poly t, ‖P (u - v)‖ ≤ D := by
      intro v hv
      have hconv : Convex ℝ {u : Vec d | ‖P (u - v)‖ ≤ D} := by
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
        have hcomb : a • u₁ + b • u₂ - v = a • (u₁ - v) + b • (u₂ - v) := by
          calc
            a • u₁ + b • u₂ - v = a • u₁ + b • u₂ - (a + b) • v := by rw [hab, one_smul]
            _ = a • (u₁ - v) + b • (u₂ - v) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hcomb, map_add, map_smul, map_smul]
        calc
          ‖a • P (u₁ - v) + b • P (u₂ - v)‖
              ≤ ‖a • P (u₁ - v)‖ + ‖b • P (u₂ - v)‖ := norm_add_le _ _
          _ = a * ‖P (u₁ - v)‖ + b * ‖P (u₂ - v)‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * D + b * D := add_le_add (mul_le_mul_of_nonneg_left hu₁ ha)
                (mul_le_mul_of_nonneg_left hu₂ hb)
          _ = D := by rw [← add_mul, hab, one_mul]
      exact convexHull_min (fun u hu ↦ norm_sub_le_thickness P hXbd hu hv) hconv
    have hconv2 : Convex ℝ {v : Vec d | ‖P (x - v)‖ ≤ D} := by
      intro v₁ hv₁ v₂ hv₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
      have hcomb : x - (a • v₁ + b • v₂) = a • (x - v₁) + b • (x - v₂) := by
        calc
          x - (a • v₁ + b • v₂) = (a + b) • x - (a • v₁ + b • v₂) := by rw [hab, one_smul]
          _ = a • (x - v₁) + b • (x - v₂) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hcomb, map_add, map_smul, map_smul]
      calc
        ‖a • P (x - v₁) + b • P (x - v₂)‖
            ≤ ‖a • P (x - v₁)‖ + ‖b • P (x - v₂)‖ := norm_add_le _ _
        _ = a * ‖P (x - v₁)‖ + b * ‖P (x - v₂)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * D + b * D := add_le_add (mul_le_mul_of_nonneg_left hv₁ ha)
              (mul_le_mul_of_nonneg_left hv₂ hb)
        _ = D := by rw [← add_mul, hab, one_mul]
    exact convexHull_min (fun v hv ↦ hstep1 v hv x hx) hconv2 hy
  · exact thickness_mono P hXne hPbd (subset_convexHull ℝ _)

/-- Monotonicity of thickness along rounds (`main.tex:1265`):
`t₁ ≤ t₂ → thickness P (E.valSet t₂) ≤ thickness P (E.valSet t₁)`. -/
theorem thickness_antitone {n d : ℕ} (hn : 0 < n) (P : Vec d →L[ℝ] Vec d)
    (E : AveragingExec n d) : Antitone fun t ↦ thickness P (E.valSet t) := by
  intro t₁ t₂ hle
  dsimp only
  rw [← thickness_poly_eq_valSet hn P E t₂, ← thickness_poly_eq_valSet hn P E t₁]
  exact thickness_mono P (E.poly_nonempty hn t₂) (E.poly_isCompact t₁).isBounded
    (E.poly_antitone hle)

/-! ### Lemmas `lem:accumulation_point` and `lem:continuity` (`main.tex:1216-1246`) -/

/-- **Lemma (`lem:accumulation_point`, `main.tex:1216-1228`)**:
For any averaging execution with `k`-broadcasting sets `M t` (`|M t| ≤ k`), the sequence of
orthogonal projections `t ↦ broadcastProj E (M t) t` has a convergent subsequence whose limit
`Pstar` is an orthogonal projection in `ℝ^d` with `dim(ker Pstar) ≤ k - 1`. -/
theorem broadcastProj_has_accumulation_point {n d k : ℕ} (E : AveragingExec n d)
    (M : ℕ → Finset (Fin n)) (hMcard : ∀ t, (M t).card ≤ k) :
    ∃ Pstar ∈ orthoProjections d,
      Module.finrank ℝ (LinearMap.ker Pstar.toLinearMap) ≤ k - 1 ∧
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        Filter.Tendsto (fun i ↦ broadcastProj E (M (τ i)) (τ i)) Filter.atTop (nhds Pstar) := by
  have hmem : ∀ t : ℕ, broadcastProj E (M t) t ∈
      {P : Vec d →L[ℝ] Vec d |
        P ∈ orthoProjections d ∧ Module.finrank ℝ (LinearMap.ker P.toLinearMap) ≤ k - 1} :=
    fun t ↦ ⟨broadcastProj_mem_orthoProjections E (M t) t,
      finrank_ker_broadcastProj_le E (hMcard t) t⟩
  obtain ⟨Pstar, ⟨hPstar, hdim⟩, τ, hτ_mono, hτ_tend⟩ :=
    (isCompact_orthoProjections_ker_le d (k - 1)).tendsto_subseq hmem
  exact ⟨Pstar, hPstar, hdim, τ, hτ_mono, hτ_tend⟩

/-- **Lemma (`lem:continuity`, `main.tex:1232-1246`)**:
For any bounded non-empty set `X ⊆ ℝ^d` (in particular any finite non-empty set `X`),
`P ↦ thickness P X` is Lipschitz continuous with Lipschitz constant
`D = thickness (ContinuousLinearMap.id ℝ (Vec d)) X = sup_{x, y ∈ X} ‖x - y‖`. -/
theorem thickness_lipschitz {d : ℕ} {X : Set (Vec d)} (hXne : X.Nonempty)
    (hXbd : Bornology.IsBounded X) :
    let D : ℝ := thickness (ContinuousLinearMap.id ℝ (Vec d)) X
    0 ≤ D ∧
    ∀ P Q : Vec d →L[ℝ] Vec d, |thickness P X - thickness Q X| ≤ D * ‖P - Q‖ := by
  set D : ℝ := thickness (ContinuousLinearMap.id ℝ (Vec d)) X
  have hD0 : 0 ≤ D := thickness_nonneg _ hXne
  refine ⟨hD0, fun P Q ↦ ?_⟩
  have hone : ∀ A B : Vec d →L[ℝ] Vec d, thickness A X - thickness B X ≤ D * ‖A - B‖ := by
    intro A B
    have hle : thickness A X ≤ thickness B X + D * ‖A - B‖ := by
      apply thickness_le hXne
      intro x hx y hy
      have htri : ‖A (x - y)‖ ≤ ‖B (x - y)‖ + ‖(A - B) (x - y)‖ := by
        have hsplit : A (x - y) = B (x - y) + (A - B) (x - y) := by simp
        rw [hsplit]
        exact norm_add_le _ _
      have hB : ‖B (x - y)‖ ≤ thickness B X := norm_sub_le_thickness B hXbd hx hy
      have hAB : ‖(A - B) (x - y)‖ ≤ D * ‖A - B‖ := by
        have h1 : ‖(A - B) (x - y)‖ ≤ ‖A - B‖ * ‖x - y‖ := (A - B).le_opNorm (x - y)
        have h2 : ‖x - y‖ ≤ D := by
          simpa [D] using norm_sub_le_thickness (ContinuousLinearMap.id ℝ (Vec d)) hXbd hx hy
        calc
          ‖(A - B) (x - y)‖ ≤ ‖A - B‖ * ‖x - y‖ := h1
          _ ≤ ‖A - B‖ * D := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = D * ‖A - B‖ := mul_comm _ _
      linarith
    linarith
  rw [abs_le]
  constructor
  · have h2 := hone Q P
    rw [norm_sub_rev] at h2
    linarith
  · exact hone P Q

/-! ### Lemma `lem:Delta-contraction` (`main.tex:1249-1368`) -/

/-- One-step contraction of thickness under `Π_t = broadcastProj E (M t) t`
(`main.tex:1295`). -/
theorem thickness_one_step_contract {n d : ℕ} (hn : 0 < n) (E : AveragingExec n d) (t : ℕ)
    (M : Finset (Fin n)) {α : ℝ} (hα : 0 < α)
    (hMwt : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j) :
    thickness (broadcastProj E M t) (E.valSet (t + 1)) ≤
      (1 - α) * thickness (broadcastProj E M t) (E.valSet t) := by
  have hMne : M.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 := hMwt ⟨0, hn⟩
    rw [hempty, Finset.sum_empty] at h0
    linarith
  have hα1 : α ≤ 1 := by
    calc
      α ≤ ∑ j ∈ M, E.weight t ⟨0, hn⟩ j := hMwt ⟨0, hn⟩
      _ ≤ ∑ j : Fin n, E.weight t ⟨0, hn⟩ j :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ E.weight_nonneg t ⟨0, hn⟩ j
      _ = 1 := E.weight_sum_one t ⟨0, hn⟩
  set P := broadcastProj E M t
  apply thickness_le (E.valSet_nonempty hn (t + 1))
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  obtain ⟨u_par, hu_par, x, hx, y, hy, hdecomp⟩ := val_succ_sub_decomp E t M hMne hα hMwt i j
  have hker : P u_par = 0 := by
    have hmem : u_par ∈ LinearMap.ker P.toLinearMap := by
      rw [ker_broadcastProj]
      exact hu_par
    exact hmem
  have happly : P (E.val (t + 1) i - E.val (t + 1) j) = (1 - α) • P (x - y) := by
    rw [hdecomp, map_add, map_smul, map_smul, hker, smul_zero, zero_add]
  rw [happly, norm_smul, Real.norm_of_nonneg (by linarith),
    ← thickness_poly_eq_valSet hn P E t]
  exact mul_le_mul_of_nonneg_left
    (norm_sub_le_thickness P (E.poly_isCompact t).isBounded hx hy) (by linarith)

/-- Contraction recursion lemma (`main.tex:1324-1354`): if `a (i + 1) ≤ (1 - α) * a i + ε i`
with `0 < α ≤ 1`, `a i ≥ 0`, `ε i ≥ 0`, and `ε i → 0`, then `a i → 0`. -/
private theorem tendsto_zero_of_contraction_add {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a ε : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hrec : ∀ i, a (i + 1) ≤ (1 - α) * a i + ε i)
    (hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := α * η / 2
  have hδ : 0 < δ := by positivity
  rw [Metric.tendsto_atTop] at hε_tend
  obtain ⟨K, hK⟩ := hε_tend δ hδ
  have hε_le : ∀ i ≥ K, ε i ≤ δ := by
    intro i hi
    have hdist := hK i hi
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self (ε i)).trans hdist.le
  have htail : ∀ m : ℕ, a (K + m) ≤ (1 - α) ^ m * a K + δ / α := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul, le_add_iff_nonneg_right]
      exact div_nonneg hδ.le hα0.le
    | succ m ih =>
      have h1 := hrec (K + m)
      have h2 := hε_le (K + m) (Nat.le_add_right K m)
      have h3 : (1 - α) * ((1 - α) ^ m * a K + δ / α) + δ =
          (1 - α) ^ (m + 1) * a K + δ / α := by
        rw [pow_succ']
        field_simp [hα0.ne']
        ring
      have h4 : (1 - α) * a (K + m) ≤ (1 - α) * ((1 - α) ^ m * a K + δ / α) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      rw [← Nat.add_assoc]
      linarith
  have hpow_tend : Filter.Tendsto (fun m : ℕ ↦ (1 - α) ^ m * a K) Filter.atTop (nhds 0) := by
    have h0 : 0 ≤ 1 - α := by linarith
    have hlt : 1 - α < 1 := by linarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).mul_const (a K)
  rw [Metric.tendsto_atTop] at hpow_tend
  obtain ⟨M, hM⟩ := hpow_tend (η / 2) (by positivity)
  refine ⟨K + M, fun i hi ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha i)]
  have hm : M ≤ i - K := by omega
  have hpow_lt : (1 - α) ^ (i - K) * a K < η / 2 := by
    have hd := hM (i - K) hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (pow_nonneg (by linarith) _) (ha K))] at hd
    exact hd
  have hi_eq : K + (i - K) = i := by omega
  have hbound := htail (i - K)
  rw [hi_eq] at hbound
  have hδα : δ / α = η / 2 := by
    dsimp only [δ]
    field_simp [hα0.ne']
  linarith

/-- **Lemma (`lem:Delta-contraction`, `main.tex:1249-1368`)**:
For `k ≥ 1`, `n ≥ 1`, and an averaging execution with minimum broadcasting weight `α > 0` for
`k`-broadcasting sets `M`, there exists an orthogonal projection `P ∈ orthoProjections d` with
`dim(ker P) ≤ k - 1` such that `lim_{t → ∞} Δ_P(X(t)) = 0`. -/
theorem thickness_contraction {n d k : ℕ} (hn : 0 < n) (E : AveragingExec n d)
    {M : ℕ → Finset (Fin n)} {α : ℝ} (hMBW : E.HasMinBroadcastWeight k M α) :
    ∃ P ∈ orthoProjections d,
      Module.finrank ℝ (LinearMap.ker P.toLinearMap) ≤ k - 1 ∧
      Filter.Tendsto (fun t ↦ thickness P (E.valSet t)) Filter.atTop (nhds 0) := by
  have hα0 : 0 < α := hMBW.1
  have hα1 : α ≤ 1 := hMBW.le_one hn
  obtain ⟨Pstar, hPstar, hdim, τ, hτ_mono, hτ_tend⟩ :=
    broadcastProj_has_accumulation_point E M (fun t ↦ (hMBW.2.1 t).1)
  let Pseq : ℕ → (Vec d →L[ℝ] Vec d) := fun i ↦ broadcastProj E (M (τ i)) (τ i)
  let a : ℕ → ℝ := fun i ↦ thickness (Pseq i) (E.valSet (τ i + 1))
  let D₀ : ℝ := thickness (ContinuousLinearMap.id ℝ (Vec d)) (E.valSet 0)
  have hD₀_nn : 0 ≤ D₀ := thickness_nonneg _ (E.valSet_nonempty hn 0)
  let ε : ℕ → ℝ := fun i ↦ (1 - α) * D₀ * ‖Pseq (i + 1) - Pseq i‖
  have hlip_t : ∀ (t : ℕ) (P Q : Vec d →L[ℝ] Vec d),
      |thickness P (E.valSet t) - thickness Q (E.valSet t)| ≤ D₀ * ‖P - Q‖ := by
    intro t P Q
    obtain ⟨_, hlip⟩ :=
      thickness_lipschitz (E.valSet_nonempty hn t) (Set.finite_range (E.val t)).isBounded
    have hDt_le : thickness (ContinuousLinearMap.id ℝ (Vec d)) (E.valSet t) ≤ D₀ :=
      thickness_antitone hn (ContinuousLinearMap.id ℝ (Vec d)) E (Nat.zero_le t)
    exact (hlip P Q).trans (mul_le_mul_of_nonneg_right hDt_le (norm_nonneg _))
  have hrec : ∀ i : ℕ, a (i + 1) ≤ (1 - α) * a i + ε i := by
    intro i
    have hstep : a (i + 1) ≤ (1 - α) * thickness (Pseq (i + 1)) (E.valSet (τ (i + 1))) :=
      thickness_one_step_contract hn E (τ (i + 1)) (M (τ (i + 1))) hα0 (hMBW.2.2 (τ (i + 1)))
    have hle_idx : τ i + 1 ≤ τ (i + 1) := hτ_mono (Nat.lt_succ_self i)
    have hmono : thickness (Pseq (i + 1)) (E.valSet (τ (i + 1))) ≤
        thickness (Pseq (i + 1)) (E.valSet (τ i + 1)) :=
      thickness_antitone hn (Pseq (i + 1)) E hle_idx
    have hlip := hlip_t (τ i + 1) (Pseq (i + 1)) (Pseq i)
    have hdiff : thickness (Pseq (i + 1)) (E.valSet (τ i + 1)) ≤
        a i + D₀ * ‖Pseq (i + 1) - Pseq i‖ := by
      have := (le_abs_self _).trans hlip
      linarith
    calc
      a (i + 1) ≤ (1 - α) * thickness (Pseq (i + 1)) (E.valSet (τ (i + 1))) := hstep
      _ ≤ (1 - α) * thickness (Pseq (i + 1)) (E.valSet (τ i + 1)) :=
        mul_le_mul_of_nonneg_left hmono (by linarith)
      _ ≤ (1 - α) * (a i + D₀ * ‖Pseq (i + 1) - Pseq i‖) :=
        mul_le_mul_of_nonneg_left hdiff (by linarith)
      _ = (1 - α) * a i + ε i := by dsimp only [ε]; ring
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto (fun i ↦ Pseq (i + 1)) Filter.atTop (nhds Pstar) :=
      hτ_tend.comp (Filter.tendsto_add_atTop_nat 1)
    have hsub : Filter.Tendsto (fun i ↦ Pseq (i + 1) - Pseq i) Filter.atTop (nhds 0) := by
      simpa using hshift.sub hτ_tend
    have hnorm : Filter.Tendsto (fun i ↦ ‖Pseq (i + 1) - Pseq i‖) Filter.atTop (nhds 0) := by
      simpa using hsub.norm
    simpa [ε] using hnorm.const_mul ((1 - α) * D₀)
  have ha_tend : Filter.Tendsto a Filter.atTop (nhds 0) :=
    tendsto_zero_of_contraction_add hα0 hα1 (fun i ↦ thickness_nonneg _ (E.valSet_nonempty hn _))
      hrec hε_tend
  have hsubseq_tend : Filter.Tendsto (fun i ↦ thickness Pstar (E.valSet (τ i + 1)))
      Filter.atTop (nhds 0) := by
    have hdiff_tend :
        Filter.Tendsto (fun i ↦ a i + D₀ * ‖Pstar - Pseq i‖) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun i ↦ Pstar - Pseq i) Filter.atTop (nhds 0) := by
        simpa [Pseq] using (tendsto_const_nhds (x := Pstar)).sub hτ_tend
      have hnorm : Filter.Tendsto (fun i ↦ D₀ * ‖Pstar - Pseq i‖) Filter.atTop (nhds 0) := by
        simpa using hsub.norm.const_mul D₀
      simpa using ha_tend.add hnorm
    refine squeeze_zero (fun i ↦ thickness_nonneg _ (E.valSet_nonempty hn _)) (fun i ↦ ?_)
      hdiff_tend
    have hlip := hlip_t (τ i + 1) Pstar (Pseq i)
    have := (le_abs_self _).trans hlip
    linarith
  refine ⟨Pstar, hPstar, hdim, ?_⟩
  rw [Metric.tendsto_atTop] at hsubseq_tend ⊢
  intro δ hδ
  obtain ⟨I, hI⟩ := hsubseq_tend δ hδ
  refine ⟨τ I + 1, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (thickness_nonneg _ (E.valSet_nonempty hn t))]
  have hmono : thickness Pstar (E.valSet t) ≤ thickness Pstar (E.valSet (τ I + 1)) :=
    thickness_antitone hn Pstar E ht
  have hIlt := hI I le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (thickness_nonneg _ (E.valSet_nonempty hn _))] at hIlt
  exact lt_of_le_of_lt hmono hIlt

/-! ### Theorem 13 (`thm:solving`, `main.tex:1109-1112`) -/

/-- Any submodule `K` of `ℝ^d` with `dim K ≤ s ≤ d` can be enlarged to a submodule `W ≥ K` of
exact dimension `s`. -/
private theorem exists_submodule_ge_finrank_eq {d : ℕ} (K : Submodule ℝ (Vec d)) {s : ℕ}
    (hK : Module.finrank ℝ K ≤ s) (hs : s ≤ d) :
    ∃ W : Submodule ℝ (Vec d), K ≤ W ∧ Module.finrank ℝ W = s := by
  induction hdiff : s - Module.finrank ℝ K generalizing K with
  | zero =>
    exact ⟨K, le_rfl, by omega⟩
  | succ m ih =>
    have hlt : Module.finrank ℝ K < d := by omega
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hlt
      exact lt_irrefl _ hlt
    have hex : ∃ v : Vec d, v ∉ K := by
      by_contra hall
      push Not at hall
      exact hK_ne_top (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨v, hv⟩ := hex
    let K' : Submodule ℝ (Vec d) := K ⊔ (ℝ ∙ v)
    have hdisj : K ⊓ (ℝ ∙ v) = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rcases Submodule.mem_span_singleton.mp hw.2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc; simp
      · exfalso
        have hvK : v ∈ K := by
          have := K.smul_mem c⁻¹ hw.1
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        exact hv hvK
    have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ K.zero_mem)
    have hfinK' : Module.finrank ℝ K' = Module.finrank ℝ K + 1 := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq K (ℝ ∙ v)
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv_ne] at hadd
      exact hadd
    obtain ⟨W, hKW, hWdim⟩ := ih K' (by omega) (by omega)
    exact ⟨W, le_sup_left.trans hKW, hWdim⟩

/-- Stronger polyhedron convergence form of **Theorem 13 (`thm:solving`, `main.tex:1109-1112`)**:
for `d ≥ k ≥ 1` and `n ≥ 1`, under `HasMinBroadcastWeight k M α`, there exists a
`(k - 1)`-dimensional affine subspace `H` such that `P(t)` converges uniformly onto `H`. -/
theorem poly_converges_onto_subspace_of_mbw {n d k : ℕ} (hn : 0 < n) (hkd : k ≤ d)
    (E : AveragingExec n d) {M : ℕ → Finset (Fin n)} {α : ℝ}
    (hMBW : E.HasMinBroadcastWeight k M α) :
    ∃ H : AffineSubspace ℝ (Vec d),
      IsAffineSubspaceDim (k - 1) H ∧
      ∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ x ∈ E.poly t, Metric.infDist x (H : Set (Vec d)) < ε := by
  obtain ⟨P, hP, hker_le, htend⟩ := thickness_contraction hn E hMBW
  have hPstar_ne : (⋂ t : ℕ, E.poly t).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      E.poly (fun t ↦ E.poly_succ_subset t) (fun t ↦ E.poly_nonempty hn t)
      (E.poly_isCompact 0) (fun t ↦ (E.poly_isCompact t).isClosed)
  obtain ⟨pstar, hpstar⟩ := hPstar_ne
  have hpstar_mem : ∀ t, pstar ∈ E.poly t := Set.mem_iInter.mp hpstar
  obtain ⟨W, hKW, hWdim⟩ := exists_submodule_ge_finrank_eq (LinearMap.ker P.toLinearMap) hker_le
    (by omega : k - 1 ≤ d)
  let H : AffineSubspace ℝ (Vec d) := AffineSubspace.mk' pstar W
  refine ⟨H, ⟨⟨pstar, AffineSubspace.self_mem_mk' _ _⟩,
    by rw [AffineSubspace.direction_mk']; exact hWdim⟩, ?_⟩
  intro ε hε
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T, hT⟩ := htend ε hε
  refine ⟨T, fun t ht x hx ↦ ?_⟩
  let q : Vec d := x - P (x - pstar)
  have hq_mem : q ∈ (H : Set (Vec d)) := by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    apply hKW
    change P (q - pstar) = 0
    have hsub : q - pstar = (x - pstar) - P (x - pstar) := by dsimp only [q]; abel
    rw [hsub, map_sub]
    have hidem : P (P (x - pstar)) = P (x - pstar) :=
      congrArg (fun f : Vec d →L[ℝ] Vec d ↦ f (x - pstar)) hP.1
    rw [hidem, sub_self]
  have hdist_le : Metric.infDist x (H : Set (Vec d)) ≤ thickness P (E.valSet t) := by
    calc
      Metric.infDist x (H : Set (Vec d)) ≤ dist x q := Metric.infDist_le_dist_of_mem hq_mem
      _ = ‖P (x - pstar)‖ := by
        rw [dist_eq_norm]
        have hsub : x - q = P (x - pstar) := by dsimp only [q]; abel
        rw [hsub]
      _ ≤ thickness P (E.poly t) :=
        norm_sub_le_thickness P (E.poly_isCompact t).isBounded hx (hpstar_mem t)
      _ = thickness P (E.valSet t) := thickness_poly_eq_valSet hn P E t
  have hlt := hT t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (thickness_nonneg _ (E.valSet_nonempty hn t))] at hlt
  exact lt_of_le_of_lt hdist_le hlt

/-- **Theorem 13 (`thm:solving`, `main.tex:1109-1112`, execution form)**:
For `d ≥ k` and `n ≥ 1`, any averaging execution with minimum broadcasting weight `α > 0`
for `k`-broadcasting sets (note `1 ≤ k` follows automatically from `0 < n` and `0 < α`)
solves `d`-to-`(k - 1)`-dimensional asymptotic subspace consensus. -/
theorem subspaceConsensus_k_of_mbw {n d k : ℕ} (hn : 0 < n) (hkd : k ≤ d)
    (E : AveragingExec n d) {M : ℕ → Finset (Fin n)} {α : ℝ}
    (hMBW : E.HasMinBroadcastWeight k M α) :
    SubspaceAgreement (k - 1) E.val ∧ Validity E.val := by
  obtain ⟨H, hHdim, hconv⟩ := poly_converges_onto_subspace_of_mbw hn hkd E hMBW
  refine ⟨⟨H, hHdim, fun i ↦ ?_⟩, E.validity⟩
  rw [convergesOnto_iff_tendsto, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := hconv ε hε
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hT t ht (E.val t i) (E.val_mem_poly t i)

/-- **Theorem 13 (`thm:solving`, `main.tex:1109-1112`, algorithm form)**:
For `d ≥ k` and `n ≥ 1`, every averaging algorithm with minimum broadcasting weight `α > 0`
for `k`-broadcasting sets in an oblivious message adversary `𝒩` (which in particular forces `𝒩`
to be `k`-broadcastable with `1 ≤ k`) solves `d`-to-`(k - 1)`-dimensional asymptotic subspace
consensus in `𝒩`. -/
theorem solves_subspace_consensus_of_broadcastable {n d k : ℕ} (hn : 0 < n) (hkd : k ≤ d)
    (𝒩 : ObliviousAdversary n) (A : AveragingAlgorithm n d) {α : ℝ}
    (hMBW : ∀ (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n), (∀ t, G t ∈ 𝒩.graphs) →
      ∃ M : ℕ → Finset (Fin n), (AveragingExec.ofAlgorithm A x₀ G).HasMinBroadcastWeight k M α) :
    SolvesSubspaceConsensus (k - 1) 𝒩 A.toAlgorithm := by
  intro x₀ G hG
  obtain ⟨M, hM⟩ := hMBW x₀ G hG
  have hres := subspaceConsensus_k_of_mbw hn hkd (AveragingExec.ofAlgorithm A x₀ G) hM
  have heq : (AveragingExec.ofAlgorithm A x₀ G).val = A.toAlgorithm.execOutput x₀ G := by
    funext t i
    exact AveragingExec.val_ofAlgorithm A x₀ G t i
  rwa [heq] at hres

/-! ### Corollary 20: Characterization of Asymptotic Subspace Consensus (`main.tex:1382-1386`) -/

/-- Any `α`-safe averaging algorithm (`α > 0`) solves `d`-to-`s`-dimensional asymptotic subspace
consensus in any `(s + 1)`-rooted oblivious message adversary (`d > s ≥ 0`, `n ≥ 1`), without
message relaying (`main.tex:1385`). -/
theorem solves_subspace_consensus_alphaSafe_rooted {n d s : ℕ} (hn : 0 < n) (hsd : s < d)
    (𝒩 : ObliviousAdversary n) (hroot : 𝒩.IsKRooted (s + 1))
    (A : AveragingAlgorithm n d) {α : ℝ} (hα : A.IsAlphaSafe α) :
    SolvesSubspaceConsensus s 𝒩 A.toAlgorithm := by
  intro x₀ G hG
  let E := AveragingExec.ofAlgorithm A x₀ G
  let R := relayPeriod n
  have hR : 0 < R := relayPeriod_pos n
  let Eblk := E.blockExec R
  have hblk_bc : ∀ m : ℕ, (Eblk.graph m).IsKBroadcastable (s + 1) := fun m ↦ by
    simp only [Eblk, AveragingExec.blockExec_graph, E, AveragingExec.ofAlgorithm_graph]
    exact rangeProd_isKBroadcastable_of_relayPeriod G (m * R) (fun j _ ↦ hroot _ (hG _))
  let M : ℕ → Finset (Fin n) := fun m ↦ (hblk_bc m).choose
  have hblk_safe : Eblk.IsAlphaSafe (α ^ R) :=
    AveragingExec.blockExec_isAlphaSafe (AveragingExec.isAlphaSafe_ofAlgorithm hα x₀ G) R
  have hblk_mbw : Eblk.HasMinBroadcastWeight (s + 1) M (α ^ R) :=
    AveragingExec.hasMinBroadcastWeight_of_isAlphaSafe hblk_safe (fun m ↦ (hblk_bc m).choose_spec)
  obtain ⟨H, hHdim, hconv⟩ :=
    poly_converges_onto_subspace_of_mbw hn hsd Eblk hblk_mbw
  have hHdim' : IsAffineSubspaceDim s H := by simpa [Nat.add_sub_cancel] using hHdim
  have heq : E.val = A.toAlgorithm.execOutput x₀ G := by
    funext t i
    exact AveragingExec.val_ofAlgorithm A x₀ G t i
  rw [← heq]
  refine ⟨⟨H, hHdim', fun i ↦ ?_⟩, E.validity⟩
  rw [convergesOnto_iff_tendsto, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hconv ε hε
  refine ⟨T₀ * R, fun t ht ↦ ?_⟩
  have hm_ge : T₀ ≤ t / R := (Nat.le_div_iff_mul_le hR).mpr ht
  have hmul_le : (t / R) * R ≤ t := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le t R
  have hx_mem : E.val t i ∈ Eblk.poly (t / R) := by
    rw [AveragingExec.blockExec_poly]
    exact E.poly_antitone hmul_le (E.val_mem_poly t i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hT₀ (t / R) hm_ge (E.val t i) hx_mem

/-- Any `α`-safe averaging algorithm (`α > 0`) with bounded periods `R ≥ 1` of intermediate
message relaying rounds solves `d`-to-`s`-dimensional asymptotic subspace consensus in any
`(s + 1)`-rooted oblivious message adversary (`d > s ≥ 0`, `n ≥ 1`, `main.tex:1385`). -/
theorem solves_subspace_consensus_relayAlgorithm_rooted {n d s R : ℕ} (hn : 0 < n) (hsd : s < d)
    (hR : 0 < R) (𝒩 : ObliviousAdversary n) (hroot : 𝒩.IsKRooted (s + 1))
    (A : AveragingAlgorithm n d) {α : ℝ} (hα : A.IsAlphaSafe α) :
    SolvesSubspaceConsensus s 𝒩 (AveragingExec.relayAlgorithm R A) := by
  intro x₀ G hG
  let Gblk : ℕ → CommGraph n := fun m ↦ CommGraph.rangeProd G (m * R) R
  let Eblk := AveragingExec.ofAlgorithm A x₀ Gblk
  have hGblk_root : ∀ m, (Gblk m).IsKRooted (s + 1) := by
    intro m
    -- `rangeProd G (m * R) R` contains all edges of `G (m * R)` since graphs are reflexive.
    obtain ⟨M₀, hM₀card, hM₀reach⟩ := hroot (G (m * R)) (hG (m * R))
    refine ⟨M₀, hM₀card, fun j ↦ ?_⟩
    obtain ⟨r, hrM, hreach⟩ := hM₀reach j
    refine ⟨r, hrM, ?_⟩
    have hedge_sub : ∀ u v, (G (m * R)).edge u v → (Gblk m).edge u v := by
      intro u v huv
      have hGblk_eq : Gblk m = (CommGraph.rangeProd G (m * R) 1).comp
          (CommGraph.rangeProd G (m * R + 1) (R - 1)) := by
        have hsplit : R = 1 + (R - 1) := by omega
        dsimp only [Gblk]
        rw [← CommGraph.rangeProd_add, ← hsplit]
      rw [hGblk_eq]
      have h1 : (CommGraph.rangeProd G (m * R) 1).edge u v := by
        simpa [CommGraph.rangeProd_one] using huv
      exact CommGraph.edge_comp_of_left h1
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (hedge_sub _ _ hbc)
  -- Apply the non-relayed theorem to the `(s + 1)`-rooted block adversary `𝒩blk`.
  let 𝒩blk : ObliviousAdversary n :=
    { graphs := Set.range Gblk
      nonempty := ⟨Gblk 0, 0, rfl⟩ }
  have h𝒩blk_root : 𝒩blk.IsKRooted (s + 1) := by
    rintro _ ⟨m, rfl⟩
    exact hGblk_root m
  obtain ⟨⟨H, hHdim, hHconv⟩, hVal⟩ :=
    solves_subspace_consensus_alphaSafe_rooted hn hsd 𝒩blk h𝒩blk_root A hα x₀ Gblk
      (fun m ↦ ⟨m, rfl⟩)
  have hout : ∀ t i, (AveragingExec.relayAlgorithm R A).execOutput x₀ G t i =
      A.toAlgorithm.execOutput x₀ Gblk (t / R) i :=
    fun t i ↦ AveragingExec.relayAlgorithm_execOutput hR A x₀ G t i
  have htend_div : Filter.Tendsto (fun t : ℕ ↦ t / R) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b * R, fun t ht ↦ (Nat.le_div_iff_mul_le hR).mpr ht⟩
  refine ⟨⟨H, hHdim, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · simp_rw [hout]
    exact (hHconv i).comp_tendsto htend_div
  · have hinit : convexHull ℝ (Set.range ((AveragingExec.relayAlgorithm R A).execOutput x₀ G 0)) =
        convexHull ℝ (Set.range (A.toAlgorithm.execOutput x₀ Gblk 0)) := by
      congr 1
      ext y
      simp only [Set.mem_range, hout, Nat.zero_div]
    rw [hinit]
    simp_rw [hout]
    exact (hVal i).comp_tendsto htend_div

/-- In particular, the equal-neighbor averaging algorithm (`α = 1 / n`) solves
`d`-to-`s`-dimensional asymptotic subspace consensus in any `(s + 1)`-rooted adversary, both
directly and with any bounded relaying period `R ≥ 1` (`main.tex:1385`). -/
theorem solves_subspace_consensus_equalNeighbor_rooted {n d s : ℕ} (hn : 0 < n) (hsd : s < d)
    (𝒩 : ObliviousAdversary n) (hroot : 𝒩.IsKRooted (s + 1)) :
    SolvesSubspaceConsensus s 𝒩 (equalNeighborAlgorithm n d).toAlgorithm ∧
    ∀ R : ℕ, 0 < R →
      SolvesSubspaceConsensus s 𝒩 (AveragingExec.relayAlgorithm R (equalNeighborAlgorithm n d)) :=
  ⟨solves_subspace_consensus_alphaSafe_rooted hn hsd 𝒩 hroot (equalNeighborAlgorithm n d)
      (equalNeighborAlgorithm_isAlphaSafe hn),
    fun _ hR ↦ solves_subspace_consensus_relayAlgorithm_rooted hn hsd hR 𝒩 hroot
      (equalNeighborAlgorithm n d) (equalNeighborAlgorithm_isAlphaSafe hn)⟩

/-- **Corollary 20 (Characterization of Asymptotic Subspace Consensus, `main.tex:1382-1386`)**:
For `d > s ≥ 0` and `n ≥ 1`, `d`-to-`s`-dimensional asymptotic subspace consensus is solvable by
a deterministic synchronous algorithm in an oblivious message adversary `𝒩` if and only if `𝒩`
is `(s + 1)`-rooted. -/
theorem solvable_subspace_consensus_iff_rooted.{u, v} {n d s : ℕ} (hn : 0 < n) (hsd : s < d)
    (𝒩 : ObliviousAdversary n) :
    (∃ (State : Type u) (Msg : Type v) (A : Algorithm n d State Msg),
      SolvesSubspaceConsensus s 𝒩 A) ↔ 𝒩.IsKRooted (s + 1) := by
  constructor
  · rintro ⟨State, Msg, A, hsolves⟩
    by_contra hnot
    exact impossibility_not_rooted hsd 𝒩 hnot A hsolves
  · intro hroot
    let A0 := (equalNeighborAlgorithm n d).toAlgorithm
    let A : Algorithm n d (ULift.{u} (Vec d)) (ULift.{v} (Vec d)) :=
      { init := fun i x ↦ ULift.up (A0.init i x)
        send := fun i st ↦ ULift.up (A0.send i st.down)
        update := fun i st m ↦ ULift.up (A0.update i st.down (fun j ↦ (m j).map ULift.down))
        output := fun st ↦ A0.output st.down
        output_init := fun i x ↦ A0.output_init i x }
    have hstate : ∀ x₀ G t i, (A.execState x₀ G t i).down = A0.execState x₀ G t i := by
      intro x₀ G t
      induction t with
      | zero => intro i; simp [A, Algorithm.execState_zero]
      | succ t ih =>
        intro i
        rw [Algorithm.execState_succ, Algorithm.execState_succ]
        change A0.update i (A.execState x₀ G t i).down
            (fun j ↦ (Algorithm.deliver (G t)
              (fun u ↦ ULift.up (A0.send u (A.execState x₀ G t u).down))
              i j).map ULift.down) = _
        rw [ih i]
        congr 1
        funext j
        by_cases h : (G t).edge j i
        · rw [Algorithm.deliver_of_edge h, Algorithm.deliver_of_edge h]
          simp [ih j]
        · rw [Algorithm.deliver_of_not_edge h, Algorithm.deliver_of_not_edge h]
          rfl
    have hout : ∀ x₀ G, A.execOutput x₀ G = A0.execOutput x₀ G := by
      intro x₀ G
      funext t i
      rw [Algorithm.execOutput_eq_output, Algorithm.execOutput_eq_output]
      exact congrArg A0.output (hstate x₀ G t i)
    refine ⟨ULift.{u} (Vec d), ULift.{v} (Vec d), A, fun x₀ G hG ↦ ?_⟩
    rw [hout]
    exact (solves_subspace_consensus_equalNeighbor_rooted hn hsd 𝒩 hroot).1 x₀ G hG

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate joint-hypothesis witness verifying that our main theorems (`thm:solving`,
`cor_bound`, and the characterization corollary) are jointly satisfied on a genuine non-trivial
3-process, 3-dimensional, 2-broadcastable (and non-1-rooted) dynamic network with affinely
independent initial points and the equal-neighbor averaging algorithm (`α = 1 / 3`). -/
theorem nonvacuity_subspace_consensus_witness :
    ∃ (𝒩 : ObliviousAdversary 3) (x₀ : Fin 3 → Vec 3),
      𝒩.IsKBroadcastable 2 ∧
      𝒩.IsKRooted 2 ∧
      ¬ 𝒩.IsKRooted 1 ∧
      (equalNeighborAlgorithm 3 3).IsAlphaSafe ((1 : ℝ) / 3) ∧
      SolvesSubspaceConsensus 1 𝒩 (equalNeighborAlgorithm 3 3).toAlgorithm ∧
      ¬ SolvesSubspaceConsensus 0 𝒩 (equalNeighborAlgorithm 3 3).toAlgorithm ∧
      x₀ 0 ≠ x₀ 1 ∧ x₀ 1 ≠ x₀ 2 ∧ x₀ 0 ≠ x₀ 2 := by
  -- Graph `G₂` on `{0, 1, 2}`: vertices `0` and `1` are isolated sources both broadcasting to `2`.
  let G₂ : CommGraph 3 :=
    { edge := fun u v ↦ u = v ∨ v = 2
      refl := fun u ↦ Or.inl rfl }
  let 𝒩 : ObliviousAdversary 3 :=
    { graphs := {G₂}
      nonempty := Set.singleton_nonempty G₂ }
  have hbc : 𝒩.IsKBroadcastable 2 := by
    intro G hG
    rw [Set.mem_singleton_iff] at hG
    subst hG
    refine ⟨{0, 1}, by decide, fun j ↦ ?_⟩
    fin_cases j
    · exact ⟨0, by decide, Or.inl rfl⟩
    · exact ⟨1, by decide, Or.inl rfl⟩
    · exact ⟨0, by decide, Or.inr rfl⟩
  have hroot2 : 𝒩.IsKRooted 2 := fun G hG ↦ CommGraph.isKRooted_of_isKBroadcastable (hbc G hG)
  have hnot1 : ¬ 𝒩.IsKRooted 1 := by
    intro h1
    obtain ⟨M, hMcard, hMreach⟩ := h1 G₂ rfl
    obtain ⟨r₀, hr₀M, hreach₀⟩ := hMreach 0
    obtain ⟨r₁, hr₁M, hreach₁⟩ := hMreach 1
    have hsrc : ∀ {u v : Fin 3}, G₂.Reachable u v → v = 0 ∨ v = 1 → u = v := by
      intro u v h
      induction h with
      | refl => intro _; rfl
      | tail _ hbc ih =>
        intro hv
        rcases hbc with rfl | h2
        · exact ih hv
        · exfalso; rcases hv with hv | hv <;> rw [h2] at hv <;> cases hv
    have hr₀ : r₀ = 0 := hsrc hreach₀ (Or.inl rfl)
    have hr₁ : r₁ = 1 := hsrc hreach₁ (Or.inr rfl)
    have heq := Finset.card_le_one.mp hMcard r₀ hr₀M r₁ hr₁M
    rw [hr₀, hr₁] at heq
    cases heq
  let x₀ : Fin 3 → Vec 3 := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hne : ∀ i j : Fin 3, i ≠ j → x₀ i ≠ x₀ j := by
    intro i j hij heq
    have hc := congrFun (congrArg WithLp.ofLp heq) i
    simp [x₀, hij] at hc
  refine ⟨𝒩, x₀, hbc, hroot2, hnot1,
    by simpa using equalNeighborAlgorithm_isAlphaSafe (n := 3) (d := 3) (by omega),
    (solves_subspace_consensus_equalNeighbor_rooted (by omega : 0 < 3) (by omega : 1 < 3)
      𝒩 hroot2).1,
    impossibility_not_rooted (by omega : 0 < 3) 𝒩 hnot1 (equalNeighborAlgorithm 3 3).toAlgorithm,
    hne 0 1 (by decide), hne 1 2 (by decide), hne 0 2 (by decide)⟩

end

end Papers.arxiv_2602_19121
