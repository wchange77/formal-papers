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

public import Papers.arxiv_2602_19121.Model

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance to Open Half-Spaces and Attraction of Broadcasting Sets

Formalization of Section 5.1 (`lem:halfspace:distance:formula` and `lem:halfspace:zone`,
`main.tex:564-678`) of Függer and Nowak, "Asymptotic Subspace Consensus in Dynamic Networks"
(`arXiv:2602.19121`).

## Main definitions

* `Papers.arxiv_2602_19121.openHalfspace`: the open half-space
  `{h ∈ ℝ^d | ⟪h - q, v⟫ < 0}` determined by a boundary point `q` and inward normal `v`.

## Main results

* `Papers.arxiv_2602_19121.setDist_singleton_openHalfspace`: Lemma
  (`lem:halfspace:distance:formula`, `main.tex:570-618`): for `v ≠ 0` and `z ∉ H`,
  `setDist {z} H = ⟪z - q, v⟫ / ‖v‖`.
* `Papers.arxiv_2602_19121.halfspace_zone`: Lemma (`lem:halfspace:zone`, `main.tex:628-678`):
  under an averaging step putting total weight at least `α > 0` on `M`, any open half-space `H`
  disjoint from `X(t)` satisfies `setDist (X(t + 1)) H ≥ α * setDist (P_M(t)) H`.
-/

namespace Papers.arxiv_2602_19121

public section

/-! ### Open Half-Spaces and Basic `setDist` Lemmas -/

/-- Open half-space `H = {h ∈ ℝ^d | ⟪h - q, v⟫ < 0}` with boundary point `q` and normal `v`. -/
@[expose] def openHalfspace {d : ℕ} (q v : Vec d) : Set (Vec d) :=
  {h : Vec d | inner ℝ (h - q) v < 0}

/-- Membership in `openHalfspace q v`. -/
theorem mem_openHalfspace_iff {d : ℕ} {q v h : Vec d} :
    h ∈ openHalfspace q v ↔ inner ℝ (h - q) v < 0 :=
  Iff.rfl

/-- `openHalfspace q v` is non-empty whenever `v ≠ 0`. -/
theorem openHalfspace_nonempty {d : ℕ} (q : Vec d) {v : Vec d} (hv : v ≠ 0) :
    (openHalfspace q v).Nonempty := by
  refine ⟨q - v, ?_⟩
  rw [mem_openHalfspace_iff]
  have hsub : (q - v) - q = -v := by abel
  rw [hsub, inner_neg_left, real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

/-- Monotonicity of `setDist` in the first argument: `a ∈ A → setDist A B ≤ setDist {a} B`. -/
theorem setDist_le_singleton_left {d : ℕ} {A B : Set (Vec d)} {a : Vec d} (ha : a ∈ A)
    (hB : B.Nonempty) : setDist A B ≤ setDist {a} B := by
  rw [setDist_singleton_left a hB]
  exact Metric.le_infDist hB |>.mpr fun b hb ↦ setDist_le_dist ha hb

/-- Lower bound on `setDist A B` from a lower bound on `setDist {a} B` for all `a ∈ A`. -/
theorem le_setDist_of_forall_singleton {d : ℕ} {A B : Set (Vec d)} (hA : A.Nonempty)
    (hB : B.Nonempty) {c : ℝ} (h : ∀ a ∈ A, c ≤ setDist {a} B) : c ≤ setDist A B := by
  refine le_setDist hA hB fun a ha b hb ↦ ?_
  calc
    c ≤ setDist {a} B := h a ha
    _ = Metric.infDist a B := setDist_singleton_left a hB
    _ ≤ dist a b := Metric.infDist_le_dist_of_mem hb

/-! ### Lemma `lem:halfspace:distance:formula` (`main.tex:570-618`) -/

/-- **Lemma (`lem:halfspace:distance:formula`, `main.tex:570-618`)**:
For any boundary point `q ∈ ℝ^d`, non-zero normal `v ∈ ℝ^d \ {0}`, and point `z ∉ H`,
the distance from `{z}` to the open half-space `H = {h | ⟪h - q, v⟫ < 0}` equals
`⟪z - q, v⟫ / ‖v‖`. -/
theorem setDist_singleton_openHalfspace {d : ℕ} {q v z : Vec d}
    (hv : v ≠ 0) (hz : z ∉ openHalfspace q v) :
    setDist {z} (openHalfspace q v) = inner ℝ (z - q) v / ‖v‖ := by
  have hHne : (openHalfspace q v).Nonempty := openHalfspace_nonempty q hv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
  have hz_nonneg : 0 ≤ inner ℝ (z - q) v := not_lt.mp hz
  rw [setDist_singleton_left z hHne]
  apply le_antisymm
  · -- Upper bound via test points `h_ε = z - (⟪z - q, v⟫ / ‖v‖² + ε) • v ∈ H`.
    apply le_of_forall_pos_le_add
    intro δ hδ
    let ε : ℝ := δ / ‖v‖
    have hε : 0 < ε := div_pos hδ hv_pos
    let c : ℝ := inner ℝ (z - q) v / ‖v‖ ^ 2 + ε
    have hc_nonneg : 0 ≤ c := by
      have h1 : 0 ≤ inner ℝ (z - q) v / ‖v‖ ^ 2 := div_nonneg hz_nonneg (sq_nonneg _)
      linarith
    let hε_pt : Vec d := z - c • v
    have hmem : hε_pt ∈ openHalfspace q v := by
      rw [mem_openHalfspace_iff]
      have hsub : hε_pt - q = (z - q) - c • v := by simp only [hε_pt]; abel
      rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hmul : c * ‖v‖ ^ 2 = inner ℝ (z - q) v + ε * ‖v‖ ^ 2 := by
        dsimp only [c]
        field_simp [hv_ne]
      rw [hmul]
      have : 0 < ε * ‖v‖ ^ 2 := by positivity
      linarith
    have hdist : dist z hε_pt = inner ℝ (z - q) v / ‖v‖ + δ := by
      rw [dist_eq_norm]
      have hsub : z - hε_pt = c • v := by simp only [hε_pt]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hc_nonneg]
      dsimp only [c, ε]
      field_simp [hv_ne]
    calc
      Metric.infDist z (openHalfspace q v) ≤ dist z hε_pt := Metric.infDist_le_dist_of_mem hmem
      _ = inner ℝ (z - q) v / ‖v‖ + δ := hdist
  · -- Lower bound via Cauchy–Schwarz.
    rw [Metric.le_infDist hHne]
    intro h hh
    rw [mem_openHalfspace_iff] at hh
    have hinner : inner ℝ (z - q) v < inner ℝ (z - h) v := by
      have hsub : inner ℝ (z - h) v = inner ℝ (z - q) v - inner ℝ (h - q) v := by
        rw [show z - h = (z - q) - (h - q) by abel, inner_sub_left]
      linarith
    have hcs : inner ℝ (z - h) v ≤ ‖z - h‖ * ‖v‖ := real_inner_le_norm (z - h) v
    rw [div_le_iff₀ hv_pos, dist_eq_norm]
    linarith

/-! ### Lemma `lem:halfspace:zone` (`main.tex:628-678`) -/

/-- **Lemma (`lem:halfspace:zone`, `main.tex:628-678`, per-round broadcasting-set form)**:
If every process places total weight at least `α > 0` on `M` at round `t`, and the open
half-space `H = openHalfspace q v` (`v ≠ 0`) is disjoint from `X(t)`, then every next-round
value `x_i(t + 1)` lies outside `H` and satisfies
`α * setDist (P_M(t)) H ≤ setDist (X(t + 1)) H`. -/
theorem halfspace_zone_of_subset {n d : ℕ} (hn : 0 < n) (E : AveragingExec n d) (t : ℕ)
    (M : Finset (Fin n)) {α : ℝ} (hα : 0 < α)
    (hM : ∀ i : Fin n, α ≤ ∑ j ∈ M, E.weight t i j)
    {q v : Vec d} (hv : v ≠ 0)
    (hdisj : Disjoint (E.valSet t) (openHalfspace q v)) :
    α * setDist (E.subsetPoly M t) (openHalfspace q v) ≤
      setDist (E.valSet (t + 1)) (openHalfspace q v) := by
  have hHne : (openHalfspace q v).Nonempty := openHalfspace_nonempty q hv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnotH : ∀ j : Fin n, E.val t j ∉ openHalfspace q v := fun j hmem ↦
    Set.disjoint_left.mp hdisj (E.val_mem_valSet t j) hmem
  have hinner_nonneg : ∀ j : Fin n, 0 ≤ inner ℝ (E.val t j - q) v := fun j ↦
    not_lt.mp (hnotH j)
  apply le_setDist_of_forall_singleton (E.valSet_nonempty hn (t + 1)) hHne
  rintro _ ⟨i, rfl⟩
  let S : ℝ := ∑ j ∈ M, E.weight t i j
  have hS_ge : α ≤ S := hM i
  have hS_pos : 0 < S := lt_of_lt_of_le hα hS_ge
  let xhat : Vec d := S⁻¹ • ∑ j ∈ M, E.weight t i j • E.val t j
  -- `xhat` is a convex combination of `{E.val t j | j ∈ M}`, so `xhat ∈ P_M(t)`.
  have hxhat_mem : xhat ∈ E.subsetPoly M t := by
    have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (s := E.subsetValSet M t) M
      (w := E.weight t i) (z := E.val t)
      (fun j _ ↦ E.weight_nonneg t i j)
      hS_pos
      (fun j hj ↦ ⟨j, hj, rfl⟩)
    rw [AveragingExec.subsetPoly_eq_convexHull]
    simpa [Finset.centerMass, xhat, S] using hcm
  -- Compute `⟪xhat - q, v⟫` and show `xhat ∉ H`.
  have hxhat_inner : S * inner ℝ (xhat - q) v =
      ∑ j ∈ M, E.weight t i j * inner ℝ (E.val t j - q) v := by
    have hsub : S • (xhat - q) = ∑ j ∈ M, E.weight t i j • (E.val t j - q) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rfl
    calc
      S * inner ℝ (xhat - q) v = inner ℝ (S • (xhat - q)) v := by
        rw [inner_smul_left, RCLike.conj_to_real]
      _ = inner ℝ (∑ j ∈ M, E.weight t i j • (E.val t j - q)) v := by rw [hsub]
      _ = ∑ j ∈ M, E.weight t i j * inner ℝ (E.val t j - q) v := by
        simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
  have hxhat_inner_nonneg : 0 ≤ inner ℝ (xhat - q) v := by
    have hsum_nonneg : 0 ≤ ∑ j ∈ M, E.weight t i j * inner ℝ (E.val t j - q) v :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (E.weight_nonneg t i j) (hinner_nonneg j)
    rw [← hxhat_inner] at hsum_nonneg
    exact nonneg_of_mul_nonneg_right hsum_nonneg hS_pos
  have hxhat_notH : xhat ∉ openHalfspace q v := not_lt.mpr hxhat_inner_nonneg
  -- Compute `⟪x_i(t + 1) - q, v⟫ ≥ α * ⟪xhat - q, v⟫`.
  have hnext_inner : α * inner ℝ (xhat - q) v ≤ inner ℝ (E.val (t + 1) i - q) v := by
    have hsub : E.val (t + 1) i - q = ∑ j : Fin n, E.weight t i j • (E.val t j - q) := by
      rw [AveragingExec.val_succ]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, E.weight_sum_one t i, one_smul]
    calc
      α * inner ℝ (xhat - q) v ≤ S * inner ℝ (xhat - q) v :=
        mul_le_mul_of_nonneg_right hS_ge hxhat_inner_nonneg
      _ = ∑ j ∈ M, E.weight t i j * inner ℝ (E.val t j - q) v := hxhat_inner
      _ ≤ ∑ j : Fin n, E.weight t i j * inner ℝ (E.val t j - q) v :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦
          mul_nonneg (E.weight_nonneg t i j) (hinner_nonneg j)
      _ = inner ℝ (E.val (t + 1) i - q) v := by
        rw [hsub]
        simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
  have hnext_notH : E.val (t + 1) i ∉ openHalfspace q v := by
    rw [mem_openHalfspace_iff, not_lt]
    exact le_trans (mul_nonneg hα.le hxhat_inner_nonneg) hnext_inner
  -- Convert both inner products into distances via `setDist_singleton_openHalfspace`.
  calc
    α * setDist (E.subsetPoly M t) (openHalfspace q v)
        ≤ α * setDist {xhat} (openHalfspace q v) :=
          mul_le_mul_of_nonneg_left (setDist_le_singleton_left hxhat_mem hHne) hα.le
    _ = α * (inner ℝ (xhat - q) v / ‖v‖) := by
          rw [setDist_singleton_openHalfspace hv hxhat_notH]
    _ = (α * inner ℝ (xhat - q) v) / ‖v‖ := by ring
    _ ≤ inner ℝ (E.val (t + 1) i - q) v / ‖v‖ :=
          div_le_div_of_nonneg_right hnext_inner hv_pos.le
    _ = setDist {E.val (t + 1) i} (openHalfspace q v) :=
          (setDist_singleton_openHalfspace hv hnext_notH).symm

/-- **Lemma (`lem:halfspace:zone`, `main.tex:628-678`)**:
In an averaging execution with minimum broadcasting weight `α > 0` for `k`-broadcasting sets
`M`, any open half-space `H` disjoint from `X(t)` satisfies
`setDist (X(t + 1)) H ≥ α * setDist (P_{M(t)}(t)) H`. -/
theorem halfspace_zone {n d k : ℕ} (hn : 0 < n) (E : AveragingExec n d)
    {M : ℕ → Finset (Fin n)} {α : ℝ} (hMBW : E.HasMinBroadcastWeight k M α) (t : ℕ)
    {q v : Vec d} (hv : v ≠ 0)
    (hdisj : Disjoint (E.valSet t) (openHalfspace q v)) :
    α * setDist (E.subsetPoly (M t) t) (openHalfspace q v) ≤
      setDist (E.valSet (t + 1)) (openHalfspace q v) :=
  halfspace_zone_of_subset hn E t (M t) hMBW.1 (hMBW.2.2 t) hv hdisj

end

end Papers.arxiv_2602_19121
