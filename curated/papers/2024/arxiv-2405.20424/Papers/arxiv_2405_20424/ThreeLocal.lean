module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Euclidean Maximum Matchings in the Plane---Local to Global", arXiv:2405.20424,
   https://arxiv.org/abs/2405.20424. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20424.Defs

import Papers.arxiv_2405_20424.BeregSixPoints
import Papers.arxiv_2405_20424.HexEquipartition
import Papers.arxiv_2405_20424.PlanarFractional
import Papers.arxiv_2405_20424.TwoLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Fingerhut's 6-Point Ellipse Theorem and Theorem 5 (`√3 / 2` Bound for 3-Local Matchings)

Formalizes the sharpened 3-local approximation theorem of Section 4 (`main.tex:214-230`) of
Biniaz, Maheshwari, and Smid (`arXiv:2405.20424`), proving Fingerhut's 6-point ellipse
intersection theorem unconditionally under standard Lean axioms (with no external axioms):

1. **Convex separation (`‖v‖²`-minimization)**: if three Fingerhut ellipses
   `E(a_i, b_i) = {c | dist c a_i + dist c b_i ≤ (2 / √3) * dist a_i b_i}` have empty common
   intersection, there exist convex weights `λ_0 + λ_1 + λ_2 = 1` and a uniform gap `δ' > 0`.
2. **Fingerhut's 6-point theorem** (`fingerhut_six_points_ellipses`): combining the smoothed
   6-cone hexagonal equipartition (`exists_approx_hex_fractional_matching`) with
   `fractional_six_matching_le` contradicts the positive gap `δ' > 0`.
3. **Theorem 5 (`\label{local3-thr-revisited}`, `three_local_max_approx_sqrt_three_div_two`,
   `muRatio_three_ge`)**: Helly's theorem applied to the convex Fingerhut ellipses of any
   `3`-local Euclidean maximum matching yields `√3 / 2 ≤ μ_3`.

## Main results

* `Papers.arxiv_2405_20424.fingerhut_three_edges_ellipses_inter`
* `Papers.arxiv_2405_20424.fingerhut_six_points_ellipses`
* `Papers.arxiv_2405_20424.three_local_max_approx_sqrt_three_div_two`
* `Papers.arxiv_2405_20424.muRatio_three_ge`
-/

public section

namespace Papers.arxiv_2405_20424

section ConvexSeparation

/-- Convex separation for three Fingerhut ellipses: if their common intersection is empty, there
exist convex weights `λ : Fin 3 → ℝ` (`0 ≤ λ i`, `∑ i, λ i = 1`) and a uniform gap `δ' > 0` such
that `∀ c : Plane, (2 / √3) * ∑ i, λ i * dist (a i) (b i) + δ' ≤
∑ i, λ i * (dist c (a i) + dist c (b i))`. -/
private lemma exists_weighted_ellipse_gap (a b : Fin 3 → Plane)
    (hempty : fingerhutEllipse (a 0) (b 0) ∩ fingerhutEllipse (a 1) (b 1) ∩
      fingerhutEllipse (a 2) (b 2) = ∅) :
    ∃ (lam : Fin 3 → ℝ) (δ : ℝ),
      (∀ i, 0 ≤ lam i) ∧ (lam 0 + lam 1 + lam 2 = 1) ∧ 0 < δ ∧
      ∀ c : Plane,
        (2 / Real.sqrt 3) * (lam 0 * dist (a 0) (b 0) + lam 1 * dist (a 1) (b 1) +
          lam 2 * dist (a 2) (b 2)) + δ ≤
        lam 0 * (dist c (a 0) + dist c (b 0)) +
        lam 1 * (dist c (a 1) + dist c (b 1)) +
        lam 2 * (dist c (a 2) + dist c (b 2)) := by
  let f : Fin 3 → Plane → ℝ := fun i c ↦
    dist c (a i) + dist c (b i) - (2 / Real.sqrt 3) * dist (a i) (b i)
  have hf_cont : ∀ i, Continuous (f i) := fun i ↦
    ((continuous_id.dist continuous_const).add (continuous_id.dist continuous_const)).sub
      continuous_const
  have hf_conv : ∀ i c₁ c₂ (t : ℝ), 0 ≤ t → t ≤ 1 →
      f i ((1 - t) • c₁ + t • c₂) ≤ (1 - t) * f i c₁ + t * f i c₂ := by
    intro i c₁ c₂ t ht0 ht1
    have hd : ∀ q : Plane, dist ((1 - t) • c₁ + t • c₂) q ≤
        (1 - t) * dist c₁ q + t * dist c₂ q := fun q ↦ by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have hrew : (1 - t) • c₁ + t • c₂ - q = (1 - t) • (c₁ - q) + t • (c₂ - q) := by module
      rw [hrew]
      have h := norm_add_le ((1 - t) • (c₁ - q)) (t • (c₂ - q))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg ht0] at h
      exact h
    dsimp [f]; linarith [hd (a i), hd (b i)]
  let K : Set (Fin 3 → ℝ) := {v | ∃ c : Plane, ∀ i : Fin 3, f i c ≤ v i}
  have h0_not_K : (0 : Fin 3 → ℝ) ∉ K := by
    rintro ⟨c, hc⟩
    have hmem : ∀ i : Fin 3, c ∈ fingerhutEllipse (a i) (b i) := fun i ↦ by
      rw [mem_fingerhutEllipse_iff]; dsimp [f] at hc; have := hc i; simp at this; linarith
    have hin : c ∈ fingerhutEllipse (a 0) (b 0) ∩ fingerhutEllipse (a 1) (b 1) ∩
        fingerhutEllipse (a 2) (b 2) := ⟨⟨hmem 0, hmem 1⟩, hmem 2⟩
    rw [hempty] at hin; exact hin
  have hK_conv : ∀ v w : Fin 3 → ℝ, v ∈ K → w ∈ K → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (fun i ↦ (1 - t) * v i + t * w i) ∈ K := by
    rintro v w ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ t ht0 ht1
    refine ⟨(1 - t) • c₁ + t • c₂, fun i ↦ ?_⟩
    exact le_trans (hf_conv i c₁ c₂ t ht0 ht1)
      (add_le_add (mul_le_mul_of_nonneg_left (hc₁ i) (by linarith))
        (mul_le_mul_of_nonneg_left (hc₂ i) ht0))
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro u v hu huv
    choose c hc using hu
    have hlim0 : Filter.Tendsto (fun n ↦ u n 0) Filter.atTop (nhds (v 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp huv
    have hbdd : ∃ M : ℝ, ∀ n, u n 0 ≤ M := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim0) 1 one_pos
      let M0 := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        (fun n ↦ u n 0)
      refine ⟨max M0 (v 0 + 1), fun n ↦ ?_⟩
      by_cases hn : n ≤ N
      · exact le_trans (Finset.le_sup' (fun k ↦ u k 0) (Finset.mem_range.mpr (by omega)))
          (le_max_left _ _)
      · have h := hN n (by omega); rw [Real.dist_eq] at h
        exact le_trans (by linarith [(abs_lt.mp h).2]) (le_max_right _ _)
    obtain ⟨M, hM⟩ := hbdd
    let R : ℝ := max 0 (M + (2 / Real.sqrt 3) * dist (a 0) (b 0))
    have hc_ball : ∀ n, c n ∈ Metric.closedBall (a 0) R := fun n ↦ by
      rw [Metric.mem_closedBall]
      have h0 := hc n 0; dsimp [f] at h0
      exact le_trans (by linarith [dist_nonneg (x := c n) (y := b 0), hM n]) (le_max_right _ _)
    obtain ⟨c0, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (a 0) R).tendsto_subseq hc_ball
    refine ⟨c0, fun i ↦ ?_⟩
    have hfi_lim : Filter.Tendsto (fun n ↦ f i (c (φ n))) Filter.atTop (nhds (f i c0)) :=
      (hf_cont i).continuousAt.tendsto.comp hφ_lim
    have hvi_lim : Filter.Tendsto (fun n ↦ u (φ n) i) Filter.atTop (nhds (v i)) :=
      ((continuous_apply i).continuousAt.tendsto.comp huv).comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hfi_lim hvi_lim (Filter.Eventually.of_forall fun n ↦ hc (φ n) i)
  -- Minimize `Q v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2` on `K`.
  let Q : (Fin 3 → ℝ) → ℝ := fun v ↦ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  have hQ_cont : Continuous Q :=
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2)
  let v0 : Fin 3 → ℝ := fun i ↦ f i 0
  have hv0_K : v0 ∈ K := ⟨0, fun _ ↦ le_rfl⟩
  let R : ℝ := Real.sqrt (Q v0)
  have hQ_nn : ∀ v, 0 ≤ Q v := fun v ↦ by dsimp [Q]; positivity
  let Box : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hBox_cpt : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_cpt : IsCompact (K ∩ Box) := hBox_cpt.inter_left hK_closed
  have hv0_S : v0 ∈ K ∩ Box := by
    refine ⟨hv0_K, fun i _ ↦ ?_⟩
    have hsq : v0 i ^ 2 ≤ Q v0 := by
      fin_cases i <;> dsimp [Q] <;> nlinarith [sq_nonneg (v0 0), sq_nonneg (v0 1), sq_nonneg (v0 2)]
    have habs : |v0 i| ≤ R := by
      dsimp [R]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    exact abs_le.mp habs
  obtain ⟨vstar, hvstar_S, hvstar_min⟩ := hS_cpt.exists_isMinOn ⟨v0, hv0_S⟩ hQ_cont.continuousOn
  have hvstar_K : vstar ∈ K := hvstar_S.1
  have hvstar_global : ∀ w ∈ K, Q vstar ≤ Q w := fun w hwK ↦ by
    by_cases hle : Q w ≤ Q v0
    · have hwBox : w ∈ Box := fun i _ ↦ by
        have hsq : w i ^ 2 ≤ Q v0 := by
          have : w i ^ 2 ≤ Q w := by
            fin_cases i <;> dsimp [Q] <;>
              nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
          linarith
        have habs : |w i| ≤ R := by
          dsimp [R]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        exact abs_le.mp habs
      exact hvstar_min ⟨hwK, hwBox⟩
    · exact le_trans (hvstar_min hv0_S) (le_of_not_ge hle)
  have hQv_pos : 0 < Q vstar := by
    refine lt_of_le_of_ne (hQ_nn vstar) fun h0 ↦ h0_not_K ?_
    have heq : vstar = 0 := by
      ext i
      fin_cases i <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
        dsimp [Q] at h0 <;>
        nlinarith [sq_nonneg (vstar 0), sq_nonneg (vstar 1), sq_nonneg (vstar 2)]
    rwa [← heq]
  have hvstar_nn : ∀ i : Fin 3, 0 ≤ vstar i := by
    intro i
    by_contra hlt; push Not at hlt
    let t := -vstar i
    have ht_pos : 0 < t := by dsimp [t]; linarith
    let w : Fin 3 → ℝ := Function.update vstar i (vstar i + t)
    have hwK : w ∈ K := by
      obtain ⟨c, hc⟩ := hvstar_K
      refine ⟨c, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp only [w, Function.update_self]; linarith [hc j]
      · simp only [w, Function.update_of_ne hj]; exact hc j
    have hle := hvstar_global w hwK
    fin_cases i <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlt hle <;>
      simp [Q, w, t] at hle <;> nlinarith
  have hsep : ∀ w ∈ K, Q vstar ≤ vstar 0 * w 0 + vstar 1 * w 1 + vstar 2 * w 2 := by
    intro w hwK
    by_contra hlt; push Not at hlt
    set D := Q vstar - (vstar 0 * w 0 + vstar 1 * w 1 + vstar 2 * w 2)
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let E := (w 0 - vstar 0) ^ 2 + (w 1 - vstar 1) ^ 2 + (w 2 - vstar 2) ^ 2
    have hE_nn : 0 ≤ E := by dsimp [E]; positivity
    let t := min 1 (D / (E + 1))
    have ht0 : 0 < t := lt_min one_pos (div_pos hD_pos (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htE : t * E < 2 * D := by
      have hle : t ≤ D / (E + 1) := min_le_right _ _
      have hmul : t * (E + 1) ≤ D := (le_div_iff₀ (by linarith)).mp hle
      nlinarith
    let u : Fin 3 → ℝ := fun i ↦ (1 - t) * vstar i + t * w i
    have huK : u ∈ K := hK_conv vstar w hvstar_K hwK t ht0.le ht1
    have hmin := hvstar_global u huK
    have hexp : Q u - Q vstar = t ^ 2 * E - 2 * t * D := by
      dsimp [Q, u, E, D]; ring
    nlinarith
  let Ssum : ℝ := vstar 0 + vstar 1 + vstar 2
  have hSsum_pos : 0 < Ssum := by
    have h0 := hvstar_nn 0; have h1 := hvstar_nn 1; have h2 := hvstar_nn 2
    by_contra hle; push Not at hle
    have z0 : vstar 0 = 0 := by dsimp [Ssum] at hle; linarith
    have z1 : vstar 1 = 0 := by dsimp [Ssum] at hle; linarith
    have z2 : vstar 2 = 0 := by dsimp [Ssum] at hle; linarith
    dsimp [Q] at hQv_pos; rw [z0, z1, z2] at hQv_pos; norm_num at hQv_pos
  refine ⟨fun i ↦ vstar i / Ssum, Q vstar / Ssum,
    fun i ↦ div_nonneg (hvstar_nn i) hSsum_pos.le,
    by rw [← add_div, ← add_div, div_self hSsum_pos.ne'], div_pos hQv_pos hSsum_pos, fun c ↦ ?_⟩
  have hfc_K : (fun i ↦ f i c) ∈ K := ⟨c, fun _ ↦ le_rfl⟩
  have hsc := hsep (fun i ↦ f i c) hfc_K
  have hdiv := div_le_div_of_nonneg_right hsc hSsum_pos.le
  dsimp [f] at hdiv
  field_simp [hSsum_pos.ne'] at hdiv ⊢
  linarith

end ConvexSeparation

section FingerhutAndTheorem5

/-- Fingerhut's 6-point ellipse theorem (3-edge form): if `{(a 0, b 0), (a 1, b 1), (a 2, b 2)}`
is a maximum Euclidean matching of the six planar points, then the three Fingerhut ellipses
`{c | dist c (a i) + dist c (b i) ≤ (2 / √3) * dist (a i) (b i)}` have a nonempty common
intersection. -/
theorem fingerhut_three_edges_ellipses_inter (a b : Fin 3 → Plane)
    (hmax : ∀ f : Equiv.Perm (Fin 6),
      let p : Fin 6 → Plane := fun i ↦ match i with
        | 0 => a 0 | 1 => b 0 | 2 => a 1 | 3 => b 1 | 4 => a 2 | 5 => b 2
      dist (p (f 0)) (p (f 1)) + dist (p (f 2)) (p (f 3)) + dist (p (f 4)) (p (f 5)) ≤
      dist (a 0) (b 0) + dist (a 1) (b 1) + dist (a 2) (b 2)) :
    (fingerhutEllipse (a 0) (b 0) ∩ fingerhutEllipse (a 1) (b 1) ∩
      fingerhutEllipse (a 2) (b 2)).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨lam, δ, hlam_nn, hlam_sum, hδ_pos, hgap⟩ := exists_weighted_ellipse_gap a b hemp
  let p : Fin 6 → Plane := fun i ↦ match i with
    | 0 => a 0 | 1 => b 0 | 2 => a 1 | 3 => b 1 | 4 => a 2 | 5 => b 2
  let w : Fin 6 → ℝ := fun i ↦ match i with
    | 0 => lam 0 | 1 => lam 0 | 2 => lam 1 | 3 => lam 1 | 4 => lam 2 | 5 => lam 2
  have hw_nn : ∀ u, 0 ≤ w u := fun u ↦ by fin_cases u <;> exact hlam_nn _
  have hw_sum : ∑ u : Fin 6, w u = 2 := by simp [Fin.sum_univ_six, w]; linarith
  let ε : ℝ := (Real.sqrt 3 / 2) * δ / 6
  have hε_pos : 0 < ε := by positivity
  obtain ⟨O, x, hx_nn, hx_sym, hx_row, hlow⟩ :=
    exists_approx_hex_fractional_matching p w hw_nn hw_sum hε_pos
  have hup := fractional_six_matching_le p hmax x hx_nn hx_sym
    (by rw [hx_row 0, hx_row 1]) (by rw [hx_row 2, hx_row 3]) (by rw [hx_row 4, hx_row 5])
  rw [hx_row 0, hx_row 2, hx_row 4] at hup
  have hgapO := hgap O
  have hsum_w : ∑ u : Fin 6, w u * dist (p u) O =
      lam 0 * (dist O (a 0) + dist O (b 0)) +
      lam 1 * (dist O (a 1) + dist O (b 1)) +
      lam 2 * (dist O (a 2) + dist O (b 2)) := by
    simp only [Fin.sum_univ_six, w, p]
    rw [dist_comm (a 0) O, dist_comm (b 0) O, dist_comm (a 1) O, dist_comm (b 1) O,
      dist_comm (a 2) O, dist_comm (b 2) O]
    ring
  rw [hsum_w] at hlow
  have hsq3 : Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 := by
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]
  have hmul_gap :
      (lam 0 * dist (a 0) (b 0) + lam 1 * dist (a 1) (b 1) + lam 2 * dist (a 2) (b 2)) +
        (Real.sqrt 3 / 2) * δ ≤
      (Real.sqrt 3 / 2) *
        (lam 0 * (dist O (a 0) + dist O (b 0)) +
         lam 1 * (dist O (a 1) + dist O (b 1)) +
         lam 2 * (dist O (a 2) + dist O (b 2))) := by
    have hm := mul_le_mul_of_nonneg_left hgapO (show 0 ≤ Real.sqrt 3 / 2 by positivity)
    rw [mul_add, ← mul_assoc, hsq3, one_mul] at hm; exact hm
  dsimp [w, p, ε] at hup hlow
  have hpos : 0 < (Real.sqrt 3 / 2) * δ := by positivity
  linarith

/-- **Fingerhut's 6-point ellipse theorem (`main.tex:216-225`)**: For any maximum Euclidean
matching `M` of any 6-point planar set `P`, the ellipses
`E(p, M p) = {c | dist c p + dist c (M p) ≤ (2 / √3) * dist p (M p)}` have a nonempty common
intersection. -/
theorem fingerhut_six_points_ellipses {P : Finset Plane} (hP : P.card = 6)
    {M : TauCeti.PerfectMatching P} (hM : IsGlobalMaxMatching (euclideanWeight P) M) :
    (⋂ p : P, fingerhutEllipse p.1 (M.val p).1).Nonempty := by
  classical
  obtain ⟨a, b, hMab, hcov, _, _, _⟩ := six_point_max_matching_edges hP hM
  let f : Fin 6 → P := fun i ↦ match i with
    | 0 => a 0 | 1 => b 0 | 2 => a 1 | 3 => b 1 | 4 => a 2 | 5 => b 2
  have hf_surj : Function.Surjective f := fun p ↦ by
    obtain ⟨i, rfl | rfl⟩ := hcov p
    · fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
    · fin_cases i
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
  have hcard : Fintype.card P = 6 := by rw [Fintype.card_coe, hP]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, by rw [Fintype.card_fin, hcard]⟩
  let e : Fin 6 ≃ P := Equiv.ofBijective f hf_bij
  have hsumM : ∑ p : P, dist p.1 (M.val p).1 =
      2 * (dist (a 0).1 (b 0).1 + dist (a 1).1 (b 1).1 + dist (a 2).1 (b 2).1) := by
    rw [← Fintype.sum_equiv e (fun i ↦ dist (f i).1 (M.val (f i)).1) _ (fun _ ↦ rfl)]
    rw [Fin.sum_univ_six]; dsimp [f]
    have hb0 : M.val (b 0) = a 0 := by rw [← hMab 0, M.apply_apply]
    have hb1 : M.val (b 1) = a 1 := by rw [← hMab 1, M.apply_apply]
    have hb2 : M.val (b 2) = a 2 := by rw [← hMab 2, M.apply_apply]
    rw [hMab 0, hMab 1, hMab 2, hb0, hb1, hb2, dist_comm (b 0).1, dist_comm (b 1).1,
      dist_comm (b 2).1]; ring
  have hmax_perm : ∀ σ : Equiv.Perm (Fin 6),
      let p : Fin 6 → Plane := fun i ↦ match i with
        | 0 => (a 0).1 | 1 => (b 0).1 | 2 => (a 1).1 | 3 => (b 1).1 | 4 => (a 2).1 | 5 => (b 2).1
      dist (p (σ 0)) (p (σ 1)) + dist (p (σ 2)) (p (σ 3)) + dist (p (σ 4)) (p (σ 5)) ≤
      dist (a 0).1 (b 0).1 + dist (a 1).1 (b 1).1 + dist (a 2).1 (b 2).1 := by
    intro σ
    let m0 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5
    have hm0_vals : m0 0 = 1 ∧ m0 1 = 0 ∧ m0 2 = 3 ∧ m0 3 = 2 ∧ m0 4 = 5 ∧ m0 5 = 4 := by
      simp [m0, Equiv.swap_apply_def]
    have hm0_inv : Function.Involutive m0 := fun i ↦ by fin_cases i <;> simp [hm0_vals]
    have hm0_ne : ∀ i : Fin 6, m0 i ≠ i := fun i ↦ by fin_cases i <;> simp [hm0_vals]
    let g : Fin 6 → Fin 6 := fun i ↦ σ (m0 (σ.symm i))
    let N : TauCeti.PerfectMatching P :=
      TauCeti.PerfectMatching.ofInvolutive (f := fun q ↦ e (g (e.symm q)))
        (fun q ↦ by simp [g, hm0_inv (σ.symm (e.symm q))])
        (fun q h ↦ hm0_ne (σ.symm (e.symm q)) (σ.injective (e.injective (by simpa [g] using h))))
    have hNval : ∀ i : Fin 6, N.val (e i) = e (g i) := fun i ↦ by
      have h := TauCeti.PerfectMatching.ofInvolutive_apply (f := fun q ↦ e (g (e.symm q)))
        (fun q ↦ by simp [g, hm0_inv (σ.symm (e.symm q))])
        (fun q h ↦ hm0_ne (σ.symm (e.symm q)) (σ.injective (e.injective (by simpa [g] using h))))
        (e i)
      simpa [N] using h
    have hle := (isGlobalMaxMatching_iff.mp hM) N
    rw [matchingWeight_eq, matchingWeight_eq] at hle; simp only [euclideanWeight_eq] at hle
    have hsumN : ∑ q : P, dist q.1 (N.val q).1 =
        2 * (dist (f (σ 0)).1 (f (σ 1)).1 + dist (f (σ 2)).1 (f (σ 3)).1 +
          dist (f (σ 4)).1 (f (σ 5)).1) := by
      rw [← Fintype.sum_equiv e (fun i ↦ dist (f i).1 (f (g i)).1) _ (fun i ↦ by rw [hNval]; rfl)]
      rw [← Equiv.sum_comp σ (fun i ↦ dist (f i).1 (f (g i)).1)]
      simp only [Fin.sum_univ_six, g, Equiv.symm_apply_apply, hm0_vals]
      rw [dist_comm (f (σ 1)).1, dist_comm (f (σ 3)).1, dist_comm (f (σ 5)).1]; ring
    have hfeq : ∀ i : Fin 6, (f i).1 = match i with
        | 0 => (a 0).1 | 1 => (b 0).1 | 2 => (a 1).1 | 3 => (b 1).1 | 4 => (a 2).1 | 5 => (b 2).1 :=
      fun i ↦ by fin_cases i <;> rfl
    simp only [hfeq] at hsumN
    linarith
  obtain ⟨c, ⟨hc0, hc1⟩, hc2⟩ :=
    fingerhut_three_edges_ellipses_inter (fun i ↦ (a i).1) (fun i ↦ (b i).1) hmax_perm
  refine ⟨c, Set.mem_iInter.mpr fun p ↦ ?_⟩
  obtain ⟨i, rfl | rfl⟩ := hcov p
  · rw [hMab i]; fin_cases i <;> first | exact hc0 | exact hc1 | exact hc2
  · have hMba : M.val (b i) = a i := by rw [← hMab i, M.apply_apply]
    rw [hMba, fingerhutEllipse_comm]; fin_cases i <;> first | exact hc0 | exact hc1 | exact hc2

/-- **Theorem 5 (`\label{local3-thr-revisited}`, `main.tex:227-230`)**: Every `3`-local Euclidean
maximum matching is a `(√3 / 2)`-approximation of any global Euclidean maximum matching (in fact,
of any perfect matching on the same point set). -/
theorem three_local_max_approx_sqrt_three_div_two {P : Finset Plane}
    {M Mstar : TauCeti.PerfectMatching P}
    (hM : IsKLocalMaxMatching (euclideanWeight P) 3 M) :
    (Real.sqrt 3 / 2) * euclideanMatchingWeight Mstar ≤ euclideanMatchingWeight M := by
  have hM' := isKLocalMaxMatching_iff.mp hM
  have htriple : ∀ p q r : P,
      (fingerhutEllipse p.1 (M.val p).1 ∩ fingerhutEllipse q.1 (M.val q).1 ∩
        fingerhutEllipse r.1 (M.val r).1).Nonempty := by
    intro p q r
    obtain ⟨S, hSinv, hScard, hpS, hqS, hrS⟩ :=
      exists_six_invariant_superset (M := M) (by omega) p q r
    have hmaxS := hM'.2 S hSinv hScard
    obtain ⟨Q, MQ, hQcard, hMQmax, hmatch⟩ := transport_six_invariant_subset hSinv hScard hmaxS
    obtain ⟨c, hc⟩ := fingerhut_six_points_ellipses hQcard hMQmax
    obtain ⟨qp, hqp1, hqp2⟩ := hmatch ⟨p, hpS⟩
    obtain ⟨qq, hqq1, hqq2⟩ := hmatch ⟨q, hqS⟩
    obtain ⟨qr, hqr1, hqr2⟩ := hmatch ⟨r, hrS⟩
    refine ⟨c, ⟨?_, ?_⟩, ?_⟩
    · have h := Set.mem_iInter.mp hc qp; rwa [hqp1, hqp2] at h
    · have h := Set.mem_iInter.mp hc qq; rwa [hqq1, hqq2] at h
    · have h := Set.mem_iInter.mp hc qr; rwa [hqr1, hqr2] at h
  obtain ⟨c, hc⟩ := helly_plane_triples (s := (Finset.univ : Finset P))
    (fun p _ ↦ convex_fingerhutEllipse p.1 (M.val p).1) (fun p _ q _ r _ ↦ htriple p q r)
  have hbound : ∀ p : P,
      dist c p.1 + dist c (M.val p).1 ≤ (2 / Real.sqrt 3) * dist p.1 (M.val p).1 := fun p ↦ by
    have hmem := Set.mem_iInter₂.mp hc p (Finset.mem_univ p)
    rwa [mem_fingerhutEllipse_iff] at hmem
  have hres := approx_of_common_center_bound (Mstar := Mstar) (α := 2 / Real.sqrt 3)
    (by positivity) hbound
  have hinv : (2 / Real.sqrt 3)⁻¹ = Real.sqrt 3 / 2 := by rw [inv_div]
  rwa [hinv] at hres

/-- Corollary of Theorem 5: the universal `3`-local Euclidean approximation ratio satisfies
`√3 / 2 ≤ μ_3`. -/
theorem muRatio_three_ge : Real.sqrt 3 / 2 ≤ muRatio 3 :=
  le_muRatio_of_forall (by norm_num) fun _ _ Mstar hM _ ↦
    three_local_max_approx_sqrt_three_div_two (Mstar := Mstar) hM

end FingerhutAndTheorem5

end Papers.arxiv_2405_20424
