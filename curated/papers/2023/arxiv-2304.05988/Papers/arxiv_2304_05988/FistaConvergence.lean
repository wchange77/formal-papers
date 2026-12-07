module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipa Valdeira, Cláudia Soares, João
   Gomes, "Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from
   Ranges, Bearings and Velocity measurements", arXiv:2304.05988v2,
   https://arxiv.org/abs/2304.05988v2, DOI: https://doi.org/10.1016/j.sigpro.2024.109471. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05988.SpectralBound
public import Papers.arxiv_2304_05988.DistributedFista
public import PaperLib.Analysis.Variational.DirectMethod

/-!
# Coercivity, Minimizer Existence, and $O(1/k^2)$ FISTA Convergence

Global minimizer existence for the dynamic range-bearing-velocity convex relaxation on
`dynConstraintSet` via Tonelli's direct method under anchor reachability, together with primal
iterate feasibility and $O(1/k^2)$ convergence guarantees for centralized and distributed FISTA,
formalizing Section 3.1 and Section 4 of Filipa Valdeira, Cláudia Soares, and João Gomes,
*Parameter-free Maximum Likelihood Localization of a Network of Moving Agents from Ranges,
Bearings and Velocity measurements* (`ML_DynRangeBearing.tex`,
`arXiv:2304.05988v2`).

## Main declarations

- **Norm coercivity and global minimizer existence (Tonelli direct method)**:
  `Papers.arxiv_2304_05988.isNormCoerciveOn_quadObj_dynConstraintSet`,
  `Papers.arxiv_2304_05988.isNormCoerciveOn_quadObj_dynConstraintSet_of_connected`,
  `Papers.arxiv_2304_05988.exists_isMinOn_quadObj_dynConstraintSet`,
  `Papers.arxiv_2304_05988.exists_isMinOn_quadObj_dynConstraintSet_of_connected`,
  `Papers.arxiv_2304_05988.isLeast_dynRelaxObj_feasible_of_isMinOn`,
  `Papers.arxiv_2304_05988.sInf_dynRelaxObj_feasible_eq_of_isMinOn`,
  `Papers.arxiv_2304_05988.exists_isMinOn_dynRelaxObj_feasible`.
- **Feasibility and $O(1/k^2)$ FISTA convergence rates**:
  `Papers.arxiv_2304_05988.fistaX_mem_dynConstraintSet`,
  `Papers.arxiv_2304_05988.distFistaX_mem_dynConstraintSet`,
  `Papers.arxiv_2304_05988.isDynFeasible_distFistaX`,
  `Papers.arxiv_2304_05988.quadObj_fista_chambolleDossal_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2304_05988.quadObj_fista_chambolleDossal_le`,
  `Papers.arxiv_2304_05988.quadObj_fista_nesterovWeight_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2304_05988.quadObj_fista_nesterovWeight_le`,
  `Papers.arxiv_2304_05988.quadObj_distFista_le_of_hasLipschitzGrad`,
  `Papers.arxiv_2304_05988.quadObj_distFista_le`,
  `Papers.arxiv_2304_05988.dynRelaxObj_distFista_convergence`,
  `Papers.arxiv_2304_05988.dynRelaxObj_distFista_convergence_networkBounds`.

## Source correspondence

From `ML_DynRangeBearing.tex`:
- Section 3.1 (`\label{eq:ref_quad}`, Eqs. (14)–(15), lines 281–310):
  `isNormCoerciveOn_quadObj_dynConstraintSet`, `exists_isMinOn_quadObj_dynConstraintSet`,
  `isLeast_dynRelaxObj_feasible_of_isMinOn`, `exists_isMinOn_dynRelaxObj_feasible`.
- Section 4 (`\label{prob:FISTA}`, Eqs. (16)–(18), lines 315–360):
  `fistaX_mem_dynConstraintSet`, `distFistaX_mem_dynConstraintSet`,
  `quadObj_fista_chambolleDossal_le`, `quadObj_fista_nesterovWeight_le`,
  `quadObj_distFista_le`, `dynRelaxObj_distFista_convergence`.

## Formalization notes

- None beyond the upstream `anchorConstEnergy` offset in Eq. (15) `\eqref{Final_Formulation_Z}`
  and the Algorithm 1 momentum typo in Eq. (17) `\eqref{eq:fista_method}` vs. `\eqref{alg:ALG1}`
  documented in `CompositeObjective.lean` and `DistributedFista.lean`;
  `dynRelaxObj_distFista_convergence` records `quadObj N D zStar + anchorConstEnergy N = sInf ...`
  explicitly and establishes the $O(1/k^2)$ rate for the Chambolle–Dossal sequence `distFistaX`.
-/

public section

namespace Papers.arxiv_2304_05988

open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

/-! ### Norm coercivity and existence of global minimizers via Tonelli's direct method -/

section Existence

variable {V K : Type*} {p T : ℕ}

private lemma abs_mul_inner_smul_le (A : ℝ) (u v : EuclideanSpace ℝ (Fin p)) (r R : ℝ)
    (hv : ‖v‖ ≤ R) : |A * ⟪u, r • v⟫_ℝ| ≤ |A| * ‖u‖ * |r| * R := by
  rw [abs_mul, real_inner_smul_right, abs_mul]
  calc |A| * (|r| * |⟪u, v⟫_ℝ|) ≤ |A| * (|r| * (‖u‖ * ‖v‖)) := by
        gcongr; exact abs_real_inner_le_norm u v
    _ ≤ |A| * (|r| * (‖u‖ * R)) := by gcongr
    _ = |A| * ‖u‖ * |r| * R := by ring

private lemma dynDistObj_le_of_quadObj_le [Fintype V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Fintype (Arc D)] (t : ℝ) :
    ∃ B : ℝ, ∀ z : ZVec V N.anchorRange D p T,
      z ∈ dynConstraintSet N D → quadObj N D z ≤ t →
        dynDistObj N D (zX z) (zY z) (zW z) ≤ B := by
  classical
  let Cang : ℝ :=
    (∑ e : Arc D, ∑ τ : Fin T,
      |N.bearingConc τ e.1.1 e.1.2| * ‖N.bearingDir τ e.1.1 e.1.2‖ *
        |(N.distMeas τ e.1.1 e.1.2)⁻¹| * |N.distMeas τ e.1.1 e.1.2|) +
    ∑ ik : AnchorPair N.anchorRange, ∑ τ : Fin T,
      |N.anchorConc τ ik.1 ik.2.1| * ‖N.anchorDir τ ik.1 ik.2.1‖ *
        |(N.anchorDistMeas τ ik.1 ik.2.1)⁻¹| * |N.anchorDistMeas τ ik.1 ik.2.1|
  let Cvel : ℝ := ∑ k : Fin (T - 1), ∑ i : V,
    |N.velConc k i| * ‖N.velDir k i‖ * |(N.velSpeed k i * N.deltaT)⁻¹| *
      |N.velSpeed k i * N.deltaT|
  refine ⟨t + anchorConstEnergy N + Cang + Cvel, fun z hz hqt ↦ ?_⟩
  rw [mem_dynConstraintSet_iff, isDynFeasible_iff] at hz
  have hrel : dynRelaxObj N D (zX z) (zY z) (zW z) (zS z) ≤ t + anchorConstEnergy N := by
    have heq := dynRelaxObj_eq_quadObj_add N D (zX z) (zY z) (zW z) (zS z)
    rw [mkZ_zX_zY_zW_zS z] at heq
    linarith
  have hang : -dynAngObj N D (zY z) (zW z) ≤ Cang := by
    rw [dynAngObj_eq_sum, neg_neg]
    refine add_le_add
      (Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_)
      (Finset.sum_le_sum fun ik _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_)
    · by_cases h : N.bearingGraph.Adj e.1.1 e.1.2
      · simp only [h, ↓reduceIte]
        exact (le_abs_self _).trans
          (abs_mul_inner_smul_le _ _ _ _ _ ((hz.1 τ e).trans (le_abs_self _)))
      · simp only [h, ↓reduceIte]; positivity
    · by_cases h : ik.2.1 ∈ N.anchorBearing ik.1
      · simp only [h, ↓reduceIte]
        exact (le_abs_self _).trans
          (abs_mul_inner_smul_le _ _ _ _ _ ((hz.2.1 τ ik).trans (le_abs_self _)))
      · simp only [h, ↓reduceIte]; positivity
  have hvel_lin : (∑ k : Fin (T - 1), ∑ i : V,
      N.velConc k i * ⟪N.velDir k i, (N.velSpeed k i * N.deltaT)⁻¹ • zS z k i⟫_ℝ) ≤ Cvel :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
      (le_abs_self _).trans (abs_mul_inner_smul_le _ _ _ _ _ ((hz.2.2 k i).trans (le_abs_self _)))
  have hvel_sq : 0 ≤ ∑ k : Fin (T - 1), ∑ i : V,
      ‖zX z (stepCurr k) i - zX z (stepPrev k) i - zS z k i‖ ^ 2 / (2 * N.velStd k i ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [dynRelaxObj_def, dynVelObj_def] at hrel
  linarith

private lemma exists_norm_zX_le_of_nonempty_anchor [Fintype V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Finite (Arc D)] {S : Set (ZVec V N.anchorRange D p T)} {B : ℝ}
    (hdist : ∀ z ∈ S, dynDistObj N D (zX z) (zY z) (zW z) ≤ B)
    (hfeas : ∀ z ∈ S, z ∈ dynConstraintSet N D)
    (τ : Fin T) {i₀ : V} (hanc : (N.anchorRange i₀).Nonempty) :
    ∃ M : ℝ, ∀ z ∈ S, ‖zX z τ i₀‖ ≤ M := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite (Arc D)
  obtain ⟨k₀, hk₀⟩ := hanc
  let ik₀ : AnchorPair N.anchorRange := ⟨i₀, ⟨k₀, hk₀⟩⟩
  refine ⟨Real.sqrt (B * (2 * N.anchorStd τ i₀ k₀ ^ 2)) + ‖N.anchorPos τ k₀‖ +
    N.anchorDistMeas τ i₀ k₀, fun z hz ↦ ?_⟩
  have hB : dynDistObj N D (zX z) (zY z) (zW z) ≤ B := hdist z hz
  have hzW : ‖zW z τ ik₀‖ ≤ N.anchorDistMeas τ i₀ k₀ :=
    ((isDynFeasible_iff.mp (mem_dynConstraintSet_iff.mp (hfeas z hz))).2.1 τ ik₀)
  have hterm : ‖zX z τ i₀ - N.anchorPos τ k₀ - zW z τ ik₀‖ ^ 2 /
      (2 * N.anchorStd τ i₀ k₀ ^ 2) ≤ B := by
    rw [dynDistObj_eq_sum] at hB
    have hnn1 : 0 ≤ ∑ e : Arc D, ∑ τ' : Fin T,
        ‖zX z τ' e.1.1 - zX z τ' e.1.2 - zY z τ' e‖ ^ 2 /
          (2 * N.rangeStd τ' e.1.1 e.1.2 ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_ik : (∑ τ' : Fin T, ‖zX z τ' i₀ - N.anchorPos τ' k₀ - zW z τ' ik₀‖ ^ 2 /
        (2 * N.anchorStd τ' i₀ k₀ ^ 2)) ≤ B :=
      (Finset.single_le_sum (f := fun ik : AnchorPair N.anchorRange ↦
          ∑ τ' : Fin T, ‖zX z τ' ik.1 - N.anchorPos τ' ik.2.1 - zW z τ' ik‖ ^ 2 /
            (2 * N.anchorStd τ' ik.1 ik.2.1 ^ 2))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ ik₀)).trans
        (by linarith)
    exact (Finset.single_le_sum (f := fun τ' : Fin T ↦
        ‖zX z τ' i₀ - N.anchorPos τ' k₀ - zW z τ' ik₀‖ ^ 2 / (2 * N.anchorStd τ' i₀ k₀ ^ 2))
      (fun _ _ ↦ by positivity) (Finset.mem_univ τ)).trans hsum_ik
  have hstd_pos : 0 < 2 * N.anchorStd τ i₀ k₀ ^ 2 := by
    have := N.anchorStd_pos τ hk₀; positivity
  have hres : ‖zX z τ i₀ - N.anchorPos τ k₀ - zW z τ ik₀‖ ≤
      Real.sqrt (B * (2 * N.anchorStd τ i₀ k₀ ^ 2)) :=
    Real.le_sqrt_of_sq_le ((div_le_iff₀ hstd_pos).mp hterm)
  have hdecomp : zX z τ i₀ =
      (zX z τ i₀ - N.anchorPos τ k₀ - zW z τ ik₀) + N.anchorPos τ k₀ + zW z τ ik₀ := by abel
  calc ‖zX z τ i₀‖
      ≤ ‖zX z τ i₀ - N.anchorPos τ k₀ - zW z τ ik₀ + N.anchorPos τ k₀‖ + ‖zW z τ ik₀‖ :=
        (congrArg norm hdecomp).trans_le (norm_add_le _ _)
    _ ≤ ‖zX z τ i₀ - N.anchorPos τ k₀ - zW z τ ik₀‖ + ‖N.anchorPos τ k₀‖ + ‖zW z τ ik₀‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ Real.sqrt (B * (2 * N.anchorStd τ i₀ k₀ ^ 2)) + ‖N.anchorPos τ k₀‖ +
          N.anchorDistMeas τ i₀ k₀ := by gcongr

private lemma exists_norm_zX_sub_le_of_adj [Fintype V] (N : DynLocNetwork V K p T)
    {D : Digraph V} [Finite (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    {S : Set (ZVec V N.anchorRange D p T)} {B : ℝ}
    (hdist : ∀ z ∈ S, dynDistObj N D (zX z) (zY z) (zW z) ≤ B)
    (hfeas : ∀ z ∈ S, z ∈ dynConstraintSet N D)
    (τ : Fin T) {u v : V} (huv : N.rangeGraph.Adj u v) :
    ∃ M : ℝ, ∀ z ∈ S, ‖zX z τ u - zX z τ v‖ ≤ M := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite (Arc D)
  have hedge_arc : ∀ e : Arc D,
      ∃ M : ℝ, ∀ z ∈ S, ‖zX z τ e.1.1 - zX z τ e.1.2‖ ≤ M := fun e ↦ by
    refine ⟨Real.sqrt (B * (2 * N.rangeStd τ e.1.1 e.1.2 ^ 2)) + N.distMeas τ e.1.1 e.1.2,
      fun z hz ↦ ?_⟩
    have hB : dynDistObj N D (zX z) (zY z) (zW z) ≤ B := hdist z hz
    have hzY : ‖zY z τ e‖ ≤ N.distMeas τ e.1.1 e.1.2 :=
      ((isDynFeasible_iff.mp (mem_dynConstraintSet_iff.mp (hfeas z hz))).1 τ e)
    have hterm : ‖zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e‖ ^ 2 /
        (2 * N.rangeStd τ e.1.1 e.1.2 ^ 2) ≤ B := by
      rw [dynDistObj_eq_sum] at hB
      have hnn2 : 0 ≤ ∑ ik : AnchorPair N.anchorRange, ∑ τ' : Fin T,
          ‖zX z τ' ik.1 - N.anchorPos τ' ik.2.1 - zW z τ' ik‖ ^ 2 /
            (2 * N.anchorStd τ' ik.1 ik.2.1 ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsum_e : (∑ τ' : Fin T, ‖zX z τ' e.1.1 - zX z τ' e.1.2 - zY z τ' e‖ ^ 2 /
          (2 * N.rangeStd τ' e.1.1 e.1.2 ^ 2)) ≤ B :=
        (Finset.single_le_sum (f := fun e' : Arc D ↦
            ∑ τ' : Fin T, ‖zX z τ' e'.1.1 - zX z τ' e'.1.2 - zY z τ' e'‖ ^ 2 /
              (2 * N.rangeStd τ' e'.1.1 e'.1.2 ^ 2))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ e)).trans
          (by linarith)
      exact (Finset.single_le_sum (f := fun τ' : Fin T ↦
          ‖zX z τ' e.1.1 - zX z τ' e.1.2 - zY z τ' e‖ ^ 2 / (2 * N.rangeStd τ' e.1.1 e.1.2 ^ 2))
        (fun _ _ ↦ by positivity) (Finset.mem_univ τ)).trans hsum_e
    have hstd_pos : 0 < 2 * N.rangeStd τ e.1.1 e.1.2 ^ 2 := by
      have := N.rangeStd_pos τ (e.graph_adj_of_isOrientationOf hD); positivity
    have hres : ‖zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e‖ ≤
        Real.sqrt (B * (2 * N.rangeStd τ e.1.1 e.1.2 ^ 2)) :=
      Real.le_sqrt_of_sq_le ((div_le_iff₀ hstd_pos).mp hterm)
    have hdecomp : zX z τ e.1.1 - zX z τ e.1.2 =
        (zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e) + zY z τ e := by abel
    calc ‖zX z τ e.1.1 - zX z τ e.1.2‖
        ≤ ‖zX z τ e.1.1 - zX z τ e.1.2 - zY z τ e‖ + ‖zY z τ e‖ :=
          (congrArg norm hdecomp).trans_le (norm_add_le _ _)
      _ ≤ Real.sqrt (B * (2 * N.rangeStd τ e.1.1 e.1.2 ^ 2)) + N.distMeas τ e.1.1 e.1.2 := by
          gcongr
  rcases hD.adj_or_adj_of_adj huv with huvD | hvuD
  · exact hedge_arc ⟨(u, v), huvD⟩
  · obtain ⟨M, hM⟩ := hedge_arc ⟨(v, u), hvuD⟩
    exact ⟨M, fun z hz ↦ by rw [norm_sub_rev]; exact hM z hz⟩

private lemma exists_norm_zX_sub_le_of_walk [Fintype V] (N : DynLocNetwork V K p T)
    {D : Digraph V} [Finite (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    {S : Set (ZVec V N.anchorRange D p T)} {B : ℝ}
    (hdist : ∀ z ∈ S, dynDistObj N D (zX z) (zY z) (zW z) ≤ B)
    (hfeas : ∀ z ∈ S, z ∈ dynConstraintSet N D)
    (τ : Fin T) {u v : V} (w : N.rangeGraph.Walk u v) :
    ∃ M : ℝ, ∀ z ∈ S, ‖zX z τ u - zX z τ v‖ ≤ M := by
  induction w with
  | nil => exact ⟨0, fun z _ ↦ by simp⟩
  | cons hadj _ ih =>
    obtain ⟨M₁, hM₁⟩ := exists_norm_zX_sub_le_of_adj N hD hdist hfeas τ hadj
    obtain ⟨M₂, hM₂⟩ := ih
    exact ⟨M₁ + M₂, fun z hz ↦
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hM₁ z hz) (hM₂ z hz))⟩

/-- **Norm coercivity of `quadObj` on `dynConstraintSet`**: whenever every agent vertex has a
path in `N.rangeGraph` to some vertex with at least one anchor range measurement, every real
sublevel set `{z ∈ dynConstraintSet N D | (quadObj N D z : EReal) ≤ t}` is norm-bounded. -/
theorem isNormCoerciveOn_quadObj_dynConstraintSet [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph)
    (hreach : ∀ i : V, ∃ i₀ : V, N.rangeGraph.Reachable i i₀ ∧ (N.anchorRange i₀).Nonempty) :
    TauCeti.IsNormCoerciveOn (fun z : ZVec V N.anchorRange D p T ↦ (quadObj N D z : EReal))
      (dynConstraintSet N D) := by
  rw [TauCeti.isNormCoerciveOn_iff]
  intro t
  set S : Set (ZVec V N.anchorRange D p T) :=
    {z ∈ dynConstraintSet N D | (quadObj N D z : EReal) ≤ (t : EReal)}
  obtain ⟨B, hB⟩ := dynDistObj_le_of_quadObj_le N D t
  have hdist : ∀ z ∈ S, dynDistObj N D (zX z) (zY z) (zW z) ≤ B :=
    fun z hz ↦ hB z hz.1 (EReal.coe_le_coe_iff.mp hz.2)
  have hfeas : ∀ z ∈ S, z ∈ dynConstraintSet N D := fun z hz ↦ hz.1
  have hnode : ∀ q : Fin T × V, ∃ M : ℝ, ∀ z ∈ S, ‖zX z q.1 q.2‖ ≤ M := fun ⟨τ, i⟩ ↦ by
    obtain ⟨i₀, hri, hanci⟩ := hreach i
    obtain ⟨w⟩ := hri
    obtain ⟨M₁, hM₁⟩ := exists_norm_zX_sub_le_of_walk N hD hdist hfeas τ w
    obtain ⟨M₂, hM₂⟩ := exists_norm_zX_le_of_nonempty_anchor N D hdist hfeas τ hanci
    exact ⟨M₁ + M₂, fun z hz ↦ by
      have hdecomp : zX z τ i = (zX z τ i - zX z τ i₀) + zX z τ i₀ := by abel
      calc ‖zX z τ i‖ ≤ ‖zX z τ i - zX z τ i₀‖ + ‖zX z τ i₀‖ :=
            (congrArg norm hdecomp).trans_le (norm_add_le _ _)
        _ ≤ M₁ + M₂ := add_le_add (hM₁ z hz) (hM₂ z hz)⟩
  choose Mx hMx using hnode
  let R : ℝ :=
    (∑ τ : Fin T, ∑ i : V, (max (Mx (τ, i)) 0) ^ 2) +
    (∑ τ : Fin T, ∑ e : Arc D, (N.distMeas τ e.1.1 e.1.2) ^ 2) +
    (∑ τ : Fin T, ∑ ik : AnchorPair N.anchorRange, (N.anchorDistMeas τ ik.1 ik.2.1) ^ 2) +
    (∑ k : Fin (T - 1), ∑ i : V, (N.velSpeed k i * N.deltaT) ^ 2)
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt R, fun z hz ↦ ?_⟩
  have hfz := isDynFeasible_iff.mp (mem_dynConstraintSet_iff.mp hz.1)
  have hsq : ‖z‖ ^ 2 ≤ R := by
    rw [norm_zVec_sq]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · refine Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) ((hMx (τ, i) z hz).trans (le_max_left _ _)) 2
    · refine Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hfz.1 τ e) 2
    · refine Finset.sum_le_sum fun τ _ ↦ Finset.sum_le_sum fun ik _ ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hfz.2.1 τ ik) 2
    · refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (hfz.2.2 k i) 2
  exact Real.le_sqrt_of_sq_le hsq

/-- Connectedness corollary for norm coercivity of `quadObj` on `dynConstraintSet` when at least
one vertex has a nonempty anchor neighborhood. -/
theorem isNormCoerciveOn_quadObj_dynConstraintSet_of_connected [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph)
    (hconn : N.rangeGraph.Connected) (hanc : ∃ i₀ : V, (N.anchorRange i₀).Nonempty) :
    TauCeti.IsNormCoerciveOn (fun z : ZVec V N.anchorRange D p T ↦ (quadObj N D z : EReal))
      (dynConstraintSet N D) :=
  let ⟨i₀, hi₀⟩ := hanc
  isNormCoerciveOn_quadObj_dynConstraintSet N hD fun i ↦ ⟨i₀, hconn.preconnected i i₀, hi₀⟩

/-- **Existence of global minimizer for `quadObj` on `dynConstraintSet`** via Tonelli's direct
method in Hilbert spaces, under orientation and anchor reachability. -/
theorem exists_isMinOn_quadObj_dynConstraintSet [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph)
    (hreach : ∀ i : V, ∃ i₀ : V, N.rangeGraph.Reachable i i₀ ∧ (N.anchorRange i₀).Nonempty) :
    ∃ zStar ∈ dynConstraintSet N D, IsMinOn (quadObj N D) (dynConstraintSet N D) zStar := by
  have hconv_epi :
      Convex ℝ {q : ZVec V N.anchorRange D p T × ℝ | (quadObj N D q.1 : EReal) ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    have h1 : quadObj N D q₁.1 ≤ q₁.2 := EReal.coe_le_coe_iff.mp hq₁
    have h2 : quadObj N D q₂.1 ≤ q₂.2 := EReal.coe_le_coe_iff.mp hq₂
    have hq : quadObj N D (a • q₁.1 + b • q₂.1) ≤ a * quadObj N D q₁.1 + b * quadObj N D q₂.1 :=
      (convexOn_quadObj N D).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hr : a * quadObj N D q₁.1 + b * quadObj N D q₂.1 ≤ a * q₁.2 + b * q₂.2 :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    exact EReal.coe_le_coe_iff.mpr (hq.trans hr)
  have hlsc :
      LowerSemicontinuous (fun z : ZVec V N.anchorRange D p T ↦ (quadObj N D z : EReal)) :=
    (EReal.continuous_coe_iff.mpr
      (continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_quadObj N D z).continuousAt))
      |>.lowerSemicontinuous
  obtain ⟨zStar, hzStar, hmin_e, -⟩ := TauCeti.exists_isMinOn_of_convex_epigraph
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    (nonempty_dynConstraintSet N hD) (isClosed_dynConstraintSet N D)
    (convex_dynConstraintSet N D) hconv_epi hlsc
    (Or.inr (isNormCoerciveOn_quadObj_dynConstraintSet N hD hreach))
  exact ⟨zStar, hzStar,
    isMinOn_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin_e z hz)⟩

/-- Connectedness corollary for global minimizer existence on `dynConstraintSet`. -/
theorem exists_isMinOn_quadObj_dynConstraintSet_of_connected [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph)
    (hconn : N.rangeGraph.Connected) (hanc : ∃ i₀ : V, (N.anchorRange i₀).Nonempty) :
    ∃ zStar ∈ dynConstraintSet N D, IsMinOn (quadObj N D) (dynConstraintSet N D) zStar :=
  let ⟨i₀, hi₀⟩ := hanc
  exists_isMinOn_quadObj_dynConstraintSet N hD fun i ↦ ⟨i₀, hconn.preconnected i i₀, hi₀⟩

/-- Any minimizer `zStar` of `quadObj N D` on `dynConstraintSet N D` witnesses `IsLeast` for the
feasible range of `dynRelaxObj` at value `quadObj N D zStar + anchorConstEnergy N`. -/
theorem isLeast_dynRelaxObj_feasible_of_isMinOn [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    {zStar : ZVec V N.anchorRange D p T} (hzStar : zStar ∈ dynConstraintSet N D)
    (hmin : IsMinOn (quadObj N D) (dynConstraintSet N D) zStar) :
    IsLeast {r : ℝ | ∃ x y w s, IsDynFeasible N D y w s ∧ dynRelaxObj N D x y w s = r}
      (quadObj N D zStar + anchorConstEnergy N) := by
  refine ⟨⟨zX zStar, zY zStar, zW zStar, zS zStar,
    mem_dynConstraintSet_iff.mp hzStar, ?_⟩, ?_⟩
  · have heq := dynRelaxObj_eq_quadObj_add N D (zX zStar) (zY zStar) (zW zStar) (zS zStar)
    rwa [mkZ_zX_zY_zW_zS] at heq
  · rintro r ⟨x, y, w, s, hfeas, rfl⟩
    rw [dynRelaxObj_eq_quadObj_add]
    exact add_le_add
      (isMinOn_iff.mp hmin (mkZ D x y w s) (mem_dynConstraintSet_mkZ_iff.mpr hfeas)) le_rfl

/-- The feasible infimum of `dynRelaxObj` equals `quadObj N D zStar + anchorConstEnergy N` for
any minimizer `zStar` of `quadObj N D` on `dynConstraintSet N D`. -/
theorem sInf_dynRelaxObj_feasible_eq_of_isMinOn [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    {zStar : ZVec V N.anchorRange D p T} (hzStar : zStar ∈ dynConstraintSet N D)
    (hmin : IsMinOn (quadObj N D) (dynConstraintSet N D) zStar) :
    sInf {r : ℝ | ∃ x y w s, IsDynFeasible N D y w s ∧ dynRelaxObj N D x y w s = r} =
      quadObj N D zStar + anchorConstEnergy N :=
  (isLeast_dynRelaxObj_feasible_of_isMinOn N hzStar hmin).csInf_eq

/-- **Existence of global minimizer for `dynRelaxObj` over `IsDynFeasible`** under orientation
and anchor reachability, coinciding with `quadObj N D zStar + anchorConstEnergy N`. -/
theorem exists_isMinOn_dynRelaxObj_feasible [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph)
    (hreach : ∀ i : V, ∃ i₀ : V, N.rangeGraph.Reachable i i₀ ∧ (N.anchorRange i₀).Nonempty) :
    ∃ (xStar : Fin T → V → EuclideanSpace ℝ (Fin p))
      (yStar : Fin T → Arc D → EuclideanSpace ℝ (Fin p))
      (wStar : Fin T → AnchorPair N.anchorRange → EuclideanSpace ℝ (Fin p))
      (sStar : Fin (T - 1) → V → EuclideanSpace ℝ (Fin p)),
      IsDynFeasible N D yStar wStar sStar ∧
        (∀ x y w s, IsDynFeasible N D y w s →
          dynRelaxObj N D xStar yStar wStar sStar ≤ dynRelaxObj N D x y w s) ∧
        ∃ zStar ∈ dynConstraintSet N D,
          IsMinOn (quadObj N D) (dynConstraintSet N D) zStar ∧
          dynRelaxObj N D xStar yStar wStar sStar = quadObj N D zStar + anchorConstEnergy N := by
  obtain ⟨zStar, hzStar, hmin⟩ := exists_isMinOn_quadObj_dynConstraintSet N hD hreach
  have hleast := isLeast_dynRelaxObj_feasible_of_isMinOn N hzStar hmin
  have heq : dynRelaxObj N D (zX zStar) (zY zStar) (zW zStar) (zS zStar) =
      quadObj N D zStar + anchorConstEnergy N := by
    have h := dynRelaxObj_eq_quadObj_add N D (zX zStar) (zY zStar) (zW zStar) (zS zStar)
    rwa [mkZ_zX_zY_zW_zS] at h
  refine ⟨zX zStar, zY zStar, zW zStar, zS zStar, mem_dynConstraintSet_iff.mp hzStar,
    fun x y w s hfeas ↦ heq.symm ▸ hleast.2 ⟨x, y, w, s, hfeas, rfl⟩,
    zStar, hzStar, hmin, heq⟩

end Existence

/-! ### Feasibility and $O(1/k^2)$ FISTA convergence rates -/

section Convergence

variable {V K : Type*} {p T : ℕ}

/-- Every primal iterate `fistaX ... k` (`1 ≤ k`) belongs to `dynConstraintSet N D`. -/
theorem fistaX_mem_dynConstraintSet [Fintype V] (N : DynLocNetwork V K p T)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    {γ : ℝ≥0} (hγ : 0 < γ) {t : ℕ → ℝ} (ht : TauCeti.IsNesterovWeightSeq t)
    (z₀ : ZVec V N.anchorRange D p T) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.fistaX (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D)) γ t z₀ k ∈
      dynConstraintSet N D := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hne := TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq
    (isProper_erealIndicator_dynConstraintSet N hD)
    (lowerSemicontinuous_erealIndicator_dynConstraintSet N D)
    (convex_epigraph_erealIndicator_dynConstraintSet N D) hγ
    (TauCeti.isAcceleratedProxGradSeq_fista (quadGrad N D)
      (TauCeti.erealIndicator (dynConstraintSet N D)) γ ht z₀) m
  exact not_not.mp (TauCeti.erealIndicator_eq_top_iff.not.mp hne)

/-- Every distributed FISTA primal iterate `distFistaX N D L z₀ k` (`1 ≤ k`) lies in
`dynConstraintSet N D`. -/
theorem distFistaX_mem_dynConstraintSet [Finite V] (N : DynLocNetwork V K p T)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    {L : ℝ} (hL : 0 < L) (z₀ : ZVec V N.anchorRange D p T) {k : ℕ} (hk : 1 ≤ k) :
    distFistaX N D L z₀ k ∈ dynConstraintSet N D := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [distFistaX_eq_fistaX N hD hL z₀ k]
  exact fistaX_mem_dynConstraintSet N hD (Subtype.mk_lt_mk.mpr (inv_pos.mpr hL))
    (TauCeti.isNesterovWeightSeq_chambolleDossalWeight le_rfl) z₀ hk

/-- Every distributed FISTA primal iterate `distFistaX N D L z₀ k` (`1 ≤ k`) satisfies
`IsDynFeasible`. -/
theorem isDynFeasible_distFistaX [Finite V] (N : DynLocNetwork V K p T)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    {L : ℝ} (hL : 0 < L) (z₀ : ZVec V N.anchorRange D p T) {k : ℕ} (hk : 1 ≤ k) :
    IsDynFeasible N D (zY (distFistaX N D L z₀ k)) (zW (distFistaX N D L z₀ k))
      (zS (distFistaX N D L z₀ k)) :=
  mem_dynConstraintSet_iff.mp (distFistaX_mem_dynConstraintSet N hD hL z₀ hk)

private lemma compositeObj_quadObj_eq_of_mem [Fintype V] (N : DynLocNetwork V K p T)
    (D : Digraph V) [Fintype (Arc D)] {z : ZVec V N.anchorRange D p T}
    (hz : z ∈ dynConstraintSet N D) :
    TauCeti.compositeObj (quadObj N D) (TauCeti.erealIndicator (dynConstraintSet N D)) z =
      quadObj N D z := by
  rw [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hz, EReal.toReal_zero, add_zero]

/-- $O(1/k^2)$ convergence of centralized FISTA with Chambolle–Dossal weights `a = 2` on
`quadObj`, from any `TauCeti.HasLipschitzGrad L (quadObj N D) (quadGrad N D)` certificate with
`0 < L`. -/
theorem quadObj_fista_chambolleDossal_le_of_hasLipschitzGrad [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L)
    (hLip : TauCeti.HasLipschitzGrad L (quadObj N D) (quadGrad N D))
    (z₀ : ZVec V N.anchorRange D p T) {zStar : ZVec V N.anchorRange D p T}
    (hzStar : zStar ∈ dynConstraintSet N D)
    (hzStar_min : IsMinOn (quadObj N D) (dynConstraintSet N D) zStar) (m : ℕ) :
    quadObj N D (TauCeti.fistaX (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D))
        ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ (TauCeti.chambolleDossalWeight 2) z₀ (m + 1)) -
      quadObj N D zStar ≤
      2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 := by
  let ψ := TauCeti.erealIndicator (dynConstraintSet N D)
  let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  have hγ : 0 < γ := Subtype.mk_lt_mk.mpr (inv_pos.mpr hL)
  have hγL : (γ : ℝ) * L ≤ 1 := (inv_mul_cancel₀ hL.ne').le
  have hxStar_dom : ψ zStar ≠ ⊤ := by
    simp only [ψ, TauCeti.erealIndicator_of_mem hzStar]; exact EReal.zero_ne_top
  have hxStar_min : ∀ w : ZVec V N.anchorRange D p T, ψ w ≠ ⊤ →
      TauCeti.compositeObj (quadObj N D) ψ zStar ≤ TauCeti.compositeObj (quadObj N D) ψ w :=
    fun w hw ↦ by
      have hwC : w ∈ dynConstraintSet N D :=
        not_not.mp (TauCeti.erealIndicator_eq_top_iff.not.mp hw)
      rw [compositeObj_quadObj_eq_of_mem N D hzStar, compositeObj_quadObj_eq_of_mem N D hwC]
      exact isMinOn_iff.mp hzStar_min w hwC
  have hrate := TauCeti.compositeObj_sub_le_chambolleDossalWeight_of_isMin
    (isProper_erealIndicator_dynConstraintSet N hD)
    (lowerSemicontinuous_erealIndicator_dynConstraintSet N D)
    (convex_epigraph_erealIndicator_dynConstraintSet N D) hγ
    (fun w y ↦ hLip.apply_le_add_inner_add_div_norm_sq y w)
    (quadObj_add_inner_le N D) hγL le_rfl
    (TauCeti.isAcceleratedProxGradSeq_fista (quadGrad N D) ψ γ
      (TauCeti.isNesterovWeightSeq_chambolleDossalWeight le_rfl) z₀)
    hxStar_dom hxStar_min m
  have hm_mem : TauCeti.fistaX (quadGrad N D) ψ γ (TauCeti.chambolleDossalWeight 2) z₀ (m + 1) ∈
      dynConstraintSet N D :=
    fistaX_mem_dynConstraintSet N hD hγ (TauCeti.isNesterovWeightSeq_chambolleDossalWeight le_rfl)
      z₀ (Nat.succ_pos m)
  rw [TauCeti.fistaX_zero, compositeObj_quadObj_eq_of_mem N D hm_mem,
    compositeObj_quadObj_eq_of_mem N D hzStar] at hrate
  refine hrate.trans_eq ?_
  have hγval : (γ : ℝ) = L⁻¹ := rfl
  rw [hγval]
  field_simp [hL.ne']

/-- $O(1/k^2)$ convergence of centralized FISTA with Chambolle–Dossal weights `a = 2` on `quadObj`
for any step parameter `L` satisfying `0 < L` and `‖matM N D‖ ≤ L`. -/
theorem quadObj_fista_chambolleDossal_le [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L) (hML : ‖matM N D‖ ≤ L)
    (z₀ : ZVec V N.anchorRange D p T) {zStar : ZVec V N.anchorRange D p T}
    (hzStar : zStar ∈ dynConstraintSet N D)
    (hzStar_min : IsMinOn (quadObj N D) (dynConstraintSet N D) zStar) (m : ℕ) :
    quadObj N D (TauCeti.fistaX (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D))
        ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ (TauCeti.chambolleDossalWeight 2) z₀ (m + 1)) -
      quadObj N D zStar ≤
      2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 :=
  quadObj_fista_chambolleDossal_le_of_hasLipschitzGrad N hD hL
    ((hasLipschitzGrad_quadObj N D).mono hML) z₀ hzStar hzStar_min m

/-- $O(1/k^2)$ convergence of centralized FISTA with canonical Nesterov weights `nesterovWeight`
on `quadObj`, from any `TauCeti.HasLipschitzGrad L (quadObj N D) (quadGrad N D)` certificate. -/
theorem quadObj_fista_nesterovWeight_le_of_hasLipschitzGrad [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L)
    (hLip : TauCeti.HasLipschitzGrad L (quadObj N D) (quadGrad N D))
    (z₀ : ZVec V N.anchorRange D p T) {zStar : ZVec V N.anchorRange D p T}
    (hzStar : zStar ∈ dynConstraintSet N D) {k : ℕ} (hk : 1 ≤ k) :
    quadObj N D (TauCeti.fistaX (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D))
        ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ TauCeti.nesterovWeight z₀ k) -
      quadObj N D zStar ≤
      2 * L * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  let ψ := TauCeti.erealIndicator (dynConstraintSet N D)
  let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  have hγ : 0 < γ := Subtype.mk_lt_mk.mpr (inv_pos.mpr hL)
  have hγL : (γ : ℝ) * L ≤ 1 := (inv_mul_cancel₀ hL.ne').le
  have hxStar_dom : ψ zStar ≠ ⊤ := by
    simp only [ψ, TauCeti.erealIndicator_of_mem hzStar]; exact EReal.zero_ne_top
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (isProper_erealIndicator_dynConstraintSet N hD)
    (lowerSemicontinuous_erealIndicator_dynConstraintSet N D)
    (convex_epigraph_erealIndicator_dynConstraintSet N D) hγ
    (fun w y ↦ hLip.apply_le_add_inner_add_div_norm_sq y w)
    (quadObj_add_inner_le N D) hγL
    (TauCeti.isAcceleratedProxGradSeq_fista (quadGrad N D) ψ γ
      TauCeti.isNesterovWeightSeq_nesterovWeight z₀)
    hxStar_dom hk
  have hk_mem : TauCeti.fistaX (quadGrad N D) ψ γ TauCeti.nesterovWeight z₀ k ∈
      dynConstraintSet N D :=
    fistaX_mem_dynConstraintSet N hD hγ TauCeti.isNesterovWeightSeq_nesterovWeight z₀ hk
  rw [TauCeti.fistaX_zero, compositeObj_quadObj_eq_of_mem N D hk_mem,
    compositeObj_quadObj_eq_of_mem N D hzStar] at hrate
  refine hrate.trans_eq ?_
  have hγval : (γ : ℝ) = L⁻¹ := rfl
  rw [hγval]
  field_simp [hL.ne']

/-- $O(1/k^2)$ convergence of centralized FISTA with canonical Nesterov weights `nesterovWeight`
on `quadObj` for any step parameter `L` satisfying `0 < L` and `‖matM N D‖ ≤ L`. -/
theorem quadObj_fista_nesterovWeight_le [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L) (hML : ‖matM N D‖ ≤ L)
    (z₀ : ZVec V N.anchorRange D p T) {zStar : ZVec V N.anchorRange D p T}
    (hzStar : zStar ∈ dynConstraintSet N D) {k : ℕ} (hk : 1 ≤ k) :
    quadObj N D (TauCeti.fistaX (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D))
        ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ TauCeti.nesterovWeight z₀ k) -
      quadObj N D zStar ≤
      2 * L * ‖z₀ - zStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2 :=
  quadObj_fista_nesterovWeight_le_of_hasLipschitzGrad N hD hL
    ((hasLipschitzGrad_quadObj N D).mono hML) z₀ hzStar hk

/-- $O(1/k^2)$ convergence of the distributed FISTA primal iterates `distFistaX` on `quadObj`,
from any `TauCeti.HasLipschitzGrad L (quadObj N D) (quadGrad N D)` certificate with `0 < L`. -/
theorem quadObj_distFista_le_of_hasLipschitzGrad [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L)
    (hLip : TauCeti.HasLipschitzGrad L (quadObj N D) (quadGrad N D))
    (z₀ : ZVec V N.anchorRange D p T) {zStar : ZVec V N.anchorRange D p T}
    (hzStar : zStar ∈ dynConstraintSet N D)
    (hzStar_min : IsMinOn (quadObj N D) (dynConstraintSet N D) zStar) (m : ℕ) :
    quadObj N D (distFistaX N D L z₀ (m + 1)) - quadObj N D zStar ≤
      2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 := by
  rw [distFistaX_eq_fistaX N hD hL z₀ (m + 1)]
  exact quadObj_fista_chambolleDossal_le_of_hasLipschitzGrad N hD hL hLip z₀ hzStar hzStar_min m

/-- $O(1/k^2)$ convergence of the distributed FISTA primal iterates `distFistaX` on `quadObj` for
any step parameter `L` satisfying `0 < L` and `‖matM N D‖ ≤ L`. -/
theorem quadObj_distFista_le [Fintype V] [DecidableEq V] [DecidableEq K]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L) (hML : ‖matM N D‖ ≤ L)
    (z₀ : ZVec V N.anchorRange D p T) {zStar : ZVec V N.anchorRange D p T}
    (hzStar : zStar ∈ dynConstraintSet N D)
    (hzStar_min : IsMinOn (quadObj N D) (dynConstraintSet N D) zStar) (m : ℕ) :
    quadObj N D (distFistaX N D L z₀ (m + 1)) - quadObj N D zStar ≤
      2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 :=
  quadObj_distFista_le_of_hasLipschitzGrad N hD hL
    ((hasLipschitzGrad_quadObj N D).mono hML) z₀ hzStar hzStar_min m

private theorem dynRelaxObj_distFista_convergence_aux [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph)
    (hreach : ∀ i : V, ∃ i₀ : V, N.rangeGraph.Reachable i i₀ ∧ (N.anchorRange i₀).Nonempty)
    {L : ℝ} (hL : 0 < L) (hLip : TauCeti.HasLipschitzGrad L (quadObj N D) (quadGrad N D))
    (z₀ : ZVec V N.anchorRange D p T) :
    ∃ zStar ∈ dynConstraintSet N D,
      IsMinOn (quadObj N D) (dynConstraintSet N D) zStar ∧
      sInf {r : ℝ | ∃ x y w s, IsDynFeasible N D y w s ∧ dynRelaxObj N D x y w s = r} =
        quadObj N D zStar + anchorConstEnergy N ∧
      ∀ m : ℕ,
        distFistaX N D L z₀ (m + 1) ∈ dynConstraintSet N D ∧
        IsDynFeasible N D (zY (distFistaX N D L z₀ (m + 1)))
          (zW (distFistaX N D L z₀ (m + 1))) (zS (distFistaX N D L z₀ (m + 1))) ∧
        dynRelaxObj N D (zX (distFistaX N D L z₀ (m + 1)))
            (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
            (zS (distFistaX N D L z₀ (m + 1))) -
            (quadObj N D zStar + anchorConstEnergy N) ≤
          2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 ∧
        dynRelaxObj N D (zX (distFistaX N D L z₀ (m + 1)))
            (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
            (zS (distFistaX N D L z₀ (m + 1))) -
            sInf {r : ℝ | ∃ x y w s, IsDynFeasible N D y w s ∧ dynRelaxObj N D x y w s = r} ≤
          2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 := by
  obtain ⟨zStar, hzStar, hzStar_min⟩ := exists_isMinOn_quadObj_dynConstraintSet N hD hreach
  have hinf := sInf_dynRelaxObj_feasible_eq_of_isMinOn N hzStar hzStar_min
  refine ⟨zStar, hzStar, hzStar_min, hinf, fun m ↦ ?_⟩
  have hmem := distFistaX_mem_dynConstraintSet N hD hL z₀ (Nat.succ_pos m)
  have hfeas := mem_dynConstraintSet_iff.mp hmem
  have hq := quadObj_distFista_le_of_hasLipschitzGrad N hD hL hLip z₀ hzStar hzStar_min m
  have heq : dynRelaxObj N D (zX (distFistaX N D L z₀ (m + 1)))
      (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
      (zS (distFistaX N D L z₀ (m + 1))) =
      quadObj N D (distFistaX N D L z₀ (m + 1)) + anchorConstEnergy N := by
    have h := dynRelaxObj_eq_quadObj_add N D (zX (distFistaX N D L z₀ (m + 1)))
      (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
      (zS (distFistaX N D L z₀ (m + 1)))
    rwa [mkZ_zX_zY_zW_zS] at h
  have hbound : dynRelaxObj N D (zX (distFistaX N D L z₀ (m + 1)))
      (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
      (zS (distFistaX N D L z₀ (m + 1))) - (quadObj N D zStar + anchorConstEnergy N) ≤
      2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 := by
    rw [heq]; linarith
  exact ⟨hmem, hfeas, hbound, hinf ▸ hbound⟩

/-- **End-to-end distributed FISTA convergence theorem** for the dynamic range-bearing-velocity
convex relaxation using the spectral Lipschitz upper bound
`L := lipschitzUpperBound σN σA σV maxDeg maxAnchors T`: establishes global minimizer existence,
iterate feasibility for all `m + 1`, and explicit $O(1/k^2)$ suboptimality decay relative to both
`quadObj N D zStar + anchorConstEnergy N` and the feasible infimum of `dynRelaxObj`. -/
theorem dynRelaxObj_distFista_convergence [Fintype V]
    (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    [DecidableRel N.rangeGraph.Adj] (hD : D.IsOrientationOf N.rangeGraph)
    (hreach : ∀ i : V, ∃ i₀ : V, N.rangeGraph.Reachable i i₀ ∧ (N.anchorRange i₀).Nonempty)
    {σN σA σV : ℝ} (hσN : 0 < σN) (hσA : 0 < σA) (hσV : 0 < σV)
    (hN : ∀ τ : Fin T, ∀ e : Arc D, σN ≤ N.rangeStd τ e.1.1 e.1.2)
    (hA : ∀ τ : Fin T, ∀ ik : AnchorPair N.anchorRange, σA ≤ N.anchorStd τ ik.1 ik.2.1)
    (hV : ∀ k : Fin (T - 1), ∀ i : V, σV ≤ N.velStd k i)
    {maxDeg maxAnchors : ℕ} (hdeg : ∀ v : V, N.rangeGraph.degree v ≤ maxDeg)
    (hanc : ∀ v : V, (N.anchorRange v).card ≤ maxAnchors)
    (z₀ : ZVec V N.anchorRange D p T) :
    let L := lipschitzUpperBound σN σA σV maxDeg maxAnchors T
    ∃ zStar ∈ dynConstraintSet N D,
      IsMinOn (quadObj N D) (dynConstraintSet N D) zStar ∧
      sInf {r : ℝ | ∃ x y w s, IsDynFeasible N D y w s ∧ dynRelaxObj N D x y w s = r} =
        quadObj N D zStar + anchorConstEnergy N ∧
      ∀ m : ℕ,
        distFistaX N D L z₀ (m + 1) ∈ dynConstraintSet N D ∧
        IsDynFeasible N D (zY (distFistaX N D L z₀ (m + 1)))
          (zW (distFistaX N D L z₀ (m + 1))) (zS (distFistaX N D L z₀ (m + 1))) ∧
        dynRelaxObj N D (zX (distFistaX N D L z₀ (m + 1)))
            (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
            (zS (distFistaX N D L z₀ (m + 1))) -
            (quadObj N D zStar + anchorConstEnergy N) ≤
          2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 ∧
        dynRelaxObj N D (zX (distFistaX N D L z₀ (m + 1)))
            (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
            (zS (distFistaX N D L z₀ (m + 1))) -
            sInf {r : ℝ | ∃ x y w s, IsDynFeasible N D y w s ∧ dynRelaxObj N D x y w s = r} ≤
          2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 :=
  dynRelaxObj_distFista_convergence_aux N hD hreach
    (lipschitzUpperBound_pos hσN hσA hσV maxDeg maxAnchors T)
    (hasLipschitzGrad_quadObj_of_lipschitzUpperBound N hD hσN hσA hσV hN hA hV hdeg hanc) z₀

/-- Network-intrinsic specialization of `dynRelaxObj_distFista_convergence` using the canonical
standard-deviation minima and maximum degrees `minRangeStd`, `minAnchorStd`, `minVelStd`,
`SimpleGraph.maxDegree`, and `maxAnchorDegree`. -/
theorem dynRelaxObj_distFista_convergence_networkBounds [Fintype V]
    (N : DynLocNetwork V K p T) [DecidableRel N.rangeGraph.Adj] {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph)
    (hreach : ∀ i : V, ∃ i₀ : V, N.rangeGraph.Reachable i i₀ ∧ (N.anchorRange i₀).Nonempty)
    (z₀ : ZVec V N.anchorRange D p T) :
    let L := lipschitzUpperBound (minRangeStd N D) (minAnchorStd N) (minVelStd N)
      N.rangeGraph.maxDegree (maxAnchorDegree N.anchorRange) T
    ∃ zStar ∈ dynConstraintSet N D,
      IsMinOn (quadObj N D) (dynConstraintSet N D) zStar ∧
      sInf {r : ℝ | ∃ x y w s, IsDynFeasible N D y w s ∧ dynRelaxObj N D x y w s = r} =
        quadObj N D zStar + anchorConstEnergy N ∧
      ∀ m : ℕ,
        distFistaX N D L z₀ (m + 1) ∈ dynConstraintSet N D ∧
        IsDynFeasible N D (zY (distFistaX N D L z₀ (m + 1)))
          (zW (distFistaX N D L z₀ (m + 1))) (zS (distFistaX N D L z₀ (m + 1))) ∧
        dynRelaxObj N D (zX (distFistaX N D L z₀ (m + 1)))
            (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
            (zS (distFistaX N D L z₀ (m + 1))) -
            (quadObj N D zStar + anchorConstEnergy N) ≤
          2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 ∧
        dynRelaxObj N D (zX (distFistaX N D L z₀ (m + 1)))
            (zY (distFistaX N D L z₀ (m + 1))) (zW (distFistaX N D L z₀ (m + 1)))
            (zS (distFistaX N D L z₀ (m + 1))) -
            sInf {r : ℝ | ∃ x y w s, IsDynFeasible N D y w s ∧ dynRelaxObj N D x y w s = r} ≤
          2 * L * ‖z₀ - zStar‖ ^ 2 / ((m : ℝ) + 2) ^ 2 :=
  dynRelaxObj_distFista_convergence_aux N hD hreach
    (lipschitzUpperBound_pos (minRangeStd_pos N hD) (minAnchorStd_pos N) (minVelStd_pos N)
      N.rangeGraph.maxDegree (maxAnchorDegree N.anchorRange) T)
    (hasLipschitzGrad_quadObj_of_networkBounds N hD) z₀

end Convergence

end Papers.arxiv_2304_05988
