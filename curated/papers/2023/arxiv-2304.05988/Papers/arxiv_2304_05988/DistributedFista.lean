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

public import Papers.arxiv_2304_05988.CompositeObjective
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal

/-!
# Distributed FISTA Algorithm and One-Hop Communication Locality

Per-node distributed decomposition of the FISTA proximal-gradient step, equivalence to
`TauCeti.proxGradStep`, `TauCeti.fistaX`, and `TauCeti.fistaY`, one-hop neighbor communication
locality, and analysis of the momentum-sequence discrepancy in Algorithm 1, formalizing Section
4 and Appendix B of Filipa Valdeira, Cláudia Soares, and João Gomes (`arXiv:2304.05988v2`,
`ML_DynRangeBearing.tex`).

## Main declarations

- **Local ingredients**: `otherEnd`, `nodeVelMat`, `nodeVelSigSq`, `distF1`–`distF4`,
  `distF4_eq_sum`, `distX_rhs_eq`.
- **Distributed updates and equivalence**: `distUpdateX`–`distUpdateS`, `nodeEdgeMat_smul_sub_eq`,
  `distProxGradStep`, `distProxGradStep_eq_proxGradStep`, `distFistaState`, `distFistaX`,
  `distFistaY`, `chambolleDossalWeight_two_momentum`, `distFistaX_eq_fistaX`,
  `distFistaY_eq_fistaY`, `isAcceleratedProxGradSeq_distFista`.
- **Locality & momentum discrepancy**: `distUpdateX_congr_oneHop`, `distUpdateY_congr_local`,
  `distUpdateW_congr_local`, `distUpdateS_congr_local`,
  `not_exists_isNesterovWeightSeq_eq_alg1_momentum`.

## Source correspondence and formalization notes

- Section 4 (`\label{eq:fista_method}`, Eq. (17), lines 321–360) and Appendix B
  (`\label{appendix_DistributedAlgo}`, Algorithm 1 `\label{alg:ALG1}`,
  `\label{eq:update_component}`–`\label{eq:up3}`, Eqs. (B.1)–(B.9), lines 605–759).
- Algorithm 1 (line 639) and Appendix B Eq. (B.1) (line 670) print momentum `(\kappa - 1) / \kappa`
  from `\kappa = 1` (`k / (k + 1)`), whereas Eq. (17) `\eqref{eq:fista_method}` (line 323) uses
  `(k - 2) / (k + 1)` (`m / (m + 3)`). `not_exists_isNesterovWeightSeq_eq_alg1_momentum` shows
  `k / (k + 1)` cannot arise from any `TauCeti.IsNesterovWeightSeq`; `distFistaState` uses
  `k / (k + 3)`.
- Algorithm 1 line 651 omits `\hat{s}_i^\kappa(\tau)` and prints `\sigma_{ij}^2` for `\sigma_i^2`;
  `distUpdateS` follows Appendix B Eq. (B.9) `\eqref{eq:up3}` (line 755). Eq. (B.8) `\eqref{eq:up2}`
  (line 750) prints `\hat{w}_{ij}^\kappa` for `\hat{w}_{ik}^\kappa`, and Eq. (B.2)
  `\eqref{eq:update_component}` (lines 676–679) reverses `\Sigma^2` and transpose factors
  relative to Eq. (B.3) (line 689); our definitions match `quadGrad`.
-/

public section

namespace Papers.arxiv_2304_05988

open scoped InnerProductSpace Kronecker Matrix NNReal

/-! ### Per-node local algebraic ingredients (`distF1`–`distF4`) -/

section LocalAlgebra

variable {V K : Type*} {p T : ℕ}

/-- The endpoint of arc `e` opposite to `i` (returning `e.1.2` if `i = e.1.1`, else `e.1.1`). -/
noncomputable def otherEnd {D : Digraph V} (e : Arc D) (i : V) : V := by
  classical exact if i = e.1.1 then e.1.2 else e.1.1

/-- Definitional formula for `otherEnd`. -/
theorem otherEnd_def [DecidableEq V] {D : Digraph V} (e : Arc D) (i : V) :
    otherEnd e i = if i = e.1.1 then e.1.2 else e.1.1 := by
  dsimp [otherEnd]; split_ifs <;> rfl

/-- At the tail `e.1.1`, `otherEnd e e.1.1 = e.1.2`. -/
@[simp] theorem otherEnd_fst {D : Digraph V} (e : Arc D) : otherEnd e e.1.1 = e.1.2 := by
  classical rw [otherEnd_def]; simp

/-- At the head `e.1.2` of a non-loop arc, `otherEnd e e.1.2 = e.1.1`. -/
theorem otherEnd_snd_of_ne {D : Digraph V} {e : Arc D} (hne : e.1.1 ≠ e.1.2) :
    otherEnd e e.1.2 = e.1.1 := by
  classical rw [otherEnd_def, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]

/-- On an orientation of a simple graph, `otherEnd e e.1.2 = e.1.1`. -/
theorem otherEnd_snd {D : Digraph V} {G : SimpleGraph V} (hD : D.IsOrientationOf G)
    (e : Arc D) : otherEnd e e.1.2 = e.1.1 :=
  otherEnd_snd_of_ne (e.ne_of_isOrientationOf hD)

/-- For an arc incident to `i` in an orientation `D` of `G`, `otherEnd e i ≠ i`. -/
theorem otherEnd_ne_self {D : Digraph V} {G : SimpleGraph V} (hD : D.IsOrientationOf G)
    {e : Arc D} {i : V} (hi : e.1.1 = i ∨ e.1.2 = i) : otherEnd e i ≠ i := by
  have hne := e.ne_of_isOrientationOf hD
  rcases hi with rfl | rfl <;> simp [otherEnd_snd hD, hne, hne.symm]

/-- For an arc incident to `i` in an orientation `D` of `G`, `G.Adj i (otherEnd e i)`. -/
theorem otherEnd_adj_of_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {e : Arc D} {i : V} (hi : e.1.1 = i ∨ e.1.2 = i) :
    G.Adj i (otherEnd e i) := by
  have hadj := e.graph_adj_of_isOrientationOf hD
  rcases hi with rfl | rfl
  · simpa using hadj
  · simpa [otherEnd_snd hD] using hadj.symm

/-- Symmetry of `rangeStd` along an incident arc `e` relative to endpoint `i`. -/
theorem rangeStd_self_otherEnd (N : DynLocNetwork V K p T) {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) (τ : Fin T) {e : Arc D} {i : V} (hi : e.1.1 = i ∨ e.1.2 = i) :
    N.rangeStd τ e.1.1 e.1.2 = N.rangeStd τ i (otherEnd e i) := by
  rcases hi with rfl | rfl
  · simp
  · rw [otherEnd_snd hD, N.rangeStd_symm]

/-- Oriented incidence sign identity `C_{(i~j, i)} (xHat_i - xHat_j) = xHat_{e.1} - xHat_{e.2}`
for either endpoint `i` of an arc `e`. -/
theorem nodeEdgeMat_smul_sub_eq (N : DynLocNetwork V K p T) (D : Digraph V)
    (zHat : ZVec V N.anchorRange D p T) (τ : Fin T) (e : Arc D) {i : V}
    (hi : e.1.1 = i ∨ e.1.2 = i) :
    nodeEdgeMat D e i • (zX zHat τ i - zX zHat τ (otherEnd e i)) =
      zX zHat τ e.1.1 - zX zHat τ e.1.2 := by
  classical
  by_cases hloop : e.1.1 = e.1.2
  · rcases hi with rfl | rfl
    · rw [otherEnd_fst, hloop, sub_self, smul_zero]
    · have hoth : otherEnd e e.1.2 = e.1.2 := by rw [otherEnd_def]; simp [hloop]
      rw [hoth, sub_self, smul_zero, hloop, sub_self]
  · rcases hi with rfl | rfl
    · simp [nodeEdgeMat_apply, hloop]
    · simp [nodeEdgeMat_apply, hloop, Ne.symm hloop, otherEnd_snd_of_ne hloop]

private lemma nodeEdgeMat_smul_sub_fst (N : DynLocNetwork V K p T) (D : Digraph V)
    (zHat : ZVec V N.anchorRange D p T) (τ : Fin T) (e : Arc D) :
    nodeEdgeMat D e e.1.1 • (zX zHat τ e.1.1 - zX zHat τ e.1.2) =
      zX zHat τ e.1.1 - zX zHat τ e.1.2 := by
  simpa only [otherEnd_fst] using nodeEdgeMat_smul_sub_eq N D zHat τ e (Or.inl rfl)

/-- Node-level temporal velocity matrix `N_i = C_{\mathrm{vel},1} ⊗ I_p`. -/
def nodeVelMat (T p : ℕ) : Matrix (Fin (T - 1) × Fin p) (Fin T × Fin p) ℝ :=
  velStepMat T ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional formula for `nodeVelMat`. -/
theorem nodeVelMat_def (T p : ℕ) :
    nodeVelMat T p = velStepMat T ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

/-- Entrywise formula for `nodeVelMat`. -/
theorem nodeVelMat_apply (T p : ℕ) (r : Fin (T - 1) × Fin p) (q : Fin T × Fin p) :
    nodeVelMat T p r q = if r.2 = q.2 then velStepMat T r.1 q.1 else 0 := by
  rw [nodeVelMat_def, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hc : r.2 = q.2 <;> simp [hc]

private lemma nodeVelMat_mulVec_apply (T p : ℕ) (u : Fin T × Fin p → ℝ)
    (k : Fin (T - 1)) (c : Fin p) :
    (nodeVelMat T p *ᵥ u) (k, c) = u (stepCurr k, c) - u (stepPrev k, c) := by
  simp only [Matrix.mulVec, dotProduct, nodeVelMat_apply, Fintype.sum_prod_type]
  have hinner (τ : Fin T) :
      (∑ c' : Fin p, (if c = c' then velStepMat T k τ else 0) * u (τ, c')) =
        velStepMat T k τ * u (τ, c) := by
    rw [Finset.sum_eq_single c] <;> simp +contextual [Ne.symm]
  simp_rw [hinner]; exact velStepMat_mulVec_apply T (fun τ ↦ u (τ, c)) k

private lemma transpose_nodeVelMat_mulVec_apply (T p : ℕ) (g : Fin (T - 1) × Fin p → ℝ)
    (τ : Fin T) (c : Fin p) :
    ((nodeVelMat T p)ᵀ *ᵥ g) (τ, c) = ∑ k : Fin (T - 1), velStepMat T k τ * g (k, c) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, nodeVelMat_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single c] <;> simp +contextual

/-- Node-level diagonal squared inverse velocity-noise matrix `Σ_{V,i}^2`. -/
noncomputable def nodeVelSigSq (N : DynLocNetwork V K p T) (i : V) :
    Matrix (Fin (T - 1) × Fin p) (Fin (T - 1) × Fin p) ℝ :=
  Matrix.diagonal fun r : Fin (T - 1) × Fin p ↦ (N.velStd r.1 i ^ 2)⁻¹

/-- Definitional formula for `nodeVelSigSq`. -/
theorem nodeVelSigSq_def (N : DynLocNetwork V K p T) (i : V) :
    nodeVelSigSq N i = Matrix.diagonal fun r : Fin (T - 1) × Fin p ↦ (N.velStd r.1 i ^ 2)⁻¹ := by
  rfl

@[simp] theorem nodeVelSigSq_mulVec_apply (N : DynLocNetwork V K p T) (i : V)
    (g : Fin (T - 1) × Fin p → ℝ) (r : Fin (T - 1) × Fin p) :
    (nodeVelSigSq N i *ᵥ g) r = (N.velStd r.1 i ^ 2)⁻¹ * g r := by
  rw [nodeVelSigSq_def, Matrix.mulVec_diagonal]

/-- Local position-centering term `F_1(τ)` in the distributed step for node `i` at time `τ`. -/
noncomputable def distF1 (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    (L : ℝ) (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    EuclideanSpace ℝ (Fin p) := by
  classical
  exact (L - ∑ e ∈ Finset.univ.filter (fun e : Arc D ↦ e.1.1 = i ∨ e.1.2 = i),
      (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ -
    ∑ k : {k : K // k ∈ N.anchorRange i}, (N.anchorStd τ i k.1 ^ 2)⁻¹) • zX zHat τ i

/-- Definitional formula for `distF1`. -/
theorem distF1_def [DecidableEq V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    (L : ℝ) (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    distF1 N D L zHat i τ =
      (L - ∑ e ∈ Finset.univ.filter (fun e : Arc D ↦ e.1.1 = i ∨ e.1.2 = i),
          (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ -
        ∑ k : {k : K // k ∈ N.anchorRange i}, (N.anchorStd τ i k.1 ^ 2)⁻¹) • zX zHat τ i := by
  rw [distF1]; convert rfl

/-- Local neighbor-range coupling term `F_2(τ)` in the distributed step for node `i` at time
`τ`. -/
noncomputable def distF2 (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    EuclideanSpace ℝ (Fin p) := by
  classical
  exact ∑ e ∈ Finset.univ.filter (fun e : Arc D ↦ e.1.1 = i ∨ e.1.2 = i),
    (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ •
      (zX zHat τ (otherEnd e i) + nodeEdgeMat D e i • zY zHat τ e)

/-- Definitional formula for `distF2`. -/
theorem distF2_def [DecidableEq V] (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
    (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    distF2 N D zHat i τ =
      ∑ e ∈ Finset.univ.filter (fun e : Arc D ↦ e.1.1 = i ∨ e.1.2 = i),
        (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ •
          (zX zHat τ (otherEnd e i) + nodeEdgeMat D e i • zY zHat τ e) := by
  rw [distF2]; convert rfl

/-- Local anchor coupling term `F_3(τ)` in the distributed step for node `i` at time `τ`. -/
noncomputable def distF3 (N : DynLocNetwork V K p T) (D : Digraph V)
    (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    EuclideanSpace ℝ (Fin p) :=
  ∑ k : {k : K // k ∈ N.anchorRange i},
    (N.anchorStd τ i k.1 ^ 2)⁻¹ • (zW zHat τ ⟨i, k⟩ + N.anchorPos τ k.1)

/-- Definitional formula for `distF3`. -/
theorem distF3_def (N : DynLocNetwork V K p T) (D : Digraph V)
    (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    distF3 N D zHat i τ =
      ∑ k : {k : K // k ∈ N.anchorRange i},
        (N.anchorStd τ i k.1 ^ 2)⁻¹ • (zW zHat τ ⟨i, k⟩ + N.anchorPos τ k.1) := by rfl

/-- Local velocity-coupling term `F_4(τ) = [N_i^T Σ_{V,i}^2 (\hat{s}_i - N_i \hat{x}_i)]_τ`. -/
noncomputable def distF4 (N : DynLocNetwork V K p T) (D : Digraph V)
    (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun c ↦
    ((nodeVelMat T p)ᵀ *ᵥ (nodeVelSigSq N i *ᵥ
      ((fun r : Fin (T - 1) × Fin p ↦ (zS zHat r.1 i).ofLp r.2) -
        nodeVelMat T p *ᵥ fun q : Fin T × Fin p ↦ (zX zHat q.1 i).ofLp q.2))) (τ, c)

/-- Definitional formula for `distF4`. -/
theorem distF4_def (N : DynLocNetwork V K p T) (D : Digraph V)
    (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    distF4 N D zHat i τ = WithLp.toLp 2 fun c ↦
      ((nodeVelMat T p)ᵀ *ᵥ (nodeVelSigSq N i *ᵥ
        ((fun r : Fin (T - 1) × Fin p ↦ (zS zHat r.1 i).ofLp r.2) -
          nodeVelMat T p *ᵥ fun q : Fin T × Fin p ↦ (zX zHat q.1 i).ofLp q.2))) (τ, c) := by
  rfl

/-- Explicit temporal-difference sum form of `distF4 N D zHat i τ`. -/
theorem distF4_eq_sum (N : DynLocNetwork V K p T) (D : Digraph V)
    (zHat : ZVec V N.anchorRange D p T) (i : V) (τ : Fin T) :
    distF4 N D zHat i τ =
      ∑ k : Fin (T - 1), (velStepMat T k τ / N.velStd k i ^ 2) •
        (zS zHat k i - (zX zHat (stepCurr k) i - zX zHat (stepPrev k) i)) := by
  ext c; rw [distF4_def]
  simp only [transpose_nodeVelMat_mulVec_apply, nodeVelSigSq_mulVec_apply, Pi.sub_apply,
    nodeVelMat_mulVec_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    WithLp.ofLp_sub, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_incidentArcs_eq_sum_neighborFinset {M : Type*} [AddCommMonoid M]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf G) (i : V)
    (f : Arc D → M) (g : V → M)
    (hfg : ∀ e : Arc D, (e.1.1 = i ∨ e.1.2 = i) → f e = g (otherEnd e i)) :
    (∑ e ∈ Finset.univ.filter (fun e : Arc D ↦ e.1.1 = i ∨ e.1.2 = i), f e) =
      ∑ j ∈ G.neighborFinset i, g j := by
  refine Finset.sum_bij (fun e _ ↦ otherEnd e i)
    (fun e he ↦ (G.mem_neighborFinset i _).mpr
      (otherEnd_adj_of_isOrientationOf hD (Finset.mem_filter.mp he).2))
    (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun j hj ↦ ?_)
    (fun e he ↦ hfg e (Finset.mem_filter.mp he).2)
  · have h1 := (Finset.mem_filter.mp he₁).2; have h2 := (Finset.mem_filter.mp he₂).2
    by_cases h1a : e₁.1.1 = i <;> by_cases h2a : e₂.1.1 = i
    · exact Arc.ext (h1a.trans h2a.symm)
        (by rw [← otherEnd_fst e₁, h1a, heq, ← h2a, otherEnd_fst])
    · have h2b := h2.resolve_left h2a
      have h1adj : D.Adj i (otherEnd e₁ i) := by rw [← h1a, otherEnd_fst]; exact h1a ▸ e₁.2
      have h2adj : D.Adj (otherEnd e₂ i) i := by rw [← h2b, otherEnd_snd hD]; exact h2b ▸ e₂.2
      exact False.elim (hD.isOriented.not_adj_symm (heq ▸ h1adj) h2adj)
    · have h1b := h1.resolve_left h1a
      have h1adj : D.Adj (otherEnd e₁ i) i := by rw [← h1b, otherEnd_snd hD]; exact h1b ▸ e₁.2
      have h2adj : D.Adj i (otherEnd e₂ i) := by rw [← h2a, otherEnd_fst]; exact h2a ▸ e₂.2
      exact False.elim (hD.isOriented.not_adj_symm h2adj (heq ▸ h1adj))
    · have h1b := h1.resolve_left h1a; have h2b := h2.resolve_left h2a
      exact Arc.ext (by rw [← otherEnd_snd hD e₁, h1b, heq, ← h2b, otherEnd_snd hD])
        (h1b.trans h2b.symm)
  · rcases hD.adj_or_adj_of_adj ((G.mem_neighborFinset i j).mp hj) with hij | hji
    · exact ⟨⟨(i, j), hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
        otherEnd_fst _⟩
    · exact ⟨⟨(j, i), hji⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,
        otherEnd_snd hD _⟩

/-- Equivalence of `distF1` with the neighbor-set sum over `N.rangeGraph.neighborFinset i`. -/
theorem distF1_eq_sum_neighborFinset [Fintype V]
    (N : DynLocNetwork V K p T) [DecidableRel N.rangeGraph.Adj] {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) (L : ℝ) (zHat : ZVec V N.anchorRange D p T)
    (i : V) (τ : Fin T) :
    distF1 N D L zHat i τ =
      (L - ∑ j ∈ N.rangeGraph.neighborFinset i, (N.rangeStd τ i j ^ 2)⁻¹ -
        ∑ k : {k : K // k ∈ N.anchorRange i}, (N.anchorStd τ i k.1 ^ 2)⁻¹) • zX zHat τ i := by
  classical
  rw [distF1_def, sum_incidentArcs_eq_sum_neighborFinset hD i _ (fun j ↦ (N.rangeStd τ i j ^ 2)⁻¹)
    fun e he ↦ by rw [rangeStd_self_otherEnd N hD τ he]]

/-- Equivalence of `distF2` with the neighbor-set sum over `N.rangeGraph.neighborFinset i`. -/
theorem distF2_eq_sum_neighborFinset [Fintype V]
    (N : DynLocNetwork V K p T) [DecidableRel N.rangeGraph.Adj] {D : Digraph V} [Fintype (Arc D)]
    [DecidableRel D.Adj] (hD : D.IsOrientationOf N.rangeGraph) (zHat : ZVec V N.anchorRange D p T)
    (i : V) (τ : Fin T) :
    distF2 N D zHat i τ =
      ∑ j ∈ N.rangeGraph.neighborFinset i, (N.rangeStd τ i j ^ 2)⁻¹ •
        (zX zHat τ j +
          if h : D.Adj i j then zY zHat τ ⟨(i, j), h⟩
          else if h' : D.Adj j i then -zY zHat τ ⟨(j, i), h'⟩
          else 0) := by
  classical
  rw [distF2_def]
  refine sum_incidentArcs_eq_sum_neighborFinset hD i _ _ fun e he ↦ ?_
  rw [rangeStd_self_otherEnd N hD τ he]; congr 2
  have hne := e.ne_of_isOrientationOf hD
  rcases he with rfl | rfl
  · rw [otherEnd_fst, nodeEdgeMat_apply_of_isOrientationOf hD]
    simp only [↓reduceIte, one_smul, e.2, ↓reduceDIte]
  · have hnot : ¬ D.Adj e.1.2 e.1.1 := hD.isOriented.not_adj_symm e.2
    rw [otherEnd_snd hD, nodeEdgeMat_apply_of_isOrientationOf hD,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
    simp only [↓reduceIte, neg_one_smul, hnot, ↓reduceDIte, e.2]

/-- Distributed primal gradient decomposition identity:
`F_1(τ) + F_2(τ) + F_3(τ) + F_4(τ) = L • \hat{x}_i(τ) - [∇g(\hat{z})]_{x,τ,i}`. -/
theorem distX_rhs_eq [Fintype V] (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) (L : ℝ) (zHat : ZVec V N.anchorRange D p T)
    (i : V) (τ : Fin T) :
    distF1 N D L zHat i τ + distF2 N D zHat i τ + distF3 N D zHat i τ + distF4 N D zHat i τ =
      L • zX zHat τ i - zX (quadGrad N D zHat) τ i := by
  classical
  have hF1 : distF1 N D L zHat i τ = L • zX zHat τ i -
      (∑ e : Arc D, if e.1.1 = i ∨ e.1.2 = i then
        (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ • zX zHat τ i else 0) -
      ∑ k : {k : K // k ∈ N.anchorRange i}, (N.anchorStd τ i k.1 ^ 2)⁻¹ • zX zHat τ i := by
    rw [distF1_def, sub_smul, sub_smul, Finset.sum_smul, Finset.sum_smul, Finset.sum_filter]
  have hEdge :
      -(∑ e : Arc D, if e.1.1 = i ∨ e.1.2 = i then
          (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ • zX zHat τ i else 0) + distF2 N D zHat i τ =
        -(∑ e : Arc D, (nodeEdgeMat D e i / N.rangeStd τ e.1.1 e.1.2 ^ 2) •
          (zX zHat τ e.1.1 - zX zHat τ e.1.2 - zY zHat τ e)) := by
    rw [distF2_def, Finset.sum_filter, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hi : e.1.1 = i ∨ e.1.2 = i
    · have hne := e.ne_of_isOrientationOf hD
      set w : ℝ := (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹
      simp only [hi, ↓reduceIte]
      change -(w • zX zHat τ i) +
          w • (zX zHat τ (otherEnd e i) + nodeEdgeMat D e i • zY zHat τ e) =
        -((nodeEdgeMat D e i * w) • (zX zHat τ e.1.1 - zX zHat τ e.1.2 - zY zHat τ e))
      rcases hi with rfl | rfl
      · rw [nodeEdgeMat_apply_of_isOrientationOf hD, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          otherEnd_fst]; module
      · rw [nodeEdgeMat_apply_of_isOrientationOf hD,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), otherEnd_snd hD]; module
    · simp only [hi, ↓reduceIte, neg_zero, add_zero]; push Not at hi
      rw [nodeEdgeMat_apply_of_isOrientationOf hD,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi.1,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi.2, zero_div, zero_smul, neg_zero]
  have hAnc :
      -(∑ k : {k : K // k ∈ N.anchorRange i}, (N.anchorStd τ i k.1 ^ 2)⁻¹ • zX zHat τ i) +
          distF3 N D zHat i τ =
        -(∑ k : {k : K // k ∈ N.anchorRange i},
            (N.anchorStd τ i k.1 ^ 2)⁻¹ • (zX zHat τ i - zW zHat τ ⟨i, k⟩)) +
          ∑ k : {k : K // k ∈ N.anchorRange i},
            (N.anchorStd τ i k.1 ^ 2)⁻¹ • N.anchorPos τ k.1 := by
    rw [distF3_def, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by module
  have hVel :
      distF4 N D zHat i τ = -(∑ k : Fin (T - 1), (velStepMat T k τ / N.velStd k i ^ 2) •
        (zX zHat (stepCurr k) i - zX zHat (stepPrev k) i - zS zHat k i)) := by
    rw [distF4_eq_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by module
  have hreord :
      distF1 N D L zHat i τ + distF2 N D zHat i τ + distF3 N D zHat i τ +
          distF4 N D zHat i τ =
        L • zX zHat τ i +
          (-(∑ e : Arc D, if e.1.1 = i ∨ e.1.2 = i then
              (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹ • zX zHat τ i else 0) + distF2 N D zHat i τ +
            (-(∑ k : {k : K // k ∈ N.anchorRange i},
                (N.anchorStd τ i k.1 ^ 2)⁻¹ • zX zHat τ i) + distF3 N D zHat i τ) +
            distF4 N D zHat i τ) := by rw [hF1]; module
  rw [hreord, hEdge, hAnc, hVel, zX_quadGrad]; module

end LocalAlgebra

/-! ### Distributed component updates and equivalence to `TauCeti.proxGradStep` -/

section DistributedStep

variable {V K : Type*} {p T : ℕ}
  (N : DynLocNetwork V K p T) (D : Digraph V) (L : ℝ) (zHat : ZVec V N.anchorRange D p T)

/-- Distributed primal position update `x_i^{\kappa+1}(\tau) = L⁻¹ (F_1 + F_2 + F_3 + F_4)`. -/
noncomputable def distUpdateX [Fintype (Arc D)] (τ : Fin T) (i : V) :
    EuclideanSpace ℝ (Fin p) :=
  L⁻¹ • (distF1 N D L zHat i τ + distF2 N D zHat i τ +
    distF3 N D zHat i τ + distF4 N D zHat i τ)

/-- Definitional formula for `distUpdateX`. -/
theorem distUpdateX_def [Fintype (Arc D)] (τ : Fin T) (i : V) :
    distUpdateX N D L zHat τ i = L⁻¹ • (distF1 N D L zHat i τ + distF2 N D zHat i τ +
      distF3 N D zHat i τ + distF4 N D zHat i τ) := by rfl

/-- Distributed node-node range-proxy update `y_{ij}^{\kappa+1}(\tau)`. -/
noncomputable def distUpdateY (τ : Fin T) (e : Arc D) : EuclideanSpace ℝ (Fin p) :=
  TauCeti.projClosedBall 0 (N.distMeas τ e.1.1 e.1.2)
    (((L - (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹) / L) • zY zHat τ e +
      (L⁻¹ * (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹) •
        (nodeEdgeMat D e e.1.1 • (zX zHat τ e.1.1 - zX zHat τ e.1.2)) +
      L⁻¹ • vecU N D τ e)

/-- Definitional formula for `distUpdateY`. -/
theorem distUpdateY_def (τ : Fin T) (e : Arc D) :
    distUpdateY N D L zHat τ e = TauCeti.projClosedBall 0 (N.distMeas τ e.1.1 e.1.2)
      (((L - (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹) / L) • zY zHat τ e +
        (L⁻¹ * (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹) •
          (nodeEdgeMat D e e.1.1 • (zX zHat τ e.1.1 - zX zHat τ e.1.2)) +
        L⁻¹ • vecU N D τ e) := by rfl

/-- Rewriting `distUpdateY` in terms of either incident endpoint `i` and `otherEnd e i`,
giving the oriented difference `C_{(i~j, i)} (\hat{x}_i - \hat{x}_j)`. -/
theorem distUpdateY_eq_endpoint (τ : Fin T) (e : Arc D) {i : V} (hi : e.1.1 = i ∨ e.1.2 = i) :
    distUpdateY N D L zHat τ e = TauCeti.projClosedBall 0 (N.distMeas τ e.1.1 e.1.2)
      (((L - (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹) / L) • zY zHat τ e +
        (L⁻¹ * (N.rangeStd τ e.1.1 e.1.2 ^ 2)⁻¹) •
          (nodeEdgeMat D e i • (zX zHat τ i - zX zHat τ (otherEnd e i))) +
        L⁻¹ • vecU N D τ e) := by
  rw [distUpdateY_def, nodeEdgeMat_smul_sub_fst, ← nodeEdgeMat_smul_sub_eq N D zHat τ e hi]

/-- Distributed node-anchor range-proxy update `w_{ik}^{\kappa+1}(\tau)`. -/
noncomputable def distUpdateW (τ : Fin T) (ik : AnchorPair N.anchorRange) :
    EuclideanSpace ℝ (Fin p) :=
  TauCeti.projClosedBall 0 (N.anchorDistMeas τ ik.1 ik.2.1)
    (((L - (N.anchorStd τ ik.1 ik.2.1 ^ 2)⁻¹) / L) • zW zHat τ ik +
      (L⁻¹ * (N.anchorStd τ ik.1 ik.2.1 ^ 2)⁻¹) • (zX zHat τ ik.1 - N.anchorPos τ ik.2.1) +
      L⁻¹ • vecQ N τ ik)

/-- Definitional formula for `distUpdateW`. -/
theorem distUpdateW_def (τ : Fin T) (ik : AnchorPair N.anchorRange) :
    distUpdateW N D L zHat τ ik = TauCeti.projClosedBall 0 (N.anchorDistMeas τ ik.1 ik.2.1)
      (((L - (N.anchorStd τ ik.1 ik.2.1 ^ 2)⁻¹) / L) • zW zHat τ ik +
        (L⁻¹ * (N.anchorStd τ ik.1 ik.2.1 ^ 2)⁻¹) • (zX zHat τ ik.1 - N.anchorPos τ ik.2.1) +
        L⁻¹ • vecQ N τ ik) := by rfl

/-- Distributed velocity displacement proxy update `s_i^{\kappa+1}(k)`. -/
noncomputable def distUpdateS (k : Fin (T - 1)) (i : V) : EuclideanSpace ℝ (Fin p) :=
  TauCeti.projClosedBall 0 (N.velSpeed k i * N.deltaT)
    (((L - (N.velStd k i ^ 2)⁻¹) / L) • zS zHat k i +
      (L⁻¹ * (N.velStd k i ^ 2)⁻¹) • (zX zHat (stepCurr k) i - zX zHat (stepPrev k) i) +
      L⁻¹ • vecV N k i)

/-- Definitional formula for `distUpdateS`. -/
theorem distUpdateS_def (k : Fin (T - 1)) (i : V) :
    distUpdateS N D L zHat k i = TauCeti.projClosedBall 0 (N.velSpeed k i * N.deltaT)
      (((L - (N.velStd k i ^ 2)⁻¹) / L) • zS zHat k i +
        (L⁻¹ * (N.velStd k i ^ 2)⁻¹) • (zX zHat (stepCurr k) i - zX zHat (stepPrev k) i) +
        L⁻¹ • vecV N k i) := by rfl

/-- Full stacked proximal-gradient step assembled from the distributed node updates. -/
noncomputable def distProxGradStep [Fintype (Arc D)] : ZVec V N.anchorRange D p T :=
  mkZ D (distUpdateX N D L zHat) (distUpdateY N D L zHat)
    (distUpdateW N D L zHat) (distUpdateS N D L zHat)

/-- Definitional formula for `distProxGradStep`. -/
theorem distProxGradStep_def [Fintype (Arc D)] :
    distProxGradStep N D L zHat = mkZ D (distUpdateX N D L zHat) (distUpdateY N D L zHat)
      (distUpdateW N D L zHat) (distUpdateS N D L zHat) := by rfl

@[simp] theorem zX_distProxGradStep [Fintype (Arc D)] :
    zX (distProxGradStep N D L zHat) = distUpdateX N D L zHat := by
  rw [distProxGradStep_def, zX_mkZ]
@[simp] theorem zY_distProxGradStep [Fintype (Arc D)] :
    zY (distProxGradStep N D L zHat) = distUpdateY N D L zHat := by
  rw [distProxGradStep_def, zY_mkZ]
@[simp] theorem zW_distProxGradStep [Fintype (Arc D)] :
    zW (distProxGradStep N D L zHat) = distUpdateW N D L zHat := by
  rw [distProxGradStep_def, zW_mkZ]
@[simp] theorem zS_distProxGradStep [Fintype (Arc D)] :
    zS (distProxGradStep N D L zHat) = distUpdateS N D L zHat := by
  rw [distProxGradStep_def, zS_mkZ]

end DistributedStep

section DistributedStepEquiv

variable {V K : Type*} {p T : ℕ}

/-- Exact block equality
`distProxGradStep N D L zHat = dynProj N D (zHat - L⁻¹ • quadGrad N D zHat)`. -/
theorem distProxGradStep_eq_dynProj [Fintype V] (N : DynLocNetwork V K p T) {D : Digraph V}
    [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : L ≠ 0)
    (zHat : ZVec V N.anchorRange D p T) :
    distProxGradStep N D L zHat = dynProj N D (zHat - L⁻¹ • quadGrad N D zHat) := by
  have hcoeff (c : ℝ) : (L - c) / L = 1 - L⁻¹ * c := by field_simp [hL]
  refine zVec_ext_blocks ?_ ?_ ?_ ?_
  · funext τ i
    rw [zX_distProxGradStep, distUpdateX_def, distX_rhs_eq N hD L zHat i τ, zX_dynProj, zX_sub,
      zX_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ hL, one_smul]
  · funext τ e
    rw [zY_distProxGradStep, distUpdateY_def, zY_dynProj, zY_sub, zY_smul]
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [zY_quadGrad, nodeEdgeMat_smul_sub_fst, hcoeff]; congr 1; module
  · funext τ ik
    rw [zW_distProxGradStep, distUpdateW_def, zW_dynProj, zW_sub, zW_smul]
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [zW_quadGrad, hcoeff]; congr 1; module
  · funext k i
    rw [zS_distProxGradStep, distUpdateS_def, zS_dynProj, zS_sub, zS_smul]
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [zS_quadGrad, hcoeff]; congr 1; module

/-- Main equivalence theorem: the distributed per-node update `distProxGradStep N D L zHat` equals
the centralized Hilbert proximal-gradient step `TauCeti.proxGradStep` for step size `γ = L⁻¹`. -/
theorem distProxGradStep_eq_proxGradStep [Fintype V] (N : DynLocNetwork V K p T)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    {L : ℝ} (hL : 0 < L) (zHat : ZVec V N.anchorRange D p T) :
    distProxGradStep N D L zHat =
      TauCeti.proxGradStep (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D))
        ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ zHat := by
  let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  have hγ : 0 < γ := NNReal.coe_lt_coe.mp (inv_pos.mpr hL)
  change distProxGradStep N D L zHat =
    TauCeti.proxGradStep (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D)) γ zHat
  rw [TauCeti.proxGradStep_def,
    proximalMap_erealIndicator_dynConstraintSet_eq_dynProj N hD hγ,
    distProxGradStep_eq_dynProj N hD hL.ne' zHat]
  rfl

end DistributedStepEquiv

/-! ### Full distributed FISTA loop, one-hop locality, and momentum discrepancy -/

section DistributedFistaLoop

variable {V K : Type*} {p T : ℕ}

section DistFistaDefs
variable (N : DynLocNetwork V K p T) (D : Digraph V) [Fintype (Arc D)]
  (L : ℝ) (z₀ : ZVec V N.anchorRange D p T)

/-- Coupled distributed FISTA state recursion `(z_k, zHat_k)` starting from `(z₀, z₀)` with
Chambolle–Dossal momentum `k / (k + 3)`. -/
noncomputable def distFistaState : ℕ → ZVec V N.anchorRange D p T × ZVec V N.anchorRange D p T
  | 0 => (z₀, z₀)
  | k + 1 =>
    let p := distFistaState k
    let zNext := distProxGradStep N D L p.2
    (zNext, zNext + ((k : ℝ) / ((k : ℝ) + 3)) • (zNext - p.1))

/-- Primal iterate sequence `z_k` of the distributed FISTA algorithm. -/
noncomputable def distFistaX (k : ℕ) : ZVec V N.anchorRange D p T := (distFistaState N D L z₀ k).1

/-- Extrapolated momentum sequence `zHat_k` of the distributed FISTA algorithm. -/
noncomputable def distFistaY (k : ℕ) : ZVec V N.anchorRange D p T := (distFistaState N D L z₀ k).2

@[simp] theorem distFistaState_zero : distFistaState N D L z₀ 0 = (z₀, z₀) := by rfl
@[simp] theorem distFistaState_succ (k : ℕ) :
    distFistaState N D L z₀ (k + 1) =
      (distProxGradStep N D L (distFistaState N D L z₀ k).2,
        distProxGradStep N D L (distFistaState N D L z₀ k).2 +
          ((k : ℝ) / ((k : ℝ) + 3)) •
            (distProxGradStep N D L (distFistaState N D L z₀ k).2 -
              (distFistaState N D L z₀ k).1)) := by rfl
/-- Definitional characterization of `distFistaState`. -/
theorem distFistaState_def (k : ℕ) :
    distFistaState N D L z₀ k =
      Nat.casesOn k (z₀, z₀) fun m ↦
        let p := distFistaState N D L z₀ m
        let zNext := distProxGradStep N D L p.2
        (zNext, zNext + ((m : ℝ) / ((m : ℝ) + 3)) • (zNext - p.1)) := by cases k <;> rfl
/-- Definitional formula for `distFistaX`. -/
theorem distFistaX_def (k : ℕ) : distFistaX N D L z₀ k = (distFistaState N D L z₀ k).1 := by rfl
/-- Definitional formula for `distFistaY`. -/
theorem distFistaY_def (k : ℕ) : distFistaY N D L z₀ k = (distFistaState N D L z₀ k).2 := by rfl
@[simp] theorem distFistaX_zero : distFistaX N D L z₀ 0 = z₀ := by rfl
@[simp] theorem distFistaY_zero : distFistaY N D L z₀ 0 = z₀ := by rfl
@[simp] theorem distFistaX_succ (k : ℕ) :
    distFistaX N D L z₀ (k + 1) = distProxGradStep N D L (distFistaY N D L z₀ k) := by rfl
@[simp] theorem distFistaY_succ (k : ℕ) :
    distFistaY N D L z₀ (k + 1) = distFistaX N D L z₀ (k + 1) +
      ((k : ℝ) / ((k : ℝ) + 3)) • (distFistaX N D L z₀ (k + 1) - distFistaX N D L z₀ k) := by
  rfl
end DistFistaDefs

/-- Exact momentum formula `(t_k - 1) / t_{k+1} = k / (k + 3)` for
`TauCeti.chambolleDossalWeight 2`. -/
theorem chambolleDossalWeight_two_momentum (k : ℕ) :
    (TauCeti.chambolleDossalWeight 2 k - 1) / TauCeti.chambolleDossalWeight 2 (k + 1) =
      (k : ℝ) / ((k : ℝ) + 3) := by
  simp only [TauCeti.chambolleDossalWeight_def, Nat.cast_add, Nat.cast_one]
  have hden : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hden]; ring

private lemma distFistaState_eq_fistaState [Fintype V] (N : DynLocNetwork V K p T)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph)
    {L : ℝ} (hL : 0 < L) (z₀ : ZVec V N.anchorRange D p T) (k : ℕ) :
    distFistaState N D L z₀ k =
      TauCeti.fistaState (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D))
        ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ (TauCeti.chambolleDossalWeight 2) z₀ k := by
  let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  change distFistaState N D L z₀ k = TauCeti.fistaState (quadGrad N D)
    (TauCeti.erealIndicator (dynConstraintSet N D)) γ (TauCeti.chambolleDossalWeight 2) z₀ k
  induction k with
  | zero => rw [distFistaState_zero, TauCeti.fistaState_zero]
  | succ k ih =>
    rw [distFistaState_succ, TauCeti.fistaState_succ, ih,
      distProxGradStep_eq_proxGradStep N hD hL, chambolleDossalWeight_two_momentum]

/-- Agreement of the distributed FISTA primal iterates `distFistaX` with `TauCeti.fistaX`. -/
theorem distFistaX_eq_fistaX [Fintype V] (N : DynLocNetwork V K p T) {D : Digraph V}
    [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L)
    (z₀ : ZVec V N.anchorRange D p T) (k : ℕ) :
    distFistaX N D L z₀ k =
      TauCeti.fistaX (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D))
        ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ (TauCeti.chambolleDossalWeight 2) z₀ k := by
  let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  change distFistaX N D L z₀ k = TauCeti.fistaX (quadGrad N D)
    (TauCeti.erealIndicator (dynConstraintSet N D)) γ (TauCeti.chambolleDossalWeight 2) z₀ k
  rw [distFistaX_def, TauCeti.fistaX_def, distFistaState_eq_fistaState N hD hL z₀ k]

/-- Agreement of the distributed FISTA momentum iterates `distFistaY` with `TauCeti.fistaY`. -/
theorem distFistaY_eq_fistaY [Fintype V] (N : DynLocNetwork V K p T) {D : Digraph V}
    [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L)
    (z₀ : ZVec V N.anchorRange D p T) (k : ℕ) :
    distFistaY N D L z₀ k =
      TauCeti.fistaY (quadGrad N D) (TauCeti.erealIndicator (dynConstraintSet N D))
        ⟨L⁻¹, inv_nonneg.mpr hL.le⟩ (TauCeti.chambolleDossalWeight 2) z₀ k := by
  let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  change distFistaY N D L z₀ k = TauCeti.fistaY (quadGrad N D)
    (TauCeti.erealIndicator (dynConstraintSet N D)) γ (TauCeti.chambolleDossalWeight 2) z₀ k
  rw [distFistaY_def, TauCeti.fistaY_def, distFistaState_eq_fistaState N hD hL z₀ k]

/-- The distributed FISTA sequences form a valid `TauCeti.IsAcceleratedProxGradSeq`. -/
theorem isAcceleratedProxGradSeq_distFista [Fintype V] (N : DynLocNetwork V K p T)
    {D : Digraph V} [Fintype (Arc D)] (hD : D.IsOrientationOf N.rangeGraph) {L : ℝ} (hL : 0 < L)
    (z₀ : ZVec V N.anchorRange D p T) :
    TauCeti.IsAcceleratedProxGradSeq (quadGrad N D)
      (TauCeti.erealIndicator (dynConstraintSet N D)) ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
      (distFistaX N D L z₀) (distFistaY N D L z₀) (TauCeti.chambolleDossalWeight 2) := by
  let γ : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr hL.le⟩
  have hx : distFistaX N D L z₀ = TauCeti.fistaX (quadGrad N D)
      (TauCeti.erealIndicator (dynConstraintSet N D)) γ (TauCeti.chambolleDossalWeight 2) z₀ :=
    funext (distFistaX_eq_fistaX N hD hL z₀)
  have hy : distFistaY N D L z₀ = TauCeti.fistaY (quadGrad N D)
      (TauCeti.erealIndicator (dynConstraintSet N D)) γ (TauCeti.chambolleDossalWeight 2) z₀ :=
    funext (distFistaY_eq_fistaY N hD hL z₀)
  change TauCeti.IsAcceleratedProxGradSeq (quadGrad N D)
    (TauCeti.erealIndicator (dynConstraintSet N D)) γ
    (distFistaX N D L z₀) (distFistaY N D L z₀) (TauCeti.chambolleDossalWeight 2)
  rw [hx, hy]
  exact TauCeti.isAcceleratedProxGradSeq_fista _ _ _
    (TauCeti.isNesterovWeightSeq_chambolleDossalWeight le_rfl) z₀

/-- One-hop communication locality for `distUpdateX`: the position update at node `i` depends only
on node `i`'s trajectory, 1-hop neighbor positions in `N.rangeGraph`, incident `y`-edges,
local `w`-anchors, and local `s`-velocities. -/
theorem distUpdateX_congr_oneHop (N : DynLocNetwork V K p T) {D : Digraph V} [Fintype (Arc D)]
    (hD : D.IsOrientationOf N.rangeGraph) (L : ℝ) {zHat₁ zHat₂ : ZVec V N.anchorRange D p T}
    (i : V) (τ : Fin T)
    (hx_self : ∀ τ', zX zHat₁ τ' i = zX zHat₂ τ' i)
    (hx_nbr : ∀ j, N.rangeGraph.Adj i j → zX zHat₁ τ j = zX zHat₂ τ j)
    (hy : ∀ e : Arc D, (e.1.1 = i ∨ e.1.2 = i) → zY zHat₁ τ e = zY zHat₂ τ e)
    (hw : ∀ ik : AnchorPair N.anchorRange, ik.1 = i → zW zHat₁ τ ik = zW zHat₂ τ ik)
    (hs : ∀ k, zS zHat₁ k i = zS zHat₂ k i) :
    distUpdateX N D L zHat₁ τ i = distUpdateX N D L zHat₂ τ i := by
  classical
  have h1 : distF1 N D L zHat₁ i τ = distF1 N D L zHat₂ i τ := by
    rw [distF1_def, distF1_def, hx_self τ]
  have h2 : distF2 N D zHat₁ i τ = distF2 N D zHat₂ i τ := by
    rw [distF2_def, distF2_def]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hi := (Finset.mem_filter.mp he).2
    rw [hx_nbr _ (otherEnd_adj_of_isOrientationOf hD hi), hy e hi]
  have h3 : distF3 N D zHat₁ i τ = distF3 N D zHat₂ i τ := by
    rw [distF3_def, distF3_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hw ⟨i, k⟩ rfl]
  have h4 : distF4 N D zHat₁ i τ = distF4 N D zHat₂ i τ := by
    rw [distF4_eq_sum, distF4_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hs k, hx_self (stepCurr k), hx_self (stepPrev k)]
  rw [distUpdateX_def, distUpdateX_def, h1, h2, h3, h4]

/-- One-hop communication locality for `distUpdateY` on any arc `e` incident to node `i`. -/
theorem distUpdateY_congr_local (N : DynLocNetwork V K p T) {D : Digraph V}
    (hD : D.IsOrientationOf N.rangeGraph) (L : ℝ) {zHat₁ zHat₂ : ZVec V N.anchorRange D p T}
    (i : V) (τ : Fin T) {e : Arc D} (he : e.1.1 = i ∨ e.1.2 = i)
    (hx_self : zX zHat₁ τ i = zX zHat₂ τ i)
    (hx_nbr : ∀ j, N.rangeGraph.Adj i j → zX zHat₁ τ j = zX zHat₂ τ j)
    (hy : zY zHat₁ τ e = zY zHat₂ τ e) :
    distUpdateY N D L zHat₁ τ e = distUpdateY N D L zHat₂ τ e := by
  rw [distUpdateY_eq_endpoint N D L zHat₁ τ e he, distUpdateY_eq_endpoint N D L zHat₂ τ e he,
    hy, hx_self, hx_nbr _ (otherEnd_adj_of_isOrientationOf hD he)]

/-- Local communication dependence for `distUpdateW` at node `i` and anchor `k`. -/
theorem distUpdateW_congr_local (N : DynLocNetwork V K p T) (D : Digraph V) (L : ℝ)
    {zHat₁ zHat₂ : ZVec V N.anchorRange D p T} (i : V) (τ : Fin T)
    (k : {k : K // k ∈ N.anchorRange i}) (hx : zX zHat₁ τ i = zX zHat₂ τ i)
    (hw : zW zHat₁ τ ⟨i, k⟩ = zW zHat₂ τ ⟨i, k⟩) :
    distUpdateW N D L zHat₁ τ ⟨i, k⟩ = distUpdateW N D L zHat₂ τ ⟨i, k⟩ := by
  rw [distUpdateW_def, distUpdateW_def, hx, hw]

/-- Local communication dependence for `distUpdateS` at node `i`. -/
theorem distUpdateS_congr_local (N : DynLocNetwork V K p T) (D : Digraph V) (L : ℝ)
    {zHat₁ zHat₂ : ZVec V N.anchorRange D p T} (i : V) (k : Fin (T - 1))
    (hx : ∀ τ, zX zHat₁ τ i = zX zHat₂ τ i) (hs : zS zHat₁ k i = zS zHat₂ k i) :
    distUpdateS N D L zHat₁ k i = distUpdateS N D L zHat₂ k i := by
  rw [distUpdateS_def, distUpdateS_def, hs, hx (stepCurr k), hx (stepPrev k)]

/-- No admissible `TauCeti.IsNesterovWeightSeq` produces the `(k : ℝ) / (k + 1)` momentum
sequence (`(\kappa - 1) / \kappa` with `\kappa = k + 1`): from `t 0 = 1`, `1 ≤ t 3`, and the
momentum relations at `k = 1, 2`, one obtains `11 / 6 ≤ t 1`, forcing
`t 1 ^ 2 - t 1 ≥ 55 / 36 > 1 = t 0 ^ 2`. -/
theorem not_exists_isNesterovWeightSeq_eq_alg1_momentum :
    ¬ ∃ t : ℕ → ℝ, TauCeti.IsNesterovWeightSeq t ∧
      ∀ k : ℕ, (t k - 1) / t (k + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
  rintro ⟨t, ht, hmom⟩
  have h0 : t 0 = 1 := ht.zero_eq
  have h1le3 : 1 ≤ t 3 := ht.one_le 3
  have hm1 := hmom 1; have hm2 := hmom 2
  norm_num at hm1 hm2
  have ht2 : t 2 = 2 * (t 1 - 1) := by rw [div_eq_iff (ht.ne_zero 2)] at hm1; linarith
  have ht3 : 2 * t 3 = 3 * (t 2 - 1) := by rw [div_eq_iff (ht.ne_zero 3)] at hm2; linarith
  have ht1_lower : (11 : ℝ) / 6 ≤ t 1 := by linarith
  have hsq : t 1 ^ 2 - t 1 ≤ t 0 ^ 2 := ht.sq_sub_le 0
  rw [h0, one_pow] at hsq
  have hdiff : (0 : ℝ) ≤ (t 1 - 11 / 6) * (t 1 + 5 / 6) := by nlinarith
  nlinarith

end DistributedFistaLoop

end Papers.arxiv_2304_05988
