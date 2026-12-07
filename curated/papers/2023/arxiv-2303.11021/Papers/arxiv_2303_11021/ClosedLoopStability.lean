module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Marcell Bartos, Amber
   Srivastava, Sebastien Gros, Roy S. Smith, "Once upon a time step: A closed-loop approach to
   robust MPC design", arXiv:2303.11021 (v1), https://arxiv.org/abs/2303.11021v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11021.OfflineDesign
public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Dynamics.DiscreteStability.InputToState

/-!
# Terminal Cost LMI, Schur-Complement Convexity, and Regional ISS (Theorem 4)

Formalization of Sections 5.3–5.4 (`eq:TermCostLyap`, `eq:Lyapunov`, `eq:SchurTerm`, Algorithm 1
`Alg:RMPC`, and Theorem 4 `Thm:Props`) from *Once upon a time step: A closed-loop approach to
robust MPC design* (`arXiv:2303.11021v1`, `CLR_main.tex`):

- **Terminal cost LMI (`SatisfiesTermCostLMI`, `termCostLMI_convexCombo`)**: Schur-complement
  passage to convex combinations across uncertainty vertices (`\eqref{eq:SchurTerm}`).
- **Theorem 4 (`closedLoop_mpc_props`, `closedLoop_mpc_props_of_offline`)**: recursive
  feasibility, closed-loop constraint satisfaction, and regional input-to-state stability
  (`Dynamics.IsRegionalISS`) on `EuclideanSpace ℝ (Fin n_x)`.

The intended-domain joint non-vacuity witness (`exists_nondegenerate_closedLoop_mpc_props`) lives in
`Papers.arxiv_2303_11021.StabilityWitness`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2303_11021

section StabilityAndTheorem4

variable {n_x n_u n_p n_w n_Δ n_Hw n_c n_Y : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Terminal cost linear matrix inequality `\eqref{eq:TermCostLyap}` (`CLR_main.tex`,
lines 917–921): for every vertex $j$,
$S^\top Q_s S - \begin{bmatrix} P_x & 0 \\ 0 & P_u \end{bmatrix} - (1 + \epsilon)
C_K^{j\top} Q_s C_K^j \succ 0$. -/
def SatisfiesTermCostLMI (N : ℕ) (hN : 0 < N)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) (eps : ℝ)
    (P_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (P_u : Matrix (Fin N × Fin n_u) (Fin N × Fin n_u) ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) : Prop :=
  ∀ j : Fin n_Δ,
    ((Smat sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Smat sys N -
      Matrix.fromBlocks P_x 0 0 P_u -
      (1 + eps) • ((matCK sys N hN j (K j) (KΔ j))ᵀ *
        trajCostMatrix N Q_x Q_u Q_N * matCK sys N hN j (K j) (KΔ j))).PosDef

/-- Definitional equality for `SatisfiesTermCostLMI`. -/
lemma satisfiesTermCostLMI_def (N : ℕ) (hN : 0 < N)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ) (eps : ℝ)
    (P_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (P_u : Matrix (Fin N × Fin n_u) (Fin N × Fin n_u) ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    SatisfiesTermCostLMI sys N hN Q_x Q_u Q_N eps P_x P_u K KΔ =
      (∀ j : Fin n_Δ,
        ((Smat sys N)ᵀ * trajCostMatrix N Q_x Q_u Q_N * Smat sys N -
          Matrix.fromBlocks P_x 0 0 P_u -
          (1 + eps) • ((matCK sys N hN j (K j) (KΔ j))ᵀ *
            trajCostMatrix N Q_x Q_u Q_N * matCK sys N hN j (K j) (KΔ j))).PosDef) := rfl

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (a : n → ℝ) (b : m → ℝ) : a ⬝ᵥ (Mᵀ *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_comm_of_posSemidef {m : Type*} [Fintype m] {Q : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (a b : m → ℝ) : a ⬝ᵥ (Q *ᵥ b) = b ⬝ᵥ (Q *ᵥ a) := by
  have hEq : Qᵀ = Q := by
    ext i j
    simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hQ.isHermitian.eq i) j
  calc a ⬝ᵥ (Q *ᵥ b) = a ⬝ᵥ (Qᵀ *ᵥ b) := by rw [hEq]
    _ = (Q *ᵥ a) ⬝ᵥ b := dotProduct_transpose_mulVec Q a b
    _ = b ⬝ᵥ (Q *ᵥ a) := dotProduct_comm _ _

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have hHerm : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
    ext (i | i) (j | j)
    · simpa using (congrFun (congrFun hA.isHermitian.eq j) i).symm
    · simp
    · simp
    · simpa using (congrFun (congrFun hD.isHermitian.eq j) i).symm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have h1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
  have h2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (D *ᵥ (v ∘ Sum.inr)) := by
    simpa using hD.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
  have hsum : v ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ v) =
      (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) + (v ∘ Sum.inr) ⬝ᵥ (D *ᵥ (v ∘ Sum.inr)) := by
    rw [← Sum.elim_comp_inl_inr v, Matrix.fromBlocks_mulVec, dotProduct_block]
    simp
  rw [star_trivial, hsum]
  by_cases hl : v ∘ Sum.inl = 0
  · have hr : v ∘ Sum.inr ≠ 0 := fun h0 ↦ hv <| by
      ext (a | b)
      · exact congrFun hl a
      · exact congrFun h0 b
    have hpos := hD.dotProduct_mulVec_pos hr
    rw [star_trivial] at hpos; linarith
  · have hpos := hA.dotProduct_mulVec_pos hl
    rw [star_trivial] at hpos; linarith

private lemma quadForm_add_le_fenchel {m : Type*} [Fintype m] {Q : Matrix m m ℝ}
    (hQ : Q.PosSemidef) {eps : ℝ} (heps : 0 < eps) (a b : m → ℝ) :
    (a + b) ⬝ᵥ (Q *ᵥ (a + b)) ≤
      (1 + eps) * (a ⬝ᵥ (Q *ᵥ a)) + (1 + eps⁻¹) * (b ⬝ᵥ (Q *ᵥ b)) := by
  have hsym := dotProduct_mulVec_comm_of_posSemidef hQ a b
  have hnn : 0 ≤ (eps • a - b) ⬝ᵥ (Q *ᵥ (eps • a - b)) := by
    simpa using hQ.dotProduct_mulVec_nonneg (eps • a - b)
  have hexp : (eps • a - b) ⬝ᵥ (Q *ᵥ (eps • a - b)) =
      eps ^ 2 * (a ⬝ᵥ (Q *ᵥ a)) - 2 * eps * (a ⬝ᵥ (Q *ᵥ b)) + b ⬝ᵥ (Q *ᵥ b) := by
    rw [mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hsym]
    simp only [smul_eq_mul]; ring
  have hmul := mul_nonneg (inv_nonneg.mpr heps.le) (hexp ▸ hnn)
  have hdiff : eps⁻¹ * (eps ^ 2 * (a ⬝ᵥ (Q *ᵥ a)) - 2 * eps * (a ⬝ᵥ (Q *ᵥ b)) +
        b ⬝ᵥ (Q *ᵥ b)) =
      (1 + eps) * (a ⬝ᵥ (Q *ᵥ a)) + (1 + eps⁻¹) * (b ⬝ᵥ (Q *ᵥ b)) -
        (a + b) ⬝ᵥ (Q *ᵥ (a + b)) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym]
    field_simp [heps.ne']
    ring
  linarith

private lemma mem_polytopeP2_of_lambda {N : ℕ} (hN : 0 < N)
    {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ} {j : Fin n_Δ}
    {Λ_j : Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y) (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ}
    {K_j : Matrix (Fin n_u) (Fin n_x) ℝ} {M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ}
    {KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ}
    (hΛ_nn : ∀ r c, 0 ≤ Λ_j r c)
    (hΛ_mul : Λ_j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j K_j M_j KΔ_j)
    (hΛ_rhs : Λ_j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term)
    {s : Fin n_x ⊕ (Fin N × Fin n_u) → ℝ} {w : Fin n_w → ℝ}
    (hP1 : Sum.elim s w ∈ polytopeP1 sys N Y z t_stage t_term) :
    Hxu sys N Y *ᵥ (matCK sys N hN j K_j KΔ_j *ᵥ s + matCM sys N j M_j *ᵥ w) ≤
      bVec sys N z - tVec N t_stage t_term := by
  rw [← mem_polytopeP2_iff sys N hN Y z t_stage t_term j K_j M_j KΔ_j s w,
    polytopeP2_def, Matrix.mem_matrixPolyhedron_iff, ← hΛ_mul, ← mulVec_mulVec]
  intro r
  rw [polytopeP1_def, Matrix.mem_matrixPolyhedron_iff] at hP1
  have h1 : (Λ_j *ᵥ (polytopeP1Mat sys N Y *ᵥ Sum.elim s w)) r ≤
      (Λ_j *ᵥ polytopeP1Rhs sys N z t_stage t_term) r := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hP1 c) (hΛ_nn r c)
  exact h1.trans (hΛ_rhs r)

/-- **Schur-complement convex-combination stability LMI (`\eqref{eq:SchurTerm}`)**: if
`\eqref{eq:TermCostLyap}` holds at every vertex `j`, then it holds for the convex-combination
matrix $\mathbf{C}_K(\tau) = \sum_j \tau_j \mathbf{C}_K^j$. -/
theorem termCostLMI_convexCombo (N : ℕ) (hN : 0 < N)
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef)
    {eps : ℝ} (heps : 0 < eps)
    {P_x : Matrix (Fin n_x) (Fin n_x) ℝ}
    {P_u : Matrix (Fin N × Fin n_u) (Fin N × Fin n_u) ℝ}
    {K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ}
    (hlmi : SatisfiesTermCostLMI sys N hN Q_x Q_u Q_N eps P_x P_u K KΔ)
    (τ : Fin n_Δ → ℝ) (hτ_nn : ∀ j, 0 ≤ τ j) (hτ_sum : ∑ j, τ j = 1) :
    let Q_s := trajCostMatrix N Q_x Q_u Q_N
    let CK_tau := ∑ j : Fin n_Δ, τ j • matCK sys N hN j (K j) (KΔ j)
    ((Smat sys N)ᵀ * Q_s * Smat sys N - Matrix.fromBlocks P_x 0 0 P_u -
      (1 + eps) • (CK_tauᵀ * Q_s * CK_tau)).PosDef := by
  intro Q_s CK_tau
  have hQ_s : Q_s.PosDef := posDef_trajCostMatrix N hQx hQu hQN
  have h1eps : 0 < 1 + eps := by linarith
  let A : Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u))
      ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) ℝ :=
    (1 + eps)⁻¹ • Q_s⁻¹
  have hA : A.PosDef := hQ_s.inv.smul (inv_pos.mpr h1eps)
  have hA_inv : A⁻¹ = (1 + eps) • Q_s := by
    have hmul : ((1 + eps) • Q_s) * A = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1eps.ne', one_smul,
        Matrix.mul_nonsing_inv Q_s ((Matrix.isUnit_iff_isUnit_det Q_s).mp hQ_s.isUnit)]
    exact Matrix.inv_eq_left_inv hmul
  let C_base : Matrix (Fin n_x ⊕ (Fin N × Fin n_u)) (Fin n_x ⊕ (Fin N × Fin n_u)) ℝ :=
    -((Smat sys N)ᵀ * Q_s * Smat sys N - Matrix.fromBlocks P_x 0 0 P_u)
  have hblock_j : ∀ j : Fin n_Δ,
      Matrix.fromBlocks (-A) (matCK sys N hN j (K j) (KΔ j))
        (matCK sys N hN j (K j) (KΔ j))ᵀ C_base ∈
          {M : Matrix _ _ ℝ | (-M).PosDef} := fun j ↦ by
    rw [Set.mem_ofPred_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hA]
    have heq : -(C_base + (matCK sys N hN j (K j) (KΔ j))ᵀ * A⁻¹ *
          matCK sys N hN j (K j) (KΔ j)) =
        (Smat sys N)ᵀ * Q_s * Smat sys N - Matrix.fromBlocks P_x 0 0 P_u -
          (1 + eps) • ((matCK sys N hN j (K j) (KΔ j))ᵀ * Q_s *
            matCK sys N hN j (K j) (KΔ j)) := by
      simp only [C_base, hA_inv, Matrix.mul_smul, Matrix.smul_mul]
      abel
    rw [heq]
    exact hlmi j
  have hblock_sum :
      (∑ j : Fin n_Δ, τ j • Matrix.fromBlocks (-A) (matCK sys N hN j (K j) (KΔ j))
          (matCK sys N hN j (K j) (KΔ j))ᵀ C_base) ∈
        {M : Matrix _ _ ℝ | (-M).PosDef} :=
    Matrix.convex_setOf_neg_posDef.sum_mem (fun j _ ↦ hτ_nn j) hτ_sum fun j _ ↦ hblock_j j
  have hblock_eq :
      (∑ j : Fin n_Δ, τ j • Matrix.fromBlocks (-A) (matCK sys N hN j (K j) (KΔ j))
          (matCK sys N hN j (K j) (KΔ j))ᵀ C_base) =
        Matrix.fromBlocks (-A) CK_tau CK_tauᵀ C_base := by
    ext (r | r) (c | c)
    · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, smul_eq_mul,
        ← Finset.sum_mul, hτ_sum, one_mul]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, CK_tau]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.transpose_apply, CK_tau]
    · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul,
        ← Finset.sum_mul, hτ_sum, one_mul]
  rw [hblock_eq, Set.mem_ofPred_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hA] at hblock_sum
  have heq_sum : -(C_base + CK_tauᵀ * A⁻¹ * CK_tau) =
      (Smat sys N)ᵀ * Q_s * Smat sys N - Matrix.fromBlocks P_x 0 0 P_u -
        (1 + eps) • (CK_tauᵀ * Q_s * CK_tau) := by
    simp only [C_base, hA_inv, Matrix.mul_smul, Matrix.smul_mul]
    abel
  rwa [heq_sum] at hblock_sum

private lemma zero_mem_polytopeP0_of_offline (hnΔ : 0 < n_Δ) {N : ℕ} (hN : 0 < N)
    {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ}
    {K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ}
    {KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ}
    (hΛ_nn : ∀ j r c, 0 ≤ Λ j r c)
    (hΛ_mul : ∀ j, Λ j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j))
    (hΛ_rhs : ∀ j,
      Λ j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term)
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef)
    {eps : ℝ} (heps : 0 < eps)
    {P_x : Matrix (Fin n_x) (Fin n_x) ℝ}
    {P_u : Matrix (Fin N × Fin n_u) (Fin N × Fin n_u) ℝ}
    (hPx : P_x.PosDef) (hPu : P_u.PosDef)
    (hlmi : SatisfiesTermCostLMI sys N hN Q_x Q_u Q_N eps P_x P_u K KΔ)
    (hC : IsCompact sys.constraintSet) (hC_ne : sys.constraintSet.Nonempty)
    (hw0 : (0 : Fin n_w → ℝ) ∈ sys.disturbanceSet)
    (hP0_ne : (polytopeP0 sys N Y z t_stage t_term).Nonempty) :
    (0 : Fin n_x ⊕ (Fin N × Fin n_u) → ℝ) ∈ polytopeP0 sys N Y z t_stage t_term := by
  let Q_s := trajCostMatrix N Q_x Q_u Q_N
  let H_s := (Smat sys N)ᵀ * Q_s * Smat sys N
  let f : (Fin n_x ⊕ (Fin N × Fin n_u) → ℝ) → ℝ := fun s ↦ s ⬝ᵥ (H_s *ᵥ s)
  have hf_cont : Continuous f := by
    have : f = fun s ↦ Optimization.qpObj ((2 : ℝ) • H_s) 0 s := funext fun s ↦ by
      rw [Optimization.qpObj_zero_grad, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
    rw [this]; exact Optimization.continuous_qpObj _ _
  have hP0_comp := isCompact_polytopeP0 sys N hN Y z t_stage t_term hC hC_ne
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := hP0_comp.exists_isMinOn hP0_ne hf_cont.continuousOn
  have hs_zero : s_min = 0 := by
    by_contra hne
    let j0 : Fin n_Δ := ⟨0, hnΔ⟩
    let x_min := s_min ∘ Sum.inl
    let u_min := Function.curry (s_min ∘ Sum.inr)
    let u_next := paramInputSeq sys N hN (K j0) (M j0) (KΔ j0) x_min u_min 0
    let s_next : Fin n_x ⊕ (Fin N × Fin n_u) → ℝ :=
      Sum.elim (sys.step x_min (u_min ⟨0, hN⟩) 0 (sys.ΔVert j0)) (Function.uncurry u_next)
    have hs_elim : Sum.elim x_min (Function.uncurry u_min) = s_min := by
      ext (a | ⟨i, l⟩) <;> rfl
    have hP1 : Sum.elim s_min (0 : Fin n_w → ℝ) ∈ polytopeP1 sys N Y z t_stage t_term :=
      (mem_polytopeP1_iff sys N Y z t_stage t_term _).mpr ⟨hs_min_mem, hw0⟩
    have hP2 := mem_polytopeP2_of_lambda sys hN (hΛ_nn j0) (hΛ_mul j0) (hΛ_rhs j0) hP1
    have hstep_S : Smat sys N *ᵥ s_next = matCK sys N hN j0 (K j0) (KΔ j0) *ᵥ s_min := by
      let τ0 : Fin n_Δ → ℝ := fun j ↦ if j = j0 then 1 else 0
      have hτ0_sum : ∑ j : Fin n_Δ, τ0 j = 1 := by simp [τ0]
      have hid := S_mat_mulVec_convexCombo_paramInputSeq_eq sys N hN K M KΔ x_min u_min 0 τ0
        hτ0_sum
      have hΔ : (∑ j : Fin n_Δ, τ0 j • sys.ΔVert j) = sys.ΔVert j0 := by simp [τ0]
      have hu : (fun i l ↦ ∑ j : Fin n_Δ, τ0 j * paramInputSeq sys N hN (K j) (M j) (KΔ j)
            x_min u_min 0 i l) = u_next := by
        ext i l; simp [τ0, u_next]
      rw [hΔ, hu, hs_elim] at hid
      simpa [τ0, mulVec_zero, add_zero] using hid
    have hs_next_mem : s_next ∈ polytopeP0 sys N Y z t_stage t_term := by
      rw [mem_polytopeP0_iff, ← mulVec_mulVec, hstep_S]
      simpa [mulVec_zero, add_zero] using hP2
    have hLMI_j0 := hlmi j0
    have hP_pos := (posDef_fromBlocks_diag hPx hPu).dotProduct_mulVec_pos hne
    have hLMI_pos := hLMI_j0.dotProduct_mulVec_pos hne
    rw [star_trivial] at hP_pos hLMI_pos
    have hquad_next : f s_next =
        (matCK sys N hN j0 (K j0) (KΔ j0) *ᵥ s_min) ⬝ᵥ
          (Q_s *ᵥ (matCK sys N hN j0 (K j0) (KΔ j0) *ᵥ s_min)) := by
      simp only [f, H_s, Matrix.mul_assoc, ← mulVec_mulVec]
      rw [dotProduct_transpose_mulVec (Smat sys N) s_next _, hstep_S]
    have hCK_T : s_min ⬝ᵥ
        (((matCK sys N hN j0 (K j0) (KΔ j0))ᵀ * Q_s * matCK sys N hN j0 (K j0) (KΔ j0)) *ᵥ
          s_min) = f s_next := by
      rw [hquad_next]
      simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      exact dotProduct_transpose_mulVec (matCK sys N hN j0 (K j0) (KΔ j0)) s_min _
    have hexpand : s_min ⬝ᵥ ((H_s - Matrix.fromBlocks P_x 0 0 P_u - (1 + eps) •
          ((matCK sys N hN j0 (K j0) (KΔ j0))ᵀ * Q_s * matCK sys N hN j0 (K j0) (KΔ j0))) *ᵥ
          s_min) =
        f s_min - s_min ⬝ᵥ (Matrix.fromBlocks P_x 0 0 P_u *ᵥ s_min) - (1 + eps) * f s_next := by
      simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, f, H_s,
        hCK_T]
    have hfs_nn : 0 ≤ f s_next := by
      have hpos := posDef_Smat_transpose_mul_trajCostMatrix sys N hQx hQu hQN
      simpa [f, H_s] using hpos.posSemidef.dotProduct_mulVec_nonneg s_next
    have hlt : f s_next < f s_min := by nlinarith
    exact not_lt_of_ge (hs_min hs_next_mem) hlt
  rwa [← hs_zero]

private lemma mpcValueFun_zero_of_zero_mem {N : ℕ} {Y : Matrix (Fin n_Y) (Fin n_x) ℝ}
    {z : Fin n_Y → ℝ} {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef)
    (h0 : (0 : Fin n_x ⊕ (Fin N × Fin n_u) → ℝ) ∈ polytopeP0 sys N Y z t_stage t_term) :
    mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N 0 = 0 := by
  have hu0 : (0 : Fin N → Fin n_u → ℝ) ∈ feasibleInputSeqs sys N Y z t_stage t_term 0 := by
    rw [mem_feasibleInputSeqs_iff, ← mem_polytopeP0_iff_isOnlineMPCFeasible]
    convert h0 using 1; ext (a | ⟨i, l⟩) <;> rfl
  have hle : mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N 0 ≤ 0 := by
    have h := mpcValueFun_le_onlineMPCQuadCost sys hQx hQu hQN hu0
    have hq0 : onlineMPCQuadCost N Q_x Q_u Q_N
        (nomRollout sys.A sys.B N 0 (0 : Fin N → Fin n_u → ℝ)) 0 = 0 := by
      have h0eq :
          Sum.elim (0 : Fin n_x → ℝ) (Function.uncurry (0 : Fin N → Fin n_u → ℝ)) = 0 := by
        ext (a | ⟨i, l⟩) <;> rfl
      rw [onlineMPCQuadCost_eq_qpObj, Optimization.qpObj_zero_grad, h0eq, mulVec_zero,
        dotProduct_zero, mul_zero]
    linarith
  have hge : 0 ≤ mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N 0 := by
    rw [mpcValueFun_eq_onlineMPCQuadCost sys hQx hQu hQN, onlineMPCQuadCost_eq_qpObj,
      Optimization.qpObj_zero_grad]
    have hpos := posDef_Smat_transpose_mul_trajCostMatrix sys N hQx hQu hQN
    have hnn := hpos.posSemidef.dotProduct_mulVec_nonneg
      (Sum.elim 0 (Function.uncurry (mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N 0)))
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * 2 := by norm_num
    simpa [mul_assoc] using mul_nonneg h2 (by simpa using hnn)
  exact le_antisymm hle hge

private lemma mpcValueFun_step_descent {N : ℕ} (hN : 0 < N)
    {Y : Matrix (Fin n_Y) (Fin n_x) ℝ} {z : Fin n_Y → ℝ}
    {t_stage : Fin N → Fin n_c → ℝ} {t_term : Fin n_Y → ℝ}
    {Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ}
    {K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ}
    {KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ}
    (hΛ_nn : ∀ j r c, 0 ≤ Λ j r c)
    (hΛ_mul : ∀ j, Λ j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j))
    (hΛ_rhs : ∀ j,
      Λ j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term)
    {Q_x : Matrix (Fin n_x) (Fin n_x) ℝ} {Q_u : Matrix (Fin n_u) (Fin n_u) ℝ}
    {Q_N : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef)
    {eps : ℝ} (heps : 0 < eps)
    {P_x : Matrix (Fin n_x) (Fin n_x) ℝ}
    {P_u : Matrix (Fin N × Fin n_u) (Fin N × Fin n_u) ℝ}
    (hPu : P_u.PosDef)
    (hlmi : SatisfiesTermCostLMI sys N hN Q_x Q_u Q_N eps P_x P_u K KΔ)
    (x : EuclideanSpace ℝ (Fin n_x))
    (hx : WithLp.equiv 2 (Fin n_x → ℝ) x ∈ polytopeP0x sys N Y z t_stage t_term)
    (w : EuclideanSpace ℝ (Fin n_w))
    (hw : WithLp.equiv 2 (Fin n_w → ℝ) w ∈ sys.disturbanceSet)
    (δ : Matrix (Fin n_p) (Fin n_p) ℝ) (hδ : δ ∈ sys.uncertaintySet) :
    let Q_s := trajCostMatrix N Q_x Q_u Q_N
    let x' := WithLp.equiv 2 (Fin n_x → ℝ) x
    let w' := WithLp.equiv 2 (Fin n_w → ℝ) w
    let x_next := sys.step x' (mpcPolicy sys N hN Y z t_stage t_term Q_x Q_u Q_N x') w' δ
    let M_entry := ∑ j : Fin n_Δ, ∑ r, ∑ c : Fin n_w, |matCM sys N j (M j) r c|
    let Q_entry := ∑ r, ∑ p, |Q_s r p|
    mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N x_next -
        mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N x' ≤
      -(x' ⬝ᵥ (P_x *ᵥ x')) + ((1 + eps⁻¹) * Q_entry * M_entry ^ 2 + 1) * ‖w‖ ^ 2 := by
  intro Q_s x' w' x_next M_entry Q_entry
  have hx_feas : (feasibleInputSeqs sys N Y z t_stage t_term x').Nonempty :=
    (mem_polytopeP0x_iff_nonempty sys N Y z t_stage t_term x').mp hx
  let uStar := mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N x'
  have huStar_feas := mpcOptInputSeq_mem_feasibleInputSeqs sys hQx hQu hQN hx_feas
  have hsStar_mem : Sum.elim x' (Function.uncurry uStar) ∈ polytopeP0 sys N Y z t_stage t_term :=
    (mem_polytopeP0_iff_isOnlineMPCFeasible sys N Y z t_stage t_term x' uStar).mpr
      ((mem_feasibleInputSeqs_iff sys N Y z t_stage t_term x' uStar).mp huStar_feas)
  obtain ⟨τ, hτ_nn, hτ_sum, hτ_eq⟩ := exists_convexCombo_uncertaintySet sys hδ
  let uCand : Fin N → Fin n_u → ℝ := fun i l ↦
    ∑ j : Fin n_Δ, τ j * paramInputSeq sys N hN (K j) (M j) (KΔ j) x' uStar w' i l
  let sStar := Sum.elim x' (Function.uncurry uStar)
  let sNext := Sum.elim x_next (Function.uncurry uCand)
  have hsNext_S : Smat sys N *ᵥ sNext =
      (∑ j : Fin n_Δ, τ j • matCK sys N hN j (K j) (KΔ j)) *ᵥ sStar +
        (∑ j : Fin n_Δ, τ j • matCM sys N j (M j)) *ᵥ w' := by
    have hstep := S_mat_mulVec_convexCombo_paramInputSeq_eq sys N hN K M KΔ x' uStar w' τ hτ_sum
    have hxnext_eq : x_next =
        sys.step x' (uStar ⟨0, hN⟩) w' (∑ j : Fin n_Δ, τ j • sys.ΔVert j) := by
      simp [x_next, mpcPolicy_def, uStar, hτ_eq]
    change Smat sys N *ᵥ Sum.elim x_next (Function.uncurry uCand) = _
    rw [hxnext_eq, hstep]
    simp only [sum_mulVec, smul_mulVec, smul_add, Finset.sum_add_distrib]
    rfl
  have hs1 : Sum.elim sStar w' ∈ polytopeP1 sys N Y z t_stage t_term :=
    (mem_polytopeP1_iff sys N Y z t_stage t_term _).mpr ⟨hsStar_mem, hw⟩
  have hP2_j : ∀ j : Fin n_Δ,
      Hxu sys N Y *ᵥ (matCK sys N hN j (K j) (KΔ j) *ᵥ sStar + matCM sys N j (M j) *ᵥ w') ≤
        bVec sys N z - tVec N t_stage t_term := fun j ↦
    mem_polytopeP2_of_lambda sys hN (hΛ_nn j) (hΛ_mul j) (hΛ_rhs j) hs1
  have hsNext_mem : sNext ∈ polytopeP0 sys N Y z t_stage t_term := by
    rw [mem_polytopeP0_iff, ← mulVec_mulVec, hsNext_S]
    have hcomb_eq : (∑ j : Fin n_Δ, τ j • matCK sys N hN j (K j) (KΔ j)) *ᵥ sStar +
        (∑ j : Fin n_Δ, τ j • matCM sys N j (M j)) *ᵥ w' =
        ∑ j : Fin n_Δ, τ j • (matCK sys N hN j (K j) (KΔ j) *ᵥ sStar +
          matCM sys N j (M j) *ᵥ w') := by
      simp only [sum_mulVec, smul_mulVec, Finset.sum_add_distrib, smul_add]
    rw [hcomb_eq, mulVec_sum]
    intro r
    rw [Finset.sum_apply]
    calc ∑ j : Fin n_Δ, (Hxu sys N Y *ᵥ (τ j • (matCK sys N hN j (K j) (KΔ j) *ᵥ sStar +
            matCM sys N j (M j) *ᵥ w'))) r
        = ∑ j : Fin n_Δ, τ j * (Hxu sys N Y *ᵥ (matCK sys N hN j (K j) (KΔ j) *ᵥ sStar +
            matCM sys N j (M j) *ᵥ w')) r :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mulVec_smul]; rfl
      _ ≤ ∑ j : Fin n_Δ, τ j * (bVec sys N z - tVec N t_stage t_term) r :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hP2_j j r) (hτ_nn j)
      _ = (bVec sys N z - tVec N t_stage t_term) r := by rw [← Finset.sum_mul, hτ_sum, one_mul]
  have huCand_feas : uCand ∈ feasibleInputSeqs sys N Y z t_stage t_term x_next :=
    (mem_feasibleInputSeqs_iff sys N Y z t_stage t_term x_next uCand).mpr
      ((mem_polytopeP0_iff_isOnlineMPCFeasible sys N Y z t_stage t_term x_next uCand).mp hsNext_mem)
  have hV_next_le : mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N x_next ≤
      (Smat sys N *ᵥ sNext) ⬝ᵥ (Q_s *ᵥ (Smat sys N *ᵥ sNext)) := by
    have h1 := mpcValueFun_le_onlineMPCQuadCost sys hQx hQu hQN huCand_feas
    have h2 : onlineMPCQuadCost N Q_x Q_u Q_N (nomRollout sys.A sys.B N x_next uCand) uCand =
        (Smat sys N *ᵥ sNext) ⬝ᵥ (Q_s *ᵥ (Smat sys N *ᵥ sNext)) := by
      rw [onlineMPCQuadCost_eq_qpObj, Optimization.qpObj_zero_grad, smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      have hT := dotProduct_transpose_mulVec (Smat sys N) sNext (Q_s *ᵥ (Smat sys N *ᵥ sNext))
      change (1 / 2 : ℝ) * (2 * (sNext ⬝ᵥ ((Smat sys N)ᵀ *ᵥ (Q_s *ᵥ (Smat sys N *ᵥ sNext))))) = _
      rw [hT]; ring
    linarith
  have hV_curr_eq : mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N x' =
      sStar ⬝ᵥ (((Smat sys N)ᵀ * Q_s * Smat sys N) *ᵥ sStar) := by
    rw [mpcValueFun_eq_onlineMPCQuadCost sys hQx hQu hQN, onlineMPCQuadCost_eq_qpObj,
      Optimization.qpObj_zero_grad, smul_mulVec, dotProduct_smul, smul_eq_mul]
    change (1 / 2 : ℝ) * (2 * (sStar ⬝ᵥ (((Smat sys N)ᵀ * Q_s * Smat sys N) *ᵥ sStar))) = _
    ring
  let CK_tau := ∑ j : Fin n_Δ, τ j • matCK sys N hN j (K j) (KΔ j)
  let CM_tau := ∑ j : Fin n_Δ, τ j • matCM sys N j (M j)
  have hQ_s : Q_s.PosDef := posDef_trajCostMatrix N hQx hQu hQN
  have hfenchel := quadForm_add_le_fenchel hQ_s.posSemidef heps (CK_tau *ᵥ sStar) (CM_tau *ᵥ w')
  rw [← hsNext_S] at hfenchel
  have hlmi_tau := termCostLMI_convexCombo sys N hN hQx hQu hQN heps hlmi τ hτ_nn hτ_sum
  have hlmi_nn : 0 ≤ sStar ⬝ᵥ (((Smat sys N)ᵀ * Q_s * Smat sys N -
      Matrix.fromBlocks P_x 0 0 P_u - (1 + eps) • (CK_tauᵀ * Q_s * CK_tau)) *ᵥ sStar) := by
    simpa using hlmi_tau.posSemidef.dotProduct_mulVec_nonneg sStar
  have hPu_nn : 0 ≤ Function.uncurry uStar ⬝ᵥ (P_u *ᵥ Function.uncurry uStar) := by
    simpa using hPu.posSemidef.dotProduct_mulVec_nonneg (Function.uncurry uStar)
  have hPblock : sStar ⬝ᵥ (Matrix.fromBlocks P_x 0 0 P_u *ᵥ sStar) =
      x' ⬝ᵥ (P_x *ᵥ x') + Function.uncurry uStar ⬝ᵥ (P_u *ᵥ Function.uncurry uStar) := by
    change Sum.elim x' (Function.uncurry uStar) ⬝ᵥ
        (Matrix.fromBlocks P_x 0 0 P_u *ᵥ Sum.elim x' (Function.uncurry uStar)) = _
    rw [Matrix.fromBlocks_mulVec, dotProduct_block]
    simp
  have hCK_T : sStar ⬝ᵥ ((CK_tauᵀ * Q_s * CK_tau) *ᵥ sStar) =
      (CK_tau *ᵥ sStar) ⬝ᵥ (Q_s *ᵥ (CK_tau *ᵥ sStar)) := by
    simp only [Matrix.mul_assoc, ← mulVec_mulVec]
    exact dotProduct_transpose_mulVec CK_tau sStar _
  have hCM_abs : ∀ r, |(CM_tau *ᵥ w') r| ≤ M_entry * ‖w‖ := fun r ↦ by
    have hτ_le1 : ∀ j : Fin n_Δ, τ j ≤ 1 := fun j ↦ by
      have hle := Finset.single_le_sum (f := τ) (fun l _ ↦ hτ_nn l) (Finset.mem_univ j)
      linarith
    have hrow_r : ∀ j : Fin n_Δ, |(matCM sys N j (M j) *ᵥ w') r| ≤
        (∑ c : Fin n_w, |matCM sys N j (M j) r c|) * ‖w‖ := fun j ↦ by
      rw [mulVec, dotProduct, Finset.sum_mul]
      calc |∑ c : Fin n_w, matCM sys N j (M j) r c * w' c|
          ≤ ∑ c : Fin n_w, |matCM sys N j (M j) r c * w' c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin n_w, |matCM sys N j (M j) r c| * ‖w‖ := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            simpa [w', Real.norm_eq_abs] using PiLp.norm_apply_le w c
    calc |(CM_tau *ᵥ w') r|
        = |∑ j : Fin n_Δ, τ j * (matCM sys N j (M j) *ᵥ w') r| := by
          simp [CM_tau, sum_mulVec, smul_mulVec]
      _ ≤ ∑ j : Fin n_Δ, |τ j * (matCM sys N j (M j) *ᵥ w') r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n_Δ, (∑ c : Fin n_w, |matCM sys N j (M j) r c|) * ‖w‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hτ_nn j)]
          have hle1 : τ j * |(matCM sys N j (M j) *ᵥ w') r| ≤
              1 * |(matCM sys N j (M j) *ᵥ w') r| :=
            mul_le_mul_of_nonneg_right (hτ_le1 j) (abs_nonneg _)
          linarith [hrow_r j]
      _ ≤ (∑ j : Fin n_Δ, ∑ r', ∑ c : Fin n_w, |matCM sys N j (M j) r' c|) * ‖w‖ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (norm_nonneg w)
          exact Finset.single_le_sum (f := fun r' ↦ ∑ c : Fin n_w, |matCM sys N j (M j) r' c|)
            (fun r' _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg _) (Finset.mem_univ r)
  have hCM_quad : (CM_tau *ᵥ w') ⬝ᵥ (Q_s *ᵥ (CM_tau *ᵥ w')) ≤
      Q_entry * M_entry ^ 2 * ‖w‖ ^ 2 := by
    let v := CM_tau *ᵥ w'
    have hv_abs : ∀ r, |v r| ≤ M_entry * ‖w‖ := hCM_abs
    change v ⬝ᵥ (Q_s *ᵥ v) ≤ _
    simp only [dotProduct, mulVec, Finset.mul_sum]
    calc ∑ r, ∑ p, v r * (Q_s r p * v p)
        ≤ ∑ r, ∑ p, |Q_s r p| * (M_entry * ‖w‖) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
          have hprod : |v r * (Q_s r p * v p)| ≤ |Q_s r p| * (M_entry * ‖w‖) ^ 2 := by
            rw [abs_mul, abs_mul]
            have hb : |v r| * (|Q_s r p| * |v p|) ≤
                (M_entry * ‖w‖) * (|Q_s r p| * (M_entry * ‖w‖)) := by
              refine mul_le_mul (hv_abs r)
                (mul_le_mul_of_nonneg_left (hv_abs p) (abs_nonneg _))
                (by positivity) (by positivity)
            linarith
          exact (le_abs_self _).trans hprod
      _ = Q_entry * M_entry ^ 2 * ‖w‖ ^ 2 := by
          simp only [Q_entry, ← Finset.sum_mul]
          ring
  have h1eps_inv_nn : 0 ≤ 1 + eps⁻¹ := by positivity
  have hw_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
  have hw_term := mul_le_mul_of_nonneg_left hCM_quad h1eps_inv_nn
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hCK_T,
    hPblock] at hlmi_nn
  linarith

/-- **Theorem 4 (`Thm:Props`, `CLR_main.tex`, lines 978–1039)**: if offline optimization
`\eqref{eq:OfflineOpt}` is feasible, the terminal cost satisfies `\eqref{eq:TermCostLyap}`,
$x_0$ is initially feasible at $k = 0$, and the origin is an interior point of $\mathbb{P}_{0,x}$
(under the Section 2 standing assumptions on $\mathcal{P}, \mathcal{W}, \mathcal{C}$), then
under the closed-loop robust MPC policy `mpcPolicy`:
(a) the online optimization remains feasible for all $k \ge 0$;
(b) the constraints `(x_k, mpcPolicy x_k) ∈ sys.constraintSet` hold for all $k \ge 0$;
(c) the closed-loop system on `EuclideanSpace ℝ (Fin n_x)` is regionally ISS
(`Dynamics.IsRegionalISS`) in `(WithLp.equiv 2 _)⁻¹' polytopeP0x` with respect to disturbances in
`sys.euclidDisturbanceSet` and uncertainties in `sys.uncertaintySet`. -/
theorem closedLoop_mpc_props (N : ℕ) (hN : 0 < N) (hnΔ : 0 < n_Δ)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (alpha : ℝ) (u_vert : (Fin n_x ⊕ Fin n_x) → Fin N → Fin n_u → ℝ)
    (Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    (hoff : IsOfflineOptFeasible sys N hN Y z t_stage t_term alpha u_vert Λ K M KΔ)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ)
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef)
    (eps : ℝ) (heps : 0 < eps)
    (P_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (P_u : Matrix (Fin N × Fin n_u) (Fin N × Fin n_u) ℝ)
    (hPx : P_x.PosDef) (hPu : P_u.PosDef)
    (hlmi : SatisfiesTermCostLMI sys N hN Q_x Q_u Q_N eps P_x P_u K KΔ)
    (hC : IsCompact sys.constraintSet)
    (hC0 : ((0 : Fin n_x → ℝ), (0 : Fin n_u → ℝ)) ∈ sys.constraintSet)
    (hw0 : (0 : Fin n_w → ℝ) ∈ sys.disturbanceSet)
    (x₀ : Fin n_x → ℝ) (hx₀ : (feasibleInputSeqs sys N Y z t_stage t_term x₀).Nonempty)
    (h0_int : (0 : Fin n_x → ℝ) ∈ interior (polytopeP0x sys N Y z t_stage t_term)) :
    let π := mpcPolicy sys N hN Y z t_stage t_term Q_x Q_u Q_N
    (∀ (w : ℕ → Fin n_w → ℝ), (∀ k, w k ∈ sys.disturbanceSet) →
      ∀ (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ), (∀ k, Δ k ∈ sys.uncertaintySet) → ∀ k : ℕ,
        (feasibleInputSeqs sys N Y z t_stage t_term (closedLoopTraj sys π w Δ x₀ k)).Nonempty) ∧
    (∀ (w : ℕ → Fin n_w → ℝ), (∀ k, w k ∈ sys.disturbanceSet) →
      ∀ (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ), (∀ k, Δ k ∈ sys.uncertaintySet) → ∀ k : ℕ,
        (closedLoopTraj sys π w Δ x₀ k, π (closedLoopTraj sys π w Δ x₀ k)) ∈
          sys.constraintSet) ∧
    Dynamics.IsRegionalISS
      (fun (x : EuclideanSpace ℝ (Fin n_x)) (w : EuclideanSpace ℝ (Fin n_w))
          (δ : Matrix (Fin n_p) (Fin n_p) ℝ) ↦
        (WithLp.equiv 2 (Fin n_x → ℝ)).symm
          (sys.step (WithLp.equiv 2 (Fin n_x → ℝ) x)
            (π (WithLp.equiv 2 (Fin n_x → ℝ) x)) (WithLp.equiv 2 (Fin n_w → ℝ) w) δ))
      ((WithLp.equiv 2 (Fin n_x → ℝ)) ⁻¹' polytopeP0x sys N Y z t_stage t_term)
      sys.euclidDisturbanceSet sys.uncertaintySet := by
  intro π
  obtain ⟨hΛ_nn, _, ht0, hΛ_mul, hΛ_rhs, _⟩ := hoff
  have hC_ne : sys.constraintSet.Nonempty := ⟨(0, 0), hC0⟩
  have hsrf : IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term := by
    refine isStronglyRecursivelyFeasible_of_subset_polytopeP2 sys N hN Y z t_stage t_term K M KΔ ?_
    intro j sw hsw
    have hsw' : Sum.elim (sw ∘ Sum.inl) (sw ∘ Sum.inr) = sw := by ext (a | b) <;> rfl
    rw [← hsw', mem_polytopeP2_iff]
    exact mem_polytopeP2_of_lambda sys hN (hΛ_nn j) (hΛ_mul j) (hΛ_rhs j) (hsw' ▸ hsw)
  have hpi : ∀ x, (feasibleInputSeqs sys N Y z t_stage t_term x).Nonempty →
      π x ∈ feasibleFirstInputs sys N hN Y z t_stage t_term x := fun x hx ↦
    mpcPolicy_mem_feasibleFirstInputs sys hN hQx hQu hQN hx
  have hcs := constraintSatisfaction_of_isStronglyRecursivelyFeasible sys N hN Y z t_stage t_term
    hsrf π hpi x₀ hx₀ ht0
  refine ⟨fun w hw Δ hΔ k ↦ (hcs w hw Δ hΔ k).1, fun w hw Δ hΔ k ↦ (hcs w hw Δ hΔ k).2, ?_⟩
  let e_x := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n_x ↦ ℝ)
  let e_w := WithLp.equiv 2 (Fin n_w → ℝ)
  let step_cl : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_w) →
      Matrix (Fin n_p) (Fin n_p) ℝ → EuclideanSpace ℝ (Fin n_x) := fun x w δ ↦
    e_x.symm (sys.step (e_x x) (π (e_x x)) (e_w w) δ)
  let 𝕏 : Set (EuclideanSpace ℝ (Fin n_x)) := e_x ⁻¹' polytopeP0x sys N Y z t_stage t_term
  let V : EuclideanSpace ℝ (Fin n_x) → ℝ := fun x ↦
    mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N (e_x x)
  have h𝕏_comp : IsCompact 𝕏 := by
    have him : 𝕏 = e_x.symm '' polytopeP0x sys N Y z t_stage t_term := by
      ext x
      simp only [𝕏, mem_preimage, mem_image]
      exact ⟨fun hx ↦ ⟨e_x x, hx, e_x.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, e_x.apply_symm_apply]; exact hy⟩
    rw [him]
    exact (isCompact_polytopeP0x sys N hN Y z t_stage t_term hC hC_ne).image e_x.symm.continuous
  have h𝕏_0 : (0 : EuclideanSpace ℝ (Fin n_x)) ∈ interior 𝕏 := by
    have he0 : e_x (0 : EuclideanSpace ℝ (Fin n_x)) = 0 := map_zero e_x
    exact (interior_mono (subset_refl 𝕏) <| by
      refine mem_interior.mpr ⟨e_x ⁻¹' interior (polytopeP0x sys N Y z t_stage t_term),
        preimage_mono interior_subset, isOpen_interior.preimage e_x.continuous, by
          change e_x 0 ∈ interior (polytopeP0x sys N Y z t_stage t_term)
          rwa [he0]⟩)
  have hrpi : Dynamics.IsRobustPosInvariant step_cl 𝕏 sys.euclidDisturbanceSet
      sys.uncertaintySet := by
    intro x hx w hw δ hδ
    have hx' : (feasibleInputSeqs sys N Y z t_stage t_term (e_x x)).Nonempty :=
      (mem_polytopeP0x_iff_nonempty sys N Y z t_stage t_term (e_x x)).mp hx
    have hr := isRecursivelyFeasible_of_isStronglyRecursivelyFeasible sys N hN Y z t_stage t_term
      hsrf π hpi (e_x x) hx' (e_w w) hw δ hδ
    change e_x (e_x.symm (sys.step (e_x x) (π (e_x x)) (e_w w) δ)) ∈
      polytopeP0x sys N Y z t_stage t_term
    rw [e_x.apply_symm_apply, mem_polytopeP0x_iff_nonempty]
    exact hr
  have hP0_ne : (polytopeP0 sys N Y z t_stage t_term).Nonempty := by
    obtain ⟨u0, hu0⟩ := hx₀
    exact ⟨Sum.elim x₀ (Function.uncurry u0),
      (mem_polytopeP0_iff_isOnlineMPCFeasible sys N Y z t_stage t_term _ _).mpr
        ((mem_feasibleInputSeqs_iff sys N Y z t_stage t_term _ _).mp hu0)⟩
  have h0_P0 := zero_mem_polytopeP0_of_offline sys hnΔ hN hΛ_nn hΛ_mul hΛ_rhs hQx hQu hQN heps
    hPx hPu hlmi hC hC_ne hw0 hP0_ne
  have hV0 : V 0 = 0 := by
    change mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N (e_x 0) = 0
    rw [map_zero]
    exact mpcValueFun_zero_of_zero_mem sys hQx hQu hQN h0_P0
  have hV_cont : ContinuousOn V 𝕏 :=
    (continuousOn_mpcValueFun sys N Y z t_stage t_term hQx hQu hQN).comp
      e_x.continuous.continuousOn (fun _ hx ↦ hx)
  obtain ⟨c_x, hc_x, hray_Qx⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hQx
  obtain ⟨c_px, hc_px, hray_Px⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hPx
  let σ₁ : ℝ → ℝ := fun r ↦ c_x * r ^ 2
  let σ₃ : ℝ → ℝ := fun r ↦ c_px * r ^ 2
  let Q_s := trajCostMatrix N Q_x Q_u Q_N
  let M_entry : ℝ := ∑ j : Fin n_Δ, ∑ r, ∑ c : Fin n_w, |matCM sys N j (M j) r c|
  let Q_entry : ℝ := ∑ r, ∑ p, |Q_s r p|
  let C_gain : ℝ := (1 + eps⁻¹) * Q_entry * M_entry ^ 2 + 1
  have hC_gain_pos : 0 < C_gain := by
    have h1 : 0 ≤ (1 + eps⁻¹) * Q_entry * M_entry ^ 2 := by
      have : 0 ≤ Q_entry := Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun p _ ↦ abs_nonneg _
      positivity
    linarith
  let lam₂ : ℝ → ℝ := fun r ↦ C_gain * r ^ 2
  have hσ₁ : ODE.IsClassKInf σ₁ := (ODE.isClassKInf_pow (n := 2) (by decide)).const_mul hc_x
  have hσ₃ : ODE.IsClassKInf σ₃ := (ODE.isClassKInf_pow (n := 2) (by decide)).const_mul hc_px
  have hlam₂ : ODE.IsClassK lam₂ := (ODE.isClassK_pow (n := 2) (by decide)).const_mul hC_gain_pos
  have hnorm_sq_dot : ∀ x : EuclideanSpace ℝ (Fin n_x),
      ‖x‖ ^ 2 = (e_x x) ⬝ᵥ (e_x x) := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    rfl
  have hlow : ∀ x ∈ 𝕏, σ₁ ‖x‖ ≤ V x := fun x _ ↦ by
    dsimp only [σ₁, V]
    rw [hnorm_sq_dot, mpcValueFun_eq_onlineMPCQuadCost sys hQx hQu hQN, onlineMPCQuadCost_def]
    let uStar := mpcOptInputSeq sys N Y z t_stage t_term Q_x Q_u Q_N (e_x x)
    let xHat := nomRollout sys.A sys.B N (e_x x) uStar
    have hN_nn : 0 ≤ xHat (Fin.last N) ⬝ᵥ (Q_N *ᵥ xHat (Fin.last N)) := by
      simpa using hQN.posSemidef.dotProduct_mulVec_nonneg _
    have hterm0 : e_x x ⬝ᵥ (Q_x *ᵥ e_x x) ≤ ∑ i : Fin N,
        (xHat i.castSucc ⬝ᵥ (Q_x *ᵥ xHat i.castSucc) + uStar i ⬝ᵥ (Q_u *ᵥ uStar i)) := by
      have hx0_nn : 0 ≤ uStar ⟨0, hN⟩ ⬝ᵥ (Q_u *ᵥ uStar ⟨0, hN⟩) := by
        simpa using hQu.posSemidef.dotProduct_mulVec_nonneg _
      have hcast0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := Fin.ext rfl
      have hsingle := Finset.single_le_sum
        (f := fun i : Fin N ↦
          xHat i.castSucc ⬝ᵥ (Q_x *ᵥ xHat i.castSucc) + uStar i ⬝ᵥ (Q_u *ᵥ uStar i))
        (fun i _ ↦ add_nonneg
          (by simpa using hQx.posSemidef.dotProduct_mulVec_nonneg _)
          (by simpa using hQu.posSemidef.dotProduct_mulVec_nonneg _))
        (Finset.mem_univ ⟨0, hN⟩)
      have hxhat0 : xHat (⟨0, hN⟩ : Fin N).castSucc = e_x x := by
        rw [hcast0]; exact nomRollout_zero sys.A sys.B N (e_x x) uStar
      rw [hxhat0] at hsingle
      linarith
    linarith [hray_Qx (e_x x)]
  have hdec : ∀ x ∈ 𝕏, ∀ w ∈ sys.euclidDisturbanceSet, ∀ δ ∈ sys.uncertaintySet,
      V (step_cl x w δ) - V x ≤ -σ₃ ‖x‖ + lam₂ ‖w‖ := fun x hx w hw δ hδ ↦ by
    have hdesc := mpcValueFun_step_descent sys hN hΛ_nn hΛ_mul hΛ_rhs hQx hQu hQN heps hPu hlmi
      x hx w hw δ hδ
    dsimp only at hdesc
    have hdesc' : mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N
          (sys.step (e_x x) (π (e_x x)) (e_w w) δ) -
          mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N (e_x x) ≤
        -((e_x x) ⬝ᵥ (P_x *ᵥ (e_x x))) + C_gain * ‖w‖ ^ 2 := hdesc
    dsimp only [V, step_cl, σ₃, lam₂]
    change mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N
        (e_x (e_x.symm (sys.step (e_x x) (π (e_x x)) (e_w w) δ))) -
        mpcValueFun sys N Y z t_stage t_term Q_x Q_u Q_N (e_x x) ≤ _
    rw [e_x.apply_symm_apply, hnorm_sq_dot]
    linarith [hray_Px (e_x x), hdesc']
  have hlyap : Dynamics.IsRegionalISSLyapunov step_cl 𝕏 sys.euclidDisturbanceSet
      sys.uncertaintySet V :=
    Dynamics.isRegionalISSLyapunov_of_continuousOn h𝕏_comp h𝕏_0 hV_cont hV0 hσ₁ hσ₃ hlam₂ hlow hdec
  exact Dynamics.isRegionalISS_of_isRegionalISSLyapunov h𝕏_comp h𝕏_0 hrpi hlyap

/-- Unconditional-on-interior corollary of Theorem 4 (`closedLoop_mpc_props`):
`0 ∈ interior (polytopeP0x ...)` follows automatically from `IsOfflineOptFeasible` (when
`0 < n_x`) or from `Subsingleton (Fin 0 → ℝ)` together with initial feasibility (when `n_x = 0`).
-/
theorem closedLoop_mpc_props_of_offline (N : ℕ) (hN : 0 < N) (hnΔ : 0 < n_Δ)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (alpha : ℝ) (u_vert : (Fin n_x ⊕ Fin n_x) → Fin N → Fin n_u → ℝ)
    (Λ : Fin n_Δ → Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
      (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    (hoff : IsOfflineOptFeasible sys N hN Y z t_stage t_term alpha u_vert Λ K M KΔ)
    (Q_x : Matrix (Fin n_x) (Fin n_x) ℝ) (Q_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Q_N : Matrix (Fin n_x) (Fin n_x) ℝ)
    (hQx : Q_x.PosDef) (hQu : Q_u.PosDef) (hQN : Q_N.PosDef)
    (eps : ℝ) (heps : 0 < eps)
    (P_x : Matrix (Fin n_x) (Fin n_x) ℝ)
    (P_u : Matrix (Fin N × Fin n_u) (Fin N × Fin n_u) ℝ)
    (hPx : P_x.PosDef) (hPu : P_u.PosDef)
    (hlmi : SatisfiesTermCostLMI sys N hN Q_x Q_u Q_N eps P_x P_u K KΔ)
    (hC : IsCompact sys.constraintSet)
    (hC0 : ((0 : Fin n_x → ℝ), (0 : Fin n_u → ℝ)) ∈ sys.constraintSet)
    (hw0 : (0 : Fin n_w → ℝ) ∈ sys.disturbanceSet)
    (x₀ : Fin n_x → ℝ) (hx₀ : (feasibleInputSeqs sys N Y z t_stage t_term x₀).Nonempty) :
    let π := mpcPolicy sys N hN Y z t_stage t_term Q_x Q_u Q_N
    (∀ (w : ℕ → Fin n_w → ℝ), (∀ k, w k ∈ sys.disturbanceSet) →
      ∀ (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ), (∀ k, Δ k ∈ sys.uncertaintySet) → ∀ k : ℕ,
        (feasibleInputSeqs sys N Y z t_stage t_term (closedLoopTraj sys π w Δ x₀ k)).Nonempty) ∧
    (∀ (w : ℕ → Fin n_w → ℝ), (∀ k, w k ∈ sys.disturbanceSet) →
      ∀ (Δ : ℕ → Matrix (Fin n_p) (Fin n_p) ℝ), (∀ k, Δ k ∈ sys.uncertaintySet) → ∀ k : ℕ,
        (closedLoopTraj sys π w Δ x₀ k, π (closedLoopTraj sys π w Δ x₀ k)) ∈
          sys.constraintSet) ∧
    Dynamics.IsRegionalISS
      (fun (x : EuclideanSpace ℝ (Fin n_x)) (w : EuclideanSpace ℝ (Fin n_w))
          (δ : Matrix (Fin n_p) (Fin n_p) ℝ) ↦
        (WithLp.equiv 2 (Fin n_x → ℝ)).symm
          (sys.step (WithLp.equiv 2 (Fin n_x → ℝ) x)
            (π (WithLp.equiv 2 (Fin n_x → ℝ) x)) (WithLp.equiv 2 (Fin n_w → ℝ) w) δ))
      ((WithLp.equiv 2 (Fin n_x → ℝ)) ⁻¹' polytopeP0x sys N Y z t_stage t_term)
      sys.euclidDisturbanceSet sys.uncertaintySet := by
  have h0_int : (0 : Fin n_x → ℝ) ∈ interior (polytopeP0x sys N Y z t_stage t_term) := by
    by_cases hnx : n_x = 0
    · exact zero_mem_interior_polytopeP0x_of_zero_dim sys hnx hx₀
    · exact zero_mem_interior_polytopeP0x_of_isOfflineOptFeasible sys (Nat.pos_of_ne_zero hnx) hoff
  exact closedLoop_mpc_props sys N hN hnΔ Y z t_stage t_term alpha u_vert Λ K M KΔ hoff
    Q_x Q_u Q_N hQx hQu hQN eps heps P_x P_u hPx hPu hlmi hC hC0 hw0 x₀ hx₀ h0_int

end StabilityAndTheorem4

end Papers.arxiv_2303_11021
