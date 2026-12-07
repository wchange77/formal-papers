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

public import Papers.arxiv_2303_11021.RecursiveFeasibility

/-!
# Necessary and Sufficient Conditions for SRF and Feedback Parameterization

Formalization of Section 4 Theorem 2 (`Thm:NecSuff`) and Section 5 (`eq:InputParameterization`,
`eq:Poytope_P1_P2j`, Theorem 3 `Thm:SuffCond`, Lemma 1 `Lem:Farkas`, and Proposition 1
`Prop:LambdaRefo`) from *Once upon a time step: A closed-loop approach to robust MPC design*
(`arXiv:2303.11021v1`, `CLR_main.tex`):

- **Theorem 2 (`isStronglyRecursivelyFeasible_iff_vertices`)**: vertex-wise necessary and
  sufficient characterization of strong recursive feasibility via $\mathbf{C}_{\mathbf{s}}^j$ and
  $\mathbf{C}_{\mathbf{w}}^j$.
- **Feedback parameterization (`paramInputSeq`, `matLK`, `matCK`, `matCM`, `polytopeP1`,
  `polytopeP2`)**: closed-loop trajectory representation under affine disturbance and perturbation
  feedback, convex-combination trajectory identity (`S_mat_mulVec_convexCombo_paramInputSeq_eq`),
  and **Theorem 3 (`isStronglyRecursivelyFeasible_of_subset_polytopeP2`)**.
- **Lemma 1 (`polytope_subset_iff_exists_nonneg_dual`,
  `polytope_subset_iff_exists_nonneg_dual_of_trivial_recession`)** and empty-polyhedron
  counterexample (`exists_polytope_subset_not_exists_dual_of_empty`).
- **Proposition 1 (`subset_polytopeP2_iff_exists_lambda_of_nonempty`,
  `subset_polytopeP2_iff_exists_lambda_of_compact`)**: Farkas dual reformulation of
  $\mathbb{P}_1 \subseteq \mathbb{P}_2^j$.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2303_11021

section VertexCharacterization

variable {n_x n_u n_p n_w n_Δ n_Hw n_c n_Y : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Convex-hull decomposition for `sys.uncertaintySet`: every `Δ ∈ sys.uncertaintySet` is a
convex combination `∑ j, τ j • sys.ΔVert j` with `0 ≤ τ j` and `∑ j, τ j = 1`. -/
theorem exists_convexCombo_uncertaintySet {Δ : Matrix (Fin n_p) (Fin n_p) ℝ}
    (hΔ : Δ ∈ sys.uncertaintySet) :
    ∃ τ : Fin n_Δ → ℝ, (∀ j, 0 ≤ τ j) ∧ (∑ j : Fin n_Δ, τ j = 1) ∧
      (∑ j : Fin n_Δ, τ j • sys.ΔVert j = Δ) := by
  let S : Set (Matrix (Fin n_p) (Fin n_p) ℝ) :=
    {M | ∃ τ : Fin n_Δ → ℝ, (∀ j, 0 ≤ τ j) ∧ (∑ j : Fin n_Δ, τ j = 1) ∧
      (∑ j : Fin n_Δ, τ j • sys.ΔVert j = M)}
  have hS_conv : Convex ℝ S := by
    rintro M₁ ⟨τ₁, hτ₁_nn, hτ₁_sum, rfl⟩ M₂ ⟨τ₂, hτ₂_nn, hτ₂_sum, rfl⟩ a b ha hb hab
    refine ⟨fun j ↦ a * τ₁ j + b * τ₂ j, fun j ↦ add_nonneg (mul_nonneg ha (hτ₁_nn j))
      (mul_nonneg hb (hτ₂_nn j)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hτ₁_sum, hτ₂_sum, mul_one, hab]
    · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  have hS_range : Set.range sys.ΔVert ⊆ S := by
    rintro _ ⟨j₀, rfl⟩
    classical
    refine ⟨fun j ↦ if j = j₀ then 1 else 0, fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · simp
    · simp
  exact convexHull_min hS_range hS_conv hΔ

/-- Vertex state-input transition matrix $\mathbf{C}_{\mathbf{s}}^j = \mathbf{L} +
\mathbf{S}_x B_p \Delta^j D_{xu}$. -/
def vertexCs (N : ℕ) (j : Fin n_Δ) :
    Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (Fin n_x ⊕ (Fin N × Fin n_u)) ℝ :=
  Lmat sys N + Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N

/-- Definitional equality for `vertexCs`. -/
lemma vertexCs_def (N : ℕ) (j : Fin n_Δ) :
    vertexCs sys N j = Lmat sys N + Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N := rfl

/-- Vertex disturbance gain matrix $\mathbf{C}_{\mathbf{w}}^j = \mathbf{S}_x (B_w +
B_p \Delta^j D_w)$. -/
def vertexCw (N : ℕ) (j : Fin n_Δ) :
    Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (Fin n_w) ℝ :=
  Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw)

/-- Definitional equality for `vertexCw`. -/
lemma vertexCw_def (N : ℕ) (j : Fin n_Δ) :
    vertexCw sys N j = Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw) := rfl

/-- **Theorem 2 (`Thm:NecSuff`)**: strong recursive feasibility holds if and only if for every
feasible condensed vector $\mathbf{s} \in \mathbb{P}_0$, every disturbance $w \in \mathcal{W}$,
and every uncertainty vertex index $j \in \{0, \dots, n_\Delta - 1\}$, there exists a next-step
control sequence $\hat{\mathbf{u}}_{k+1}^j$ satisfying
$\mathbf{H}_{xu}(\mathbf{C}_{\mathbf{s}}^j \mathbf{s} + \mathbf{C}_{\mathbf{w}}^j w +
\mathbf{S}_u \hat{\mathbf{u}}_{k+1}^j) \le \mathbf{b} - \mathbf{t}$. -/
theorem isStronglyRecursivelyFeasible_iff_vertices (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term ↔
      ∀ s ∈ polytopeP0 sys N Y z t_stage t_term, ∀ w ∈ sys.disturbanceSet, ∀ j : Fin n_Δ,
        ∃ u_next : Fin N → Fin n_u → ℝ,
          Hxu sys N Y *ᵥ (vertexCs sys N j *ᵥ s + vertexCw sys N j *ᵥ w +
              Su sys N *ᵥ Function.uncurry u_next) ≤
            bVec sys N z - tVec N t_stage t_term := by
  rw [isStronglyRecursivelyFeasible_iff_polytopeP0]
  constructor
  · intro hsrf s hs w hw j
    let x : Fin n_x → ℝ := fun a ↦ s (Sum.inl a)
    let u : Fin N → Fin n_u → ℝ := fun i l ↦ s (Sum.inr (i, l))
    have hs_eq : Sum.elim x (Function.uncurry u) = s := by ext (a | ⟨i, l⟩) <;> rfl
    have hs_mem : Sum.elim x (Function.uncurry u) ∈ polytopeP0 sys N Y z t_stage t_term := by
      rwa [hs_eq]
    obtain ⟨u_next, hu_next⟩ :=
      hsrf x u hs_mem w hw (sys.ΔVert j) (sys.vertex_mem_uncertaintySet j)
    refine ⟨u_next, ?_⟩
    rw [mem_polytopeP0_iff, ← mulVec_mulVec, S_mat_mulVec_step_eq sys N hN, hs_eq] at hu_next
    exact hu_next
  · intro hvert
    let Good : Set (Matrix (Fin n_p) (Fin n_p) ℝ) :=
      {Δ | ∀ x u, Sum.elim x (Function.uncurry u) ∈ polytopeP0 sys N Y z t_stage t_term →
        ∀ w ∈ sys.disturbanceSet, ∃ u_next : Fin N → Fin n_u → ℝ,
          Sum.elim (sys.step x (u ⟨0, hN⟩) w Δ) (Function.uncurry u_next) ∈
            polytopeP0 sys N Y z t_stage t_term}
    have hGood_conv : Convex ℝ Good := by
      intro Δ₁ h₁ Δ₂ h₂ a b ha hb hab x u hu w hw
      obtain ⟨u₁, hu₁⟩ := h₁ x u hu w hw
      obtain ⟨u₂, hu₂⟩ := h₂ x u hu w hw
      refine ⟨fun i j ↦ a * u₁ i j + b * u₂ i j, ?_⟩
      have hstep : sys.step x (u ⟨0, hN⟩) w (a • Δ₁ + b • Δ₂) =
          a • sys.step x (u ⟨0, hN⟩) w Δ₁ + b • sys.step x (u ⟨0, hN⟩) w Δ₂ := by
        ext r
        simp only [UncertainLFTPlant.step_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.add_mulVec, Matrix.smul_mulVec, mulVec_add, mulVec_smul]
        calc (sys.A *ᵥ x) r + (sys.B *ᵥ u ⟨0, hN⟩) r +
              (a * (sys.Bp *ᵥ Δ₁ *ᵥ sys.outputChan x (u ⟨0, hN⟩) w) r +
                b * (sys.Bp *ᵥ Δ₂ *ᵥ sys.outputChan x (u ⟨0, hN⟩) w) r) + (sys.Bw *ᵥ w) r
            = (a + b) * ((sys.A *ᵥ x) r + (sys.B *ᵥ u ⟨0, hN⟩) r) +
                (a * (sys.Bp *ᵥ Δ₁ *ᵥ sys.outputChan x (u ⟨0, hN⟩) w) r +
                  b * (sys.Bp *ᵥ Δ₂ *ᵥ sys.outputChan x (u ⟨0, hN⟩) w) r) +
                (a + b) * (sys.Bw *ᵥ w) r := by rw [hab, one_mul, one_mul]
          _ = _ := by ring
      have helim : Sum.elim (sys.step x (u ⟨0, hN⟩) w (a • Δ₁ + b • Δ₂))
            (Function.uncurry fun i j ↦ a * u₁ i j + b * u₂ i j) =
          a • Sum.elim (sys.step x (u ⟨0, hN⟩) w Δ₁) (Function.uncurry u₁) +
            b • Sum.elim (sys.step x (u ⟨0, hN⟩) w Δ₂) (Function.uncurry u₂) := by
        ext (r | ⟨i, l⟩)
        · simp [hstep]
        · simp [Function.uncurry]
      rw [helim]
      exact convex_polytopeP0 sys N Y z t_stage t_term hu₁ hu₂ ha hb hab
    have hGood_range : Set.range sys.ΔVert ⊆ Good := by
      rintro _ ⟨j, rfl⟩ x u hu w hw
      obtain ⟨u_next, hu_next⟩ := hvert (Sum.elim x (Function.uncurry u)) hu w hw j
      refine ⟨u_next, ?_⟩
      rw [mem_polytopeP0_iff, ← mulVec_mulVec, S_mat_mulVec_step_eq sys N hN]
      exact hu_next
    intro x u hu w hw Δ hΔ
    exact convexHull_min hGood_range hGood_conv hΔ x u hu w hw

end VertexCharacterization

section FeedbackParameterization

variable {n_x n_u n_p n_w n_Δ n_Hw n_c n_Y : ℕ}
  (sys : UncertainLFTPlant n_x n_u n_p n_w n_Δ n_Hw n_c)

/-- Nominal shifted control sequence $\hat{u}_{\mathrm{nom}, i}^j$ equal to $\hat{u}_{i+1|k}$
for $i < N - 1$ and $K^j \hat{x}_{N|k}$ for $i = N - 1$. -/
def paramNomSeq (N : ℕ) (_hN : 0 < N) (K_j : Matrix (Fin n_u) (Fin n_x) ℝ)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) (i : Fin N) : Fin n_u → ℝ :=
  if h : i.1 + 1 < N then u ⟨i.1 + 1, h⟩ else K_j *ᵥ nomRollout sys.A sys.B N x u (Fin.last N)

/-- Parameterized candidate control input sequence `\eqref{eq:InputParameterization}` for vertex
`j`: $\hat{u}_{i|k+1}^j = \hat{u}_{\mathrm{nom}, i}^j + M_i^j B_w w_k + K_{i,\Delta}^j y_k$
with $y_k = [x_k^\top \;\; u_{0|k}^\top]^\top$. -/
def paramInputSeq (N : ℕ) (hN : 0 < N) (K_j : Matrix (Fin n_u) (Fin n_x) ℝ)
    (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) (w : Fin n_w → ℝ) (i : Fin N) : Fin n_u → ℝ :=
  paramNomSeq sys N hN K_j x u i + M_j i *ᵥ (sys.Bw *ᵥ w) +
    KΔ_j i *ᵥ Sum.elim x (u ⟨0, hN⟩)

/-- Stacked disturbance feedback matrix $\mathbf{M}^j \in \mathbb{R}^{N n_u \times n_x}$. -/
def matMStack (N : ℕ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ) :
    Matrix (Fin N × Fin n_u) (Fin n_x) ℝ :=
  Matrix.of fun (i, l) a ↦ M_j i l a

/-- Entry evaluation of `matMStack`. -/
@[simp, grind =] lemma matMStack_apply (N : ℕ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (p : Fin N × Fin n_u) (a : Fin n_x) : matMStack N M_j p a = M_j p.1 p.2 a := rfl

/-- Stacked perturbation feedback matrix $\mathbf{K}_\Delta^j \in \mathbb{R}^{N n_u \times
(n_x + n_u)}$. -/
def matKΔStack (N : ℕ) (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    Matrix (Fin N × Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ :=
  Matrix.of fun (i, l) col ↦ KΔ_j i l col

/-- Entry evaluation of `matKΔStack`. -/
@[simp, grind =] lemma matKΔStack_apply (N : ℕ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) (p : Fin N × Fin n_u)
    (col : Fin n_x ⊕ Fin n_u) : matKΔStack N KΔ_j p col = KΔ_j p.1 p.2 col := rfl

/-- Extraction matrix $[I_{n_x + n_u} \;\; 0_{n_x + n_u, (N-1)n_u}]$ mapping
$\mathbf{s}_k = [x_k^\top \;\; \hat{\mathbf{u}}_k^\top]^\top$ to
$y_k = [x_k^\top \;\; \hat{u}_{0|k}^\top]^\top$. -/
def projY (n_x n_u N : ℕ) (hN : 0 < N) :
    Matrix (Fin n_x ⊕ Fin n_u) (Fin n_x ⊕ (Fin N × Fin n_u)) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl a, Sum.inl a' => if a = a' then 1 else 0
    | Sum.inr l, Sum.inr (m, l') => if m = ⟨0, hN⟩ ∧ l = l' then 1 else 0
    | _, _ => 0

private lemma projY_mulVec_eq {N : ℕ} (hN : 0 < N) (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    projY n_x n_u N hN *ᵥ Sum.elim x (Function.uncurry u) = Sum.elim x (u ⟨0, hN⟩) := by
  ext (a | l)
  · simp [projY, mulVec, dotProduct]
  · simp only [projY, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add,
      Function.uncurry_apply_pair, ite_mul, one_mul]
    rw [Finset.sum_eq_single ⟨0, hN⟩]
    · simp
    · intro m _ hm; simp [hm]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))

/-- Shifted nominal closed-loop matrix $\mathbf{L}_K^j$ defined in Section 5 (`CLR_main.tex`,
lines 603–607). -/
def matLK (N : ℕ) (_hN : 0 < N) (K_j : Matrix (Fin n_u) (Fin n_x) ℝ) :
    Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (Fin n_x ⊕ (Fin N × Fin n_u)) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl (r, a), Sum.inl a' =>
      if r.1 < N then (sys.A ^ (r.1 + 1)) a a' else ((sys.A + sys.B * K_j) * sys.A ^ N) a a'
    | Sum.inl (r, a), Sum.inr (m, j) =>
      if r.1 < N then
        if m.1 ≤ r.1 then (sys.A ^ (r.1 - m.1) * sys.B) a j else 0
      else ((sys.A + sys.B * K_j) * (sys.A ^ (N - 1 - m.1) * sys.B)) a j
    | Sum.inr (i, l), Sum.inl a' => if i.1 + 1 < N then 0 else (K_j * sys.A ^ N) l a'
    | Sum.inr (i, l), Sum.inr (m, j) =>
      if i.1 + 1 < N then if m.1 = i.1 + 1 ∧ l = j then 1 else 0
      else (K_j * (sys.A ^ (N - 1 - m.1) * sys.B)) l j

/-- Entry evaluation of `matLK`. -/
@[simp, grind =] lemma matLK_apply (N : ℕ) (hN : 0 < N) (K_j : Matrix (Fin n_u) (Fin n_x) ℝ)
    (row : (Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u))
    (col : Fin n_x ⊕ (Fin N × Fin n_u)) : matLK sys N hN K_j row col = match row, col with
      | Sum.inl (r, a), Sum.inl a' =>
        if r.1 < N then (sys.A ^ (r.1 + 1)) a a' else ((sys.A + sys.B * K_j) * sys.A ^ N) a a'
      | Sum.inl (r, a), Sum.inr (m, j) =>
        if r.1 < N then
          if m.1 ≤ r.1 then (sys.A ^ (r.1 - m.1) * sys.B) a j else 0
        else ((sys.A + sys.B * K_j) * (sys.A ^ (N - 1 - m.1) * sys.B)) a j
      | Sum.inr (i, l), Sum.inl a' => if i.1 + 1 < N then 0 else (K_j * sys.A ^ N) l a'
      | Sum.inr (i, l), Sum.inr (m, j) =>
        if i.1 + 1 < N then if m.1 = i.1 + 1 ∧ l = j then 1 else 0
        else (K_j * (sys.A ^ (N - 1 - m.1) * sys.B)) l j := rfl

private lemma nomRollout_step_shift (N : ℕ) (hN : 0 < N) (K_j : Matrix (Fin n_u) (Fin n_x) ℝ)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    ∀ (k : ℕ) (hk : k < N),
      nomRollout sys.A sys.B N (sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩)
          (paramNomSeq sys N hN K_j x u) ⟨k, Nat.lt_succ_of_lt hk⟩ =
        nomRollout sys.A sys.B N x u ⟨k + 1, Nat.succ_lt_succ hk⟩
  | 0, hk => by
    have h0 : (⟨0, Nat.lt_succ_of_lt hk⟩ : Fin (N + 1)) = 0 := Fin.ext rfl
    have h1 : (⟨1, Nat.succ_lt_succ hk⟩ : Fin (N + 1)) = (⟨0, hk⟩ : Fin N).succ := Fin.ext rfl
    have hcast0 : (⟨0, hk⟩ : Fin N).castSucc = 0 := Fin.ext rfl
    have hidx : (⟨0, hk⟩ : Fin N) = ⟨0, hN⟩ := Fin.ext rfl
    rw [h0, h1, nomRollout_zero, nomRollout_succ, hcast0, nomRollout_zero, hidx]
  | k + 1, hk => by
    have hkN : k < N := Nat.lt_of_succ_lt hk
    have hk1 : (⟨k + 1, Nat.lt_succ_of_lt hk⟩ : Fin (N + 1)) = (⟨k, hkN⟩ : Fin N).succ :=
      Fin.ext rfl
    have hk2 : (⟨k + 2, Nat.succ_lt_succ hk⟩ : Fin (N + 1)) = (⟨k + 1, hk⟩ : Fin N).succ :=
      Fin.ext rfl
    have ih := nomRollout_step_shift N hN K_j x u k hkN
    have hcast1 : (⟨k, hkN⟩ : Fin N).castSucc = ⟨k, Nat.lt_succ_of_lt hkN⟩ := Fin.ext rfl
    have hcast2 : (⟨k + 1, hk⟩ : Fin N).castSucc = ⟨k + 1, Nat.succ_lt_succ hkN⟩ := Fin.ext rfl
    rw [hk1, hk2, nomRollout_succ, nomRollout_succ, hcast1, hcast2, ih]
    simp only [paramNomSeq, hk, ↓reduceDIte]

private lemma nomRollout_last_shift (N : ℕ) (hN : 0 < N) (K_j : Matrix (Fin n_u) (Fin n_x) ℝ)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    nomRollout sys.A sys.B N (sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩)
        (paramNomSeq sys N hN K_j x u) (Fin.last N) =
      (sys.A + sys.B * K_j) *ᵥ nomRollout sys.A sys.B N x u (Fin.last N) := by
  have hNm1 : N - 1 < N := Nat.sub_lt hN Nat.zero_lt_one
  let idx : Fin N := ⟨N - 1, hNm1⟩
  have hlast : Fin.last N = idx.succ := Fin.ext (by simp [idx]; omega)
  have hcast : idx.castSucc = ⟨N - 1, Nat.lt_succ_of_lt hNm1⟩ := Fin.ext rfl
  have hnot : ¬ (idx.1 + 1 < N) := by simp [idx]; omega
  rw [hlast, nomRollout_succ, hcast, nomRollout_step_shift sys N hN K_j x u (N - 1) hNm1]
  have hlast_eq : (⟨N - 1 + 1, Nat.succ_lt_succ hNm1⟩ : Fin (N + 1)) = Fin.last N :=
    Fin.ext (by simp; omega)
  rw [hlast_eq]
  simp only [paramNomSeq, hnot, ↓reduceDIte]
  rw [Matrix.add_mulVec, mulVec_mulVec, ← hlast]

private lemma nomRollout_eq_mulVec_of_matLK (N : ℕ) (hN : 0 < N)
    (K_j : Matrix (Fin n_u) (Fin n_x) ℝ) (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) :
    matLK sys N hN K_j *ᵥ Sum.elim x (Function.uncurry u) =
      Lmat sys N *ᵥ Sum.elim x (Function.uncurry u) +
        Su sys N *ᵥ Function.uncurry (paramNomSeq sys N hN K_j x u) := by
  have hrhs : Lmat sys N *ᵥ Sum.elim x (Function.uncurry u) +
        Su sys N *ᵥ Function.uncurry (paramNomSeq sys N hN K_j x u) =
      Sum.elim (Function.uncurry (nomRollout sys.A sys.B N (sys.A *ᵥ x + sys.B *ᵥ u ⟨0, hN⟩)
          (paramNomSeq sys N hN K_j x u)))
        (Function.uncurry (paramNomSeq sys N hN K_j x u)) := by
    rw [L_mat_mulVec_eq sys N hN, ← S_mat_mulVec_eq sys N, S_mat_def,
      Matrix.fromCols_mulVec_sumElim]
  rw [hrhs]
  ext row; rcases row with ⟨r, a⟩ | ⟨i, l⟩
  · by_cases hr : r.1 < N
    · have hr_eq : r = ⟨r.1, Nat.lt_succ_of_lt hr⟩ := Fin.ext rfl
      rw [Sum.elim_inl, Function.uncurry_apply_pair, hr_eq,
        nomRollout_step_shift sys N hN K_j x u r.1 hr, nomRollout_eq_pow_add_sum]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
        Sum.elim_inr, matLK_apply, hr, Function.uncurry_apply_pair, Pi.add_apply,
        Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hiff : m.1 < r.1 + 1 ↔ m.1 ≤ r.1 := Nat.lt_succ_iff
      by_cases hm : m.1 ≤ r.1
      · have hm1 : m.1 < (⟨r.1 + 1, Nat.succ_lt_succ hr⟩ : Fin (N + 1)).1 := hiff.mpr hm
        simp [hm, hm1, mulVec, dotProduct]
      · have hm1 : ¬ m.1 < (⟨r.1 + 1, Nat.succ_lt_succ hr⟩ : Fin (N + 1)).1 := fun h ↦
          hm (hiff.mp h)
        simp [hm, hm1]
    · have hr_lt := r.isLt
      have hrN : r = Fin.last N := Fin.ext (by rw [Fin.val_last]; omega)
      subst hrN
      rw [Sum.elim_inl, Function.uncurry_apply_pair, nomRollout_last_shift sys N hN,
        nomRollout_eq_pow_add_sum]
      simp only [mulVec_add, mulVec_mulVec, Pi.add_apply, Matrix.mulVec_sum]
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
        Sum.elim_inr, matLK_apply, Function.uncurry_apply_pair, Fin.val_last, Nat.lt_irrefl,
        ↓reduceIte, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [m.isLt, ↓reduceIte, mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      ring
  · simp only [Sum.elim_inr, Function.uncurry_apply_pair, mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, matLK_apply]
    by_cases hi : i.1 + 1 < N
    · simp only [hi, ↓reduceDIte, zero_mul, paramNomSeq, ite_mul, one_mul]
      rw [Finset.sum_eq_single (⟨i.1 + 1, hi⟩ : Fin N)]
      · simp
      · intro m _ hm; have hm' : m.1 ≠ i.1 + 1 := fun h ↦ hm (Fin.ext h); simp [hm']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hi, ↓reduceDIte, paramNomSeq]
      rw [nomRollout_eq_pow_add_sum]
      simp only [mulVec_add, mulVec_mulVec, Pi.add_apply, Matrix.mulVec_sum, Finset.sum_apply,
        Fin.val_last]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [m.isLt, ↓reduceIte, mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      ring

/-- Feedback-closed-loop state-input matrix $\mathbf{C}_K^j$ mapping $\mathbf{s}_k$ to the
next-step predicted trajectory when $\Delta_k = \Delta^j$. -/
def matCK (N : ℕ) (hN : 0 < N) (j : Fin n_Δ) (K_j : Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (Fin n_x ⊕ (Fin N × Fin n_u)) ℝ :=
  matLK sys N hN K_j + Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N +
    Su sys N * matKΔStack N KΔ_j * projY n_x n_u N hN

/-- Definitional equality for `matCK`. -/
lemma matCK_def (N : ℕ) (hN : 0 < N) (j : Fin n_Δ) (K_j : Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    matCK sys N hN j K_j KΔ_j = matLK sys N hN K_j + Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N +
      Su sys N * matKΔStack N KΔ_j * projY n_x n_u N hN := rfl

/-- Feedback-closed-loop disturbance gain matrix $\mathbf{C}_M^j$ mapping $w_k$ to the
next-step predicted trajectory when $\Delta_k = \Delta^j$. -/
def matCM (N : ℕ) (j : Fin n_Δ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ) :
    Matrix ((Fin (N + 1) × Fin n_x) ⊕ (Fin N × Fin n_u)) (Fin n_w) ℝ :=
  Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw) + Su sys N * matMStack N M_j * sys.Bw

/-- Definitional equality for `matCM`. -/
lemma matCM_def (N : ℕ) (j : Fin n_Δ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ) :
    matCM sys N j M_j =
      Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw) + Su sys N * matMStack N M_j * sys.Bw :=
  rfl

/-- Exact condensed next-step identity under a convex combination of vertex feedback policies:
for $\Delta = \sum_j \tau_j \Delta^j$ and $\hat{\mathbf{u}}_{k+1} = \sum_j \tau_j
\hat{\mathbf{u}}_{k+1}^j$ (`paramInputSeq`),
$\mathbf{S} \mathbf{s}_{k+1} = \sum_j \tau_j (\mathbf{C}_K^j \mathbf{s}_k +
\mathbf{C}_M^j w_k)$. -/
theorem S_mat_mulVec_convexCombo_paramInputSeq_eq (N : ℕ) (hN : 0 < N)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    (x : Fin n_x → ℝ) (u : Fin N → Fin n_u → ℝ) (w : Fin n_w → ℝ)
    (τ : Fin n_Δ → ℝ) (hτ_sum : ∑ j : Fin n_Δ, τ j = 1) :
    Smat sys N *ᵥ Sum.elim (sys.step x (u ⟨0, hN⟩) w (∑ j : Fin n_Δ, τ j • sys.ΔVert j))
        (Function.uncurry fun i l ↦ ∑ j : Fin n_Δ,
          τ j * paramInputSeq sys N hN (K j) (M j) (KΔ j) x u w i l) =
      ∑ j : Fin n_Δ, τ j •
        (matCK sys N hN j (K j) (KΔ j) *ᵥ Sum.elim x (Function.uncurry u) +
          matCM sys N j (M j) *ᵥ w) := by
  let s := Sum.elim x (Function.uncurry u)
  have hsingle : ∀ j : Fin n_Δ,
      (Lmat sys N + Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N) *ᵥ s +
        (Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw)) *ᵥ w +
        Su sys N *ᵥ Function.uncurry (paramInputSeq sys N hN (K j) (M j) (KΔ j) x u w) =
      matCK sys N hN j (K j) (KΔ j) *ᵥ s + matCM sys N j (M j) *ᵥ w := by
    intro j
    have hu_decomp : Function.uncurry (paramInputSeq sys N hN (K j) (M j) (KΔ j) x u w) =
        Function.uncurry (paramNomSeq sys N hN (K j) x u) +
          matMStack N (M j) *ᵥ (sys.Bw *ᵥ w) +
          matKΔStack N (KΔ j) *ᵥ (projY n_x n_u N hN *ᵥ s) := by
      rw [projY_mulVec_eq]
      ext ⟨i, l⟩
      simp [paramInputSeq, mulVec, dotProduct, Matrix.mul_apply]
    have hLK := nomRollout_eq_mulVec_of_matLK sys N hN (K j) x u
    have h1 : (Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N) *ᵥ s +
        Su sys N *ᵥ (matKΔStack N (KΔ j) *ᵥ (projY n_x n_u N hN *ᵥ s)) =
        (Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N +
          Su sys N * matKΔStack N (KΔ j) * projY n_x n_u N hN) *ᵥ s := by
      simp only [add_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have h2 : Su sys N *ᵥ (matMStack N (M j) *ᵥ (sys.Bw *ᵥ w)) =
        (Su sys N * matMStack N (M j) * sys.Bw) *ᵥ w := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hu_decomp, mulVec_add, mulVec_add, add_mulVec]
    calc Lmat sys N *ᵥ s + (Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N) *ᵥ s +
          (Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw)) *ᵥ w +
          (Su sys N *ᵥ Function.uncurry (paramNomSeq sys N hN (K j) x u) +
            Su sys N *ᵥ (matMStack N (M j) *ᵥ (sys.Bw *ᵥ w)) +
            Su sys N *ᵥ (matKΔStack N (KΔ j) *ᵥ (projY n_x n_u N hN *ᵥ s)))
        = (Lmat sys N *ᵥ s + Su sys N *ᵥ Function.uncurry (paramNomSeq sys N hN (K j) x u)) +
            ((Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N) *ᵥ s +
              Su sys N *ᵥ (matKΔStack N (KΔ j) *ᵥ (projY n_x n_u N hN *ᵥ s))) +
            ((Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw)) *ᵥ w +
              Su sys N *ᵥ (matMStack N (M j) *ᵥ (sys.Bw *ᵥ w))) := by abel
      _ = matLK sys N hN (K j) *ᵥ s +
            (Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N +
              Su sys N * matKΔStack N (KΔ j) * projY n_x n_u N hN) *ᵥ s +
            ((Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw)) *ᵥ w +
              (Su sys N * matMStack N (M j) * sys.Bw) *ᵥ w) := by rw [← hLK, h1, h2]
      _ = matCK sys N hN j (K j) (KΔ j) *ᵥ s + matCM sys N j (M j) *ᵥ w := by
          simp only [matCK, matCM, add_mulVec, add_assoc]
  rw [S_mat_mulVec_step_eq sys N hN]
  have hsum_L : Lmat sys N = ∑ j : Fin n_Δ, τ j • Lmat sys N := by
    rw [← Finset.sum_smul, hτ_sum, one_smul]
  have hsum_Bw : sys.Bw = ∑ j : Fin n_Δ, τ j • sys.Bw := by
    rw [← Finset.sum_smul, hτ_sum, one_smul]
  have hu_sum : Function.uncurry (fun i l ↦ ∑ j : Fin n_Δ,
        τ j * paramInputSeq sys N hN (K j) (M j) (KΔ j) x u w i l) =
      ∑ j : Fin n_Δ, τ j • Function.uncurry (paramInputSeq sys N hN (K j) (M j) (KΔ j) x u w) := by
    ext ⟨i, l⟩; simp [Function.uncurry, Finset.sum_apply, smul_eq_mul]
  rw [hu_sum, mulVec_sum]
  have hL_term : (Lmat sys N + Sx sys N * sys.Bp * (∑ j, τ j • sys.ΔVert j) * Dxu sys N) *ᵥ s =
      ∑ j : Fin n_Δ, τ j • ((Lmat sys N + Sx sys N * sys.Bp * sys.ΔVert j * Dxu sys N) *ᵥ s) := by
    conv_lhs => rw [hsum_L]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, add_mulVec,
      sum_mulVec, smul_mulVec, Finset.sum_add_distrib, smul_add]
  have hw_term : (Sx sys N * (sys.Bw + sys.Bp * (∑ j, τ j • sys.ΔVert j) * sys.Dw)) *ᵥ w =
      ∑ j : Fin n_Δ, τ j • ((Sx sys N * (sys.Bw + sys.Bp * sys.ΔVert j * sys.Dw)) *ᵥ w) := by
    conv_lhs => rw [hsum_Bw]
    simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      add_mulVec, sum_mulVec, smul_mulVec, Finset.sum_add_distrib, smul_add]
  rw [hL_term, hw_term, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_smul, ← smul_add, ← smul_add, hsingle j, smul_add]

/-- Augmented feasible polytope $\mathbb{P}_1 = \{(\mathbf{s}, w) \mid \mathbf{s} \in \mathbb{P}_0
\land w \in \mathcal{W}\}$ (`eq:Poytope_P1_P2j`). -/
def polytopeP1Mat (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) :
    Matrix (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw)
      ((Fin n_x ⊕ (Fin N × Fin n_u)) ⊕ Fin n_w) ℝ :=
  Matrix.fromBlocks (Hxu sys N Y * Smat sys N) 0 0 sys.Hw

/-- Definitional equality for `polytopeP1Mat`. -/
lemma polytopeP1Mat_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) :
    polytopeP1Mat sys N Y = Matrix.fromBlocks (Hxu sys N Y * Smat sys N) 0 0 sys.Hw := rfl

/-- Augmented right-hand side for $\mathbb{P}_1$. -/
def polytopeP1Rhs (N : ℕ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) : ((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw → ℝ :=
  Sum.elim (bVec sys N z - tVec N t_stage t_term) sys.hw

/-- Definitional equality for `polytopeP1Rhs`. -/
lemma polytopeP1Rhs_def (N : ℕ) (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ)
    (t_term : Fin n_Y → ℝ) :
    polytopeP1Rhs sys N z t_stage t_term = Sum.elim (bVec sys N z - tVec N t_stage t_term) sys.hw :=
  rfl

/-- Augmented polytope $\mathbb{P}_1 \subseteq \mathbb{R}^{n_x + N n_u + n_w}$. -/
def polytopeP1 (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    Set ((Fin n_x ⊕ (Fin N × Fin n_u)) ⊕ Fin n_w → ℝ) :=
  Matrix.matrixPolyhedron (polytopeP1Mat sys N Y) (polytopeP1Rhs sys N z t_stage t_term)

/-- Definitional equality for `polytopeP1`. -/
lemma polytopeP1_def (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) :
    polytopeP1 sys N Y z t_stage t_term =
      Matrix.matrixPolyhedron (polytopeP1Mat sys N Y) (polytopeP1Rhs sys N z t_stage t_term) :=
  rfl

/-- Membership in `polytopeP1` decomposes into `polytopeP0` and `sys.disturbanceSet`. -/
@[simp, grind =] lemma mem_polytopeP1_iff (N : ℕ) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ)
    (z : Fin n_Y → ℝ) (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (sw : (Fin n_x ⊕ (Fin N × Fin n_u)) ⊕ Fin n_w → ℝ) :
    sw ∈ polytopeP1 sys N Y z t_stage t_term ↔
      (sw ∘ Sum.inl) ∈ polytopeP0 sys N Y z t_stage t_term ∧
        (sw ∘ Sum.inr) ∈ sys.disturbanceSet := by
  rw [polytopeP1, Matrix.mem_matrixPolyhedron_iff, polytopeP1Mat, polytopeP1Rhs,
    Matrix.fromBlocks_mulVec, mem_polytopeP0_iff, UncertainLFTPlant.mem_disturbanceSet_iff]
  simp only [zero_mulVec, add_zero, zero_add, Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- Pre-image matrix $\mathbf{H}_{xu}[\mathbf{C}_K^j \;\; \mathbf{C}_M^j]$ defining
$\mathbb{P}_2^j$. -/
def polytopeP2Mat (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (j : Fin n_Δ)
    (K_j : Matrix (Fin n_u) (Fin n_x) ℝ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y) ((Fin n_x ⊕ (Fin N × Fin n_u)) ⊕ Fin n_w) ℝ :=
  Hxu sys N Y * Matrix.fromCols (matCK sys N hN j K_j KΔ_j) (matCM sys N j M_j)

/-- Definitional equality for `polytopeP2Mat`. -/
lemma polytopeP2Mat_def (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (j : Fin n_Δ)
    (K_j : Matrix (Fin n_u) (Fin n_x) ℝ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    polytopeP2Mat sys N hN Y j K_j M_j KΔ_j =
      Hxu sys N Y * Matrix.fromCols (matCK sys N hN j K_j KΔ_j) (matCM sys N j M_j) := rfl

/-- Pre-image polytope $\mathbb{P}_2^j$ (`eq:Poytope_P1_P2j`) of $(\mathbf{s}, w)$ for which
applying vertex-$j$ feedback keeps $\mathbf{s}_{k+1} \in \mathbb{P}_0$ at vertex $\Delta^j$. -/
def polytopeP2 (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (j : Fin n_Δ)
    (K_j : Matrix (Fin n_u) (Fin n_x) ℝ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    Set ((Fin n_x ⊕ (Fin N × Fin n_u)) ⊕ Fin n_w → ℝ) :=
  Matrix.matrixPolyhedron (polytopeP2Mat sys N hN Y j K_j M_j KΔ_j)
    (bVec sys N z - tVec N t_stage t_term)

/-- Definitional equality for `polytopeP2`. -/
lemma polytopeP2_def (N : ℕ) (hN : 0 < N) (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (j : Fin n_Δ)
    (K_j : Matrix (Fin n_u) (Fin n_x) ℝ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    polytopeP2 sys N hN Y z t_stage t_term j K_j M_j KΔ_j =
      Matrix.matrixPolyhedron (polytopeP2Mat sys N hN Y j K_j M_j KΔ_j)
        (bVec sys N z - tVec N t_stage t_term) := rfl

/-- Membership characterization for `polytopeP2`. -/
@[simp, grind =] lemma mem_polytopeP2_iff (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ) (j : Fin n_Δ)
    (K_j : Matrix (Fin n_u) (Fin n_x) ℝ) (M_j : Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ_j : Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    (s : Fin n_x ⊕ (Fin N × Fin n_u) → ℝ) (w : Fin n_w → ℝ) :
    Sum.elim s w ∈ polytopeP2 sys N hN Y z t_stage t_term j K_j M_j KΔ_j ↔
      Hxu sys N Y *ᵥ (matCK sys N hN j K_j KΔ_j *ᵥ s + matCM sys N j M_j *ᵥ w) ≤
        bVec sys N z - tVec N t_stage t_term := by
  rw [polytopeP2, Matrix.mem_matrixPolyhedron_iff, polytopeP2Mat, ← mulVec_mulVec,
    Matrix.fromCols_mulVec_sumElim]

/-- **Theorem 3 (`Thm:SuffCond`)**: if there exist feedback gains `K`, `M`, `KΔ` such that
$\mathbb{P}_1 \subseteq \mathbb{P}_2^j$ for all $j \in \mathrm{Fin}\; n_\Delta$, then the online
MPC optimization satisfies strong recursive feasibility. -/
theorem isStronglyRecursivelyFeasible_of_subset_polytopeP2 (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    (hsub : ∀ j : Fin n_Δ, polytopeP1 sys N Y z t_stage t_term ⊆
      polytopeP2 sys N hN Y z t_stage t_term j (K j) (M j) (KΔ j)) :
    IsStronglyRecursivelyFeasible sys N hN Y z t_stage t_term := by
  rw [isStronglyRecursivelyFeasible_iff_polytopeP0]
  intro x u hs w hw Δ hΔ
  obtain ⟨τ, hτ_nn, hτ_sum, hτ_eq⟩ := exists_convexCombo_uncertaintySet sys hΔ
  let u_next : Fin N → Fin n_u → ℝ := fun i l ↦ ∑ j : Fin n_Δ,
    τ j * paramInputSeq sys N hN (K j) (M j) (KΔ j) x u w i l
  refine ⟨u_next, ?_⟩
  rw [mem_polytopeP0_iff, ← mulVec_mulVec, ← hτ_eq,
    S_mat_mulVec_convexCombo_paramInputSeq_eq sys N hN K M KΔ x u w τ hτ_sum, mulVec_sum]
  have hs1 : Sum.elim (Sum.elim x (Function.uncurry u)) w ∈
      polytopeP1 sys N Y z t_stage t_term :=
    (mem_polytopeP1_iff sys N Y z t_stage t_term _).mpr ⟨hs, hw⟩
  have hterm : ∀ j : Fin n_Δ,
      Hxu sys N Y *ᵥ (matCK sys N hN j (K j) (KΔ j) *ᵥ Sum.elim x (Function.uncurry u) +
        matCM sys N j (M j) *ᵥ w) ≤ bVec sys N z - tVec N t_stage t_term := fun j ↦
    (mem_polytopeP2_iff sys N hN Y z t_stage t_term j (K j) (M j) (KΔ j) _ _).mp (hsub j hs1)
  intro r
  rw [Finset.sum_apply]
  have hle : ∑ j : Fin n_Δ, (τ j • Hxu sys N Y *ᵥ
        (matCK sys N hN j (K j) (KΔ j) *ᵥ Sum.elim x (Function.uncurry u) +
          matCM sys N j (M j) *ᵥ w)) r ≤
      ∑ j : Fin n_Δ, τ j * (bVec sys N z - tVec N t_stage t_term) r := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hterm j r) (hτ_nn j)
  calc ∑ j : Fin n_Δ, (Hxu sys N Y *ᵥ (τ j • (matCK sys N hN j (K j) (KΔ j) *ᵥ
          Sum.elim x (Function.uncurry u) + matCM sys N j (M j) *ᵥ w))) r
      = ∑ j : Fin n_Δ, (τ j • Hxu sys N Y *ᵥ
          (matCK sys N hN j (K j) (KΔ j) *ᵥ Sum.elim x (Function.uncurry u) +
            matCM sys N j (M j) *ᵥ w)) r := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mulVec_smul]
    _ ≤ ∑ j : Fin n_Δ, τ j * (bVec sys N z - tVec N t_stage t_term) r := hle
    _ = (bVec sys N z - tVec N t_stage t_term) r := by
        rw [← Finset.sum_mul, hτ_sum, one_mul]

private lemma empty_compact_polyhedron_has_dual {m₁ m₂ d : ℕ}
    {H₁ : Matrix (Fin m₁) (Fin d) ℝ} {h₁ : Fin m₁ → ℝ}
    (hempty : Matrix.matrixPolyhedron H₁ h₁ = ∅)
    (hrec : ∀ y : Fin d → ℝ, H₁ *ᵥ y ≤ 0 → y = 0)
    (H₂ : Matrix (Fin m₂) (Fin d) ℝ) (h₂ : Fin m₂ → ℝ) :
    ∃ Λ : Matrix (Fin m₂) (Fin m₁) ℝ,
      (∀ i j, 0 ≤ Λ i j) ∧ Λ * H₁ = H₂ ∧ Λ *ᵥ h₁ ≤ h₂ := by
  have hno : ¬ ∃ y : Fin d → ℝ, H₁ *ᵥ y ≤ h₁ := fun ⟨y, hy⟩ ↦ by
    have hmem : y ∈ Matrix.matrixPolyhedron H₁ h₁ := hy
    rw [hempty] at hmem; exact hmem
  rw [H₁.exists_mulVec_le_iff_not_exists_dual h₁, not_not] at hno
  obtain ⟨μ, hμ_nn, hμH, hμh⟩ := hno
  have hrow : ∀ i : Fin m₂, ∃ lam : Fin m₁ → ℝ, (∀ j, 0 ≤ lam j) ∧ H₁ᵀ *ᵥ lam = H₂ i := by
    intro i
    let G := Matrix.fromRows H₁ (Matrix.replicateRow Unit (-(H₂ i)))
    let g : Fin m₁ ⊕ Unit → ℝ := Sum.elim 0 (fun _ ↦ (-1 : ℝ))
    have hGno : ¬ ∃ y : Fin d → ℝ, G *ᵥ y ≤ g := by
      rintro ⟨y, hy⟩
      have hy1 : H₁ *ᵥ y ≤ 0 := fun j ↦ by simpa [G, g] using hy (Sum.inl j)
      have hy2 : (-(H₂ i)) ⬝ᵥ y ≤ -1 := by
        simpa [G, g, mulVec, dotProduct] using hy (Sum.inr ())
      rw [hrec y hy1, dotProduct_zero] at hy2
      linarith
    rw [G.exists_mulVec_le_iff_not_exists_dual g, not_not] at hGno
    obtain ⟨ν, hν_nn, hνG, hνg⟩ := hGno
    let t : ℝ := ν (Sum.inr ())
    have ht_pos : 0 < t := by
      have hsum : ν ⬝ᵥ g = -t := by
        simp [dotProduct, Fintype.sum_sum_type, g, t]
      linarith
    refine ⟨fun j ↦ (t⁻¹) * ν (Sum.inl j), fun j ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le)
      (hν_nn (Sum.inl j)), ?_⟩
    ext k
    have hk := congrFun hνG k
    have hsum_k : (Gᵀ *ᵥ ν) k = (H₁ᵀ *ᵥ (ν ∘ Sum.inl)) k - t * H₂ i k := by
      simp only [G, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        PUnit.default_eq_unit, transpose_apply, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.replicateRow_apply, Pi.neg_apply, neg_mul, mul_comm,
        Function.comp_apply, t]
      ring
    rw [hsum_k, Pi.zero_apply] at hk
    have hmul : (H₁ᵀ *ᵥ (fun j ↦ t⁻¹ * ν (Sum.inl j))) k = t⁻¹ * (H₁ᵀ *ᵥ (ν ∘ Sum.inl)) k := by
      simp only [mulVec, dotProduct, transpose_apply, Function.comp_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hmul, show (H₁ᵀ *ᵥ (ν ∘ Sum.inl)) k = t * H₂ i k by linarith, ← mul_assoc,
      inv_mul_cancel₀ ht_pos.ne', one_mul]
  choose lam hlam_nn hlamH using hrow
  let M : Fin m₂ → ℝ := fun i ↦ max 0 ((lam i ⬝ᵥ h₁ - h₂ i) / (-(μ ⬝ᵥ h₁)))
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ le_max_left _ _
  refine ⟨Matrix.of fun i j ↦ lam i j + M i * μ j, fun i j ↦
    add_nonneg (hlam_nn i j) (mul_nonneg (hM_nn i) (hμ_nn j)), ?_, ?_⟩
  · ext i k
    have hk1 := congrFun (hlamH i) k
    have hk2 := congrFun hμH k
    simp only [Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have hA : ∑ j : Fin m₁, lam i j * H₁ j k = (H₁ᵀ *ᵥ lam i) k := by
      simp [mulVec, dotProduct, mul_comm]
    have hB : ∑ j : Fin m₁, M i * μ j * H₁ j k = M i * (H₁ᵀ *ᵥ μ) k := by
      simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hA, hk1, hB, hk2, Pi.zero_apply, mul_zero, add_zero]
  · intro i
    have hdot : (Matrix.of (fun r j ↦ lam r j + M r * μ j) *ᵥ h₁) i =
        lam i ⬝ᵥ h₁ + M i * (μ ⬝ᵥ h₁) := by
      simp only [mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hdot]
    have hneg_pos : 0 < -(μ ⬝ᵥ h₁) := by linarith
    have hM_ge : (lam i ⬝ᵥ h₁ - h₂ i) / (-(μ ⬝ᵥ h₁)) ≤ M i := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hM_ge hneg_pos.le
    rw [div_mul_cancel₀ _ hneg_pos.ne'] at hmul
    linarith

/-- **Lemma 1 (`Lem:Farkas`, repaired with nonemptiness)**: for polyhedra
$\mathbb{X}_i = \{x \mid H_i x \le h_i\}$, assuming $\mathbb{X}_1 \neq \emptyset$,
$\mathbb{X}_1 \subseteq \mathbb{X}_2$ holds if and only if there exists an entrywise nonnegative
matrix $\Lambda$ with $\Lambda H_1 = H_2$ and $\Lambda h_1 \le h_2$. -/
theorem polytope_subset_iff_exists_nonneg_dual {m₁ m₂ d : ℕ}
    {H₁ : Matrix (Fin m₁) (Fin d) ℝ} {h₁ : Fin m₁ → ℝ}
    (hne : (Matrix.matrixPolyhedron H₁ h₁).Nonempty)
    (H₂ : Matrix (Fin m₂) (Fin d) ℝ) (h₂ : Fin m₂ → ℝ) :
    Matrix.matrixPolyhedron H₁ h₁ ⊆ Matrix.matrixPolyhedron H₂ h₂ ↔
      ∃ Λ : Matrix (Fin m₂) (Fin m₁) ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H₁ = H₂ ∧ Λ *ᵥ h₁ ≤ h₂ := by
  have hsub : Matrix.matrixPolyhedron H₁ h₁ ⊆ Matrix.matrixPolyhedron H₂ h₂ ↔
      ∀ s ∈ Matrix.matrixPolyhedron H₁ h₁, H₂ *ᵥ s + 0 ≤ h₂ := by
    simp [Set.subset_def, Matrix.mem_matrixPolyhedron_iff]
  rw [hsub, Matrix.forall_mem_matrixPolyhedron_mulVec_add_le_iff hne H₂ 0 h₂]
  simp

/-- **Lemma 1 (`Lem:Farkas`, repaired with trivial recession cone)**: for polyhedra
$\mathbb{X}_i = \{x \mid H_i x \le h_i\}$, assuming $\{y \mid H_1 y \le 0\} = \{0\}$,
$\mathbb{X}_1 \subseteq \mathbb{X}_2$ holds if and only if there exists an entrywise
nonnegative matrix $\Lambda$ with $\Lambda H_1 = H_2$ and $\Lambda h_1 \le h_2$ (even when
$\mathbb{X}_1 = \emptyset$). -/
theorem polytope_subset_iff_exists_nonneg_dual_of_trivial_recession {m₁ m₂ d : ℕ}
    {H₁ : Matrix (Fin m₁) (Fin d) ℝ} {h₁ : Fin m₁ → ℝ}
    (hrec : ∀ y : Fin d → ℝ, H₁ *ᵥ y ≤ 0 → y = 0)
    (H₂ : Matrix (Fin m₂) (Fin d) ℝ) (h₂ : Fin m₂ → ℝ) :
    Matrix.matrixPolyhedron H₁ h₁ ⊆ Matrix.matrixPolyhedron H₂ h₂ ↔
      ∃ Λ : Matrix (Fin m₂) (Fin m₁) ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H₁ = H₂ ∧ Λ *ᵥ h₁ ≤ h₂ := by
  by_cases hne : (Matrix.matrixPolyhedron H₁ h₁).Nonempty
  · exact polytope_subset_iff_exists_nonneg_dual hne H₂ h₂
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨fun _ ↦ empty_compact_polyhedron_has_dual hne hrec H₂ h₂,
      fun _ ↦ hne ▸ Set.empty_subset _⟩

/-- **Counterexample showing nonemptiness cannot be omitted from Lemma 1 (`Lem:Farkas`)**:
on `Fin 2 → ℝ`, $\mathbb{X}_1 = \{x \mid H_1 x \le h_1\} = \emptyset$ is bounded (hence a
polytope), $\mathbb{X}_2 = [-1, 1]^2$ is nonempty and compact, and $\mathbb{X}_1 \subseteq
\mathbb{X}_2$ holds vacuously, yet no $\Lambda \ge 0$ satisfies $\Lambda H_1 = H_2$ and
$\Lambda h_1 \le h_2$. -/
theorem exists_polytope_subset_not_exists_dual_of_empty :
    ∃ (H₁ : Matrix (Fin 2) (Fin 2) ℝ) (h₁ : Fin 2 → ℝ)
      (H₂ : Matrix (Fin 4) (Fin 2) ℝ) (h₂ : Fin 4 → ℝ),
      Matrix.matrixPolyhedron H₁ h₁ = ∅ ∧
      Bornology.IsBounded (Matrix.matrixPolyhedron H₁ h₁) ∧
      (Matrix.matrixPolyhedron H₂ h₂).Nonempty ∧
      IsCompact (Matrix.matrixPolyhedron H₂ h₂) ∧
      Matrix.matrixPolyhedron H₁ h₁ ⊆ Matrix.matrixPolyhedron H₂ h₂ ∧
      ¬ ∃ Λ : Matrix (Fin 4) (Fin 2) ℝ,
        (∀ i j, 0 ≤ Λ i j) ∧ Λ * H₁ = H₂ ∧ Λ *ᵥ h₁ ≤ h₂ := by
  let H₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0
  let h₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
  let H₂ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 0 then -1 else 0)
    else if i = 2 then (if j = 1 then 1 else 0)
    else (if j = 1 then -1 else 0)
  let h₂ : Fin 4 → ℝ := fun _ ↦ 1
  have h1_empty : Matrix.matrixPolyhedron H₁ h₁ = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false, Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
    intro hx
    have h0 := hx 0
    have h1 := hx 1
    simp only [H₁, h₁, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ite_true, Fin.reduceEq, ite_false, zero_mul, add_zero, one_mul, neg_mul] at h0 h1
    linarith
  have h2_ne : (Matrix.matrixPolyhedron H₂ h₂).Nonempty := ⟨0, fun i ↦ by simp [h₂]⟩
  have h2_comp : IsCompact (Matrix.matrixPolyhedron H₂ h₂) := by
    refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset
      (Matrix.isClosed_matrixPolyhedron H₂ h₂) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    simp only [H₂, h₂, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ite_true, Fin.reduceEq, ite_false, zero_mul, add_zero, one_mul] at h0
    simp only [H₂, h₂, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ite_true, Fin.reduceEq, ite_false, zero_mul, add_zero, one_mul, neg_mul] at h1
    simp only [H₂, h₂, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ite_true, Fin.reduceEq, ite_false, zero_mul, zero_add, one_mul] at h2
    simp only [H₂, h₂, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      ite_true, Fin.reduceEq, ite_false, zero_mul, zero_add, one_mul, neg_mul] at h3
    intro i; fin_cases i <;> (dsimp; rw [abs_le]; constructor <;> linarith)
  refine ⟨H₁, h₁, H₂, h₂, h1_empty, h1_empty ▸ Bornology.isBounded_empty, h2_ne, h2_comp,
    h1_empty ▸ Set.empty_subset _, ?_⟩
  rintro ⟨Λ, _, hmul, _⟩
  have h21 := congrFun (congrFun hmul 2) 1
  simp [H₁, H₂, Matrix.mul_apply] at h21

/-- **Proposition 1 (`Prop:LambdaRefo`, nonempty case)**: when $\mathbb{P}_1 \neq \emptyset$,
the inclusions $\mathbb{P}_1 \subseteq \mathbb{P}_2^j$ ($\forall j$) hold if and only if there
exist matrices $\{\Lambda^j\}$ satisfying `\eqref{eq:LambdaRefo}`. -/
theorem subset_polytopeP2_iff_exists_lambda_of_nonempty (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    (hne : (polytopeP1 sys N Y z t_stage t_term).Nonempty) :
    (∀ j : Fin n_Δ, polytopeP1 sys N Y z t_stage t_term ⊆
        polytopeP2 sys N hN Y z t_stage t_term j (K j) (M j) (KΔ j)) ↔
      ∀ j : Fin n_Δ, ∃ Λ_j : Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
          (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ,
        (∀ r c, 0 ≤ Λ_j r c) ∧
        Λ_j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j) ∧
        Λ_j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term := by
  refine forall_congr' fun j ↦ ?_
  have hsub : polytopeP1 sys N Y z t_stage t_term ⊆
      polytopeP2 sys N hN Y z t_stage t_term j (K j) (M j) (KΔ j) ↔
      ∀ sw ∈ Matrix.matrixPolyhedron (polytopeP1Mat sys N Y) (polytopeP1Rhs sys N z t_stage t_term),
        polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j) *ᵥ sw + 0 ≤
          bVec sys N z - tVec N t_stage t_term := by
    simp [polytopeP1, polytopeP2, Set.subset_def, Matrix.mem_matrixPolyhedron_iff]
  rw [polytopeP1] at hne
  rw [hsub, Matrix.forall_mem_matrixPolyhedron_mulVec_add_le_iff hne]
  simp

/-- **Proposition 1 (`Prop:LambdaRefo`, compact standing assumptions)**: when `0 < N` and
`sys.constraintSet` and `sys.disturbanceSet` are compact and nonempty (as assumed in Section 2),
the inclusions $\mathbb{P}_1 \subseteq \mathbb{P}_2^j$ ($\forall j$) are equivalent to the
existence of dual matrices $\{\Lambda^j\}$ satisfying `\eqref{eq:LambdaRefo}`, even without
assuming $\mathbb{P}_1 \neq \emptyset$. -/
theorem subset_polytopeP2_iff_exists_lambda_of_compact (N : ℕ) (hN : 0 < N)
    (Y : Matrix (Fin n_Y) (Fin n_x) ℝ) (z : Fin n_Y → ℝ)
    (t_stage : Fin N → Fin n_c → ℝ) (t_term : Fin n_Y → ℝ)
    (K : Fin n_Δ → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x) ℝ)
    (KΔ : Fin n_Δ → Fin N → Matrix (Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ)
    (hC : IsCompact sys.constraintSet) (hC_ne : sys.constraintSet.Nonempty)
    (hW : IsCompact sys.disturbanceSet) (hW_ne : sys.disturbanceSet.Nonempty) :
    (∀ j : Fin n_Δ, polytopeP1 sys N Y z t_stage t_term ⊆
        polytopeP2 sys N hN Y z t_stage t_term j (K j) (M j) (KΔ j)) ↔
      ∀ j : Fin n_Δ, ∃ Λ_j : Matrix ((Fin N × Fin n_c) ⊕ Fin n_Y)
          (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw) ℝ,
        (∀ r c, 0 ≤ Λ_j r c) ∧
        Λ_j * polytopeP1Mat sys N Y = polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j) ∧
        Λ_j *ᵥ polytopeP1Rhs sys N z t_stage t_term ≤ bVec sys N z - tVec N t_stage t_term := by
  by_cases hne : (polytopeP1 sys N Y z t_stage t_term).Nonempty
  · exact subset_polytopeP2_iff_exists_lambda_of_nonempty sys N hN Y z t_stage t_term K M KΔ hne
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hrec : ∀ sw : (Fin n_x ⊕ (Fin N × Fin n_u)) ⊕ Fin n_w → ℝ,
        polytopeP1Mat sys N Y *ᵥ sw ≤ 0 → sw = 0 := by
      intro sw hsw
      have hs0 : (Hxu sys N Y * Smat sys N) *ᵥ (sw ∘ Sum.inl) ≤ 0 := fun r ↦ by
        have h := hsw (Sum.inl r)
        rw [polytopeP1Mat, Matrix.fromBlocks_mulVec] at h
        simpa using h
      have hw0 : sys.Hw *ᵥ (sw ∘ Sum.inr) ≤ 0 := fun r ↦ by
        have h := hsw (Sum.inr r)
        rw [polytopeP1Mat, Matrix.fromBlocks_mulVec] at h
        simpa using h
      have h_s_zero : sw ∘ Sum.inl = 0 := by
        have hP0_comp := isCompact_polytopeP0 sys N hN Y 0 (fun _ ↦ sys.b) 0 hC hC_ne
        obtain ⟨R, hR⟩ := hP0_comp.isBounded.subset_closedBall 0
        by_contra hne_s
        have hnorm_pos : 0 < ‖sw ∘ Sum.inl‖ := norm_pos_iff.mpr hne_s
        let k : ℕ := Nat.ceil ((R + 1) / ‖sw ∘ Sum.inl‖)
        have hk_ge : (R + 1) / ‖sw ∘ Sum.inl‖ ≤ k := Nat.le_ceil _
        have hmem : (k : ℝ) • (sw ∘ Sum.inl) ∈ polytopeP0 sys N Y 0 (fun _ ↦ sys.b) 0 := by
          rw [mem_polytopeP0_iff, mulVec_smul]
          intro r
          have hrhs : (bVec sys N (0 : Fin n_Y → ℝ) -
              tVec N (fun _ ↦ sys.b) (0 : Fin n_Y → ℝ)) r = 0 := by
            rcases r with ⟨i, c⟩ | q <;> simp
          rw [hrhs, Pi.smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (hs0 r)
        have hball := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (Nat.cast_nonneg k)] at hball
        have hgt : R + 1 ≤ (k : ℝ) * ‖sw ∘ Sum.inl‖ := (div_le_iff₀ hnorm_pos).mp hk_ge
        linarith
      have h_w_zero : sw ∘ Sum.inr = 0 := by
        obtain ⟨w₀, hw₀⟩ := hW_ne
        obtain ⟨R, hR⟩ := hW.isBounded.subset_closedBall 0
        by_contra hne_w
        have hnorm_pos : 0 < ‖sw ∘ Sum.inr‖ := norm_pos_iff.mpr hne_w
        let k : ℕ := Nat.ceil ((R + ‖w₀‖ + 1) / ‖sw ∘ Sum.inr‖)
        have hk_ge : (R + ‖w₀‖ + 1) / ‖sw ∘ Sum.inr‖ ≤ k := Nat.le_ceil _
        have hmem : w₀ + (k : ℝ) • (sw ∘ Sum.inr) ∈ sys.disturbanceSet := by
          rw [sys.mem_disturbanceSet_iff, mulVec_add, mulVec_smul]
          intro r
          exact add_le_of_le_of_nonpos (hw₀ r)
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (hw0 r))
        have hball := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        have hk_le : ‖(k : ℝ) • (sw ∘ Sum.inr)‖ ≤ R + ‖w₀‖ := by
          calc ‖(k : ℝ) • (sw ∘ Sum.inr)‖
              = ‖(w₀ + (k : ℝ) • (sw ∘ Sum.inr)) - w₀‖ := by simp
            _ ≤ ‖w₀ + (k : ℝ) • (sw ∘ Sum.inr)‖ + ‖w₀‖ := norm_sub_le _ _
            _ ≤ R + ‖w₀‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)] at hk_le
        have hgt : R + ‖w₀‖ + 1 ≤ (k : ℝ) * ‖sw ∘ Sum.inr‖ := (div_le_iff₀ hnorm_pos).mp hk_ge
        linarith
      ext (a | b)
      · exact congrFun h_s_zero a
      · exact congrFun h_w_zero b
    let eRows := Fintype.equivFin (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw)
    let eOut := Fintype.equivFin ((Fin N × Fin n_c) ⊕ Fin n_Y)
    let eCols := Fintype.equivFin ((Fin n_x ⊕ (Fin N × Fin n_u)) ⊕ Fin n_w)
    constructor
    · intro _ j
      let H₁ := (polytopeP1Mat sys N Y).submatrix eRows.symm eCols.symm
      let h₁ : Fin (Fintype.card (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw)) → ℝ :=
        fun r ↦ polytopeP1Rhs sys N z t_stage t_term (eRows.symm r)
      let H₂ := (polytopeP2Mat sys N hN Y j (K j) (M j) (KΔ j)).submatrix eOut.symm eCols.symm
      let h₂ : Fin (Fintype.card ((Fin N × Fin n_c) ⊕ Fin n_Y)) → ℝ :=
        fun r ↦ (bVec sys N z - tVec N t_stage t_term) (eOut.symm r)
      have hempty' : Matrix.matrixPolyhedron H₁ h₁ = ∅ := by
        ext y
        simp only [mem_empty_iff_false, iff_false, Matrix.mem_matrixPolyhedron_iff]
        intro hy
        have hmem : y ∘ eCols ∈ polytopeP1 sys N Y z t_stage t_term := by
          rw [polytopeP1, Matrix.mem_matrixPolyhedron_iff]
          intro r
          have hyr := hy (eRows r)
          have heq : (H₁ *ᵥ y) (eRows r) = (polytopeP1Mat sys N Y *ᵥ (y ∘ eCols)) r := by
            simp only [H₁, mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
            calc ∑ x, polytopeP1Mat sys N Y r (eCols.symm x) * y x
                = ∑ x, polytopeP1Mat sys N Y r (eCols.symm x) * (y ∘ eCols) (eCols.symm x) :=
                  Finset.sum_congr rfl fun x _ ↦ by simp
              _ = ∑ x, polytopeP1Mat sys N Y r x * (y ∘ eCols) x :=
                  eCols.symm.sum_comp fun x ↦ polytopeP1Mat sys N Y r x * (y ∘ eCols) x
          simpa [h₁, heq] using hyr
        rw [hne] at hmem; exact hmem
      have hrec' : ∀ y, H₁ *ᵥ y ≤ 0 → y = 0 := by
        intro y hy
        have hy0 : y ∘ eCols = 0 := hrec (y ∘ eCols) fun r ↦ by
          have hyr := hy (eRows r)
          have heq : (H₁ *ᵥ y) (eRows r) = (polytopeP1Mat sys N Y *ᵥ (y ∘ eCols)) r := by
            simp only [H₁, mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
            calc ∑ x, polytopeP1Mat sys N Y r (eCols.symm x) * y x
                = ∑ x, polytopeP1Mat sys N Y r (eCols.symm x) * (y ∘ eCols) (eCols.symm x) :=
                  Finset.sum_congr rfl fun x _ ↦ by simp
              _ = ∑ x, polytopeP1Mat sys N Y r x * (y ∘ eCols) x :=
                  eCols.symm.sum_comp fun x ↦ polytopeP1Mat sys N Y r x * (y ∘ eCols) x
          simpa [heq] using hyr
        ext k; simpa using congrFun hy0 (eCols.symm k)
      obtain ⟨Λ', hΛ'_nn, hΛ'mul, hΛ'rhs⟩ :=
        empty_compact_polyhedron_has_dual hempty' hrec' H₂ h₂
      refine ⟨Λ'.submatrix eOut eRows, fun r c ↦ hΛ'_nn (eOut r) (eRows c), ?_, ?_⟩
      · ext r c
        have hrc := congrFun (congrFun hΛ'mul (eOut r)) (eCols c)
        have hsum : ∑ k : ((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw,
            Λ' (eOut r) (eRows k) * polytopeP1Mat sys N Y k c =
            ∑ k : Fin (Fintype.card (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw)),
              Λ' (eOut r) k * H₁ k (eCols c) := by
          calc ∑ k, Λ' (eOut r) (eRows k) * polytopeP1Mat sys N Y k c
              = ∑ k, Λ' (eOut r) (eRows k) * H₁ (eRows k) (eCols c) :=
                Finset.sum_congr rfl fun k _ ↦ by simp [H₁]
            _ = ∑ k, Λ' (eOut r) k * H₁ k (eCols c) :=
                eRows.sum_comp fun k ↦ Λ' (eOut r) k * H₁ k (eCols c)
        simpa [Matrix.mul_apply, hsum, H₂] using hrc
      · intro r
        have hr := hΛ'rhs (eOut r)
        have hsum : ∑ k : ((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw,
            Λ' (eOut r) (eRows k) * polytopeP1Rhs sys N z t_stage t_term k =
            ∑ k : Fin (Fintype.card (((Fin N × Fin n_c) ⊕ Fin n_Y) ⊕ Fin n_Hw)),
              Λ' (eOut r) k * h₁ k := by
          calc ∑ k, Λ' (eOut r) (eRows k) * polytopeP1Rhs sys N z t_stage t_term k
              = ∑ k, Λ' (eOut r) (eRows k) * h₁ (eRows k) :=
                Finset.sum_congr rfl fun k _ ↦ by simp [h₁]
            _ = ∑ k, Λ' (eOut r) k * h₁ k := eRows.sum_comp fun k ↦ Λ' (eOut r) k * h₁ k
        simpa [mulVec, dotProduct, hsum, h₂] using hr
    · intro _ j; rw [hne]; exact Set.empty_subset _

end FeedbackParameterization

end Papers.arxiv_2303_11021
