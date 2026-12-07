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

public import Papers.arxiv_2303_11021.ClosedLoopStability

/-!
# Intended-Domain Joint Non-Vacuity Witness for Theorem 4

Concrete nontrivial uncertain LFT system witnessing all hypotheses and conclusions of **Theorem 4**
(`Papers.arxiv_2303_11021.closedLoop_mpc_props`) jointly:

- **Non-vacuity witness (`exists_nondegenerate_closedLoop_mpc_props`)**: constructs an uncertain
  LFT plant with nonzero uncertainty channel `Bp ≠ 0`, distinct uncertainty vertices, nonzero `Du`
  and `Dw`, positive definite cost and Lyapunov weights (`Q_x`, `Q_u`, `Q_N`, `P_x`, `P_u`),
  compact constraint and disturbance sets containing the origin, offline optimization feasibility
  (`IsOfflineOptFeasible`), the terminal cost LMI (`SatisfiesTermCostLMI`), nonempty online
  feasibility at `x₀ = 0`, and `0 ∈ interior polytopeP0x`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2303_11021

section Witness

private noncomputable def witnessPlant : UncertainLFTPlant 1 1 1 1 2 2 4 where
  A := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  B := Matrix.of fun _ _ ↦ (1 : ℝ)
  Bp := Matrix.of fun _ _ ↦ (1 / 8 : ℝ)
  Bw := Matrix.of fun _ _ ↦ (1 / 8 : ℝ)
  Dx := Matrix.of fun _ _ ↦ (1 : ℝ)
  Du := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  Dw := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
  ΔVert := fun v ↦ Matrix.of fun _ _ ↦ if v = 0 then (-1 : ℝ) else (1 : ℝ)
  Hw := fun i _ ↦ if i = 0 then (1 : ℝ) else (-1 : ℝ)
  hw := fun _ ↦ (1 : ℝ)
  F := fun i _ ↦ if i = 0 then (1 : ℝ) else if i = 1 then (-1 : ℝ) else 0
  G := fun i _ ↦ if i = 2 then (1 : ℝ) else if i = 3 then (-1 : ℝ) else 0
  b := fun _ ↦ (2 : ℝ)

private noncomputable def witnessY : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (2 : ℝ) else (-2 : ℝ)

private noncomputable def witnessDualRow (j : Fin 2) (posRow : Bool)
    (col : ((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2) : ℝ :=
  let wCoef : ℝ := if j = 0 then (3 / 32 : ℝ) else (5 / 32 : ℝ)
  match col with
  | Sum.inl (Sum.inl (_, c)) =>
      if posRow then
        if c.1 = 0 then (if j = 1 then 1 / 8 else 0)
        else if c.1 = 1 then (if j = 0 then 1 / 8 else 0)
        else if c.1 = 2 then (if j = 1 then 1 / 16 else 0)
        else (if j = 0 then 1 / 16 else 0)
      else
        if c.1 = 0 then (if j = 0 then 1 / 8 else 0)
        else if c.1 = 1 then (if j = 1 then 1 / 8 else 0)
        else if c.1 = 2 then (if j = 0 then 1 / 16 else 0)
        else (if j = 1 then 1 / 16 else 0)
  | Sum.inl (Sum.inr q) => if decide (q.1 = 0) = posRow then (1 / 2 : ℝ) else 0
  | Sum.inr hw => if decide (hw.1 = 0) = posRow then wCoef else 0

private noncomputable def witnessDual (j : Fin 2) :
    Matrix ((Fin 1 × Fin 4) ⊕ Fin 2) (((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2) ℝ :=
  Matrix.of fun row col ↦ match row with
    | Sum.inl (_, c) =>
        if c.1 = 0 then witnessDualRow j true col
        else if c.1 = 1 then witnessDualRow j false col
        else 0
    | Sum.inr q => witnessDualRow j (decide (q.1 = 0)) col

private lemma witnessDual_inl (j : Fin 2) (i : Fin 1) (c' : Fin 4)
    (col' : ((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2) :
    witnessDual j (Sum.inl (i, c')) col' =
      if c'.1 = 0 then witnessDualRow j true col'
      else if c'.1 = 1 then witnessDualRow j false col'
      else 0 := rfl

private lemma witnessDual_inr (j : Fin 2) (q : Fin 2)
    (col' : ((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2) :
    witnessDual j (Sum.inr q) col' = witnessDualRow j (decide (q.1 = 0)) col' := rfl

private lemma witnessDualRow_nonneg (j : Fin 2) (posRow : Bool)
    (col : ((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2) : 0 ≤ witnessDualRow j posRow col := by
  rcases col with (⟨_, c⟩ | q) | hw
  · dsimp only [witnessDualRow]; split_ifs <;> norm_num
  · dsimp only [witnessDualRow]; split_ifs <;> norm_num
  · dsimp only [witnessDualRow]; split_ifs <;> norm_num

private lemma witnessDual_nonneg (j : Fin 2) (r : (Fin 1 × Fin 4) ⊕ Fin 2)
    (c : ((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2) : 0 ≤ witnessDual j r c := by
  rw [witnessDual, Matrix.of_apply]
  rcases r with ⟨_, c'⟩ | q
  · dsimp only; split_ifs <;> [exact witnessDualRow_nonneg j true c;
      exact witnessDualRow_nonneg j false c; exact le_rfl]
  · exact witnessDualRow_nonneg j (decide (q.1 = 0)) c

private lemma witness_Smat_apply (r : (Fin 2 × Fin 1) ⊕ (Fin 1 × Fin 1))
    (c : Fin 1 ⊕ (Fin 1 × Fin 1)) :
    Smat witnessPlant 1 r c = match r, c with
      | Sum.inl (r', _), Sum.inl _ => if r'.1 = 0 then (1 : ℝ) else (1 / 2 : ℝ)
      | Sum.inl (r', _), Sum.inr _ => if r'.1 = 0 then 0 else (1 : ℝ)
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr _, Sum.inr _ => (1 : ℝ) := by
  rcases r with ⟨r', a⟩ | ⟨i, l⟩ <;> rcases c with a' | ⟨m, j⟩
  · rw [S_mat_apply_inl, S_x_apply]
    fin_cases r' <;> simp [witnessPlant, Fin.eq_zero a, Fin.eq_zero a']
  · rw [S_mat_apply_inr, S_u_apply]
    fin_cases r' <;> simp [witnessPlant, Fin.eq_zero a, Fin.eq_zero m, Fin.eq_zero j]
  · simp [Fin.eq_zero a']
  · simp [Fin.eq_zero i, Fin.eq_zero l, Fin.eq_zero m, Fin.eq_zero j]

private lemma witness_Hxu_Smat_apply (r : (Fin 1 × Fin 4) ⊕ Fin 2)
    (c : Fin 1 ⊕ (Fin 1 × Fin 1)) :
    (Hxu witnessPlant 1 witnessY * Smat witnessPlant 1) r c = match r, c with
      | Sum.inl (_, c'), Sum.inl _ =>
          if c'.1 = 0 then (1 : ℝ) else if c'.1 = 1 then (-1 : ℝ) else 0
      | Sum.inl (_, c'), Sum.inr _ =>
          if c'.1 = 2 then (1 : ℝ) else if c'.1 = 3 then (-1 : ℝ) else 0
      | Sum.inr q, Sum.inl _ => if q.1 = 0 then (1 : ℝ) else (-1 : ℝ)
      | Sum.inr q, Sum.inr _ => if q.1 = 0 then (2 : ℝ) else (-2 : ℝ) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  rcases r with ⟨i, c'⟩ | q <;> rcases c with a | ⟨m, l⟩
  · simp_rw [witness_Smat_apply]
    fin_cases c' <;> simp [witnessPlant, Fin.eq_zero]
  · simp_rw [witness_Smat_apply]
    fin_cases c' <;> simp [witnessPlant, Fin.eq_zero]
  · simp_rw [witness_Smat_apply]
    fin_cases q <;> simp [witnessY, Fin.eq_zero]
  · simp_rw [witness_Smat_apply]
    fin_cases q <;> simp [witnessY, Fin.eq_zero]

private lemma witness_polytopeP1Mat_apply (r : ((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2)
    (c : (Fin 1 ⊕ (Fin 1 × Fin 1)) ⊕ Fin 1) :
    polytopeP1Mat witnessPlant 1 witnessY r c = match r, c with
      | Sum.inl (Sum.inl (_, c')), Sum.inl (Sum.inl _) =>
          if c'.1 = 0 then (1 : ℝ) else if c'.1 = 1 then (-1 : ℝ) else 0
      | Sum.inl (Sum.inl (_, c')), Sum.inl (Sum.inr _) =>
          if c'.1 = 2 then (1 : ℝ) else if c'.1 = 3 then (-1 : ℝ) else 0
      | Sum.inl (Sum.inr q), Sum.inl (Sum.inl _) => if q.1 = 0 then (1 : ℝ) else (-1 : ℝ)
      | Sum.inl (Sum.inr q), Sum.inl (Sum.inr _) => if q.1 = 0 then (2 : ℝ) else (-2 : ℝ)
      | Sum.inr hw, Sum.inr _ => if hw.1 = 0 then (1 : ℝ) else (-1 : ℝ)
      | _, _ => 0 := by
  rcases r with (⟨i, c'⟩ | q) | hw <;> rcases c with (a | ⟨m, l⟩) | w
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₁₁, witness_Hxu_Smat_apply]
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₁₁, witness_Hxu_Smat_apply]
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₁₁, witness_Hxu_Smat_apply]
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₁₁, witness_Hxu_Smat_apply]
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · rw [polytopeP1Mat_def, Matrix.fromBlocks_apply₂₂]
    fin_cases hw <;> simp [witnessPlant]

private lemma witness_matCK_apply (j : Fin 2) (r : (Fin 2 × Fin 1) ⊕ (Fin 1 × Fin 1))
    (c : Fin 1 ⊕ (Fin 1 × Fin 1)) :
    matCK witnessPlant 1 Nat.zero_lt_one j 0 0 r c =
      let s : ℝ := if j = 0 then -1 else 1
      match r, c with
      | Sum.inl (r', _), Sum.inl _ => if r'.1 = 0 then 1 / 2 + s / 8 else 1 / 4 + s / 16
      | Sum.inl (r', _), Sum.inr _ => if r'.1 = 0 then 1 + s / 16 else 1 / 2 + s / 32
      | Sum.inr _, _ => 0 := by
  rw [matCK_def]
  have hzero : Su witnessPlant 1 * matKΔStack 1 (0 : Fin 1 → Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
      projY 1 1 1 Nat.zero_lt_one = 0 := by
    have hK : matKΔStack 1 (0 : Fin 1 → Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 0 := by
      ext ⟨_, _⟩ _; rfl
    rw [hK, Matrix.mul_zero, Matrix.zero_mul]
  rw [hzero, add_zero, Matrix.add_apply]
  rcases r with ⟨r', a⟩ | ⟨i, l⟩ <;> rcases c with a' | ⟨m, j'⟩
  · fin_cases r' <;> fin_cases j <;> dsimp only <;>
      simp [witnessPlant, Matrix.mul_apply, Fin.eq_zero] <;> norm_num
  · fin_cases r' <;> fin_cases j <;> dsimp only <;>
      simp [witnessPlant, Matrix.mul_apply, Fin.eq_zero] <;> norm_num
  · fin_cases j <;> dsimp only <;>
      simp [witnessPlant, Matrix.mul_apply, Fin.eq_zero]
  · fin_cases j <;> dsimp only <;>
      simp [witnessPlant, Matrix.mul_apply, Fin.eq_zero]

private lemma witness_matCM_apply (j : Fin 2) (r : (Fin 2 × Fin 1) ⊕ (Fin 1 × Fin 1)) (c : Fin 1) :
    matCM witnessPlant 1 j 0 r c =
      let wCoef : ℝ := if j = 0 then (3 / 32 : ℝ) else (5 / 32 : ℝ)
      match r with
      | Sum.inl (r', _) => if r'.1 = 0 then wCoef else wCoef / 2
      | Sum.inr _ => 0 := by
  rw [matCM_def]
  have hzero : Su witnessPlant 1 * matMStack 1 (0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) *
      witnessPlant.Bw = 0 := by
    have hM : matMStack 1 (0 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      ext ⟨_, _⟩ _; rfl
    rw [hM, Matrix.mul_zero, Matrix.zero_mul]
  rw [hzero, add_zero]
  rcases r with ⟨r', a⟩ | ⟨i, l⟩
  · fin_cases r' <;> fin_cases j <;> dsimp only <;>
      simp [witnessPlant, Matrix.mul_apply, Matrix.add_apply, Fin.eq_zero] <;> norm_num
  · fin_cases j <;> dsimp only <;>
      simp [witnessPlant, Matrix.mul_apply, Fin.eq_zero]

private lemma witness_polytopeP2Mat_apply (j : Fin 2) (r : (Fin 1 × Fin 4) ⊕ Fin 2)
    (c : (Fin 1 ⊕ (Fin 1 × Fin 1)) ⊕ Fin 1) :
    polytopeP2Mat witnessPlant 1 Nat.zero_lt_one witnessY j 0 0 0 r c =
      let s : ℝ := if j = 0 then -1 else 1
      let wCoef : ℝ := if j = 0 then (3 / 32 : ℝ) else (5 / 32 : ℝ)
      match r, c with
      | Sum.inl (_, c'), Sum.inl (Sum.inl _) =>
          if c'.1 = 0 then 1 / 2 + s / 8 else if c'.1 = 1 then -(1 / 2 + s / 8) else 0
      | Sum.inl (_, c'), Sum.inl (Sum.inr _) =>
          if c'.1 = 0 then 1 + s / 16 else if c'.1 = 1 then -(1 + s / 16) else 0
      | Sum.inl (_, c'), Sum.inr _ =>
          if c'.1 = 0 then wCoef else if c'.1 = 1 then -wCoef else 0
      | Sum.inr q, Sum.inl (Sum.inl _) =>
          if q.1 = 0 then 1 / 2 + s / 8 else -(1 / 2 + s / 8)
      | Sum.inr q, Sum.inl (Sum.inr _) =>
          if q.1 = 0 then 1 + s / 16 else -(1 + s / 16)
      | Sum.inr q, Sum.inr _ => if q.1 = 0 then wCoef else -wCoef := by
  rw [polytopeP2Mat_def, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  rcases r with ⟨i, c'⟩ | q <;> rcases c with c1 | w1
  · simp_rw [Matrix.fromCols_apply_inl, witness_matCK_apply]
    rcases c1 with a | ⟨m, l⟩ <;> fin_cases c' <;> simp [witnessPlant, Fin.eq_zero]
  · simp_rw [Matrix.fromCols_apply_inr, witness_matCM_apply]
    fin_cases c' <;> fin_cases j <;> simp [witnessPlant, Fin.eq_zero]
  · simp_rw [Matrix.fromCols_apply_inl, witness_matCK_apply]
    rcases c1 with a | ⟨m, l⟩ <;> fin_cases q <;> fin_cases j <;> simp [witnessY, Fin.eq_zero] <;>
      norm_num
  · simp_rw [Matrix.fromCols_apply_inr, witness_matCM_apply]
    fin_cases q <;> fin_cases j <;> simp [witnessY, Fin.eq_zero] <;> norm_num

private lemma witnessDualRow_mul_P1 (j : Fin 2) (posRow : Bool)
    (col : (Fin 1 ⊕ (Fin 1 × Fin 1)) ⊕ Fin 1) :
    (∑ k : ((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2,
        witnessDualRow j posRow k * polytopeP1Mat witnessPlant 1 witnessY k col) =
      let s : ℝ := if j = 0 then -1 else 1
      let wCoef : ℝ := if j = 0 then (3 / 32 : ℝ) else (5 / 32 : ℝ)
      let sgn : ℝ := if posRow then 1 else -1
      match col with
      | Sum.inl (Sum.inl _) => sgn * (1 / 2 + s / 8)
      | Sum.inl (Sum.inr _) => sgn * (1 + s / 16)
      | Sum.inr _ => sgn * wCoef := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four,
    Fin.sum_univ_two]
  rcases col with (a | ⟨m, l⟩) | w <;> cases posRow <;> fin_cases j <;>
    simp [witnessDualRow, witness_polytopeP1Mat_apply] <;> norm_num

private lemma witness_dual_mul (j : Fin 2) :
    witnessDual j * polytopeP1Mat witnessPlant 1 witnessY =
      polytopeP2Mat witnessPlant 1 Nat.zero_lt_one witnessY j 0 0 0 := by
  ext row col
  rw [Matrix.mul_apply, witness_polytopeP2Mat_apply]
  rcases row with ⟨i, c'⟩ | q
  · simp_rw [witnessDual_inl]
    fin_cases c' <;> dsimp only
    · simp only [↓reduceIte, witnessDualRow_mul_P1]
      rcases col with (a | ⟨m, l⟩) | w <;> fin_cases j <;> simp
    · simp only [one_ne_zero, ↓reduceIte, witnessDualRow_mul_P1]
      rcases col with (a | ⟨m, l⟩) | w <;> fin_cases j <;> simp
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, zero_mul,
        Finset.sum_const_zero]
      rcases col with (a | ⟨m, l⟩) | w <;> simp
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, zero_mul,
        Finset.sum_const_zero]
      rcases col with (a | ⟨m, l⟩) | w <;> simp
  · simp_rw [witnessDual_inr]
    fin_cases q <;> dsimp only
    · simp only [decide_true, witnessDualRow_mul_P1]
      rcases col with (a | ⟨m, l⟩) | w <;> fin_cases j <;> simp
    · simp only [Nat.one_ne_zero, decide_false, witnessDualRow_mul_P1]
      rcases col with (a | ⟨m, l⟩) | w <;> fin_cases j <;> simp

private lemma witness_dual_rhs (j : Fin 2) :
    witnessDual j *ᵥ polytopeP1Rhs witnessPlant 1 (fun _ ↦ 2) 0 0 ≤
      bVec witnessPlant 1 (fun _ ↦ 2) - tVec 1 0 0 := by
  intro row
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one]
  rcases row with ⟨i, c'⟩ | q
  · fin_cases c' <;> fin_cases j <;>
      simp [witnessDual, witnessDualRow, polytopeP1Rhs_def, witnessPlant, Fin.eq_zero] <;>
      norm_num
  · fin_cases q <;> fin_cases j <;>
      simp [witnessDual, witnessDualRow, polytopeP1Rhs_def, witnessPlant] <;>
      norm_num

private lemma posDef_scalar1 {m : Type*} [Finite m] [Nonempty m] [Subsingleton m]
    (c : ℝ) (hc : 0 < c) : (Matrix.of (fun (_ _ : m) ↦ c)).PosDef := by
  cases nonempty_fintype m
  have hHerm : (Matrix.of (fun (_ _ : m) ↦ c)).IsHermitian := by
    ext i j; simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hv0 : v i₀ ≠ 0 := fun h ↦ hv (funext fun i ↦ by rw [Subsingleton.elim i i₀]; exact h)
  have hsum : star v ⬝ᵥ (Matrix.of (fun (_ _ : m) ↦ c) *ᵥ v) = c * (v i₀) ^ 2 := by
    rw [star_trivial, dotProduct,
      Fintype.sum_eq_single i₀ (fun i hi ↦ absurd (Subsingleton.elim i i₀) hi)]
    rw [mulVec, dotProduct,
      Fintype.sum_eq_single i₀ (fun i hi ↦ absurd (Subsingleton.elim i i₀) hi),
      Matrix.of_apply]
    ring
  rw [hsum]
  exact mul_pos hc (sq_pos_of_ne_zero hv0)

/-- Joint intended-domain non-vacuity witness for **Theorem 4 (`closedLoop_mpc_props`)**:
on a non-degenerate uncertain LFT plant (`Bp ≠ 0`, distinct uncertainty vertices, nonzero
`Du`, `Dw`, positive definite weights `Q_x`, `Q_u`, `Q_N`, `P_x`, `P_u`, compact constraint and
disturbance sets containing the origin), offline feasibility, the terminal cost LMI, and the
conclusions of Theorem 4 hold jointly at `x₀ = 0`. -/
theorem exists_nondegenerate_closedLoop_mpc_props :
    ∃ (sys : UncertainLFTPlant 1 1 1 1 2 2 4)
      (Y : Matrix (Fin 2) (Fin 1) ℝ) (z : Fin 2 → ℝ)
      (t_stage : Fin 1 → Fin 4 → ℝ) (t_term : Fin 2 → ℝ)
      (alpha : ℝ) (u_vert : (Fin 1 ⊕ Fin 1) → Fin 1 → Fin 1 → ℝ)
      (Λ : Fin 2 → Matrix ((Fin 1 × Fin 4) ⊕ Fin 2) (((Fin 1 × Fin 4) ⊕ Fin 2) ⊕ Fin 2) ℝ)
      (K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (M : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (KΔ : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (Q_x Q_N : Matrix (Fin 1) (Fin 1) ℝ) (Q_u : Matrix (Fin 1) (Fin 1) ℝ)
      (eps : ℝ) (P_x : Matrix (Fin 1) (Fin 1) ℝ)
      (P_u : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) (x₀ : Fin 1 → ℝ),
      sys.Bp ≠ 0 ∧ sys.ΔVert 0 ≠ sys.ΔVert 1 ∧
      IsOfflineOptFeasible sys 1 Nat.zero_lt_one Y z t_stage t_term alpha u_vert Λ K M KΔ ∧
      Q_x.PosDef ∧ Q_u.PosDef ∧ Q_N.PosDef ∧ 0 < eps ∧ P_x.PosDef ∧ P_u.PosDef ∧
      SatisfiesTermCostLMI sys 1 Nat.zero_lt_one Q_x Q_u Q_N eps P_x P_u K KΔ ∧
      IsCompact sys.constraintSet ∧
      ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ sys.constraintSet ∧
      (0 : Fin 1 → ℝ) ∈ sys.disturbanceSet ∧
      (feasibleInputSeqs sys 1 Y z t_stage t_term x₀).Nonempty ∧
      (0 : Fin 1 → ℝ) ∈ interior (polytopeP0x sys 1 Y z t_stage t_term) := by
  let z : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)
  let t_stage : Fin 1 → Fin 4 → ℝ := 0
  let t_term : Fin 2 → ℝ := 0
  let alpha : ℝ := 1
  let u_vert : (Fin 1 ⊕ Fin 1) → Fin 1 → Fin 1 → ℝ := fun i _ _ ↦
    match i with | Sum.inl _ => (-1 / 2 : ℝ) | Sum.inr _ => (1 / 2 : ℝ)
  let K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
  let M : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := 0
  let KΔ : Fin 2 → Fin 1 → Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 0
  let Q_x : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Q_N : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Q_u : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (4 : ℝ)
  let eps : ℝ := 1 / 16
  let P_x : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 16 : ℝ)
  let P_u : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
  let x₀ : Fin 1 → ℝ := 0
  have hBp : witnessPlant.Bp ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [witnessPlant] at h00
  have hVert : witnessPlant.ΔVert 0 ≠ witnessPlant.ΔVert 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [witnessPlant] at h00
  have hoff : IsOfflineOptFeasible witnessPlant 1 Nat.zero_lt_one witnessY z t_stage t_term alpha
      u_vert witnessDual K M KΔ := by
    refine ⟨witnessDual_nonneg, by norm_num [alpha], fun _ ↦ le_rfl, witness_dual_mul,
      witness_dual_rhs, fun i ↦ ?_⟩
    rw [mem_polytopeP0_iff]
    intro r
    rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp_rw [witness_Hxu_Smat_apply]
    rcases i with k | k <;> rcases r with ⟨m, c'⟩ | q
    · rw [Fin.eq_zero m, Fin.eq_zero k]
      fin_cases c' <;>
        simp [l1BallVertices_inl, alpha, u_vert, z, t_stage, t_term, witnessPlant, Fin.eq_zero] <;>
        norm_num
    · rw [Fin.eq_zero k]
      fin_cases q <;>
        simp [l1BallVertices_inl, alpha, u_vert, z, t_stage, t_term, Fin.eq_zero] <;> norm_num
    · rw [Fin.eq_zero m, Fin.eq_zero k]
      fin_cases c' <;>
        simp [l1BallVertices_inr, alpha, u_vert, z, t_stage, t_term, witnessPlant, Fin.eq_zero] <;>
        norm_num
    · rw [Fin.eq_zero k]
      fin_cases q <;>
        simp [l1BallVertices_inr, alpha, u_vert, z, t_stage, t_term, Fin.eq_zero]
  have hQx : Q_x.PosDef := posDef_scalar1 1 zero_lt_one
  have hQu : Q_u.PosDef := posDef_scalar1 4 (by norm_num)
  have hQN : Q_N.PosDef := posDef_scalar1 1 zero_lt_one
  have hPx : P_x.PosDef := posDef_scalar1 (1 / 16) (by norm_num)
  have hPu : P_u.PosDef := posDef_scalar1 (1 / 4) (by norm_num)
  have hlmi : SatisfiesTermCostLMI witnessPlant 1 Nat.zero_lt_one Q_x Q_u Q_N eps P_x P_u K KΔ := by
    intro j
    have hHerm : ((Smat witnessPlant 1)ᵀ * trajCostMatrix 1 Q_x Q_u Q_N * Smat witnessPlant 1 -
        Matrix.fromBlocks P_x 0 0 P_u -
        (1 + eps) • ((matCK witnessPlant 1 Nat.zero_lt_one j (K j) (KΔ j))ᵀ *
          trajCostMatrix 1 Q_x Q_u Q_N *
          matCK witnessPlant 1 Nat.zero_lt_one j (K j) (KΔ j))).IsHermitian := by
      ext (a | ⟨m, l⟩) (a' | ⟨m', l'⟩) <;>
        simp [Matrix.conjTranspose_apply, star_trivial, witness_matCK_apply,
          K, KΔ, Q_x, Q_u, Q_N, P_x, P_u, Matrix.mul_apply, Fintype.sum_sum_type,
          Fintype.sum_prod_type, Fin.eq_zero, Fin.sum_univ_two] <;> ring
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    let vx : ℝ := v (Sum.inl 0)
    let vu : ℝ := v (Sum.inr (0, 0))
    have hv_ne : vx ≠ 0 ∨ vu ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv
      ext (a | ⟨m, l⟩)
      · rw [Fin.eq_zero a]; exact h0.1
      · rw [Fin.eq_zero m, Fin.eq_zero l]; exact h0.2
    have hquad0 : j = 0 → star v ⬝ᵥ (((Smat witnessPlant 1)ᵀ * trajCostMatrix 1 Q_x Q_u Q_N *
          Smat witnessPlant 1 - Matrix.fromBlocks P_x 0 0 P_u -
          (1 + eps) • ((matCK witnessPlant 1 Nat.zero_lt_one j (K j) (KΔ j))ᵀ *
            trajCostMatrix 1 Q_x Q_u Q_N *
            matCK witnessPlant 1 Nat.zero_lt_one j (K j) (KΔ j))) *ᵥ v) =
        (19 / 16 - 17 / 16 * (45 / 256)) * vx ^ 2 +
          (1 - 17 / 16 * (225 / 256)) * vx * vu +
          (19 / 4 - 17 / 16 * (1125 / 1024)) * vu ^ 2 := by
      intro hj; subst hj
      simp [star_trivial, dotProduct, mulVec, witness_Smat_apply, witness_matCK_apply,
        K, KΔ, Q_x, Q_u, Q_N, P_x, P_u, eps, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.eq_zero, Fin.sum_univ_two, vx, vu]; ring
    have hquad1 : j = 1 → star v ⬝ᵥ (((Smat witnessPlant 1)ᵀ * trajCostMatrix 1 Q_x Q_u Q_N *
          Smat witnessPlant 1 - Matrix.fromBlocks P_x 0 0 P_u -
          (1 + eps) • ((matCK witnessPlant 1 Nat.zero_lt_one j (K j) (KΔ j))ᵀ *
            trajCostMatrix 1 Q_x Q_u Q_N *
            matCK witnessPlant 1 Nat.zero_lt_one j (K j) (KΔ j))) *ᵥ v) =
        (19 / 16 - 17 / 16 * (125 / 256)) * vx ^ 2 +
          (1 - 17 / 16 * (425 / 256)) * vx * vu +
          (19 / 4 - 17 / 16 * (1445 / 1024)) * vu ^ 2 := by
      intro hj; subst hj
      simp [star_trivial, dotProduct, mulVec, witness_Smat_apply, witness_matCK_apply,
        K, KΔ, Q_x, Q_u, Q_N, P_x, P_u, eps, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.eq_zero, Fin.sum_univ_two, vx, vu]; ring
    fin_cases j
    · rw [hquad0 rfl]
      by_cases hvx : vx ≠ 0
      · nlinarith [sq_nonneg (vx - vu), sq_nonneg (vx + vu), sq_nonneg vu, sq_pos_of_ne_zero hvx]
      · nlinarith [sq_nonneg (vx - vu), sq_nonneg (vx + vu), sq_nonneg vx,
          sq_pos_of_ne_zero (hv_ne.resolve_left hvx)]
    · rw [hquad1 rfl]
      by_cases hvx : vx ≠ 0
      · nlinarith [sq_nonneg (8192 * vx - 3129 * vu), sq_nonneg vu, sq_pos_of_ne_zero hvx]
      · nlinarith [sq_nonneg (8192 * vx - 3129 * vu), sq_nonneg vx,
          sq_pos_of_ne_zero (hv_ne.resolve_left hvx)]
  have hC : IsCompact witnessPlant.constraintSet := by
    refine (isCompact_closedBall ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) 2).of_isClosed_subset
      witnessPlant.isClosed_constraintSet fun ⟨x, u⟩ hxu ↦ ?_
    rw [UncertainLFTPlant.mem_constraintSet_iff] at hxu
    have h0 := hxu 0; have h1 := hxu 1; have h2 := hxu 2; have h3 := hxu 3
    simp only [witnessPlant, mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Pi.add_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
    refine max_le ?_ ?_ <;>
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro a; rw [Fin.eq_zero a]; simp [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hC0 : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ witnessPlant.constraintSet := by
    rw [UncertainLFTPlant.mem_constraintSet_iff, mulVec_zero, mulVec_zero, zero_add]
    intro i; simp [witnessPlant]
  have hw0 : (0 : Fin 1 → ℝ) ∈ witnessPlant.disturbanceSet := by
    rw [UncertainLFTPlant.mem_disturbanceSet_iff, mulVec_zero]
    intro i; simp [witnessPlant]
  have hx₀ : (feasibleInputSeqs witnessPlant 1 witnessY z t_stage t_term x₀).Nonempty := by
    refine ⟨0, (mem_feasibleInputSeqs_iff witnessPlant 1 witnessY z t_stage t_term x₀ 0).mpr ?_⟩
    rw [← mem_polytopeP0_iff_isOnlineMPCFeasible, mem_polytopeP0_iff]
    intro r
    have hz : (Hxu witnessPlant 1 witnessY * Smat witnessPlant 1) *ᵥ
        Sum.elim x₀ (Function.uncurry (0 : Fin 1 → Fin 1 → ℝ)) = 0 := by
      have h0 : Sum.elim x₀ (Function.uncurry (0 : Fin 1 → Fin 1 → ℝ)) = 0 := by
        ext (a | ⟨i, l⟩) <;> rfl
      rw [h0, mulVec_zero]
    rw [hz]
    rcases r with ⟨i, c'⟩ | q <;> simp [witnessPlant, z, t_stage, t_term]
  exact ⟨witnessPlant, witnessY, z, t_stage, t_term, alpha, u_vert, witnessDual, K, M, KΔ,
    Q_x, Q_N, Q_u, eps, P_x, P_u, x₀, hBp, hVert, hoff, hQx, hQu, hQN, by norm_num [eps],
    hPx, hPu, hlmi, hC, hC0, hw0, hx₀,
    zero_mem_interior_polytopeP0x_of_isOfflineOptFeasible witnessPlant Nat.zero_lt_one hoff⟩

end Witness

end Papers.arxiv_2303_11021
