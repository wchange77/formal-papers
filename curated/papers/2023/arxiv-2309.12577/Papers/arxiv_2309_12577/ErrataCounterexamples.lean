module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liping Zhang, Juanjuan Xu, Huanshui Zhang,
   Lihua Xie, "Distributed Optimal Control and Application to Consensus of Multi-Agent Systems",
   arXiv:2309.12577, https://arxiv.org/abs/2309.12577. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12577.ErrorConsensus
public import Papers.arxiv_2309_12577.StateConsensus
public import Papers.arxiv_2309_12577.SimulationExamples

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.Matrix.Order

/-!
# Genuine-Carrier Counterexamples for Source Paper Errata

Counterexamples for errata 1–7 of `arXiv:2309.12577v1` under standard Lean axioms:
1–2. `|E| = 6 ≠ 3 = N` & `consensusStageCost` vs `completeLaplacianCost`.
3. `K = \mathcal{L} \otimes F` failure & non-stabilizing `u = 0` achieving strictly lower cost
   than `X(0)ᵀ P X(0)` in Lemma 2.
4. Non-stabilizing `PosDef` DARE solutions in Theorems 1 and 3.
5–6. LMI (22) (`ρ = 1`) & one-step norm exceeding `spectralRadius`.
7. Print typo `sim1H3 ≠ sim1H2` & `\hat{X}_N` vs `\hat{X}_i` in Eq. (40).
-/

public section

open Filter Matrix Relation
open scoped Kronecker Matrix ENNReal Topology Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_12577

/-! ### Non-degenerate strongly connected digraphs and shared helpers -/

section CounterexampleGraphs

private lemma isLoopless_ne {V : Type*} :
    (⟨fun u v : V ↦ u ≠ v⟩ : Digraph V).IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ h ↦ h rfl

private lemma isStronglyConnected_ne {V : Type*} :
    (⟨fun u v : V ↦ u ≠ v⟩ : Digraph V).IsStronglyConnected := by
  classical
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro u v
  exact if h : u = v then h ▸ ReflTransGen.refl else ReflTransGen.single h

/-- Complete loopless digraph on two agents `Fin 2`. -/
@[nolint defsWithUnderscore]
def completeDigraph2 : Digraph (Fin 2) where Adj u v := u ≠ v
/-- Decidability of adjacency in `completeDigraph2`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelCompleteDigraph2Adj : DecidableRel completeDigraph2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
theorem completeDigraph2_def : completeDigraph2 = ⟨fun u v ↦ u ≠ v⟩ := by rfl
@[simp] theorem completeDigraph2_adj (u v : Fin 2) : completeDigraph2.Adj u v ↔ u ≠ v := by rfl
theorem isLoopless_completeDigraph2 : completeDigraph2.IsLoopless :=
  completeDigraph2_def ▸ isLoopless_ne
theorem isStronglyConnected_completeDigraph2 : completeDigraph2.IsStronglyConnected :=
  completeDigraph2_def ▸ isStronglyConnected_ne

/-- Complete loopless digraph on three agents `Fin 3`. -/
@[nolint defsWithUnderscore]
def completeDigraph3 : Digraph (Fin 3) where Adj u v := u ≠ v
/-- Decidability of adjacency in `completeDigraph3`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelCompleteDigraph3Adj : DecidableRel completeDigraph3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
theorem completeDigraph3_def : completeDigraph3 = ⟨fun u v ↦ u ≠ v⟩ := by rfl
@[simp] theorem completeDigraph3_adj (u v : Fin 3) : completeDigraph3.Adj u v ↔ u ≠ v := by rfl
theorem isLoopless_completeDigraph3 : completeDigraph3.IsLoopless :=
  completeDigraph3_def ▸ isLoopless_ne
theorem isStronglyConnected_completeDigraph3 : completeDigraph3.IsStronglyConnected :=
  completeDigraph3_def ▸ isStronglyConnected_ne

/-- Asymmetric strongly connected digraph on `Fin 3` (`0 → 1`, `1 → 2`, `2 → 0`, `0 → 2`). -/
@[nolint defsWithUnderscore]
def asymm3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)
/-- Decidability of adjacency in `asymm3`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelAsymm3Adj : DecidableRel asymm3.Adj := fun u v ↦ inferInstanceAs
  (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)))
theorem asymm3_def : asymm3 = ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)⟩ := by rfl
@[simp] theorem asymm3_adj (u v : Fin 3) : asymm3.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) := by rfl
theorem isLoopless_asymm3 : asymm3.IsLoopless :=
  Digraph.isLoopless_iff.mpr fun v ↦ by fin_cases v <;> decide
theorem isStronglyConnected_asymm3 : asymm3.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro u v
  fin_cases u <;> fin_cases v <;> first | exact ReflTransGen.refl |
    exact ReflTransGen.single (by decide) |
    exact (ReflTransGen.single (b := (2 : Fin 3)) (by decide)).tail (by decide) |
    exact (ReflTransGen.single (b := (0 : Fin 3)) (by decide)).tail (by decide)

private def completeDigraph2ErrorEquiv : Fin 2 ≃ ErrorEdge completeDigraph2 where
  toFun | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(1, 0), by decide⟩
  invFun e := if e.1.1 = 0 then 0 else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv e := by rcases e with ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma sum_errorEdge_completeDigraph2 {α : Type*} [AddCommMonoid α]
    (f : ErrorEdge completeDigraph2 → α) : (∑ e : ErrorEdge completeDigraph2, f e) =
      f ⟨(0, 1), by decide⟩ + f ⟨(1, 0), by decide⟩ :=
  (Fintype.sum_equiv completeDigraph2ErrorEquiv _ _ fun _ ↦ rfl).symm.trans (Fin.sum_univ_two _)

private lemma completeDigraph2_errorEdge_cases (e : ErrorEdge completeDigraph2) :
    e = ⟨(0, 1), by decide⟩ ∨ e = ⟨(1, 0), by decide⟩ := by
  rcases e with ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢

private def completeDigraph3ErrorEquiv : Fin 6 ≃ ErrorEdge completeDigraph3 where
  toFun | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(1, 0), by decide⟩
        | 3 => ⟨(1, 2), by decide⟩ | 4 => ⟨(2, 0), by decide⟩ | 5 => ⟨(2, 1), by decide⟩
  invFun e := match e.1.1, e.1.2 with
    | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 2 | 1, 2 => 3 | 2, 0 => 4 | 2, 1 => 5 | _, _ => 0
  left_inv k := by fin_cases k <;> rfl
  right_inv e := by rcases e with ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma neighborStateMeas_completeDigraph2_transpose_mul_self (i : Fin 2) :
    (neighborStateMeas (n := Fin 2) completeDigraph2 i)ᵀ *
      neighborStateMeas (n := Fin 2) completeDigraph2 i = 1 := by
  have hmeas (r : { j : Fin 2 // j = i ∨ completeDigraph2.Adj j i } × Fin 2)
      (c : Fin 2 × Fin 2) : neighborStateMeas (n := Fin 2) completeDigraph2 i r c =
        if r.1.1 = c.1 ∧ r.2 = c.2 then 1 else 0 := by
    have hv := neighborStateMeas_mulVec_apply (n := Fin 2) completeDigraph2 i
      (fun p ↦ if p = c then (1 : ℝ) else 0) r.1 r.2
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hv; simpa [Prod.ext_iff] using hv
  ext ⟨j₁, α₁⟩ ⟨j₂, α₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq, hmeas]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem
      ⟨j₁, if h : j₁ = i then Or.inl h else Or.inr h⟩ (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem α₁ (Finset.mem_univ _)]
  · by_cases h12 : j₁ = j₂ <;> by_cases ha : α₁ = α₂ <;> simp [h12, ha]
  · intro α _ hα; simp [hα]
  · intro ⟨j, _⟩ _ hne; exact Finset.sum_eq_zero fun α _ ↦ by
      simp [show j ≠ j₁ from fun h ↦ hne (Subtype.ext h)]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma r_diag_fin2_smul (c : ℝ) :
    rDiag (fun _ : Fin 2 ↦ c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c • 1 := by
  ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β
  by_cases hij : i = j <;> simp [R_diag_apply, Matrix.blockDiagonal'_apply, hij]

private lemma inv_symm2x2_sigma {a b p q : ℝ} (hp : a * p + b * q = 1) (hq : a * q + b * p = 0) :
    (Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦ if r.1 = c.1 then a else b)⁻¹ =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦ if r.1 = c.1 then p else q := by
  refine Matrix.inv_eq_right_inv ?_; ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> linarith

private lemma quad2_pos {a b u v : ℝ} (h1 : 0 < a + b) (h2 : 0 < a - b) (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < ((a + b) / 2) * (u + v) ^ 2 + ((a - b) / 2) * (u - v) ^ 2 := by
  by_cases h0 : u + v = 0
  · nlinarith [sq_nonneg (u + v), sq_pos_iff.mpr (show u - v ≠ 0 from fun h ↦
      huv.elim (fun hu ↦ hu (by linarith)) (fun hv ↦ hv (by linarith)))]
  · nlinarith [sq_pos_iff.mpr h0, sq_nonneg (u - v)]

private lemma posDef_symm2x2_sigma {a b : ℝ} (hab1 : 0 < a + b) (hab2 : 0 < a - b) :
    (Matrix.of fun r c : Fin 2 × Fin 1 ↦ if r.1 = c.1 then a else b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr <| by
    ext ⟨i, α⟩ ⟨j, β⟩; fin_cases i <;> fin_cases j <;> simp [eq_comm]) fun x hx ↦ ?_
  rw [star_trivial, show x ⬝ᵥ ((Matrix.of fun r c : Fin 2 × Fin 1 ↦
      if r.1 = c.1 then a else b) *ᵥ x) = ((a + b) / 2) * (x (0, 0) + x (1, 0)) ^ 2 +
      ((a - b) / 2) * (x (0, 0) - x (1, 0)) ^ 2 from by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two]; ring]
  exact quad2_pos hab1 hab2 (by
    by_contra h; push Not at h; apply hx
    ext ⟨i, α⟩; fin_cases α; fin_cases i <;> simp [h.1, h.2])

private lemma posDef_blockDiag2x2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e₀ e₁ : ι) (hne : e₀ ≠ e₁) (hsum : ∀ f : ι → ℝ, (∑ e : ι, f e) = f e₀ + f e₁)
    (hcases : ∀ e : ι, e = e₀ ∨ e = e₁) {a b : ℝ} (hab1 : 0 < a + b) (hab2 : 0 < a - b) :
    (Matrix.of fun r c : ι × Fin 2 ↦ if r.2 = 0 ∧ c.2 = 0 then (if r.1 = c.1 then a else b)
      else if r.2 = 1 ∧ c.2 = 1 then (if r.1 = c.1 then (1 : ℝ) else 0) else 0).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr <| by
    ext ⟨i, α⟩ ⟨j, β⟩; rcases hcases i with hi | hi <;> rcases hcases j with hj | hj <;>
      fin_cases α <;> fin_cases β <;> simp [hi, hj, hne, hne.symm, eq_comm]) fun x hx ↦ ?_
  rw [star_trivial, show x ⬝ᵥ ((Matrix.of fun r c : ι × Fin 2 ↦
      if r.2 = 0 ∧ c.2 = 0 then (if r.1 = c.1 then a else b)
      else if r.2 = 1 ∧ c.2 = 1 then (if r.1 = c.1 then (1 : ℝ) else 0) else 0) *ᵥ x) =
      ((a + b) / 2) * (x (e₀, 0) + x (e₁, 0)) ^ 2 +
        ((a - b) / 2) * (x (e₀, 0) - x (e₁, 0)) ^ 2 + x (e₀, 1) ^ 2 + x (e₁, 1) ^ 2 from by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, hsum, Fin.sum_univ_two, hne,
      hne.symm]; ring]
  by_cases h0 : x (e₀, 0) ≠ 0 ∨ x (e₁, 0) ≠ 0
  · linarith [quad2_pos hab1 hab2 h0, sq_nonneg (x (e₀, 1)), sq_nonneg (x (e₁, 1))]
  · push Not at h0
    have h1 : x (e₀, 1) ≠ 0 ∨ x (e₁, 1) ≠ 0 := by
      by_contra h1; push Not at h1; apply hx; ext ⟨e, α⟩
      rcases hcases e with rfl | rfl <;> fin_cases α <;> simp [h0.1, h0.2, h1.1, h1.2]
    rcases h1 with h1 | h1 <;> nlinarith [sq_pos_iff.mpr h1, sq_nonneg (x (e₀, 0) + x (e₁, 0)),
      sq_nonneg (x (e₀, 0) - x (e₁, 0)), sq_nonneg (x (e₀, 1)), sq_nonneg (x (e₁, 1))]

private lemma posSemidef_neg_observerGainLMI_of_sq_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {ρ : ℝ} (hbound : ∀ x : ι → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ρ * (x ⬝ᵥ x)) :
    (-observerGainLMI M ρ).PosSemidef := by
  rw [posSemidef_neg_observerGainLMI_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr <| by
    simp [Matrix.IsSymm]) fun x ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul,
    show x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) from by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]]
  linarith [hbound x]

private lemma not_isSchurStable_of_col_eq_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (p₀ : ι) (hcol : ∀ r : ι, M r p₀ = if r = p₀ then 1 else 0) :
    ¬ M.IsSchurStable := by
  intro hstab; let v : ι → ℂ := fun p ↦ if p = p₀ then 1 else 0
  exact absurd ((Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one.mp hstab) (1 : ℂ) v
    (fun h ↦ by simpa [v] using congrFun h p₀) (by
      ext r; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
        RingHom.algebraMap_toAlgebra, v, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hcol r, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp)) (by norm_num)

private lemma trajs_coord_const {f : ℕ → Fin 2 → Fin 2 → ℝ}
    (h0 : ∀ i, f 0 i 1 = if i = 0 then 1 else 0) (hs : ∀ k i, f (k + 1) i 1 = f k i 1) :
    ¬ AchievesConsensus f := by
  have hc (k i) : f k i 1 = if i = 0 then 1 else 0 := by
    induction k with | zero => exact h0 i | succ k ih => rw [hs, ih]
  intro hcons; have ht := tendsto_pi_nhds.mp (hcons 0 1) 1
  simp only [Pi.sub_apply, hc, ↓reduceIte, one_ne_zero, sub_zero] at ht
  exact one_ne_zero (tendsto_const_nhds_iff.mp ht)

end CounterexampleGraphs

/-! ### Erratum 1 & Erratum 2: Dimension mismatch and cost-matrix discrepancies -/

/-- **Erratum 1 (Eq. (6))**: on `completeDigraph3` (`N = 3`), the stacked
neighbor-error space has dimension `|E| * n = 6` whereas `I_N ⊗ A` has dimension `N * n = 3`. -/
theorem card_errorEdge_completeDigraph3_ne :
    Fintype.card (ErrorEdge completeDigraph3 × Fin 1) = 6 ∧
      Fintype.card (Fin 3 × Fin 1) = 3 ∧
      Fintype.card (ErrorEdge completeDigraph3 × Fin 1) ≠ Fintype.card (Fin 3 × Fin 1) := by
  simp [show Fintype.card (ErrorEdge completeDigraph3) = 6 from by
    simpa using (Fintype.card_congr completeDigraph3ErrorEquiv).symm]

/-- **Erratum 2a (Eq. (32))**: on `completeDigraph2`, the true
neighbor-error stage cost equals `2` whereas `stateStageCost (completeLaplacianCost Q)` equals
`1`. -/
theorem consensusStageCost_ne_completeLaplacianCost :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let x : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
    let u : Fin 2 → Fin 1 → ℝ := 0
    consensusStageCost completeDigraph2 Q R x u = 2 ∧
      stateStageCost (completeLaplacianCost (V := Fin 2) Q) R x u = 1 ∧
      consensusStageCost completeDigraph2 Q R x u ≠
        stateStageCost (completeLaplacianCost (V := Fin 2) Q) R x u := by
  intro Q R x u
  have h1 : consensusStageCost completeDigraph2 Q R x u = 2 := by
    rw [consensusStageCost_def, sum_errorEdge_completeDigraph2]
    simp [Q, R, x, u, dotProduct, Matrix.mulVec]; norm_num
  have h2 : stateStageCost (completeLaplacianCost (V := Fin 2) Q) R x u = 1 := by
    rw [stateStageCost_def]; simp [Q, R, x, u, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      completeLaplacianCost_apply]; norm_num
  exact ⟨h1, h2, fun h ↦ by linarith⟩

/-- **Erratum 2b (Eq. (32))**: on `asymm3`, `unweightedGraphStateCost`
is not a scalar multiple of `completeLaplacianCost 1`. -/
theorem unweightedGraphStateCost_asymm3_ne_smul_completeLaplacianCost :
    ¬ ∃ c : ℝ, unweightedGraphStateCost asymm3 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      c • completeLaplacianCost (V := Fin 3) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rintro ⟨c, hc⟩; have h01 := congrFun (congrFun hc (0, 0)) (1, 0)
  have h02 := congrFun (congrFun hc (0, 0)) (2, 0)
  simp [unweightedGraphStateCost_def, completeLaplacianCost_apply] at h01 h02; linarith

/-! ### Erratum 3: Failure of `K = \mathcal{L} \otimes F` in Lemma 2 -/

private lemma erratum3_Hinv :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      Matrix.of fun r c ↦ if r.1 = c.1 then 5 else -2
    (Matrix.lqrControlHessian (tildeB B) (rDiag R) P)⁻¹ =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦
        if r.1 = c.1 then (3 / 16 : ℝ) else (1 / 16 : ℝ) := by
  intro B R P
  rw [show Matrix.lqrControlHessian (tildeB B) (rDiag R) P =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦ if r.1 = c.1 then (6 : ℝ) else -2 from by
    rw [Matrix.lqrControlHessian_def, show rDiag R = 1 from by simpa using r_diag_fin2_smul 1]
    ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, B, P] <;> norm_num]
  exact inv_symm2x2_sigma (by norm_num) (by norm_num)

private lemma erratum3_K_apply (i j : Fin 2) (β α : Fin 1) :
    centralizedStateGain ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.of fun (r c : Fin 2 × Fin 1) ↦ if r.1 = c.1 then 5 else -2) ⟨i, β⟩ (j, α) =
      if i = j then (-13 / 8 : ℝ) else (1 / 8 : ℝ) := by
  rw [centralizedStateGain_def, dareFeedbackGain_def, Matrix.lqrGain_def, erratum3_Hinv]
  fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, tildeA_state_def] <;>
    norm_num

private lemma erratum3_unique_posDef {P' : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ} :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (7 / 4 : ℝ)
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    P'.PosDef → Matrix.riccatiStep (tildeAState A) (tildeB B)
      (completeLaplacianCost (V := Fin 2) Q) (rDiag R) P' = P' →
    P' = Matrix.of fun r c ↦ if r.1 = c.1 then 5 else -2 := by
  intro A B Q R hP' hdare
  let A₂ := tildeAState (V := Fin 2) A; let U := tildeB B
  let Q_c := completeLaplacianCost (V := Fin 2) Q; let R₂ := rDiag R
  let S : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1 + P'
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    (Matrix.PosDef.one.add_posSemidef hP'.posSemidef).isUnit
  have hS_mul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  have hS_mul' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have hUU : U * Uᵀ = 1 := by ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;>
    fin_cases j <;> simp [U, Matrix.mul_apply, Fintype.sum_sigma, B]
  have hUtU : Uᵀ * U = 1 := by ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;>
    fin_cases j <;> simp [U, Matrix.mul_apply, Fintype.sum_prod_type, B]
  have hA2 : A₂ = (2 : ℝ) • 1 := by
    ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β
    by_cases hij : i = j <;> simp [A₂, tildeA_state_def, A, hij]
  let H := Matrix.lqrControlHessian U R₂ P'
  have hUHinvUt : U * H⁻¹ * Uᵀ = S⁻¹ := by
    have hHinv : H⁻¹ = Uᵀ * S⁻¹ * U := Matrix.inv_eq_right_inv (by
      rw [show H = Uᵀ * S * U from by dsimp only [H]; rw [Matrix.lqrControlHessian_def,
        show R₂ = 1 from by simpa using r_diag_fin2_smul 1, ← hUtU]; simp only [S,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]]
      calc (Uᵀ * S * U) * (Uᵀ * S⁻¹ * U) = Uᵀ * (S * ((U * Uᵀ) * S⁻¹)) * U := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.one_mul, hS_mul, Matrix.mul_one, hUtU])
    calc U * H⁻¹ * Uᵀ = (U * Uᵀ) * S⁻¹ * (U * Uᵀ) := by rw [hHinv]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hpoly : P' * (1 + P') = Q_c * (1 + P') + (4 : ℝ) • P' := by
    have hr := hdare.symm; rw [Matrix.riccatiStep_def] at hr
    change P' = Q_c + A₂ᵀ * P' * A₂ - A₂ᵀ * P' * U * H⁻¹ * (Uᵀ * P' * A₂) at hr
    rw [show A₂ᵀ * P' * A₂ = (4 : ℝ) • P' from by simp [hA2, smul_smul]; norm_num,
      show A₂ᵀ * P' * U * H⁻¹ * (Uᵀ * P' * A₂) = (4 : ℝ) • (P' * S⁻¹ * P') from by
        rw [show A₂ᵀ * P' * U * H⁻¹ * (Uᵀ * P' * A₂) =
          A₂ᵀ * P' * (U * H⁻¹ * Uᵀ) * P' * A₂ from by simp only [Matrix.mul_assoc], hUHinvUt, hA2]
        simp [smul_smul, Matrix.mul_assoc]; norm_num,
      add_sub_assoc, ← smul_sub, show P' - P' * S⁻¹ * P' = P' * S⁻¹ from by
        rw [show P' - P' * S⁻¹ * P' = P' * (1 - S⁻¹ * P') from by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc],
          show S⁻¹ * P' = 1 - S⁻¹ from by
            rw [show P' = S - 1 from by dsimp [S]; abel, Matrix.mul_sub, hS_mul', Matrix.mul_one],
          sub_sub_cancel]] at hr
    simpa [Matrix.add_mul, smul_mul_assoc, Matrix.mul_assoc, hS_mul', S] using congrArg (· * S) hr
  set a := P' (0, 0) (0, 0); set b := P' (0, 0) (1, 0); set d := P' (1, 0) (1, 0)
  have hb' : P' (1, 0) (0, 0) = b := (congrFun (congrFun
    (Matrix.isHermitian_iff_isSymm.mp hP'.isHermitian).eq (1, 0)) (0, 0)).symm
  have he (i j : Fin 2) := congrFun (congrFun hpoly (i, 0)) (j, 0)
  have he00 := he 0 0; have he11 := he 1 1; have he01 := he 0 1; have he10 := he 1 0
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, completeLaplacianCost_apply, Q_c,
    Q, Fin.isValue, ↓reduceIte, Prod.mk.injEq, one_ne_zero, and_true, hb', zero_add,
    Fintype.card_fin, Nat.cast_ofNat, of_apply, zero_ne_one, neg_mul] at he00 he11 he01 he10
  have hda : d = a := by linarith
  have hpos : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 < a + s * b := fun s hs ↦ by
    have hv := hP'.dotProduct_mulVec_pos
      (x := fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (1 : ℝ) else s)
      (fun h ↦ by simpa using congrFun h (0, 0))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, ↓reduceIte, one_ne_zero, hb'] at hv; rcases hs with rfl | rfl <;> linarith
  have hs_pos := hpos 1 (Or.inl rfl); have ht_pos := hpos (-1) (Or.inr rfl)
  have hs3 : a + b = 3 := sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith :
    (a + b) * (a + b - 3) = 0)).resolve_left (by linarith))
  have ht7 : a - b = 7 := sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith :
    (2 * (a - b) + 1) * (a - b - 7) = 0)).resolve_left (by linarith))
  obtain ⟨ha5, hb2, hd5⟩ : a = 5 ∧ b = -2 ∧ d = 5 := ⟨by linarith, by linarith, by linarith⟩
  ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, of_apply, ↓reduceIte]
  exacts [ha5, hb2, hb'.trans hb2, hd5]

/-- **Erratum 3**: `P` uniquely solves the DARE among `PosDef`
matrices, yet `centralizedStateGain A B R P` is not `\mathcal{L} \otimes F`. -/
theorem erratum3_stateFeedback_not_kronecker :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (7 / 4 : ℝ)
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      Matrix.of fun r c ↦ if r.1 = c.1 then 5 else -2
    P.PosDef ∧
      Matrix.riccatiStep (tildeAState A) (tildeB B)
        (completeLaplacianCost (V := Fin 2) Q) (rDiag R) P = P ∧
      (∀ P' : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ, P'.PosDef →
        Matrix.riccatiStep (tildeAState A) (tildeB B)
          (completeLaplacianCost (V := Fin 2) Q) (rDiag R) P' = P' → P' = P) ∧
      ¬ ∃ F : Matrix (Fin 1) (Fin 1) ℝ,
        (centralizedStateGain A B R P).submatrix
            (Equiv.sigmaEquivProd (Fin 2) (Fin 1)).symm id =
          (unweightedAdj completeDigraph2).outLaplacian ⊗ₖ F := by
  intro A B Q R P
  have hdare : Matrix.riccatiStep (tildeAState A) (tildeB B)
      (completeLaplacianCost (V := Fin 2) Q) (rDiag R) P = P := by
    rw [Matrix.riccatiStep_def, erratum3_Hinv]; ext ⟨i, α⟩ ⟨j, β⟩
    fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,
      Fintype.sum_sigma, Fintype.sum_prod_type, tildeA_state_def, completeLaplacianCost_apply,
      A, B, Q, P] <;> norm_num
  refine ⟨posDef_symm2x2_sigma (by norm_num) (by norm_num), hdare,
    fun _ ↦ erratum3_unique_posDef, ?_⟩
  rintro ⟨F, hF⟩; let ones : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
  have h00 := congrFun (congrArg (· *ᵥ ones) hF) (0, 0)
  have hrhs : (((unweightedAdj completeDigraph2).outLaplacian ⊗ₖ F) *ᵥ ones) (0, 0) = 0 := by
    simp [Matrix.mulVec, dotProduct, Matrix.outLaplacian_apply, Matrix.outWeight_def,
      Fintype.sum_prod_type, Fin.sum_univ_two, ones]
  have hlhs : ((centralizedStateGain A B R P).submatrix
      (Equiv.sigmaEquivProd (Fin 2) (Fin 1)).symm id *ᵥ ones) (0, 0) = -3 / 2 := by
    have hK0 := erratum3_K_apply 0 0 0 0; have hK1 := erratum3_K_apply 0 1 0 0
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Equiv.sigmaEquivProd_symm_apply, id_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, ones, mul_one]
    dsimp only [A, B, R, P] at hK0 hK1 ⊢; rw [hK0, hK1]; norm_num
  rw [hlhs, hrhs] at h00; norm_num at h00

/-- **Erratum 3b**: even with `Q.PosDef` and unique `PosDef`
DARE solution `P`, an unconstrained non-stabilizing control `u = 0` on `x₀ = 1` achieves consensus
with `stateCost = 0 < 6 = X(0)ᵀ P X(0)`, while `X(k) ↛ 0`. -/
theorem erratum3b_lemma2_nonstabilizing_lower_cost :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (7 / 4 : ℝ)
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      Matrix.of fun r c ↦ if r.1 = c.1 then 5 else -2
    let x₀ : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let u : ℕ → Fin 2 → Fin 1 → ℝ := 0
    Q.PosDef ∧ (∀ i, (R i).PosDef) ∧ P.PosDef ∧
      Matrix.riccatiStep (tildeAState A) (tildeB B)
        (completeLaplacianCost (V := Fin 2) Q) (rDiag R) P = P ∧
      (∀ P' : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ, P'.PosDef →
        Matrix.riccatiStep (tildeAState A) (tildeB B)
          (completeLaplacianCost (V := Fin 2) Q) (rDiag R) P' = P' → P' = P) ∧
      stateCost (completeLaplacianCost (V := Fin 2) Q) R (agentTrajectory A B x₀ u) u 0 = 0 ∧
      stackState x₀ ⬝ᵥ (P *ᵥ stackState x₀) = 6 ∧
      stateCost (completeLaplacianCost (V := Fin 2) Q) R (agentTrajectory A B x₀ u) u 0 <
        stackState x₀ ⬝ᵥ (P *ᵥ stackState x₀) ∧
      AchievesConsensus (agentTrajectory A B x₀ u) ∧
      ¬ Tendsto (fun k ↦ stackState (agentTrajectory A B x₀ u k)) atTop (𝓝 0) := by
  intro A B Q R P x₀ u
  obtain ⟨hP, hdare, huniq, -⟩ := erratum3_stateFeedback_not_kronecker
  have hQ_pd : Q.PosDef := by
    rw [show Q = (7 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from by
      ext α β; fin_cases α; fin_cases β; simp [Q]]
    exact Matrix.PosDef.one.smul (by norm_num)
  have htraj : ∀ k i α, agentTrajectory A B x₀ u k i α = (2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => intro i α; simp [x₀]
    | succ k ih =>
      intro i α; fin_cases α
      simp [agentTrajectory_succ, A, u, Matrix.mulVec, dotProduct, ih i 0, pow_succ']
  have hstage0 : ∀ k, stateStageCost (completeLaplacianCost (V := Fin 2) Q) R
      (agentTrajectory A B x₀ u k) (u k) = 0 := fun k ↦ by
    have hQX : completeLaplacianCost (V := Fin 2) Q *ᵥ
        stackState (agentTrajectory A B x₀ u k) = 0 := by
      ext ⟨i, α⟩; fin_cases α; fin_cases i <;>
        · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            completeLaplacianCost_apply, htraj]; ring
    rw [stateStageCost_def, hQX, dotProduct_zero, zero_add]
    simp [u]
  have hcost0 : stateCost (completeLaplacianCost (V := Fin 2) Q) R
      (agentTrajectory A B x₀ u) u 0 = 0 := by
    rw [stateCost_def]; simp_rw [Nat.zero_add, hstage0, tsum_zero]
  have hquad6 : stackState x₀ ⬝ᵥ (P *ᵥ stackState x₀) = 6 := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, x₀, P]; norm_num
  have hcons : AchievesConsensus (agentTrajectory A B x₀ u) := fun i j ↦ by
    rw [show (fun k ↦ agentTrajectory A B x₀ u k i - agentTrajectory A B x₀ u k j) = 0 from
      funext fun k ↦ funext fun α ↦ by simp [htraj]]
    exact tendsto_const_nhds
  refine ⟨hQ_pd, fun _ ↦ .one, hP, hdare, huniq, hcost0, hquad6, by linarith, hcons, fun h0 ↦ ?_⟩
  have h00 := tendsto_pi_nhds.mp h0 (0, 0)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h00) (1 / 2 : ℝ) (by norm_num)
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hd := hN N le_rfl
  rw [stackState_apply, htraj, Pi.zero_apply, Real.dist_eq, sub_zero,
    abs_of_nonneg (by positivity)] at hd
  linarith

/-! ### Erratum 4a: Non-stabilizing `PosDef` DARE solution in Theorem 3 -/

private lemma isSchurStable_of_pow_four_eq_smul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (h4 : M ^ 4 = c • M ^ 2) :
    M.IsSchurStable := by
  rw [Matrix.isSchurStable_iff, ← tendsto_add_atTop_iff_nat 2]
  have hpow : ∀ n : ℕ, M ^ (n + 2) = c ^ (n / 2) • M ^ (n % 2 + 2) := fun n ↦ by
    refine Nat.strong_induction_on n fun n ih ↦ ?_
    rcases n with _ | _ | m <;> [simp; simp; rw [show (m + 2) + 2 = m + 4 from rfl, pow_add, h4,
      mul_smul_comm, ← pow_add, ih m (by omega), smul_smul,
      show (m + 2) / 2 = m / 2 + 1 from by omega, show (m + 2) % 2 = m % 2 from by omega,
      mul_comm c _, ← pow_succ]]
  let B : ℝ := max ‖M ^ 2‖ ‖M ^ 3‖
  have hbound : Filter.Tendsto (fun n ↦ c ^ (n / 2) * B) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)).mul_const B
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
    rw [hpow n, norm_smul, Real.norm_of_nonneg (pow_nonneg hc0 _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc0 _)
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, B]) hbound)

/-- **Erratum 4a**: `P.PosDef` solves the DARE and `tildeAc` is
Schur stable, yet `tildeAState + tildeB * K` is unstable and consensus fails. -/
theorem erratum4a_stateConsensus_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun | 0 => 2 | 1 => 1
    let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun | 0, _ => 1 | 1, _ => 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun | 0 => 2 / 5 | 1 => 0
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun r c ↦
        if r.2 = 0 ∧ c.2 = 0 then (if r.1 = c.1 then (7 / 2 : ℝ) else (-1 / 2 : ℝ))
        else if r.2 = 1 ∧ c.2 = 1 then (if r.1 = c.1 then (1 : ℝ) else 0) else 0
    let K := centralizedStateGain A B R P
    let C := neighborStateMeas completeDigraph2
    let L (i : Fin 2) :=
      (tildeAState A + tildeB B * K - tildeBAgent B i * errFeedbackBlock K i) * (C i)ᵀ
    let Ac := tildeAc A B K C L
    let x₀ : Fin 2 → Fin 2 → ℝ := fun i α ↦ if i = 0 ∧ α = 1 then 1 else 0
    let XHat₀ : Fin 2 → Fin 2 × Fin 2 → ℝ := 0
    Q.PosSemidef ∧ (∀ i, (R i).PosDef) ∧ P.PosDef ∧
      Matrix.riccatiStep (tildeAState A) (tildeB B)
        (completeLaplacianCost (V := Fin 2) Q) (rDiag R) P = P ∧
      Ac ^ 4 = (1 / 400 : ℝ) • Ac ^ 2 ∧ Ac.IsSchurStable ∧
      ¬ (tildeAState A + tildeB B * K).IsSchurStable ∧
      ¬ AchievesConsensus (distributedStateAgentTraj A B K C L x₀ XHat₀) := by
  intro A B Q R P K C L Ac x₀ XHat₀
  have hP_pd : P.PosDef := posDef_blockDiag2x2 (0 : Fin 2) 1 (by decide)
    Fin.sum_univ_two fin2_cases (by norm_num) (by norm_num)
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP_pd.isHermitian
  have hHinv : (Matrix.lqrControlHessian (tildeB B) (rDiag R) P)⁻¹ =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦ if r.1 = c.1 then (9 / 40 : ℝ) else 1 / 40 := by
    rw [show Matrix.lqrControlHessian (tildeB B) (rDiag R) P = Matrix.of fun (r c : Σ _ : Fin 2,
        Fin 1) ↦ if r.1 = c.1 then (9 / 2 : ℝ) else -1 / 2 from by
      rw [Matrix.lqrControlHessian_def, show rDiag R = 1 from by simpa using r_diag_fin2_smul 1]
      ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_prod_type, B, P] <;> norm_num]
    exact inv_symm2x2_sigma (by norm_num) (by norm_num)
  have hBtPA : (tildeB B)ᵀ * P * tildeAState A =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : Fin 2 × Fin 2) ↦
        if c.2 = 0 then (if r.1 = c.1 then (7 : ℝ) else -1) else 0 := by
    ext ⟨i, β⟩ ⟨j, α⟩; fin_cases β; fin_cases i <;> fin_cases j <;> fin_cases α <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, tildeA_state_def, A, B, P]
  have hHinvBtPA : (Matrix.lqrControlHessian (tildeB B) (rDiag R) P)⁻¹ *
        ((tildeB B)ᵀ * P * tildeAState A) =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : Fin 2 × Fin 2) ↦
        if c.2 = 0 then (if r.1 = c.1 then (31 / 20 : ℝ) else (-1 / 20 : ℝ)) else 0 := by
    rw [hHinv, hBtPA]; ext ⟨i, β⟩ ⟨j, α⟩; fin_cases β; fin_cases i <;> fin_cases j <;>
      fin_cases α <;> simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> norm_num
  have hAtPA : (tildeAState A)ᵀ * P * tildeAState A =
      Matrix.of fun r c : Fin 2 × Fin 2 ↦
        if r.2 = 0 ∧ c.2 = 0 then (if r.1 = c.1 then (14 : ℝ) else -2)
        else if r.2 = 1 ∧ c.2 = 1 then (if r.1 = c.1 then (1 : ℝ) else 0) else 0 := by
    ext ⟨i, α⟩ ⟨j, β⟩; fin_cases i <;> fin_cases α <;> fin_cases j <;> fin_cases β <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, tildeA_state_def, A, P] <;> norm_num
  have hdare : Matrix.riccatiStep (tildeAState A) (tildeB B)
      (completeLaplacianCost (V := Fin 2) Q) (rDiag R) P = P := by
    rw [Matrix.riccatiStep_def, Matrix.mul_assoc ((tildeAState A)ᵀ * P * tildeB B) _ _,
      hHinvBtPA, show (tildeAState A)ᵀ * P * tildeB B = ((tildeB B)ᵀ * P * tildeAState A)ᵀ from
        by simp [Matrix.transpose_mul, hPsymm.eq, Matrix.mul_assoc], hBtPA, hAtPA]
    ext ⟨i, α⟩ ⟨j, β⟩; fin_cases i <;> fin_cases α <;> fin_cases j <;> fin_cases β <;>
      simp [Matrix.mul_apply, Fintype.sum_sigma, completeLaplacianCost_apply, Q, P] <;> norm_num
  have hK : ∀ i j β α, K ⟨i, β⟩ (j, α) =
      if α = 0 then (if i = j then (-31 / 20 : ℝ) else (1 / 20 : ℝ)) else 0 := by
    intro i j β α; dsimp only [K]; fin_cases β
    rw [centralizedStateGain_def, dareFeedbackGain_def, Matrix.lqrGain_def, hHinvBtPA]
    fin_cases i <;> fin_cases j <;> fin_cases α <;> simp <;> norm_num
  have hAc_entry : ∀ i j k l α β : Fin 2, Ac (i, (k, α)) (j, (l, β)) =
      if i ≠ j ∧ k = j ∧ α = 0 ∧ β = 0 then (if l = j then (31 / 20 : ℝ) else (-1 / 20 : ℝ))
      else 0 := by
    intro i j k l α β; dsimp only [Ac]; rw [tildeA_c_apply]
    by_cases hij : i = j
    · subst hij
      rw [show tildeAState A + tildeB B * K - tildeBAgent B i * errFeedbackBlock K i -
          L i * C i = 0 from by
        dsimp only [L, C]; rw [Matrix.mul_assoc,
          neighborStateMeas_completeDigraph2_transpose_mul_self, Matrix.mul_one, sub_self]]; simp
    · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Matrix.neg_apply,
        Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases α <;> fin_cases β <;>
        first | (simp [tildeB_agent_apply, errFeedbackBlock_apply, B, hK]; done) |
        (fin_cases j <;> fin_cases k <;> fin_cases l <;>
          simp [tildeB_agent_apply, errFeedbackBlock_apply, B, hK] <;> norm_num)
  have hAc2_entry : ∀ i j k l α β : Fin 2, (Ac ^ 2) (i, (k, α)) (j, (l, β)) =
      if i = j ∧ k ≠ i ∧ α = 0 ∧ β = 0 then (if l = i then (-31 / 400 : ℝ) else (1 / 400 : ℝ))
      else 0 := by
    intro i j k l α β; rw [sq, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, hAc_entry]
    fin_cases α <;> fin_cases β <;> first | (simp; done) |
      ((fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp); all_goals norm_num)
  have hAc4 : Ac ^ 4 = (1 / 400 : ℝ) • Ac ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ext ⟨i, ⟨k, α⟩⟩ ⟨j, ⟨l, β⟩⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, hAc2_entry]
    fin_cases α <;> fin_cases β <;> first | (simp; done) |
      (fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp)
  have hnot_cons := trajs_coord_const (f := distributedStateAgentTraj A B K C L x₀ XHat₀)
    (fun i ↦ by rw [distributedStateAgentTraj_zero]; simp [x₀]) fun k i ↦ by
      rw [distributedStateAgentTraj_succ, Pi.add_apply,
        show (A *ᵥ distributedStateAgentTraj A B K C L x₀ XHat₀ k i) 1 =
            distributedStateAgentTraj A B K C L x₀ XHat₀ k i 1 from by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
        show (B i *ᵥ distributedStateControl K (distributedStateObsTraj A B K C L x₀ XHat₀ k) i)
          1 = 0 from by simp [B, Matrix.mulVec, dotProduct], add_zero]
  exact ⟨Matrix.PosSemidef.diagonal fun α ↦ by fin_cases α <;> norm_num,
    fun _ ↦ Matrix.PosDef.one, hP_pd, hdare, hAc4,
    isSchurStable_of_pow_four_eq_smul_sq (by norm_num) (by norm_num) hAc4,
    not_isSchurStable_of_col_eq_basis (0, 1) fun ⟨i, α⟩ ↦ by
      fin_cases i <;> fin_cases α <;> simp [Matrix.mul_apply, tildeA_state_def, A, B, hK],
    hnot_cons⟩

/-! ### Erratum 4b: Non-stabilizing `PosDef` error DARE solution in Theorem 1 -/

private noncomputable abbrev e4bA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun | 0 => 1 / 2 | 1 => 1
private noncomputable abbrev e4bB : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of fun | 0, _ => 1 | 1, _ => 0
private noncomputable abbrev e4bQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun | 0 => 7 / 8 | 1 => 0
private noncomputable abbrev e4bR : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (4 : ℝ) • 1
private noncomputable abbrev e4bPe :
    Matrix (ErrorEdge completeDigraph2 × Fin 2) (ErrorEdge completeDigraph2 × Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r.2 = 0 ∧ c.2 = 0 then (if r.1 = c.1 then (13 / 12 : ℝ) else 1 / 12)
    else if r.2 = 1 ∧ c.2 = 1 then (if r.1 = c.1 then (1 : ℝ) else 0) else 0

private lemma erratum4b_HinvBtPA :
    ((barB completeDigraph2 e4bB)ᵀ * e4bPe * tildeAErr completeDigraph2 e4bA =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : ErrorEdge completeDigraph2 × Fin 2) ↦
        if c.2 = 0 then (if c.1.1.1 = r.1 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) else 0) ∧
    ((Matrix.lqrControlHessian (barB completeDigraph2 e4bB) (rDiag e4bR) e4bPe)⁻¹ *
      ((barB completeDigraph2 e4bB)ᵀ * e4bPe * tildeAErr completeDigraph2 e4bA) =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : ErrorEdge completeDigraph2 × Fin 2) ↦
        if c.2 = 0 then (if c.1.1.1 = r.1 then (1 / 16 : ℝ) else (-1 / 16 : ℝ)) else 0) := by
  have hHinv : (Matrix.lqrControlHessian (barB completeDigraph2 e4bB) (rDiag e4bR) e4bPe)⁻¹ =
      Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦ if r.1 = c.1 then (3 / 16 : ℝ) else 1 / 16 := by
    rw [show Matrix.lqrControlHessian (barB completeDigraph2 e4bB) (rDiag e4bR) e4bPe =
        Matrix.of fun (r c : Σ _ : Fin 2, Fin 1) ↦ if r.1 = c.1 then (6 : ℝ) else -2 from by
      rw [Matrix.lqrControlHessian_def, show rDiag e4bR = (4 : ℝ) • 1 from r_diag_fin2_smul 4]
      ext ⟨i, α⟩ ⟨j, β⟩; fin_cases α; fin_cases β; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2,
          Fin.sum_univ_two, e4bB, e4bPe] <;> norm_num]
    exact inv_symm2x2_sigma (by norm_num) (by norm_num)
  have hBtPA : (barB completeDigraph2 e4bB)ᵀ * e4bPe * tildeAErr completeDigraph2 e4bA =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : ErrorEdge completeDigraph2 × Fin 2) ↦
        if c.2 = 0 then (if c.1.1.1 = r.1 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) else 0 := by
    ext ⟨i, β⟩ ⟨e, α⟩; fin_cases β; rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;>
      fin_cases i <;> fin_cases α <;> simp [Matrix.mul_apply, Fintype.sum_prod_type,
        sum_errorEdge_completeDigraph2, Fin.sum_univ_two, tildeA_err_def, e4bA, e4bB, e4bPe] <;>
      norm_num
  refine ⟨hBtPA, ?_⟩; rw [hHinv, hBtPA]; ext ⟨i, β⟩ ⟨e, α⟩; fin_cases β
  rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;> fin_cases i <;> fin_cases α <;>
    simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> norm_num

private lemma erratum4b_dare :
    Matrix.riccatiStep (tildeAErr completeDigraph2 e4bA) (barB completeDigraph2 e4bB)
      (tildeQErr completeDigraph2 e4bQ) (rDiag e4bR) e4bPe = e4bPe := by
  obtain ⟨hBtPA, hHinvBtPA⟩ := erratum4b_HinvBtPA
  have hPesymm : e4bPe.IsSymm := by
    ext ⟨e₁, α⟩ ⟨e₂, β⟩; rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;> rcases
      completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases α <;> fin_cases β <;>
      simp [e4bPe, eq_comm]
  have hgain_e : (tildeAErr completeDigraph2 e4bA)ᵀ * e4bPe * barB completeDigraph2 e4bB *
      ((Matrix.lqrControlHessian (barB completeDigraph2 e4bB) (rDiag e4bR) e4bPe)⁻¹ *
        ((barB completeDigraph2 e4bB)ᵀ * e4bPe * tildeAErr completeDigraph2 e4bA)) =
      Matrix.of fun r c : ErrorEdge completeDigraph2 × Fin 2 ↦
        if r.2 = 0 ∧ c.2 = 0 then (if r.1 = c.1 then (1 / 16 : ℝ) else -1 / 16) else 0 := by
    rw [show (tildeAErr completeDigraph2 e4bA)ᵀ * e4bPe * barB completeDigraph2 e4bB =
        ((barB completeDigraph2 e4bB)ᵀ * e4bPe * tildeAErr completeDigraph2 e4bA)ᵀ from by
      simp [Matrix.transpose_mul, hPesymm.eq, Matrix.mul_assoc], hHinvBtPA, hBtPA]
    ext ⟨e₁, α⟩ ⟨e₂, β⟩; rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
      rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases α <;>
      fin_cases β <;> simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two] <;> norm_num
  have hAtPA : (tildeAErr completeDigraph2 e4bA)ᵀ * e4bPe * tildeAErr completeDigraph2 e4bA =
      Matrix.of fun r c : ErrorEdge completeDigraph2 × Fin 2 ↦
        if r.2 = 0 ∧ c.2 = 0 then (if r.1 = c.1 then (13 / 48 : ℝ) else 1 / 48)
        else if r.2 = 1 ∧ c.2 = 1 then (if r.1 = c.1 then (1 : ℝ) else 0) else 0 := by
    ext ⟨e₁, α⟩ ⟨e₂, β⟩; rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;> rcases
      completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases α <;> fin_cases β <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2,
        Fin.sum_univ_two, tildeA_err_def, e4bA, e4bPe] <;> norm_num
  rw [Matrix.riccatiStep_def, Matrix.mul_assoc ((tildeAErr _ e4bA)ᵀ * e4bPe * barB _ e4bB) _ _,
    hgain_e, hAtPA]
  ext ⟨e₁, α⟩ ⟨e₂, β⟩; rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
    rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases α <;> fin_cases β <;>
    simp [tildeQ_err_def, e4bQ, e4bPe] <;> norm_num

/-- **Erratum 4b**: `Pe.PosDef` solves the error DARE and `Aec` is
Schur stable via the LMI, yet `tildeAErr + barB * Ke` fails stability and consensus. -/
theorem erratum4b_errorConsensus_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun | 0 => 1 / 2 | 1 => 1
    let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun | 0, _ => 1 | 1, _ => 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun | 0 => 7 / 8 | 1 => 0
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (4 : ℝ) • 1
    let Pe : Matrix (ErrorEdge completeDigraph2 × Fin 2)
        (ErrorEdge completeDigraph2 × Fin 2) ℝ :=
      Matrix.of fun r c ↦
        if r.2 = 0 ∧ c.2 = 0 then (if r.1 = c.1 then (13 / 12 : ℝ) else 1 / 12)
        else if r.2 = 1 ∧ c.2 = 1 then (if r.1 = c.1 then (1 : ℝ) else 0) else 0
    let Ke := centralizedErrorGain completeDigraph2 A B R Pe
    let H : Fin 2 → Matrix (ErrorEdge completeDigraph2 × Fin 2)
        (ErrorEdge completeDigraph2 × Fin 2) ℝ := fun _ ↦ 1
    let Upsilon (i : Fin 2) :=
      tildeAErr completeDigraph2 A + barB completeDigraph2 B * Ke -
        barBAgent completeDigraph2 B i * errFeedbackBlock Ke i
    let Aec := tildeAEc completeDigraph2 A B Ke H Upsilon
    let x₀ : Fin 2 → Fin 2 → ℝ := fun i α ↦ if i = 0 ∧ α = 1 then 1 else 0
    let eHat₀ : Fin 2 → ErrorEdge completeDigraph2 × Fin 2 → ℝ := 0
    Q.PosSemidef ∧ (∀ i, (R i).PosDef) ∧ Pe.PosDef ∧
      Matrix.riccatiStep (tildeAErr completeDigraph2 A) (barB completeDigraph2 B)
        (tildeQErr completeDigraph2 Q) (rDiag R) Pe = Pe ∧
      (-observerGainLMI Aec (1 / 2 : ℝ)).PosSemidef ∧ Aec.IsSchurStable ∧
      ¬ (tildeAErr completeDigraph2 A + barB completeDigraph2 B * Ke).IsSchurStable ∧
      ¬ AchievesConsensus
        (distributedErrorAgentTraj completeDigraph2 A B Ke H Upsilon x₀ eHat₀) := by
  intro A B Q R Pe Ke H Upsilon Aec x₀ eHat₀
  let e₀ : ErrorEdge completeDigraph2 := ⟨(0, 1), by decide⟩
  let e₁ : ErrorEdge completeDigraph2 := ⟨(1, 0), by decide⟩
  have he01 : e₀ ≠ e₁ := by decide
  have hHinvBtPA : (Matrix.lqrControlHessian (barB completeDigraph2 B) (rDiag R) Pe)⁻¹ *
        ((barB completeDigraph2 B)ᵀ * Pe * tildeAErr completeDigraph2 A) =
      Matrix.of fun (r : Σ _ : Fin 2, Fin 1) (c : ErrorEdge completeDigraph2 × Fin 2) ↦
        if c.2 = 0 then (if c.1.1.1 = r.1 then (1 / 16 : ℝ) else (-1 / 16 : ℝ)) else 0 :=
    erratum4b_HinvBtPA.2
  have hKe : ∀ i β e α, Ke ⟨i, β⟩ (e, α) =
      if α = 0 then (if e.1.1 = i then (-1 / 16 : ℝ) else (1 / 16 : ℝ)) else 0 := by
    intro i β e α; dsimp only [Ke]; fin_cases β
    rw [centralizedErrorGain_def, dareFeedbackGain_def, Matrix.lqrGain_def, hHinvBtPA]
    rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;> fin_cases i <;> fin_cases α <;>
      simp <;> norm_num
  have hAec_entry : ∀ i j e₁ e₂ α β, Aec (i, (e₁, α)) (j, (e₂, β)) = if i ≠ j ∧ α = 0 ∧ β = 0 then
      (if e₁ = e₂ then (1 / 16 : ℝ) else (-1 / 16 : ℝ)) else 0 := by
    intro i j e₁ e₂ α β; dsimp only [Aec]; rw [tildeA_ec_apply]
    by_cases hij : i = j
    · subst hij
      rw [show tildeAErr completeDigraph2 A + barB completeDigraph2 B * Ke -
          barBAgent completeDigraph2 B i * errFeedbackBlock Ke i - Upsilon i * H i = 0 from by
        dsimp only [Upsilon, H]; rw [Matrix.mul_one, sub_self]]; simp
    · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Matrix.neg_apply,
        Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases α <;> fin_cases β <;>
        first | (simp [barB_agent_apply, errFeedbackBlock_apply, B, hKe]; done) |
        (rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
          rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases j <;>
          simp [barB_agent_apply, errFeedbackBlock_apply, B, hKe] <;> norm_num)
  have hlmi : (-observerGainLMI Aec (1 / 2 : ℝ)).PosSemidef := by
    refine posSemidef_neg_observerGainLMI_of_sq_norm_le fun x ↦ ?_
    have hmul1 : ∀ i e, (Aec *ᵥ x) (i, (e, 1)) = 0 := fun i e ↦ by
      simp [Matrix.mulVec, dotProduct, hAec_entry]
    have hmul0 : ∀ i e, (Aec *ᵥ x) (i, (e, 0)) = (1 / 16 : ℝ) *
        (x (1 - i, (e, 0)) - x (1 - i, (if e = e₀ then e₁ else e₀, 0))) := by
      intro i e; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        sum_errorEdge_completeDigraph2, Fin.sum_univ_two, hAec_entry]
      rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;> fin_cases i <;>
        · simp [e₀, e₁, he01, he01.symm]; ring
    simp only [dotProduct, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2,
      Fin.sum_univ_two, hmul1, mul_zero, add_zero]
    rw [show (⟨(0, 1), by decide⟩ : ErrorEdge completeDigraph2) = e₀ from rfl,
      show (⟨(1, 0), by decide⟩ : ErrorEdge completeDigraph2) = e₁ from rfl,
      hmul0 0 e₀, hmul0 0 e₁, hmul0 1 e₀, hmul0 1 e₁]
    simp only [e₀, e₁, he01.symm, ↓reduceIte, Fin.isValue, Fin.reduceSub]
    nlinarith [mul_self_nonneg (x (0, (e₀, 0)) + x (0, (e₁, 0))),
      mul_self_nonneg (x (1, (e₀, 0)) + x (1, (e₁, 0))), mul_self_nonneg (x (0, (e₀, 1))),
      mul_self_nonneg (x (0, (e₁, 1))), mul_self_nonneg (x (1, (e₀, 1))),
      mul_self_nonneg (x (1, (e₁, 1)))]
  have hnot_cons := trajs_coord_const
    (f := distributedErrorAgentTraj completeDigraph2 A B Ke H Upsilon x₀ eHat₀)
    (fun i ↦ by rw [distributedErrorAgentTraj_zero]; simp [x₀]) fun k i ↦ by
      rw [distributedErrorAgentTraj_succ, Pi.add_apply,
        show (A *ᵥ distributedErrorAgentTraj completeDigraph2 A B Ke H Upsilon x₀ eHat₀ k i) 1 =
            distributedErrorAgentTraj completeDigraph2 A B Ke H Upsilon x₀ eHat₀ k i 1 from by
          simp [A, Matrix.mulVec, dotProduct],
        show (B i *ᵥ distributedErrorControl Ke (distributedErrorObsTraj completeDigraph2
          A B Ke H Upsilon x₀ eHat₀ k) i) 1 = 0 from by simp [B, Matrix.mulVec, dotProduct],
        add_zero]
  exact ⟨Matrix.PosSemidef.diagonal fun α ↦ by fin_cases α <;> norm_num,
    fun _ ↦ Matrix.PosDef.one.smul (by norm_num), posDef_blockDiag2x2 e₀ e₁ he01
      sum_errorEdge_completeDigraph2 completeDigraph2_errorEdge_cases (by norm_num) (by norm_num),
    erratum4b_dare, hlmi, isSchurStable_of_observerGainLMI (by norm_num : (1 / 2 : ℝ) < 1) hlmi,
    not_isSchurStable_of_col_eq_basis (e₀, 1) fun ⟨e, α⟩ ↦ by
      rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;> fin_cases α <;>
        simp [Matrix.mul_apply, tildeA_err_def, A, B, hKe, e₀], hnot_cons⟩

/-! ### Erratum 5 & Erratum 6: Observer LMI boundary and spectral-radius one-step norm -/

/-- **Erratum 5 (LMIs (22)–(23))**: `(-observerGainLMI 1 1).PosSemidef`
holds with `ρ = 1 > 0`, while the identity matrix `1` is not Schur stable. -/
theorem erratum5_observerGainLMI_not_schurStable :
    (-observerGainLMI (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).PosSemidef ∧
      ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable :=
  ⟨by rw [posSemidef_neg_observerGainLMI_iff, one_smul, Matrix.transpose_one, Matrix.mul_one,
        sub_self]; exact Matrix.PosSemidef.zero,
   by rw [Matrix.isSchurStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num⟩

/-- **Erratum 6 (Eq. (30))**: `Pe = I_2 ⊗ diag(1, 101)` solves the
error DARE with `Ke = 0`, `spectralRadius = 0`, yet `0 < ‖augErrorVec 1‖`. -/
theorem erratum6_oneStep_norm_gt_spectralRadius :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun | 0, 1 => 10 | _, _ => 0
    let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun | 1, _ => 1 | _, _ => 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Pe : Matrix (ErrorEdge completeDigraph2 × Fin 2)
        (ErrorEdge completeDigraph2 × Fin 2) ℝ :=
      (1 : Matrix (ErrorEdge completeDigraph2) (ErrorEdge completeDigraph2) ℝ) ⊗ₖ
        Matrix.diagonal fun | 0 => (1 : ℝ) | 1 => 101
    let Ke := centralizedErrorGain completeDigraph2 A B R Pe
    let H := neighborErrorMeas completeDigraph2
    let Upsilon : ∀ i : Fin 2, Matrix (ErrorEdge completeDigraph2 × Fin 2)
        ({ j : Fin 2 // completeDigraph2.Adj j i } × Fin 2) ℝ := fun _ ↦ 0
    let Abar := barAEc completeDigraph2 A B Ke H Upsilon
    let x₀ : Fin 2 → Fin 2 → ℝ := fun i α ↦ if i = 0 ∧ α = 1 then 1 else 0
    let eHat₀ : Fin 2 → ErrorEdge completeDigraph2 × Fin 2 → ℝ := 0
    Q.PosDef ∧ (∀ i, (R i).PosDef) ∧ Pe.PosDef ∧
      Matrix.riccatiStep (tildeAErr completeDigraph2 A) (barB completeDigraph2 B)
        (tildeQErr completeDigraph2 Q) (rDiag R) Pe = Pe ∧
      (∀ P' : Matrix (ErrorEdge completeDigraph2 × Fin 2)
          (ErrorEdge completeDigraph2 × Fin 2) ℝ, P'.PosDef →
        Matrix.riccatiStep (tildeAErr completeDigraph2 A) (barB completeDigraph2 B)
          (tildeQErr completeDigraph2 Q) (rDiag R) P' = P' → P' = Pe) ∧
      Ke = 0 ∧ Abar ^ 2 = 0 ∧ Abar.IsSchurStable ∧
      spectralRadius ℂ (Abar.map Complex.ofRealHom) = 0 ∧
      0 < ‖WithLp.toLp 2 (augErrorVec completeDigraph2 A B Ke H Upsilon x₀ eHat₀ 1)‖ ∧
      (spectralRadius ℂ (Abar.map Complex.ofRealHom)).toReal *
        ‖WithLp.toLp 2 (augErrorVec completeDigraph2 A B Ke H Upsilon x₀ eHat₀ 0)‖ = 0 := by
  intro A B Q R Pe Ke H Upsilon Abar x₀ eHat₀
  have hQ_pd : Q.PosDef := .one; have hR_pd : ∀ i, (R i).PosDef := fun _ ↦ .one
  have hPe_pd : Pe.PosDef :=
    Matrix.PosDef.one.kronecker (Matrix.PosDef.diagonal fun α ↦ by fin_cases α <;> norm_num)
  have hBtPA : (barB completeDigraph2 B)ᵀ * Pe * tildeAErr completeDigraph2 A = 0 := by
    ext ⟨i, β⟩ ⟨e, α⟩; fin_cases β; rcases completeDigraph2_errorEdge_cases e with rfl | rfl <;>
      fin_cases i <;> fin_cases α <;> simp [Matrix.mul_apply, Fintype.sum_prod_type,
        sum_errorEdge_completeDigraph2, Fin.sum_univ_two, tildeA_err_def, A, B, Pe]
  have hdare : Matrix.riccatiStep (tildeAErr completeDigraph2 A) (barB completeDigraph2 B)
      (tildeQErr completeDigraph2 Q) (rDiag R) Pe = Pe := by
    rw [Matrix.riccatiStep_def, hBtPA, Matrix.mul_zero, sub_zero]
    ext ⟨e₁, α⟩ ⟨e₂, β⟩; rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;> rcases
      completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases α <;> fin_cases β <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, sum_errorEdge_completeDigraph2,
        tildeA_err_def, tildeQ_err_def, A, Q, Pe] <;> norm_num
  have huniq : ∀ P', P'.PosDef → Matrix.riccatiStep (tildeAErr completeDigraph2 A)
      (barB completeDigraph2 B) (tildeQErr completeDigraph2 Q) (rDiag R) P' = P' → P' = Pe :=
    fun P' hP' hd' ↦ Matrix.eq_of_isStabilizingDARE (posSemidef_tildeQ_err _ hQ_pd.posSemidef)
      (posDef_R_diag hR_pd) (isStabilizingDARE_of_posDef_of_posDef_Q
        (posDef_tildeQ_err _ hQ_pd) (posDef_R_diag hR_pd) hP' hd')
      (isStabilizingDARE_of_posDef_of_posDef_Q (posDef_tildeQ_err _ hQ_pd) (posDef_R_diag hR_pd)
        hPe_pd hdare)
  have hKe : Ke = 0 := by dsimp only [Ke]; rw [centralizedErrorGain_def, dareFeedbackGain_def,
    Matrix.lqrGain_def, hBtPA, Matrix.mul_zero, neg_zero]
  have htilde_sq : (tildeAErr completeDigraph2 A) ^ 2 = 0 := by
    rw [sq]; ext ⟨e₁, α⟩ ⟨e₂, β⟩; rcases completeDigraph2_errorEdge_cases e₁ with rfl | rfl <;>
      rcases completeDigraph2_errorEdge_cases e₂ with rfl | rfl <;> fin_cases α <;>
      fin_cases β <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, tildeA_err_def, A]
  have hAbar_sq : Abar ^ 2 = 0 := by
    have hAec_sq : (tildeAEc completeDigraph2 A B Ke H Upsilon) ^ 2 = 0 := by
      have hAec : tildeAEc completeDigraph2 A B Ke H Upsilon = Matrix.of fun r c ↦
          if r.1 = c.1 then tildeAErr completeDigraph2 A r.2 c.2 else 0 := by
        ext ⟨i, r⟩ ⟨j, c⟩
        by_cases hij : i = j <;> simp [tildeA_ec_apply, Matrix.mul_apply, hKe, Upsilon, hij]
      rw [sq, hAec]; ext ⟨i, r⟩ ⟨j, c⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;> first | (simp; done) | simpa [sq, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] using congrFun (congrFun htilde_sq r) c
    rw [show Abar = Matrix.fromBlocks (tildeAErr completeDigraph2 A) 0 0
        (tildeAEc completeDigraph2 A B Ke H Upsilon) from by
      dsimp only [Abar]; rw [barA_ec_def, hKe, Matrix.mul_zero, add_zero,
        show omegaE completeDigraph2 B 0 = 0 from by
          ext r ⟨j, c⟩; simp [omega_e_apply, Matrix.mul_apply]], sq, Matrix.fromBlocks_multiply]
    ext (r | r) (c | c) <;> simp [← sq, htilde_sq, hAec_sq]
  have hrho0 : spectralRadius ℂ (Abar.map Complex.ofRealHom) = 0 := by
    have hpow := spectrum.spectralRadius_pow_le
      (𝕜 := ℂ) (Abar.map Complex.ofRealHom) 2 (by norm_num)
    rw [show (Abar.map Complex.ofRealHom) ^ 2 = 0 from by
      rw [← show (Abar ^ 2).map Complex.ofRealHom = (Abar.map Complex.ofRealHom) ^ 2 from by
        rw [sq, sq]; ext r c; simp [Matrix.mul_apply], hAbar_sq]; ext r c; simp,
      spectrum.spectralRadius_zero, le_zero_iff] at hpow
    by_contra h; exact pow_ne_zero 2 h hpow
  have hnorm_pos : 0 < ‖WithLp.toLp 2
      (augErrorVec completeDigraph2 A B Ke H Upsilon x₀ eHat₀ 1)‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hval : augErrorVec completeDigraph2 A B Ke H Upsilon x₀ eHat₀ 1
        (Sum.inl (⟨(0, 1), by decide⟩, 0)) = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h0) (Sum.inl (⟨(0, 1), by decide⟩, 0))
    rw [augErrorVec_inl, errorVector_apply, distributedErrorAgentTraj_succ,
      distributedErrorAgentTraj_zero] at hval
    simp [hKe, distributedErrorControl_def, A, x₀, eHat₀, Matrix.mulVec, dotProduct] at hval
  refine ⟨hQ_pd, hR_pd, hPe_pd, hdare, huniq, hKe, hAbar_sq,
    IsNilpotent.isSchurStable ⟨2, hAbar_sq⟩, hrho0, hnorm_pos, by rw [hrho0]; simp⟩

/-! ### Erratum 7: Print typo `sim1H3 ≠ sim1H2` and Eq. (40) indexing -/

/-- **Erratum 7a (`sim1H3 ≠ sim1H2`)**: in the Section 4 simulation parameters, `sim1H3`
(`[0, 0, I_2]`) is distinct from `sim1H2` (`[0, I_2, 0]`). -/
theorem sim1H3_ne_sim1H2 : sim1H3 ≠ sim1H2 := fun h ↦ by
  simpa using congrArg (fun M ↦ M 0 (2, 0)) h

private lemma erratum7_obs_diff (C : Fin 2 → Matrix (Fin 1) (Fin 2 × Fin 1) ℝ)
    (L : Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 1) ℝ)
    (K : Matrix (Σ _ : Fin 2, Fin 1) (Fin 2 × Fin 1) ℝ)
    (x₀ : Fin 2 → Fin 1 → ℝ) (XHat₀ : Fin 2 → Fin 2 × Fin 1 → ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    stackState (fun i ↦ A *ᵥ x₀ i + B i *ᵥ distributedStateControl K XHat₀ i) -
      (tildeAState A *ᵥ XHat₀ 0 + tildeBAgent B 0 *ᵥ distributedStateControl K XHat₀ 0 +
        (tildeBAgent B 1 * errFeedbackBlock K 1) *ᵥ XHat₀ 1 +
        L 0 *ᵥ (C 0 *ᵥ stackState x₀ - C 0 *ᵥ XHat₀ 0)) =
      (tildeAState A - L 0 * C 0) *ᵥ (stackState x₀ - XHat₀ 0) := by
  intro A B
  rw [show stackState (fun i ↦ A *ᵥ x₀ i + B i *ᵥ distributedStateControl K XHat₀ i) =
      tildeAState A *ᵥ stackState x₀ + tildeBAgent B 0 *ᵥ distributedStateControl K XHat₀ 0 +
      (tildeBAgent B 1 * errFeedbackBlock K 1) *ᵥ XHat₀ 1 from by
    ext ⟨i, α⟩; fin_cases α; fin_cases i <;> simp [distributedStateControl_def, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, tildeA_state_def, tildeB_agent_apply,
      errFeedbackBlock_apply, Matrix.mul_apply, A, B], Matrix.sub_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; abel

/-- **Erratum 7b (Eq. (40))**: replacing `\hat{X}_0(k)` by `\hat{X}_1(k)` in
`\tilde{B}_1 K_1` eliminates the nonzero `(0, 1)` off-diagonal block of `tildeAc`. -/
theorem erratum7_literal_observer_removes_offDiag
    (C : Fin 2 → Matrix (Fin 1) (Fin 2 × Fin 1) ℝ)
    (L : Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 1) ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      Matrix.of fun r c ↦ if r.1 = c.1 then 5 else -2
    let K := centralizedStateGain A B R P
    let litErr (x₀ : Fin 2 → Fin 1 → ℝ) (XHat₀ : Fin 2 → Fin 2 × Fin 1 → ℝ) :
        Fin 2 × Fin 1 → ℝ :=
      stackState (fun i ↦ A *ᵥ x₀ i + B i *ᵥ distributedStateControl K XHat₀ i) -
        (tildeAState A *ᵥ XHat₀ 0 + tildeBAgent B 0 *ᵥ distributedStateControl K XHat₀ 0 +
          (tildeBAgent B 1 * errFeedbackBlock K 1) *ᵥ XHat₀ 1 +
          L 0 *ᵥ (C 0 *ᵥ stackState x₀ - C 0 *ᵥ XHat₀ 0))
    (-(tildeBAgent B 1 * errFeedbackBlock K 1) ≠ 0 ∧
      (∀ x₀ XHat₀, litErr x₀ XHat₀ =
        (tildeAState A - L 0 * C 0) *ᵥ (stackState x₀ - XHat₀ 0)) ∧
      (let x₀ : Fin 2 → Fin 1 → ℝ := 0
       let XHat₀ : Fin 2 → Fin 2 × Fin 1 → ℝ := fun i _ ↦ if i = 1 then 1 else 0
       litErr x₀ XHat₀ (1, 0) = 0 ∧ stateObsTilde A B K C L x₀ XHat₀ 1 0 (1, 0) = -3 / 2)) := by
  intro A B R P K litErr
  have hK10 : K ⟨1, 0⟩ (0, 0) = 1 / 8 := by simpa [K, A, B, R, P] using erratum3_K_apply 1 0 0 0
  have hK11 : K ⟨1, 0⟩ (1, 0) = -13 / 8 := by simpa [K, A, B, R, P] using erratum3_K_apply 1 1 0 0
  refine ⟨fun h0 ↦ ?_, fun x₀ XHat₀ ↦ erratum7_obs_diff C L K x₀ XHat₀, ?_⟩
  · have h11 := congrFun (congrFun h0 (1, 0)) (1, 0)
    simp [Matrix.mul_apply, tildeB_agent_apply, errFeedbackBlock_apply, B, hK11] at h11
  · intro x₀ XHat₀; refine ⟨?_, ?_⟩
    · dsimp only [litErr]; rw [erratum7_obs_diff, show stackState x₀ - XHat₀ 0 = 0 from by
        ext ⟨i, α⟩; simp [x₀, XHat₀], Matrix.mulVec_zero, Pi.zero_apply]
    · rw [← stackStateObsTilde_apply, stackStateObsTilde_succ, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      have htilde : ∀ j p, stackStateObsTilde A B K C L x₀ XHat₀ 0 (j, p) =
          if j = 0 then 0 else -1 := fun j ⟨i, α⟩ ↦ by
        rw [stackStateObsTilde_apply, stateObsTilde_def]; fin_cases j <;> simp [stackState_apply,
          distributedStateAgentTraj_zero, distributedStateObsTraj_zero, x₀, XHat₀]
      simp [htilde, show ∀ p : Fin 2 × Fin 1, tildeAc A B K C L (0, (1, 0)) (1, p) =
          -(tildeBAgent B 1 * errFeedbackBlock K 1) (1, 0) p from fun p ↦ by
            rw [tildeA_c_apply]; simp, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
        tildeB_agent_apply, errFeedbackBlock_apply, B, hK10, hK11]; norm_num

end Papers.arxiv_2309_12577
