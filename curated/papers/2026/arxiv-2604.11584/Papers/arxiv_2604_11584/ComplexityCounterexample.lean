module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Meng, Andrés Gómez, Rahul Mazumder,
   "Computation of Least Trimmed Squares: A Branch-and-Bound framework with Hyperplane
   Arrangement Enhancements", arXiv:2604.11584 (v1), https://arxiv.org/abs/2604.11584. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11584.Complexity

import Mathlib.Tactic.FinCases

/-!
# Coincident-Threshold Exponential Lower-Bound Counterexample

This module formalizes an explicit $p = 1$ coincident-threshold family demonstrating that the
$\mathcal{O}(n^{p+1})$ complexity bound in Proposition 5 (`prop:complexity`) fails when affine
general position of the threshold hyperplane arrangement is omitted, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_11584.erratum4X`, `Papers.arxiv_2604_11584.erratum4y`: $p = 1$
  coincident-threshold family with pairwise distinct nonzero rows `i + 1` and `yᵢ = 1`.
* `Papers.arxiv_2604_11584.erratum4_card_thresholdArr_le`,
  `Papers.arxiv_2604_11584.erratum4_thresholdPatterns_lower`: the threshold arrangement has at
  most $2n + 1$ full-dimensional regions while admitting at least $2^n$ feasible integer threshold
  patterns `(zM, zP)`.
* `Papers.arxiv_2604_11584.erratum4_minEigWeight_eq_quarter`,
  `Papers.arxiv_2604_11584.erratum4_bnb_exponential`,
  `Papers.arxiv_2604_11584.erratum4_exists_optimalBnBTree`: for every $n \ge 1$, optimal
  variable-dichotomy branch-and-bound trees satisfying all hypotheses of Proposition 5 exist and
  every such tree explores at least $2^n$ leaves and $2^{n+1} - 1$ nodes, refuting every
  polynomial bound $C n^2$.

## Source correspondence

Read against `Sections/Mathemetical_Formulation.tex` (lines
232–260):
* `Mathemetical_Formulation.tex`, `prop:complexity` (Proposition 5, lines 232–259):
  `erratum4X`, `erratum4y`, `erratum4_card_thresholdArr_le`, `erratum4_thresholdPatterns_lower`,
  `erratum4_bnb_exponential`, `erratum4_exists_optimalBnBTree`.

## Formalization Notes

* In `Sections/Mathemetical_Formulation.tex` lines 232–245 (`prop:complexity`), Proposition 5
  claims that the branch-and-bound tree has at most $\mathcal{O}(\min\{4^n, n^{p+1}\})$ nodes
  without assuming general position on the threshold hyperplane arrangement
  $\{\langle x_i, \beta\rangle = y_i \pm \sqrt{2\mu}\}_{i=1}^n$. Without general position,
  `erratum4_bnb_exponential` exhibits for every $n \ge 1$ a $p = 1$ instance with distinct nonzero
  rows whose arrangement has at most $2n + 1$ regions yet admits $2^n$ feasible integer patterns
  and forces every optimal variable-dichotomy BnB tree satisfying the hypotheses of Proposition 5
  to have at least $2^{n+1} - 1$ nodes.
-/

public section
noncomputable section

open HyperplaneArrangement
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2604_11584

/-- Counterexample design matrix `erratum4X n` in `ℝ^{n × 1}` with distinct nonzero rows `i + 1`.
-/
def erratum4X (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ (i : ℝ) + 1

/-- Counterexample response vector `erratum4y n = (1, ..., 1)` with all threshold hyperplanes
`⟨xᵢ, β⟩ = yᵢ - √(2μ)` (for `μ = 1/2`) coinciding at `β = 0`. -/
def erratum4y (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

theorem erratum4X_rows_distinct_ne_zero (n : ℕ) :
    (∀ i : Fin n, rowVec (erratum4X n) i ≠ 0) ∧
      Function.Injective (rowVec (erratum4X n)) := by
  refine ⟨fun i h ↦ ?_, fun i j h ↦ ?_⟩
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp only [rowVec_def, erratum4X, Matrix.of_apply, PiLp.zero_apply] at h0
    linarith [Nat.cast_nonneg (α := ℝ) i.1]
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp only [rowVec_def, erratum4X, Matrix.of_apply] at h0
    exact Fin.ext (by exact_mod_cast show (i : ℝ) = (j : ℝ) by linarith)

theorem erratum4_card_thresholdArr_le (n : ℕ) :
    Fintype.card (FaceOfDim (thresholdArr (erratum4X n) (erratum4y n) (1 / 2)) 1) ≤ 2 * n + 1 := by
  have h := card_faceOfDim_thresholdArr_le (erratum4X n) (erratum4y n) (1 / 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right] at h
  omega

theorem erratum4_thresholdPatterns_lower (n : ℕ) :
    let P := {zp : (Fin n → ℝ) × (Fin n → ℝ) //
      ∃ β : EuclideanSpace ℝ (Fin 1),
        IsThresholdPatternFeasible (erratum4X n) (erratum4y n) (1 / 2) β zp.1 zp.2}
    let _ : Finite P :=
      Finite.of_injective (f := fun q : P ↦
        (fun i ↦ decide (q.1.1 i = 1), fun i ↦ decide (q.1.2 i = 1))) fun q₁ q₂ h ↦ by
        apply Subtype.ext; obtain ⟨_, h1⟩ := q₁.2; obtain ⟨_, h2⟩ := q₂.2
        ext i <;> [have h' := congrFun (congrArg Prod.fst h) i;
          have h' := congrFun (congrArg Prod.snd h) i]
        · rcases h1.1 i with hm1 | hm1 <;> rcases h2.1 i with hm2 | hm2 <;> simp_all
        · rcases h1.2.1 i with hp1 | hp1 <;> rcases h2.2.1 i with hp2 | hp2 <;> simp_all
    let _ : Fintype P := Fintype.ofFinite P
    2 ^ n ≤ Fintype.card P := by
  intro P _ _
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  let embed : (Fin n → Bool) → P := fun b ↦
    ⟨(0, fun i ↦ if b i then 1 else 0), 0, fun i ↦ Or.inl rfl,
      fun i ↦ by dsimp only; split_ifs <;> simp,
      fun i ↦ by dsimp only; split_ifs <;> norm_num,
      fun i hm ↦ by simp at hm,
      fun i _ ↦ by
        simp only [residual_def, inner_rowVec_left, erratum4y, PiLp.zero_apply, mul_zero,
          Finset.sum_const_zero, sub_zero, hsqrt]; exact le_rfl,
      fun i _ _ ↦ by
        simp only [residual_def, inner_rowVec_left, erratum4y, PiLp.zero_apply, mul_zero,
          Finset.sum_const_zero, sub_zero, hsqrt, abs_one, le_rfl]⟩
  have hinj : Function.Injective embed := fun b₁ b₂ h ↦ by
    ext i
    have hi := congrFun (congrArg Prod.snd (congrArg Subtype.val h)) i
    dsimp only [embed] at hi
    by_cases h1 : b₁ i <;> by_cases h2 : b₂ i <;> simp_all
  calc 2 ^ n = Fintype.card (Fin n → Bool) := by simp
    _ ≤ Fintype.card P := Fintype.card_le_of_injective embed hinj

theorem erratum4_minEigWeight_eq_quarter {n : ℕ} [NeZero n] :
    let S : ℝ := ∑ i : Fin n, ((i : ℝ) + 1) ^ 2
    let tildeLam : ℝ := 16 * (n : ℝ) ^ 4
    let lam : ℝ := tildeLam + S
    minEigWeight (erratum4X n) lam tildeLam = fun _ ↦ (1 / 4 : ℝ) := by
  intro S tildeLam lam
  let u : Fin n → ℝ := fun i ↦ (i : ℝ) + 1
  have hS_pos : 0 < S := by
    have hmem : (0 : Fin n) ∈ Finset.univ := Finset.mem_univ (0 : Fin n)
    have hle : (((0 : Fin n) : ℝ) + 1) ^ 2 ≤ S :=
      Finset.single_le_sum (fun (i : Fin n) _ ↦ sq_nonneg ((i : ℝ) + 1)) hmem
    linarith [show (0 : ℝ) < (((0 : Fin n) : ℝ) + 1) ^ 2 by positivity]
  have hS_eq : dotProduct u u = S := by
    simp only [dotProduct, u, sq, S]
  have hXTX : (erratum4X n)ᵀ * (erratum4X n) = Matrix.of (fun _ _ ↦ S) := by
    ext j k; fin_cases j; fin_cases k
    simp [Matrix.mul_apply, erratum4X, S, sq]
  have hA :
      (erratum4X n)ᵀ * (erratum4X n) + (lam - tildeLam) • 1 = Matrix.of (fun _ _ ↦ 2 * S) := by
    rw [hXTX]; ext j k; fin_cases j; fin_cases k
    simp [lam, two_mul]
  have hA_inv : ((erratum4X n)ᵀ * (erratum4X n) + (lam - tildeLam) • 1)⁻¹ =
      Matrix.of (fun _ _ ↦ 1 / (2 * S)) := by
    rw [hA]
    apply Matrix.inv_eq_right_inv
    ext j k; fin_cases j; fin_cases k
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    field_simp [hS_pos.ne']
  have hschur_mul : ∀ v : Fin n → ℝ,
      schurArgMatrix (erratum4X n) lam tildeLam *ᵥ v =
        v - ((dotProduct u v) / (2 * S)) • u := fun v ↦ by
    rw [schurArgMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, hA_inv]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    have h2 : ((erratum4X n * ((Matrix.of fun (_ _ : Fin 1) ↦ 1 / (2 * S)) *
        (erratum4X n)ᵀ)) *ᵥ v) i = u i * (dotProduct u v / (2 * S)) := by
      simp only [← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, erratum4X, u, div_eq_inv_mul]
    rw [h2]; ring
  have hschur_ge : (1 / 2 : ℝ) ≤ schurMinEig (erratum4X n) lam tildeLam := by
    rw [schurMinEig_def, Finset.le_inf'_iff]
    intro i _
    have hS := isHermitian_schurArgMatrix (erratum4X n) lam tildeLam
    let v : Fin n → ℝ := fun j ↦ hS.eigenvectorUnitary j i
    have hv_norm : dotProduct v v = 1 := by
      have hU := Unitary.coe_star_mul_self hS.eigenvectorUnitary
      have hii := congrFun (congrFun hU i) i
      simpa [dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose, v] using hii
    have hev : schurArgMatrix (erratum4X n) lam tildeLam *ᵥ v = hS.eigenvalues i • v := by
      have hspec :
          schurArgMatrix (erratum4X n) lam tildeLam * (hS.eigenvectorUnitary : Matrix _ _ _) =
            (hS.eigenvectorUnitary : Matrix _ _ _) * Matrix.diagonal hS.eigenvalues := by
        have hst := hS.spectral_theorem
        have hU := Unitary.coe_star_mul_self hS.eigenvectorUnitary
        calc schurArgMatrix (erratum4X n) lam tildeLam * (hS.eigenvectorUnitary : Matrix _ _ _)
            = ((hS.eigenvectorUnitary : Matrix _ _ _) * Matrix.diagonal hS.eigenvalues *
                star (hS.eigenvectorUnitary : Matrix _ _ _)) *
                  (hS.eigenvectorUnitary : Matrix _ _ _) := by
                simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using
                  congrArg (· * (hS.eigenvectorUnitary : Matrix _ _ _)) hst
          _ = (hS.eigenvectorUnitary : Matrix _ _ _) * Matrix.diagonal hS.eigenvalues *
                (star (hS.eigenvectorUnitary : Matrix _ _ _) *
                  (hS.eigenvectorUnitary : Matrix _ _ _)) := by simp [Matrix.mul_assoc]
          _ = (hS.eigenvectorUnitary : Matrix _ _ _) * Matrix.diagonal hS.eigenvalues := by
                rw [hU, Matrix.mul_one]
      ext j
      have hj := congrFun (congrFun hspec j) i
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, v, mul_comm]
        using hj
    have hdot :
        dotProduct v (schurArgMatrix (erratum4X n) lam tildeLam *ᵥ v) = hS.eigenvalues i := by
      rw [hev, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
    have hquad : dotProduct v (schurArgMatrix (erratum4X n) lam tildeLam *ᵥ v) =
        1 - (dotProduct u v) ^ 2 / (2 * S) := by
      rw [hschur_mul v, dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_norm,
        dotProduct_comm v u, sq]; ring
    have hcs : (dotProduct u v) ^ 2 ≤ S := by
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have hu2 : ∑ k : Fin n, u k ^ 2 = S := by simp [u, S]
      have hv2 : ∑ k : Fin n, v k ^ 2 = 1 := by
        simpa [dotProduct, sq] using hv_norm
      rw [hu2, hv2, mul_one] at hcs'
      simpa [dotProduct] using hcs'
    have hdiv : (dotProduct u v) ^ 2 / (2 * S) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [hdot, hquad, hdiv]
  have hschur_le : schurMinEig (erratum4X n) lam tildeLam ≤ 1 / 2 := by
    have hpsd := posSemidef_schurArgMatrix_sub_schurMinEig (erratum4X n) lam tildeLam
    have hnn := hpsd.dotProduct_mulVec_nonneg u
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hschur_mul u, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hS_eq] at hnn
    have hsimp : S - S / (2 * S) * S = (1 / 2 : ℝ) * S := by
      field_simp [hS_pos.ne']; ring
    rw [hsimp] at hnn
    have hmul : 0 ≤ (1 / 2 - schurMinEig (erratum4X n) lam tildeLam) * S := by linarith
    linarith [nonneg_of_mul_nonneg_left hmul hS_pos]
  have hschur_eq : schurMinEig (erratum4X n) lam tildeLam = 1 / 2 := le_antisymm hschur_le hschur_ge
  ext i; rw [minEigWeight_apply, hschur_eq]; norm_num

private lemma phiBar_lt_half_sq_and_mu {r μ d : ℝ} (hμ : 0 < μ) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (h1 : 2 * Real.sqrt (μ * d) < |r|) (h2 : |r| < Real.sqrt (μ / d)) :
    phiBar μ d r < (1 / 2 : ℝ) * r ^ 2 ∧ phiBar μ d r < μ := by
  have h1d : 0 < 1 - 2 * d := by linarith
  have hle : |r| ≤ Real.sqrt (μ / d) := h2.le
  have hnot : ¬ |r| ≤ 2 * Real.sqrt (μ * d) := not_le.mpr h1
  rw [phiBar_def, ite_eq_right hnot, ite_eq_left hle]
  constructor
  · rw [div_lt_iff₀ h1d]
    have hdiff : (1 / 2 : ℝ) * r ^ 2 * (1 - 2 * d) -
        (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) =
        (1 / 2 : ℝ) * (|r| - 2 * Real.sqrt (μ * d)) ^ 2 := by
      have h1' : |r| ^ 2 = r ^ 2 := sq_abs r
      have h2' : Real.sqrt (μ * d) ^ 2 = μ * d := Real.sq_sqrt (by positivity)
      calc (1 / 2 : ℝ) * r ^ 2 * (1 - 2 * d) -
            (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d)
          = (1 / 2 : ℝ) * |r| ^ 2 - 2 * Real.sqrt (μ * d) * |r| + 2 * Real.sqrt (μ * d) ^ 2 := by
            rw [h1', h2']; ring
        _ = (1 / 2 : ℝ) * (|r| - 2 * Real.sqrt (μ * d)) ^ 2 := by ring
    have hpos : 0 < (1 / 2 : ℝ) * (|r| - 2 * Real.sqrt (μ * d)) ^ 2 := by
      have hne : |r| - 2 * Real.sqrt (μ * d) ≠ 0 := by linarith
      positivity
    linarith
  · rw [div_lt_iff₀ h1d]
    have hdiff : μ * (1 - 2 * d) -
        (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d) =
        (Real.sqrt d * |r| - Real.sqrt μ) ^ 2 := by
      have h1' : |r| ^ 2 = r ^ 2 := sq_abs r
      have h2' : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
      have h3' : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
      have h4' : Real.sqrt d * Real.sqrt μ = Real.sqrt (μ * d) := by
        rw [← Real.sqrt_mul hd0.le, mul_comm]
      calc μ * (1 - 2 * d) - (-d * r ^ 2 + 2 * Real.sqrt (μ * d) * |r| - 2 * μ * d)
          = Real.sqrt d ^ 2 * |r| ^ 2 - 2 * (Real.sqrt d * Real.sqrt μ) * |r| +
              Real.sqrt μ ^ 2 := by
            rw [h1', h2', h3', h4']; ring
        _ = (Real.sqrt d * |r| - Real.sqrt μ) ^ 2 := by ring
    have hne : Real.sqrt d * |r| - Real.sqrt μ ≠ 0 := by
      intro heq
      have hsq : Real.sqrt d * |r| = Real.sqrt μ := sub_eq_zero.mp heq
      have hmul := congrArg (· / Real.sqrt d) hsq
      have hrt : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
      have heq_r : |r| = Real.sqrt (μ / d) := by
        rw [mul_div_cancel_left₀ _ hrt, ← Real.sqrt_div hμ.le] at hmul; exact hmul
      linarith
    have hpos : 0 < (Real.sqrt d * |r| - Real.sqrt μ) ^ 2 := sq_pos_of_ne_zero hne
    linarith

private lemma erratum4_opt_frac {r : ℝ} (hr0 : 3 / 4 < r) (hr1 : r < 5 / 4)
    {wM wP zM zP : ℝ}
    (hfeas : IsPhi1DFeasible r (1 / 2) 0 0 1 1 wM wP zM zP)
    (hopt : ∀ wM' wP' zM' zP', IsPhi1DFeasible r (1 / 2) 0 0 1 1 wM' wP' zM' zP' →
      phi1DObj r (1 / 2) (1 / 4) wM wP zM zP ≤ phi1DObj r (1 / 2) (1 / 4) wM' wP' zM' zP') :
    zM = 0 ∧ 0 < zP ∧ zP < 1 := by
  have hμ : (0 : ℝ) < 1 / 2 := by norm_num
  have hd0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hd1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have ha_lt : 2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4)) < |r| := by
    rw [abs_of_pos (by linarith)]
    have hsq : (2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4))) ^ 2 < r ^ 2 := by
      have h1 : (2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4))) ^ 2 = 1 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2 * (1 / 4))]
      rw [h1]; nlinarith
    nlinarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * (1 / 4))]
  have hb_gt : |r| < Real.sqrt ((1 / 2 : ℝ) / (1 / 4)) := by
    rw [abs_of_pos (by linarith)]
    rw [show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num]
    rw [← Real.sqrt_sq (by linarith : 0 ≤ r)]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith)
  have hpl := prop_perspectiveLoss (r := r) hμ hd0 hd1
  have hlt_half := (phiBar_lt_half_sq_and_mu hμ hd0 hd1 ha_lt hb_gt).1
  have hlt_mu := (phiBar_lt_half_sq_and_mu hμ hd0 hd1 ha_lt hb_gt).2
  have hval_eq : phi1DObj r (1 / 2) (1 / 4) wM wP zM zP = phi1D r (1 / 2) 0 0 1 1 (1 / 4) := by
    rw [phi1D_def]
    apply le_antisymm
    · exact le_sInf fun v ⟨wM', wP', zM', zP', hf', hv'⟩ ↦ hv' ▸ hopt wM' wP' zM' zP' hf'
    · exact sInf_le ⟨wM, wP, zM, zP, hfeas, rfl⟩
  rw [hpl] at hval_eq
  have hfin : phi1DObj r (1 / 2) (1 / 4) wM wP zM zP ≠ ⊤ := by
    rw [hval_eq]; exact EReal.coe_ne_top _
  have hcomp := lem_complementarity hμ hd0 (Or.inl rfl) (Or.inl rfl) hfeas hfin hopt
  have hM0 : zM = 0 := by
    by_contra hne
    have hzM_pos : 0 < zM := lt_of_le_of_ne hfeas.2.2.2.2.2.2.2.2.2.1 (Ne.symm hne)
    have hzP0 : zP = 0 := by
      rcases mul_eq_zero.mp hcomp.2 with h | h
      · exact absurd h hzM_pos.ne'
      · exact h
    have hwP0 : wP = 0 := by
      by_contra hwne
      have htop : phi1DObj r (1 / 2) (1 / 4) wM wP zM zP = ⊤ := by
        have hnb : ((1 / 4 : ℝ) : EReal) * perspSq wM zM ≠ ⊥ := by
          have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0.le) (perspSq_nonneg wM zM)
          intro hb; rw [hb] at h0; exact absurd h0 (by decide)
        rw [phi1DObj_def, hzP0, perspSq_zero_right_of_ne hwne, EReal.coe_mul_top_of_pos hd0,
          EReal.coe_add_top, EReal.top_add_of_ne_bot hnb]
      exact hfin htop
    have hwM_pos : 0 < wM := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (by positivity)) hzM_pos)
      hfeas.2.2.1
    have hfeas' : IsPhi1DFeasible r (1 / 2) 0 0 1 1 0 wM 0 zM := by
      refine ⟨le_rfl, hwM_pos.le, by simp, hfeas.2.2.1, ?_, le_rfl, zero_le_one,
        hfeas.2.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.1, le_rfl, hfeas.2.2.2.2.2.2.2.2.2.1,
        by linarith [hfeas.2.2.2.2.2.2.2.2.2.2.2]⟩
      have habs := hfeas.2.2.2.2.1
      rw [hwP0, hzP0, sub_zero, sub_zero] at habs
      have h1 : |r - wM + 0| ≤ |r + wM| := by
        rw [add_zero, abs_of_pos (by linarith [hr0, hwM_pos] : 0 < r + wM), abs_le]
        constructor <;> linarith [hr0, hwM_pos]
      have habs' : |r + wM| ≤ Real.sqrt (2 * (1 / 2)) * (1 - 0 - zM) := by simpa using habs
      exact h1.trans habs'
    have hcmp := hopt 0 wM 0 zM hfeas'
    rw [phi1DObj_def, phi1DObj_def, hwP0, hzP0, perspSq_zero_zero, perspSq_of_pos hzM_pos] at hcmp
    norm_cast at hcmp
    nlinarith [mul_pos (by linarith : 0 < r) hwM_pos]
  have hwM0 : wM = 0 := by
    by_contra hwne
    have hnb : ((1 / 4 : ℝ) : EReal) * perspSq wP zP ≠ ⊥ := by
      have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0.le) (perspSq_nonneg wP zP)
      intro hb; rw [hb] at h0; exact absurd h0 (by decide)
    have htop : phi1DObj r (1 / 2) (1 / 4) wM wP zM zP = ⊤ := by
      rw [phi1DObj_def, hM0, perspSq_zero_right_of_ne hwne, EReal.coe_mul_top_of_pos hd0]
      exact EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hnb⟩)
    exact hfin htop
  refine ⟨hM0, ?_, ?_⟩
  · by_contra hzP0
    have hzP_eq : zP = 0 := le_antisymm (not_lt.mp hzP0) hfeas.2.2.2.2.2.2.2.2.2.2.1
    have hwP0 : wP = 0 := by
      by_contra hwne
      have hnb : ((1 / 4 : ℝ) : EReal) * perspSq wM zM ≠ ⊥ := by
        have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr hd0.le) (perspSq_nonneg wM zM)
        intro hb; rw [hb] at h0; exact absurd h0 (by decide)
      have htop : phi1DObj r (1 / 2) (1 / 4) wM wP zM zP = ⊤ := by
        rw [phi1DObj_def, hzP_eq, perspSq_zero_right_of_ne hwne, EReal.coe_mul_top_of_pos hd0,
          EReal.coe_add_top, EReal.top_add_of_ne_bot hnb]
      exact hfin htop
    rw [phi1DObj_def, hM0, hwM0, hzP_eq, hwP0, perspSq_zero_zero] at hval_eq
    simp only [sub_zero, add_zero, mul_zero] at hval_eq
    norm_cast at hval_eq
    linarith
  · by_contra hzP1
    have hzP_eq : zP = 1 := le_antisymm hfeas.2.2.2.2.2.2.2.2.1 (not_lt.mp hzP1)
    have hr_wP : wP = r := by
      have habs := hfeas.2.2.2.2.1
      rw [hM0, hwM0, hzP_eq] at habs
      have h0 : |r - wP| ≤ 0 := by simpa using habs
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp h0)).symm
    rw [phi1DObj_def, hM0, hwM0, hzP_eq, hr_wP, perspSq_zero_zero, perspSq_of_pos zero_lt_one]
      at hval_eq
    norm_cast at hval_eq
    linarith

private lemma opt_box_implies_1d_opt {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (b : NodeBox n)
    {β : EuclideanSpace ℝ (Fin p)} {w z wM wP zM zP : Fin n → ℝ}
    (hfeas : IsPerspHARelaxFeasible X y μ β w z wM wP zM zP) (hbox : InBox b zM zP)
    (hM0 : ∀ i, zM i = 0 → wM i = 0) (hP0 : ∀ i, zP i = 0 → wP i = 0)
    (hopt : ∀ β' w' z' wM' wP' zM' zP',
      IsPerspHARelaxFeasible X y μ β' w' z' wM' wP' zM' zP' → InBox b zM' zP' →
        perspHAObj X y lam μ d β w z wM wP zM zP ≤
          perspHAObj X y lam μ d β' w' z' wM' wP' zM' zP') (i : Fin n) :
    ∀ wM' wP' zM' zP',
      IsPhi1DFeasible (residual X y β i) μ (b.lM i) (b.lP i) (b.uM i) (b.uP i) wM' wP' zM' zP' →
        phi1DObj (residual X y β i) μ (d i) (wM i) (wP i) (zM i) (zP i) ≤
          phi1DObj (residual X y β i) μ (d i) wM' wP' zM' zP' := by
  classical
  intro wM' wP' zM' zP' hf'
  by_cases hfin' : (zM' = 0 → wM' = 0) ∧ (zP' = 0 → wP' = 0)
  · let wM'' := Function.update wM i wM'
    let wP'' := Function.update wP i wP'
    let zM'' := Function.update zM i zM'
    let zP'' := Function.update zP i zP'
    let w'' : Fin n → ℝ := fun j ↦ wP'' j - wM'' j
    let z'' : Fin n → ℝ := fun j ↦ zP'' j + zM'' j
    have hfeas'' : IsPerspHARelaxFeasible X y μ β w'' z'' wM'' wP'' zM'' zP'' := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ⟨rfl, rfl⟩⟩
      all_goals by_cases hj : j = i
      · subst hj
        simp only [z'', zP'', zM'', Function.update_self]
        exact ⟨⟨by linarith [hf'.2.2.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.2.2.1],
          by linarith [hf'.2.2.2.2.2.2.2.2.2.2.2]⟩,
          ⟨hf'.2.2.2.2.2.2.2.2.2.1,
            by linarith [hf'.2.2.2.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.2.2.2]⟩,
          ⟨hf'.2.2.2.2.2.2.2.2.2.2.1,
            by linarith [hf'.2.2.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.2.2.2]⟩⟩
      · simp only [z'', zP'', zM'', Function.update_of_ne hj, ← (hfeas.2.2.2.2 j).1]
        exact hfeas.1 j
      · subst hj; simp [wM'', wP'', hf'.1, hf'.2.1]
      · simp only [wM'', wP'', Function.update_of_ne hj]; exact hfeas.2.1 j
      · subst hj; simp only [wM'', wP'', zM'', zP'', Function.update_self]
        exact ⟨hf'.2.2.1, hf'.2.2.2.1⟩
      · simp only [wM'', wP'', zM'', zP'', Function.update_of_ne hj]; exact hfeas.2.2.1 j
      · subst hj; simp only [w'', wP'', wM'', zM'', zP'', Function.update_self]
        simpa [sub_eq_add_neg, add_comm (-wP'), add_assoc] using hf'.2.2.2.2.1
      · simp only [w'', wP'', wM'', zM'', zP'', Function.update_of_ne hj, ← (hfeas.2.2.2.2 j).2]
        exact hfeas.2.2.2.1 j
    have hbox'' : InBox b zM'' zP'' := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [zM'', zP'', hf'.2.2.2.2.2.1, hf'.2.2.2.2.2.2.1,
          hf'.2.2.2.2.2.2.2.1, hf'.2.2.2.2.2.2.2.2.1]
      · simp only [zM'', zP'', Function.update_of_ne hj]; exact hbox j
    have hM0'' : ∀ j, zM'' j = 0 → wM'' j = 0 := fun j hj0 ↦ by
      by_cases hj : j = i
      · subst hj; simpa [zM'', wM''] using hfin'.1 (by simpa [zM''] using hj0)
      · simpa [zM'', wM'', Function.update_of_ne hj] using
          hM0 j (by simpa [zM'', Function.update_of_ne hj] using hj0)
    have hP0'' : ∀ j, zP'' j = 0 → wP'' j = 0 := fun j hj0 ↦ by
      by_cases hj : j = i
      · subst hj; simpa [zP'', wP''] using hfin'.2 (by simpa [zP''] using hj0)
      · simpa [zP'', wP'', Function.update_of_ne hj] using
          hP0 j (by simpa [zP'', Function.update_of_ne hj] using hj0)
    have hcmp := hopt β w'' z'' wM'' wP'' zM'' zP'' hfeas'' hbox''
    rw [perspHAObj_eq_coe_real X y lam μ d β w z wM wP zM zP
        (fun j ↦ (hfeas.1 j).2.2.1) (fun j ↦ (hfeas.1 j).2.1.1) hP0 hM0,
      perspHAObj_eq_coe_real X y lam μ d β w'' z'' wM'' wP'' zM'' zP''
        (fun j ↦ (hfeas''.1 j).2.2.1) (fun j ↦ (hfeas''.1 j).2.1.1) hP0'' hM0'',
      EReal.coe_le_coe_iff] at hcmp
    have hterm_eq : ∀ (w' z' wM0 wP0 zM0 zP0 : Fin n → ℝ),
        (∀ j, z' j = zP0 j + zM0 j) → (∀ j, w' j = wP0 j - wM0 j) →
        perspHAObjReal X y lam μ d β w' z' wM0 wP0 zM0 zP0 =
          (lam / 2) * ‖β‖ ^ 2 +
            ∑ j, ((1 / 2 : ℝ) * (residual X y β j - wP0 j + wM0 j) ^ 2 +
              μ * (zM0 j + zP0 j) - d j * (wP0 j - wM0 j) ^ 2 +
              d j * (if zP0 j = 0 then 0 else (wP0 j) ^ 2 / zP0 j) +
              d j * (if zM0 j = 0 then 0 else (wM0 j) ^ 2 / zM0 j)) := by
      intro w' z' wM0 wP0 zM0 zP0 hz' hw'
      have htq : tildeQuadPart X y lam d β w' =
          (lam / 2) * ‖β‖ ^ 2 + (1 / 2 : ℝ) * ∑ j, (residual X y β j - w' j) ^ 2 -
            ∑ j, d j * (w' j) ^ 2 := by
        linarith [tildeQuadPart_add_sum_sq X y lam d β w']
      rw [perspHAObjReal_def, htq]
      have hw_sq : ∀ j, (residual X y β j - w' j) ^ 2 =
          (residual X y β j - wP0 j + wM0 j) ^ 2 := fun j ↦ by rw [hw' j]; ring
      have hzw : ∀ j, μ * z' j = μ * (zM0 j + zP0 j) := fun j ↦ by rw [hz' j, add_comm]
      have hdw : ∀ j, d j * (w' j) ^ 2 = d j * (wP0 j - wM0 j) ^ 2 := fun j ↦ by rw [hw' j]
      calc (lam / 2) * ‖β‖ ^ 2 +
            (1 / 2 : ℝ) * ∑ j, (residual X y β j - w' j) ^ 2 - ∑ j, d j * (w' j) ^ 2 +
            ∑ j, (μ * z' j + d j * (if zP0 j = 0 then 0 else (wP0 j) ^ 2 / zP0 j) +
              d j * (if zM0 j = 0 then 0 else (wM0 j) ^ 2 / zM0 j))
          = (lam / 2) * ‖β‖ ^ 2 +
              ∑ j, ((1 / 2 : ℝ) * (residual X y β j - wP0 j + wM0 j) ^ 2 -
                d j * (wP0 j - wM0 j) ^ 2 +
                (μ * (zM0 j + zP0 j) + d j * (if zP0 j = 0 then 0 else (wP0 j) ^ 2 / zP0 j) +
                  d j * (if zM0 j = 0 then 0 else (wM0 j) ^ 2 / zM0 j))) := by
            rw [Finset.mul_sum]
            simp_rw [hw_sq, hzw, hdw, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            ring
        _ = (lam / 2) * ‖β‖ ^ 2 +
              ∑ j, ((1 / 2 : ℝ) * (residual X y β j - wP0 j + wM0 j) ^ 2 +
                μ * (zM0 j + zP0 j) - d j * (wP0 j - wM0 j) ^ 2 +
                d j * (if zP0 j = 0 then 0 else (wP0 j) ^ 2 / zP0 j) +
                d j * (if zM0 j = 0 then 0 else (wM0 j) ^ 2 / zM0 j)) := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hterm_eq w z wM wP zM zP (fun j ↦ (hfeas.2.2.2.2 j).1) (fun j ↦ (hfeas.2.2.2.2 j).2),
      hterm_eq w'' z'' wM'' wP'' zM'' zP'' (fun _ ↦ rfl) (fun _ ↦ rfl)] at hcmp
    have hsub_eq : ∀ j ∈ Finset.univ.erase i,
        ((1 / 2 : ℝ) * (residual X y β j - wP j + wM j) ^ 2 +
          μ * (zM j + zP j) - d j * (wP j - wM j) ^ 2 +
          d j * (if zP j = 0 then 0 else (wP j) ^ 2 / zP j) +
          d j * (if zM j = 0 then 0 else (wM j) ^ 2 / zM j)) =
        ((1 / 2 : ℝ) * (residual X y β j - wP'' j + wM'' j) ^ 2 +
          μ * (zM'' j + zP'' j) - d j * (wP'' j - wM'' j) ^ 2 +
          d j * (if zP'' j = 0 then 0 else (wP'' j) ^ 2 / zP'' j) +
          d j * (if zM'' j = 0 then 0 else (wM'' j) ^ 2 / zM'' j)) := fun j hj ↦ by
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [wP'', wM'', zP'', zM'', Function.update_of_ne hne]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hcmp
    have hsum_er := Finset.sum_congr rfl hsub_eq
    rw [hsum_er] at hcmp
    have h1d : (1 / 2 : ℝ) * (residual X y β i - wP i + wM i) ^ 2 + μ * (zM i + zP i) -
        d i * (wP i - wM i) ^ 2 + d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
        d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i) ≤
        (1 / 2 : ℝ) * (residual X y β i - wP' + wM') ^ 2 + μ * (zM' + zP') -
        d i * (wP' - wM') ^ 2 + d i * (if zP' = 0 then 0 else wP' ^ 2 / zP') +
        d i * (if zM' = 0 then 0 else wM' ^ 2 / zM') := by
      have hi_eq : wM'' i = wM' ∧ wP'' i = wP' ∧ zM'' i = zM' ∧ zP'' i = zP' := by
        simp [wM'', wP'', zM'', zP'']
      rw [hi_eq.1, hi_eq.2.1, hi_eq.2.2.1, hi_eq.2.2.2] at hcmp
      linarith
    have hp1 : perspSq (wP i) (zP i) =
        ((if zP i = 0 then 0 else (wP i) ^ 2 / zP i : ℝ) : EReal) := by
      rcases eq_or_lt_of_le (hfeas.1 i).2.2.1 with h0 | hp
      · simp [← h0, hP0 i h0.symm]
      · simp [hp.ne', perspSq_of_pos hp]
    have hm1 : perspSq (wM i) (zM i) =
        ((if zM i = 0 then 0 else (wM i) ^ 2 / zM i : ℝ) : EReal) := by
      rcases eq_or_lt_of_le (hfeas.1 i).2.1.1 with h0 | hp
      · simp [← h0, hM0 i h0.symm]
      · simp [hp.ne', perspSq_of_pos hp]
    have hp2 : perspSq wP' zP' = ((if zP' = 0 then 0 else wP' ^ 2 / zP' : ℝ) : EReal) := by
      rcases eq_or_lt_of_le hf'.2.2.2.2.2.2.2.2.2.2.1 with h0 | hp
      · simp [← h0, hfin'.2 h0.symm]
      · simp [hp.ne', perspSq_of_pos hp]
    have hm2 : perspSq wM' zM' = ((if zM' = 0 then 0 else wM' ^ 2 / zM' : ℝ) : EReal) := by
      rcases eq_or_lt_of_le hf'.2.2.2.2.2.2.2.2.2.1 with h0 | hp
      · simp [← h0, hfin'.1 h0.symm]
      · simp [hp.ne', perspSq_of_pos hp]
    rw [phi1DObj_def, phi1DObj_def, hp1, hm1, hp2, hm2]
    norm_cast
  · have htop : phi1DObj (residual X y β i) μ (d i) wM' wP' zM' zP' = ⊤ := by
      by_cases h1 : zP' = 0 → wP' = 0
      · have h2 : ¬ (zM' = 0 → wM' = 0) := fun h2 ↦ hfin' ⟨h2, h1⟩
        push Not at h2
        have hnb : (d i : EReal) * perspSq wP' zP' ≠ ⊥ := by
          have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg wP' zP')
          intro hb; rw [hb] at h0; exact absurd h0 (by decide)
        rw [phi1DObj_def, h2.1, perspSq_zero_right_of_ne h2.2, EReal.coe_mul_top_of_pos (hd i)]
        exact EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hnb⟩)
      · push Not at h1
        have hnb : (d i : EReal) * perspSq wM' zM' ≠ ⊥ := by
          have h0 := EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg wM' zM')
          intro hb; rw [hb] at h0; exact absurd h0 (by decide)
        rw [phi1DObj_def, h1.1, perspSq_zero_right_of_ne h1.2, EReal.coe_mul_top_of_pos (hd i),
          EReal.coe_add_top, EReal.top_add_of_ne_bot hnb]
    rw [htop]; exact le_top

private lemma erratum4_node_props {n : ℕ} [NeZero n] {b : NodeBox n} (hb : IsBinaryBox b)
    (hlM_zero : ∀ i, b.lM i = 0 ∧ b.uM i = 1) :
    let S : ℝ := ∑ i : Fin n, ((i : ℝ) + 1) ^ 2
    let tildeLam : ℝ := 16 * (n : ℝ) ^ 4
    let lam : ℝ := tildeLam + S
    let d : Fin n → ℝ := minEigWeight (erratum4X n) lam tildeLam
    IsNodeRelaxFeasible (erratum4X n) (erratum4y n) (1 / 2) b ∧
      ∀ {β w z wM wP zM zP},
        IsPerspHARelaxFeasible (erratum4X n) (erratum4y n) (1 / 2) β w z wM wP zM zP →
        InBox b zM zP →
        (∀ i, zM i = 0 → wM i = 0) → (∀ i, zP i = 0 → wP i = 0) →
        (∀ β' w' z' wM' wP' zM' zP',
          IsPerspHARelaxFeasible (erratum4X n) (erratum4y n) (1 / 2) β' w' z' wM' wP' zM' zP' →
          InBox b zM' zP' →
            perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d β w z wM wP zM zP ≤
              perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d β' w' z' wM' wP' zM' zP') →
        ∀ i, zM i = 0 ∧ (b.lP i = 0 ∧ b.uP i = 1 → 0 < zP i ∧ zP i < 1) := by
  intro S tildeLam lam d
  have hn_pos : 1 ≤ n := NeZero.one_le
  have hS_pos : 0 < S := by
    have hle : (((0 : Fin n) : ℝ) + 1) ^ 2 ≤ S :=
      Finset.single_le_sum (fun (i : Fin n) _ ↦ sq_nonneg ((i : ℝ) + 1))
        (Finset.mem_univ (0 : Fin n))
    linarith [show (0 : ℝ) < (((0 : Fin n) : ℝ) + 1) ^ 2 by positivity]
  have hd_eq : d = fun _ ↦ (1 / 4 : ℝ) := erratum4_minEigWeight_eq_quarter
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by rw [hd_eq]; norm_num
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  let zP0 : Fin n → ℝ := fun i ↦ if b.lP i = 1 then 1 else 0
  let zM0 : Fin n → ℝ := 0
  let wP0 : Fin n → ℝ := zP0
  let wM0 : Fin n → ℝ := 0
  let w0 : Fin n → ℝ := zP0
  let z0 : Fin n → ℝ := zP0
  have hfeas0 : IsPerspHARelaxFeasible (erratum4X n) (erratum4y n) (1 / 2)
      0 w0 z0 wM0 wP0 zM0 zP0 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp [z0, zP0, zM0]; split_ifs <;> norm_num
    · dsimp [wM0, wP0, zP0]; split_ifs <;> norm_num
    · rw [hsqrt]; dsimp [wM0, wP0, zM0, zP0]; split_ifs <;> norm_num
    · rw [hsqrt]; simp only [residual_def, inner_rowVec_left, erratum4y, PiLp.zero_apply,
        mul_zero, Finset.sum_const_zero, sub_zero]
      dsimp [w0, zM0, zP0]; split_ifs <;> norm_num
    · dsimp [z0, w0, zP0, zM0, wP0, wM0]; exact ⟨by ring, by ring⟩
  have hbox0 : InBox b zM0 zP0 := fun i ↦ by
    refine ⟨by simp [zM0, (hlM_zero i).1], by simp [zM0, (hlM_zero i).2], ?_⟩
    rcases (hb i).2.2.2.1 with hl0 | hl1 <;> rcases (hb i).2.2.2.2.1 with hu0 | hu1
    · simp [zP0, hl0, hu0]
    · simp [zP0, hl0, hu1]
    · exfalso; linarith [(hb i).2.2.2.2.2]
    · simp [zP0, hl1, hu1]
  have hzero_val : perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d 0 w0 z0 wM0 wP0 zM0 zP0 =
      (((n : ℝ) / 2 : ℝ) : EReal) := by
    rw [perspHAObj_eq_coe_real (erratum4X n) (erratum4y n) lam (1 / 2) d 0 w0 z0 wM0 wP0 zM0 zP0
      (fun i ↦ by dsimp [zP0]; split_ifs <;> norm_num) (fun _ ↦ le_rfl)
      (fun i hi ↦ by simp [wP0, hi]) (fun _ _ ↦ rfl)]
    congr 1
    have htq0 : tildeQuadPart (erratum4X n) (erratum4y n) lam d 0 w0 =
        (lam / 2) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i, (residual (erratum4X n) (erratum4y n) 0 i - w0 i) ^ 2 -
          ∑ i, d i * (w0 i) ^ 2 := by
      linarith [tildeQuadPart_add_sum_sq (erratum4X n) (erratum4y n) lam d 0 w0]
    rw [perspHAObjReal_def, htq0, hd_eq]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, residual_def, inner_rowVec_left, erratum4y, PiLp.zero_apply, Finset.sum_const_zero,
      sub_zero]
    have hsum_eq : (1 / 2 : ℝ) * ∑ i : Fin n, (1 - w0 i) ^ 2 - ∑ i : Fin n, (1 / 4 : ℝ) * w0 i ^ 2 +
        ∑ i : Fin n, ((1 / 2 : ℝ) * z0 i +
          (1 / 4 : ℝ) * (if zP0 i = 0 then 0 else wP0 i ^ 2 / zP0 i) +
          (1 / 4 : ℝ) * (if zM0 i = 0 then 0 else wM0 i ^ 2 / zM0 i)) =
        ∑ i : Fin n, (1 / 2 : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w0, z0, wP0, zP0, wM0, zM0]
      by_cases hb' : b.lP i = 1 <;> simp [hb']
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨⟨0, w0, z0, wM0, wP0, zM0, zP0, hfeas0, hbox0, fun _ _ ↦ rfl,
      fun i hi ↦ by simp [wP0, hi]⟩, ?_⟩
  intro β w z wM wP zM zP hfeas hbox hM0 hP0 hopt
  have hopt_le := hopt 0 w0 z0 wM0 wP0 zM0 zP0 hfeas0 hbox0
  rw [perspHAObj_eq_coe_real (erratum4X n) (erratum4y n) lam (1 / 2) d β w z wM wP zM zP
      (fun i ↦ (hfeas.1 i).2.2.1) (fun i ↦ (hfeas.1 i).2.1.1) hP0 hM0,
    hzero_val, EReal.coe_le_coe_iff] at hopt_le
  have hlb : (lam / 2) * ‖β‖ ^ 2 ≤
      perspHAObjReal (erratum4X n) (erratum4y n) lam (1 / 2) d β w z wM wP zM zP := by
    have htq : tildeQuadPart (erratum4X n) (erratum4y n) lam d β w =
        (lam / 2) * ‖β‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i, (residual (erratum4X n) (erratum4y n) β i - w i) ^ 2 -
          ∑ i, d i * (w i) ^ 2 := by
      linarith [tildeQuadPart_add_sum_sq (erratum4X n) (erratum4y n) lam d β w]
    rw [perspHAObjReal_def, htq]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i, (residual (erratum4X n) (erratum4y n) β i - w i) ^ 2 -
        ∑ i, d i * (w i) ^ 2 +
        ∑ i, ((1 / 2 : ℝ) * z i + d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
          d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)) := by
      have hterm : (1 / 2 : ℝ) * ∑ i, (residual (erratum4X n) (erratum4y n) β i - w i) ^ 2 -
          ∑ i, d i * (w i) ^ 2 +
          ∑ i, ((1 / 2 : ℝ) * z i + d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
            d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)) =
          ∑ i, ((1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β i - wP i + wM i) ^ 2 +
            (1 / 2 : ℝ) * (zM i + zP i) - d i * (wP i - wM i) ^ 2 +
            d i * (if zP i = 0 then 0 else (wP i) ^ 2 / zP i) +
            d i * (if zM i = 0 then 0 else (wM i) ^ 2 / zM i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hfeas.2.2.2.2 i).1, (hfeas.2.2.2.2 i).2]; ring
      rw [hterm]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hzsum : zM i + zP i ≤ 1 := by linarith [(hfeas.1 i).1.2, (hfeas.2.2.2.2 i).1]
      have hsub := (real_persp_quad_sub_nonneg_shared (hd_pos i).le (hfeas.1 i).2.1.1
        (hfeas.1 i).2.2.1 hzsum (hM0 i) (hP0 i)).1
      nlinarith [sq_nonneg (residual (erratum4X n) (erratum4y n) β i - wP i + wM i),
        (hfeas.1 i).2.1.1, (hfeas.1 i).2.2.1, hsub]
    linarith
  have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hbeta_sq : ‖β‖ ^ 2 < 1 / (16 * (n : ℝ) ^ 2) := by
    have h1 : lam * ‖β‖ ^ 2 ≤ n := by linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    have hn34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    have hlam_gt : 16 * (n : ℝ) ^ 3 < lam := by dsimp [lam, tildeLam]; linarith
    have hlam_pos : 0 < lam := by positivity
    calc ‖β‖ ^ 2 ≤ (n : ℝ) / lam := (le_div_iff₀ hlam_pos).mpr (by linarith)
      _ < (n : ℝ) / (16 * (n : ℝ) ^ 3) :=
          div_lt_div_of_pos_left hn_pos' (by positivity) hlam_gt
      _ = 1 / (16 * (n : ℝ) ^ 2) := by field_simp
  have hbeta_abs : |β 0| < 1 / (4 * (n : ℝ)) := by
    have hnorm0 : (β 0) ^ 2 ≤ ‖β‖ ^ 2 := by
      have hid := EuclideanSpace.norm_sq_eq β
      rw [hid, Fin.sum_univ_one]
      simp [sq]
    have hsq : (β 0) ^ 2 < (1 / (4 * (n : ℝ))) ^ 2 := by
      calc (β 0) ^ 2 ≤ ‖β‖ ^ 2 := hnorm0
        _ < 1 / (16 * (n : ℝ) ^ 2) := hbeta_sq
        _ = (1 / (4 * (n : ℝ))) ^ 2 := by ring
    have hc_pos : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  intro i
  have hri_eq : residual (erratum4X n) (erratum4y n) β i = 1 - ((i : ℝ) + 1) * β 0 := by
    simp [residual_def, inner_rowVec_left, erratum4X, erratum4y]
  have hi_bd : 1 ≤ ((i : ℝ) + 1) ∧ ((i : ℝ) + 1) ≤ (n : ℝ) := by
    constructor
    · linarith [Nat.cast_nonneg (α := ℝ) i.1]
    · have : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
      exact this
  have hprod_lt : |((i : ℝ) + 1) * β 0| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc ((i : ℝ) + 1) * |β 0|
        ≤ (n : ℝ) * |β 0| := mul_le_mul_of_nonneg_right hi_bd.2 (abs_nonneg _)
      _ < (n : ℝ) * (1 / (4 * (n : ℝ))) := mul_lt_mul_of_pos_left hbeta_abs (by positivity)
      _ = 1 / 4 := by field_simp
  have hri_lo : 3 / 4 < residual (erratum4X n) (erratum4y n) β i := by
    rw [hri_eq]; linarith [(abs_lt.mp hprod_lt).2]
  have hri_hi : residual (erratum4X n) (erratum4y n) β i < 5 / 4 := by
    rw [hri_eq]; linarith [(abs_lt.mp hprod_lt).1]
  have h1d_i := opt_box_implies_1d_opt (erratum4X n) (erratum4y n) lam (1 / 2)
    d hd_pos b hfeas hbox hM0 hP0 hopt i
  have hfeas1d : IsPhi1DFeasible (residual (erratum4X n) (erratum4y n) β i) (1 / 2)
      (b.lM i) (b.lP i) (b.uM i) (b.uP i) (wM i) (wP i) (zM i) (zP i) := by
    refine ⟨(hfeas.2.1 i).1, (hfeas.2.1 i).2, (hfeas.2.2.1 i).1, (hfeas.2.2.1 i).2, ?_,
      (hbox i).1, (hbox i).2.1, (hbox i).2.2.1, (hbox i).2.2.2, (hfeas.1 i).2.1.1,
      (hfeas.1 i).2.2.1, by linarith [(hfeas.1 i).1.2, (hfeas.2.2.2.2 i).1]⟩
    have h5 := hfeas.2.2.2.1 i
    rw [(hfeas.2.2.2.2 i).2] at h5
    simpa [sub_eq_add_neg, add_comm (-wP i), add_assoc] using h5
  rw [hd_eq] at h1d_i
  rcases (hb i).2.2.2.1 with hl0 | hl1 <;> rcases (hb i).2.2.2.2.1 with hu0 | hu1
  · refine ⟨?_, fun h ↦ by exfalso; linarith [h.2]⟩
    have hzP0 : zP i = 0 := le_antisymm (by linarith [(hbox i).2.2.2, hu0]) (hfeas.1 i).2.2.1
    have hwP0 : wP i = 0 := hP0 i hzP0
    have hri_le1 : residual (erratum4X n) (erratum4y n) β i ≤ 1 := by
      have habs := (abs_le.mp (hfeas.2.2.2.1 i)).2
      rw [hsqrt] at habs
      have hweq : w i = -wM i := by linarith [(hfeas.2.2.2.2 i).2, hwP0]
      have hwM_nn : 0 ≤ wM i := (hfeas.2.1 i).1
      have hzM_nn : 0 ≤ zM i := (hfeas.1 i).2.1.1
      nlinarith
    have h0_feas : IsPhi1DFeasible (residual (erratum4X n) (erratum4y n) β i) (1 / 2)
        (b.lM i) (b.lP i) (b.uM i) (b.uP i) 0 0 0 0 := by
      refine ⟨le_rfl, le_rfl, by simp, by simp, ?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl, by norm_num⟩
      · rw [sub_zero, add_zero, sub_zero, sub_zero, mul_one, hsqrt, abs_of_pos (by linarith)]
        exact hri_le1
      all_goals linarith [(hlM_zero i).1, (hlM_zero i).2, hl0, hu0]
    by_contra hzM_ne
    have hzM_pos : 0 < zM i := lt_of_le_of_ne (hfeas.1 i).2.1.1 (Ne.symm hzM_ne)
    have hcmp := h1d_i 0 0 0 0 h0_feas
    rw [phi1DObj_def, phi1DObj_def, hzP0, hwP0, perspSq_zero_zero, perspSq_of_pos hzM_pos] at hcmp
    simp only [sub_zero, add_zero, mul_zero] at hcmp
    norm_cast at hcmp
    have hwM_ge : zM i ≤ wM i := by simpa [hsqrt] using (hfeas.2.2.1 i).1
    have hwM_pos : 0 < wM i := lt_of_lt_of_le hzM_pos hwM_ge
    have hdiff : (1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β i + wM i) ^ 2 -
        (1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β i) ^ 2 > 0 := by
      nlinarith [mul_pos (by linarith : 0 < residual (erratum4X n) (erratum4y n) β i) hwM_pos]
    have hpersp_ge : 0 ≤ (1 / 4 : ℝ) * ((wM i) ^ 2 / zM i - (wM i) ^ 2) := by
      have h1 : (wM i) ^ 2 ≤ (wM i) ^ 2 / zM i := by
        rw [le_div_iff₀ hzM_pos]
        exact mul_le_of_le_one_right (sq_nonneg _) (hfeas.1 i).2.1.2
      linarith
    have hsimp_cmp : (1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β i + wM i) ^ 2 +
        (1 / 2 : ℝ) * zM i - (1 / 4 : ℝ) * (wM i) ^ 2 +
        (1 / 4 : ℝ) * ((wM i) ^ 2 / zM i) ≤
        (1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β i) ^ 2 := by
      linarith
    linarith
  · have hfeas_unit : ∀ wM' wP' zM' zP',
        IsPhi1DFeasible (residual (erratum4X n) (erratum4y n) β i) (1 / 2) 0 0 1 1 wM' wP' zM' zP' →
        IsPhi1DFeasible (residual (erratum4X n) (erratum4y n) β i) (1 / 2)
          (b.lM i) (b.lP i) (b.uM i) (b.uP i) wM' wP' zM' zP' := by
      intro wM' wP' zM' zP' hf
      rwa [(hlM_zero i).1, (hlM_zero i).2, hl0, hu1]
    have hfeas1d_u : IsPhi1DFeasible (residual (erratum4X n) (erratum4y n) β i) (1 / 2)
        0 0 1 1 (wM i) (wP i) (zM i) (zP i) := by
      rw [(hlM_zero i).1, (hlM_zero i).2, hl0, hu1] at hfeas1d
      exact hfeas1d
    have hfrac := erratum4_opt_frac hri_lo hri_hi hfeas1d_u
      fun wM' wP' zM' zP' hf' ↦ h1d_i wM' wP' zM' zP' (hfeas_unit wM' wP' zM' zP' hf')
    exact ⟨hfrac.1, fun _ ↦ hfrac.2⟩
  · exfalso; linarith [(hb i).2.2.2.2.2]
  · refine ⟨?_, fun h ↦ by exfalso; linarith [h.1]⟩
    have hzP1 : zP i = 1 := le_antisymm (hfeas.1 i).2.2.2 (by linarith [(hbox i).2.2.1, hl1])
    have hzM0 : zM i = 0 := by linarith [(hfeas.1 i).2.1.1, (hfeas.1 i).1.2, (hfeas.2.2.2.2 i).1]
    exact hzM0

private def unfixedPCount {n : ℕ} (b : NodeBox n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ b.lP i = 0 ∧ b.uP i = 1).card

private lemma unfixedPCount_rootBox (n : ℕ) : unfixedPCount (rootBox n) = n := by
  classical
  simp [unfixedPCount, rootBox_def]

private lemma unfixedPCount_fixZero_true {n : ℕ} {b : NodeBox n} {i : Fin n}
    (hi : b.lP i = 0 ∧ b.uP i = 1) :
    unfixedPCount (fixZero b (i, true)) + 1 = unfixedPCount b := by
  classical
  have heq : (Finset.univ.filter fun j : Fin n ↦
        (fixZero b (i, true)).lP j = 0 ∧ (fixZero b (i, true)).uP j = 1) =
      (Finset.univ.filter fun j : Fin n ↦ b.lP j = 0 ∧ b.uP j = 1).erase i := by
    refine Finset.ext fun j ↦ ?_
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, fixZero_true]
    simp only [Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd rfl h.1⟩
    · rw [Function.update_of_ne hj]; exact ⟨fun h ↦ ⟨hj, h⟩, fun h ↦ h.2⟩
  dsimp only [unfixedPCount]; rw [heq]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ b.lP j = 0 ∧ b.uP j = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [Finset.card_erase_of_mem hmem]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hmem⟩)

private lemma unfixedPCount_fixOne_true {n : ℕ} {b : NodeBox n} {i : Fin n}
    (hi : b.lP i = 0 ∧ b.uP i = 1) :
    unfixedPCount (fixOne b (i, true)) + 1 = unfixedPCount b := by
  classical
  have heq : (Finset.univ.filter fun j : Fin n ↦
        (fixOne b (i, true)).lP j = 0 ∧ (fixOne b (i, true)).uP j = 1) =
      (Finset.univ.filter fun j : Fin n ↦ b.lP j = 0 ∧ b.uP j = 1).erase i := by
    refine Finset.ext fun j ↦ ?_
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, fixOne_true]
    simp only [Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd rfl h.1⟩
    · rw [Function.update_of_ne hj]; exact ⟨fun h ↦ ⟨hj, h⟩, fun h ↦ h.2⟩
  dsimp only [unfixedPCount]; rw [heq]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ b.lP j = 0 ∧ b.uP j = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [Finset.card_erase_of_mem hmem]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hmem⟩)

private lemma perspHAObj_ne_top_imp_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam μ : ℝ) (hμ : 0 ≤ μ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {β : EuclideanSpace ℝ (Fin p)} {w z wM wP zM zP : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hne_top : perspHAObj X y lam μ d β w z wM wP zM zP ≠ ⊤) :
    (∀ i, zM i = 0 → wM i = 0) ∧ (∀ i, zP i = 0 → wP i = 0) := by
  classical
  have hterm_ne_top : ∀ i, (((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) +
      (d i : EReal) * perspSq (wM i) (zM i)) ≠ ⊤ := fun i hterm ↦ by
    have hsum_top : (∑ j, (((μ * z j : ℝ) : EReal) + (d j : EReal) * perspSq (wP j) (zP j) +
        (d j : EReal) * perspSq (wM j) (zM j))) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hterm]
      refine EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot
        (Finset.sum_nonneg fun j _ ↦ ?_))
      have h1 := EReal.coe_nonneg.mpr (mul_nonneg hμ (hz j))
      have h2 := EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd j).le) (perspSq_nonneg (wP j) (zP j))
      have h3 := EReal.mul_nonneg (EReal.coe_nonneg.mpr (hd j).le) (perspSq_nonneg (wM j) (zM j))
      exact add_nonneg (add_nonneg h1 h2) h3
    rw [perspHAObj_def, hsum_top, EReal.coe_add_top] at hne_top
    exact hne_top rfl
  refine ⟨fun i hzi ↦ ?_, fun i hzi ↦ ?_⟩
  · by_contra hne
    have hnb : ((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) ≠ ⊥ := by
      have h0 : ((μ * z i : ℝ) : EReal) ≤
          ((μ * z i : ℝ) : EReal) + (d i : EReal) * perspSq (wP i) (zP i) :=
        le_add_of_nonneg_right
          (mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg _ _))
      intro hbot; rw [hbot] at h0; exact EReal.coe_ne_bot _ (le_bot_iff.mp h0)
    exact hterm_ne_top i (by
      rw [hzi, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos (hd i)]
      exact EReal.add_top_of_ne_bot hnb)
  · by_contra hne
    have hnb : (d i : EReal) * perspSq (wM i) (zM i) ≠ ⊥ := by
      have h0 : (0 : EReal) ≤ (d i : EReal) * perspSq (wM i) (zM i) :=
        mul_nonneg (EReal.coe_nonneg.mpr (hd i).le) (perspSq_nonneg _ _)
      intro hbot; rw [hbot] at h0; exact absurd h0 (by decide)
    exact hterm_ne_top i (by
      rw [hzi, perspSq_zero_right_of_ne hne, EReal.coe_mul_top_of_pos (hd i), EReal.coe_add_top]
      exact EReal.top_add_of_ne_bot hnb)

/-- Coincident-threshold exponential lower bound: for every `n ≥ 1`, on the 1-dimensional instance
`(erratum4X n, erratum4y n)` with `μ = 1/2` and `tildeLam = 16 * n^4` (which has distinct nonzero
rows and threshold arrangement with at most `2 * n + 1` regions, yet `2 ^ n` feasible integer
threshold patterns), every valid optimal-relaxation variable-dichotomy branch-and-bound tree `T`
starting from `rootBox n` has at least `2 ^ n` leaves and `2 ^ (n + 1) - 1` nodes. -/
theorem erratum4_bnb_exponential (n : ℕ) [NeZero n] :
    let S : ℝ := ∑ i : Fin n, ((i : ℝ) + 1) ^ 2
    let tildeLam : ℝ := 16 * (n : ℝ) ^ 4
    let lam : ℝ := tildeLam + S
    let d : Fin n → ℝ := minEigWeight (erratum4X n) lam tildeLam
    ∀ (T : BnBTree n),
      IsOptimalBnBTree (erratum4X n) (erratum4y n) lam (1 / 2) d T (rootBox n) →
      2 ^ n ≤ T.numLeaves ∧ 2 ^ (n + 1) - 1 ≤ T.numNodes := by
  intro S tildeLam lam d T hopt
  have hsub : ∀ {b : NodeBox n} {T' : BnBTree n},
      IsBinaryBox b → (∀ i, b.lM i = 0 ∧ b.uM i = 1) →
      IsOptimalBnBTree (erratum4X n) (erratum4y n) lam (1 / 2) d T' b →
      2 ^ unfixedPCount b ≤ T'.numLeaves := by
    intro b T' hb hlM hT
    induction hT with
    | @leaf_true b' β w z wM wP zM zP hfeas hbox hzM hzP hM0 hP0 hopt' =>
      have hnp := (erratum4_node_props hb hlM).2 hfeas hbox hM0 hP0 hopt'
      have hzero : unfixedPCount b' = 0 := by
        classical
        rw [unfixedPCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        have hfrac := (hnp i).2 hi
        rcases hzP i with h0 | h1 <;> linarith
      rw [hzero, pow_zero, BnBTree.numLeaves_leaf]
    | leaf_false hinfeas =>
      exact absurd (erratum4_node_props hb hlM).1 hinfeas
    | @leaf_bound b' _ β_inc w_inc z_inc wM_inc wP_inc zM_inc zP_inc _ hinc hbound =>
      by_cases hzero : unfixedPCount b' = 0
      · rw [hzero, pow_zero, BnBTree.numLeaves_leaf]
      · exfalso
        have hcard_pos :
            0 < (Finset.univ.filter fun i : Fin n ↦ b'.lP i = 0 ∧ b'.uP i = 1).card :=
          Nat.pos_of_ne_zero hzero
        obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp hcard_pos
        obtain ⟨hi₀_l, hi₀_u⟩ := (Finset.mem_filter.mp hi₀_mem).2
        have hd_eq : d = fun _ ↦ (1 / 4 : ℝ) := erratum4_minEigWeight_eq_quarter
        have hd_pos : ∀ i, 0 < d i := fun i ↦ by rw [hd_eq]; norm_num
        have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
        let zM' : Fin n → ℝ := 0
        let wM' : Fin n → ℝ := 0
        let zP' : Fin n → ℝ := fun i ↦ if i = i₀ then 1 / 2 else if b'.lP i = 1 then 1 else 0
        let wP' : Fin n → ℝ := fun i ↦ if i = i₀ then 3 / 4 else if b'.lP i = 1 then 1 else 0
        let w' : Fin n → ℝ := wP'
        let z' : Fin n → ℝ := zP'
        have hfeas' : IsPerspHARelaxFeasible (erratum4X n) (erratum4y n) (1 / 2)
            0 w' z' wM' wP' zM' zP' := by
          refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
          · dsimp [z', zP', zM']; split_ifs <;> norm_num
          · dsimp [wM', wP']; split_ifs <;> norm_num
          · rw [hsqrt]; dsimp [wM', wP', zM', zP']; split_ifs <;> norm_num
          · rw [hsqrt]; simp only [residual_def, inner_rowVec_left, erratum4y, PiLp.zero_apply,
              mul_zero, Finset.sum_const_zero, sub_zero]
            dsimp [w', zM', zP', wP']; split_ifs <;> norm_num
          · dsimp [z', w', zP', zM', wP', wM']; exact ⟨by ring, by ring⟩
        have hbox' : InBox b' zM' zP' := fun i ↦ by
          refine ⟨by simp [zM', (hlM i).1], by simp [zM', (hlM i).2], ?_⟩
          by_cases hi : i = i₀
          · subst hi; simp [zP', hi₀_l, hi₀_u]; norm_num
          · dsimp only [zP']; rw [ite_eq_right hi]
            rcases (hb i).2.2.2.1 with hl0 | hl1 <;> rcases (hb i).2.2.2.2.1 with hu0 | hu1
            · simp [hl0, hu0]
            · simp [hl0, hu1]
            · exfalso; linarith [(hb i).2.2.2.2.2]
            · simp [hl1, hu1]
        have hval_test : perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d
            0 w' z' wM' wP' zM' zP' = (((n : ℝ) / 2 - 5 / 64 : ℝ) : EReal) := by
          rw [perspHAObj_eq_coe_real (erratum4X n) (erratum4y n) lam (1 / 2) d
            0 w' z' wM' wP' zM' zP'
            (fun i ↦ (hfeas'.1 i).2.2.1) (fun i ↦ (hfeas'.1 i).2.1.1)
            (fun i hi ↦ by
              dsimp [wP', zP'] at hi ⊢; split_ifs at hi ⊢ <;> first | rfl | norm_num at hi)
            (fun _ _ ↦ rfl)]
          congr 1
          have htq' : tildeQuadPart (erratum4X n) (erratum4y n) lam d 0 w' =
              (lam / 2) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
                (1 / 2 : ℝ) * ∑ i, (residual (erratum4X n) (erratum4y n) 0 i - w' i) ^ 2 -
                ∑ i, d i * (w' i) ^ 2 := by
            linarith [tildeQuadPart_add_sum_sq (erratum4X n) (erratum4y n) lam d 0 w']
          rw [perspHAObjReal_def, htq', hd_eq]
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            zero_add, residual_def, inner_rowVec_left, erratum4y, PiLp.zero_apply,
            Finset.sum_const_zero, sub_zero]
          have hsum_eq : (1 / 2 : ℝ) * ∑ i : Fin n, (1 - w' i) ^ 2 -
              ∑ i : Fin n, (1 / 4 : ℝ) * w' i ^ 2 +
              ∑ i : Fin n, ((1 / 2 : ℝ) * z' i +
                (1 / 4 : ℝ) * (if zP' i = 0 then 0 else wP' i ^ 2 / zP' i) +
                (1 / 4 : ℝ) * (if zM' i = 0 then 0 else wM' i ^ 2 / zM' i)) =
              ∑ i : Fin n, ((1 / 2 : ℝ) - if i = i₀ then (5 / 64 : ℝ) else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [w', z', wP', zP', wM', zM']
            by_cases hi : i = i₀
            · subst hi; simp; norm_num
            · by_cases hlp : b'.lP i = 1 <;> simp [hi, hlp]
          rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i₀)]
          ring
        have hle_test := hbound 0 w' z' wM' wP' zM' zP' hfeas' hbox'
        rw [hval_test] at hle_test
        have hne_top : perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d
            β_inc w_inc z_inc wM_inc wP_inc zM_inc zP_inc ≠ ⊤ :=
          (hle_test.trans_lt (EReal.coe_lt_top _)).ne
        have hrelax_inc := hinc.isPerspHARelaxFeasible
        obtain ⟨hM0_inc, hP0_inc⟩ := perspHAObj_ne_top_imp_zero (erratum4X n) (erratum4y n) lam
          (1 / 2) (by norm_num) hd_pos (fun i ↦ (hrelax_inc.1 i).1.1) hne_top
        rw [perspHAObj_eq_coe_real (erratum4X n) (erratum4y n) lam (1 / 2) d
            β_inc w_inc z_inc wM_inc wP_inc zM_inc zP_inc
            (fun i ↦ (hrelax_inc.1 i).2.2.1) (fun i ↦ (hrelax_inc.1 i).2.1.1) hP0_inc hM0_inc,
          EReal.coe_le_coe_iff] at hle_test
        have htq_inc : tildeQuadPart (erratum4X n) (erratum4y n) lam d β_inc w_inc =
            (lam / 2) * ‖β_inc‖ ^ 2 +
              (1 / 2 : ℝ) * ∑ i, (residual (erratum4X n) (erratum4y n) β_inc i - w_inc i) ^ 2 -
              ∑ i, d i * (w_inc i) ^ 2 := by
          linarith [tildeQuadPart_add_sum_sq (erratum4X n) (erratum4y n) lam d β_inc w_inc]
        have hterm_inc : perspHAObjReal (erratum4X n) (erratum4y n) lam (1 / 2) d
            β_inc w_inc z_inc wM_inc wP_inc zM_inc zP_inc =
            (lam / 2) * ‖β_inc‖ ^ 2 +
              ∑ i : Fin n, ((1 / 2 : ℝ) *
                (residual (erratum4X n) (erratum4y n) β_inc i - w_inc i) ^ 2 +
                (1 / 2 : ℝ) * (zM_inc i + zP_inc i) - d i * (wP_inc i - wM_inc i) ^ 2 +
                d i * (if zP_inc i = 0 then 0 else (wP_inc i) ^ 2 / zP_inc i) +
                d i * (if zM_inc i = 0 then 0 else (wM_inc i) ^ 2 / zM_inc i)) := by
          rw [perspHAObjReal_def, htq_inc, Finset.mul_sum, add_sub_assoc, add_assoc,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(hrelax_inc.2.2.2.2 i).1, (hrelax_inc.2.2.2.2 i).2]; ring
        have hsum_lb : ∑ i : Fin n, ((1 / 2 : ℝ) - ((i : ℝ) + 1) * |β_inc 0|) ≤
            ∑ i : Fin n, ((1 / 2 : ℝ) *
              (residual (erratum4X n) (erratum4y n) β_inc i - w_inc i) ^ 2 +
              (1 / 2 : ℝ) * (zM_inc i + zP_inc i) - d i * (wP_inc i - wM_inc i) ^ 2 +
              d i * (if zP_inc i = 0 then 0 else (wP_inc i) ^ 2 / zP_inc i) +
              d i * (if zM_inc i = 0 then 0 else (wM_inc i) ^ 2 / zM_inc i)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hzsum : zM_inc i + zP_inc i ≤ 1 := by
            linarith [(hrelax_inc.1 i).1.2, (hrelax_inc.2.2.2.2 i).1]
          have hq := (real_persp_quad_sub_nonneg_shared (hd_pos i).le (hrelax_inc.1 i).2.1.1
            (hrelax_inc.1 i).2.2.1 hzsum (hM0_inc i) (hP0_inc i)).1
          have hcore : (1 / 2 : ℝ) - ((i : ℝ) + 1) * |β_inc 0| ≤
              (1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β_inc i - w_inc i) ^ 2 +
                (1 / 2 : ℝ) * (zM_inc i + zP_inc i) := by
            rcases hinc.1 i with hz0 | hz1
            · have hzP0 : zP_inc i = 0 := by
                linarith [(hrelax_inc.2.2.2.2 i).1, (hrelax_inc.1 i).2.1.1,
                  (hrelax_inc.1 i).2.2.1]
              have hzM0 : zM_inc i = 0 := by
                linarith [(hrelax_inc.2.2.2.2 i).1, (hrelax_inc.1 i).2.1.1,
                  (hrelax_inc.1 i).2.2.1]
              have hw0 : w_inc i = 0 := by
                rw [(hrelax_inc.2.2.2.2 i).2, hP0_inc i hzP0, hM0_inc i hzM0, sub_zero]
              have hres : residual (erratum4X n) (erratum4y n) β_inc i =
                  1 - ((i : ℝ) + 1) * β_inc 0 := by
                simp [residual_def, inner_rowVec_left, erratum4X, erratum4y]
              rw [hzP0, hzM0, hw0, hres, sub_zero, add_zero, mul_zero, add_zero]
              have hsq : (1 / 2 : ℝ) * (1 - ((i : ℝ) + 1) * β_inc 0) ^ 2 =
                  1 / 2 - ((i : ℝ) + 1) * β_inc 0 +
                    (1 / 2 : ℝ) * (((i : ℝ) + 1) * β_inc 0) ^ 2 := by ring
              have h1 : ((i : ℝ) + 1) * β_inc 0 ≤ ((i : ℝ) + 1) * |β_inc 0| :=
                mul_le_mul_of_nonneg_left (le_abs_self _)
                  (by linarith [Nat.cast_nonneg (α := ℝ) i.1])
              linarith [hsq, sq_nonneg (((i : ℝ) + 1) * β_inc 0)]
            · have hsum1 : zM_inc i + zP_inc i = 1 := by linarith [(hrelax_inc.2.2.2.2 i).1]
              rw [hsum1, mul_one]
              have hnn1 : 0 ≤ (1 / 2 : ℝ) *
                  (residual (erratum4X n) (erratum4y n) β_inc i - w_inc i) ^ 2 := by positivity
              have hnn2 : 0 ≤ ((i : ℝ) + 1) * |β_inc 0| :=
                mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.1]) (abs_nonneg _)
              linarith
          linarith
        have hlin_sum : (n : ℝ) / 2 - (n : ℝ) ^ 2 * |β_inc 0| ≤
            ∑ i : Fin n, ((1 / 2 : ℝ) - ((i : ℝ) + 1) * |β_inc 0|) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_mul]
          have hidx_sum : ∑ i : Fin n, ((i : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
            calc ∑ i : Fin n, ((i : ℝ) + 1) ≤ ∑ _ : Fin n, (n : ℝ) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  exact_mod_cast i.isLt
              _ = (n : ℝ) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          have hmul := mul_le_mul_of_nonneg_right hidx_sum (abs_nonneg (β_inc 0))
          linarith
        have hS_pos : 0 < S := by
          have hmem : (0 : Fin n) ∈ Finset.univ := Finset.mem_univ (0 : Fin n)
          have hle : (((0 : Fin n) : ℝ) + 1) ^ 2 ≤ S :=
            Finset.single_le_sum (fun (i : Fin n) _ ↦ sq_nonneg ((i : ℝ) + 1)) hmem
          linarith [show (0 : ℝ) < (((0 : Fin n) : ℝ) + 1) ^ 2 by positivity]
        have hnorm_eq : ‖β_inc‖ ^ 2 = |β_inc 0| ^ 2 := by
          have hid := EuclideanSpace.norm_sq_eq β_inc
          rw [hid, Fin.sum_univ_one]
          simp [sq]
        have hlam_ge : 8 * (n : ℝ) ^ 4 * |β_inc 0| ^ 2 ≤ (lam / 2) * ‖β_inc‖ ^ 2 := by
          rw [hnorm_eq]
          have hlam' : 8 * (n : ℝ) ^ 4 ≤ lam / 2 := by dsimp [lam, tildeLam]; linarith
          exact mul_le_mul_of_nonneg_right hlam' (sq_nonneg _)
        have hcomp_sq : (n : ℝ) / 2 - 1 / 32 ≤
            8 * (n : ℝ) ^ 4 * |β_inc 0| ^ 2 - (n : ℝ) ^ 2 * |β_inc 0| + (n : ℝ) / 2 := by
          have hid : 8 * (n : ℝ) ^ 4 * |β_inc 0| ^ 2 - (n : ℝ) ^ 2 * |β_inc 0| + (n : ℝ) / 2 -
              ((n : ℝ) / 2 - 1 / 32) = 8 * ((n : ℝ) ^ 2 * |β_inc 0| - 1 / 16) ^ 2 := by ring
          linarith [hid, sq_nonneg ((n : ℝ) ^ 2 * |β_inc 0| - 1 / 16)]
        linarith
    | @branch b' v l r β w z wM wP zM zP hfeas hbox hM0 hP0 hopt' hfrac hunf _ _ ihl ihr =>
      have hnp := (erratum4_node_props hb hlM).2 hfeas hbox hM0 hP0 hopt'
      rcases v with ⟨i₀, isPlus⟩
      cases isPlus
      · exfalso
        have hzM0 := (hnp i₀).1
        dsimp only at hfrac
        linarith [hfrac.1]
      · rw [isUnfixed_iff] at hunf
        dsimp only at hunf
        have hlM0 : ∀ i, (fixZero b' (i₀, true)).lM i = 0 ∧ (fixZero b' (i₀, true)).uM i = 1 :=
          fun i ↦ by rw [fixZero_true]; exact hlM i
        have hlM1 : ∀ i, (fixOne b' (i₀, true)).lM i = 0 ∧ (fixOne b' (i₀, true)).uM i = 1 :=
          fun i ↦ by rw [fixOne_true]; exact hlM i
        have hc0 := unfixedPCount_fixZero_true hunf
        have hc1 := unfixedPCount_fixOne_true hunf
        have hpow : 2 ^ unfixedPCount b' =
            2 ^ unfixedPCount (fixZero b' (i₀, true)) +
              2 ^ unfixedPCount (fixOne b' (i₀, true)) := by
          rw [← hc0, pow_succ, mul_two]
          congr 1
          exact congrArg (2 ^ ·)
            (by omega : unfixedPCount (fixZero b' (i₀, true)) =
              unfixedPCount (fixOne b' (i₀, true)))
        have hL := ihl (hb.fixZero hunf) hlM0
        have hR := ihr (hb.fixOne hunf) hlM1
        rw [hpow, BnBTree.numLeaves_branch]
        exact Nat.add_le_add hL hR
  have hleaves := hsub (isBinaryBox_rootBox n)
    (fun _ ↦ by rw [rootBox_def]; exact ⟨rfl, rfl⟩) hopt
  rw [unfixedPCount_rootBox] at hleaves
  have hnodes := T.numNodes_add_one_eq_two_mul_numLeaves
  refine ⟨hleaves, ?_⟩
  have h2 : 2 * 2 ^ n ≤ T.numNodes + 1 := by linarith
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  omega

private lemma erratum4_phiBar_mid_eq {r : ℝ} (hr0 : 3 / 4 ≤ r) (hr1 : r ≤ 5 / 4) :
    phiBar (1 / 2 : ℝ) (1 / 4) r = -(1 / 2 : ℝ) * r ^ 2 + Real.sqrt 2 * r - 1 / 2 := by
  have habs : |r| = r := abs_of_pos (by linarith)
  have hnot1 : ¬ |r| ≤ 2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4)) := by
    rw [habs, not_le]
    have hsq : (2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4))) ^ 2 < r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    nlinarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * (1 / 4))]
  have hle2 : |r| ≤ Real.sqrt ((1 / 2 : ℝ) / (1 / 4)) := by
    rw [habs, show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num]
    have hsq : r ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hrt8 : 4 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4)) = Real.sqrt 2 := by
    have h : (4 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4))) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * (1 / 4)), Real.sqrt_nonneg (2 : ℝ)]
  rw [phiBar_def, ite_eq_right hnot1, ite_eq_left hle2, habs]
  calc (-(1 / 4) * r ^ 2 + 2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4)) * r -
          2 * (1 / 2) * (1 / 4)) / (1 - 2 * (1 / 4))
      = -(1 / 2 : ℝ) * r ^ 2 + (4 * Real.sqrt ((1 / 2 : ℝ) * (1 / 4))) * r - 1 / 2 := by ring
    _ = -(1 / 2 : ℝ) * r ^ 2 + Real.sqrt 2 * r - 1 / 2 := by rw [hrt8]

private lemma erratum4_phi1D_mid_attain {r : ℝ} (hr0 : 3 / 4 ≤ r) (hr1 : r ≤ 5 / 4) :
    ∃ wP zP : ℝ, IsPhi1DFeasible r (1 / 2) 0 0 1 1 0 wP 0 zP ∧ 0 < zP ∧ zP < 1 ∧
      phi1DObj r (1 / 2) (1 / 4) 0 wP 0 zP = (phiBar (1 / 2 : ℝ) (1 / 4) r : EReal) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_gt1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hw_lt : r < Real.sqrt 2 := by
    have : r ^ 2 < (Real.sqrt 2) ^ 2 := by rw [hsq2]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  let zP : ℝ := Real.sqrt 2 * r - 1
  let wP : ℝ := Real.sqrt 2 * zP
  have hz_lo : 0 < zP := by
    have : (1 : ℝ) ^ 2 < (Real.sqrt 2 * r) ^ 2 := by rw [mul_pow, hsq2]; nlinarith
    have : 0 ≤ Real.sqrt 2 * r := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    dsimp only [zP]; nlinarith
  have hz_hi : zP < 1 := by
    have : (Real.sqrt 2 * r) ^ 2 < 2 ^ 2 := by rw [mul_pow, hsq2]; nlinarith
    dsimp only [zP]; nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hwP_ge : zP ≤ wP := by dsimp only [wP]; nlinarith
  have hband : |r - wP + 0| ≤ Real.sqrt (2 * (1 / 2)) * (1 - 0 - zP) := by
    have hid1 : r - wP = Real.sqrt 2 - r := by dsimp only [wP, zP]; nlinarith [hsq2]
    have hid2 : 1 - zP = Real.sqrt 2 * (Real.sqrt 2 - r) := by dsimp only [zP]; nlinarith [hsq2]
    rw [add_zero, hid1, abs_of_pos (sub_pos.mpr hw_lt), show Real.sqrt (2 * (1 / 2 : ℝ)) = 1 by
      norm_num, one_mul, sub_zero, hid2]
    nlinarith [sub_pos.mpr hw_lt]
  refine ⟨wP, zP, ⟨le_rfl, by linarith, by simp, by
    rw [show Real.sqrt (2 * (1 / 2 : ℝ)) = 1 by norm_num, one_mul]; exact hwP_ge,
    hband, le_rfl, zero_le_one, hz_lo.le, hz_hi.le, le_rfl, hz_lo.le, by linarith⟩,
    hz_lo, hz_hi, ?_⟩
  rw [erratum4_phiBar_mid_eq hr0 hr1, phi1DObj_def, perspSq_zero_zero, perspSq_of_pos hz_lo]
  norm_cast
  have hwsq : wP ^ 2 = 2 * zP ^ 2 := by dsimp only [wP]; rw [mul_pow, hsq2]
  have hwdiv : wP ^ 2 / zP = 2 * zP := by rw [hwsq]; field_simp [hz_lo.ne']
  have hzsq : zP ^ 2 = 2 * r ^ 2 - 2 * Real.sqrt 2 * r + 1 := by
    dsimp only [zP]; nlinarith [hsq2]
  have hrw : r - wP = Real.sqrt 2 - r := by dsimp only [wP, zP]; nlinarith [hsq2]
  have hrw2 : (r - wP) ^ 2 = 2 - 2 * Real.sqrt 2 * r + r ^ 2 := by rw [hrw]; nlinarith [hsq2]
  rw [hwdiv]
  have hsub : (r - wP + 0) ^ 2 = (r - wP) ^ 2 := by ring
  dsimp only [zP] at hzsq ⊢; linarith [hwsq, hzsq, hrw2, hsub]

private lemma erratum4_exists_node_opt {n : ℕ} [NeZero n] {b : NodeBox n} (hb : IsBinaryBox b)
    (hlM_zero : ∀ i, b.lM i = 0 ∧ b.uM i = 1) :
    let S : ℝ := ∑ i : Fin n, ((i : ℝ) + 1) ^ 2
    let tildeLam : ℝ := 16 * (n : ℝ) ^ 4
    let lam : ℝ := tildeLam + S
    let d : Fin n → ℝ := minEigWeight (erratum4X n) lam tildeLam
    ∃ (β : EuclideanSpace ℝ (Fin 1)) (w z wM wP zM zP : Fin n → ℝ),
      IsPerspHARelaxFeasible (erratum4X n) (erratum4y n) (1 / 2) β w z wM wP zM zP ∧
      InBox b zM zP ∧ (∀ i, zM i = 0 → wM i = 0) ∧ (∀ i, zP i = 0 → wP i = 0) ∧
      ∀ β' w' z' wM' wP' zM' zP',
        IsPerspHARelaxFeasible (erratum4X n) (erratum4y n) (1 / 2) β' w' z' wM' wP' zM' zP' →
        InBox b zM' zP' →
          perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d β w z wM wP zM zP ≤
            perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d β' w' z' wM' wP' zM' zP' := by
  classical
  intro S tildeLam lam d
  have hn_pos : 1 ≤ n := NeZero.one_le
  have hd_eq : d = fun _ ↦ (1 / 4 : ℝ) := erratum4_minEigWeight_eq_quarter
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by rw [hd_eq]; norm_num
  have hsqrt : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  let rB : ℝ := 1 / (4 * (n : ℝ))
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {β | |β 0| ≤ rB ∧
    (∀ i, b.lP i = 1 → 1 ≤ residual (erratum4X n) (erratum4y n) β i) ∧
    (∀ i, b.uP i = 0 → residual (erratum4X n) (erratum4y n) β i ≤ 1)}
  have hcont_res : ∀ i : Fin n, Continuous fun β : EuclideanSpace ℝ (Fin 1) ↦
      residual (erratum4X n) (erratum4y n) β i := fun i ↦ by
    have heq : (fun β : EuclideanSpace ℝ (Fin 1) ↦
        residual (erratum4X n) (erratum4y n) β i) = fun β ↦ 1 - ((i : ℝ) + 1) * β 0 := by
      ext β; simp [residual_def, inner_rowVec_left, erratum4X, erratum4y]
    rw [heq]; exact continuous_const.sub (continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
  have hK_closed : IsClosed K := by
    rw [show K = {β : EuclideanSpace ℝ (Fin 1) | |β 0| ≤ rB} ∩
        ((⋂ i, if b.lP i = 1 then {β | 1 ≤ residual (erratum4X n) (erratum4y n) β i}
          else Set.univ) ∩
        (⋂ i, if b.uP i = 0 then {β | residual (erratum4X n) (erratum4y n) β i ≤ 1}
          else Set.univ)) by ext β; simp [K]]
    refine (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).abs
      continuous_const).inter ((isClosed_iInter fun i ↦ ?_).inter (isClosed_iInter fun i ↦ ?_))
    · split_ifs with h
      · exact isClosed_le continuous_const (hcont_res i)
      · exact isClosed_univ
    · split_ifs with h
      · exact isClosed_le (hcont_res i) continuous_const
      · exact isClosed_univ
  have hK_sub : K ⊆ Metric.closedBall 0 rB := fun β hβ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖β‖ ^ 2 = |β 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq]
    have hsq : ‖β‖ ^ 2 ≤ rB ^ 2 := by rw [hnorm]; exact pow_le_pow_left₀ (abs_nonneg _) hβ.1 2
    nlinarith [norm_nonneg β, show 0 ≤ rB by dsimp [rB]; positivity]
  have hK_comp : IsCompact K := (isCompact_closedBall 0 rB).of_isClosed_subset hK_closed hK_sub
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K := by
    refine ⟨by simp [rB], fun i _ ↦ ?_, fun i _ ↦ ?_⟩ <;> simp [residual_def, erratum4y]
  let term : Fin n → ℝ → ℝ := fun i r ↦ if b.lP i = 1 then (1 / 2 : ℝ)
    else if b.uP i = 0 then (1 / 2 : ℝ) * r ^ 2 else phiBar (1 / 2) (1 / 4) r
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun β ↦
    (lam / 2) * ‖β‖ ^ 2 + ∑ i : Fin n, term i (residual (erratum4X n) (erratum4y n) β i)
  have hcont_phiBar : Continuous (phiBar (1 / 2 : ℝ) (1 / 4)) :=
    continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_phiBar (by norm_num) (by norm_num) (by norm_num) r).continuousAt
  have hsum_cont : ∀ s : Finset (Fin n), Continuous fun β : EuclideanSpace ℝ (Fin 1) ↦
      ∑ i ∈ s, term i (residual (erratum4X n) (erratum4y n) β i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hterm_c : Continuous fun β : EuclideanSpace ℝ (Fin 1) ↦
          term a (residual (erratum4X n) (erratum4y n) β a) := by
        dsimp only [term]; split_ifs
        · exact continuous_const
        · exact continuous_const.mul ((hcont_res a).pow 2)
        · exact hcont_phiBar.comp (hcont_res a)
      exact (hterm_c.add ih).congr fun β ↦ by simp [Finset.sum_insert ha]
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_norm.pow 2)).add (hsum_cont Finset.univ)
  obtain ⟨β, hβ_mem, hβ_min⟩ := hK_comp.exists_isMinOn ⟨0, h0_mem⟩ hg_cont.continuousOn
  have hres_bounds : ∀ (β' : EuclideanSpace ℝ (Fin 1)), |β' 0| ≤ rB → ∀ i : Fin n,
      3 / 4 ≤ residual (erratum4X n) (erratum4y n) β' i ∧
        residual (erratum4X n) (erratum4y n) β' i ≤ 5 / 4 := fun β' hβ' i ↦ by
    have hri_eq : residual (erratum4X n) (erratum4y n) β' i = 1 - ((i : ℝ) + 1) * β' 0 := by
      simp [residual_def, inner_rowVec_left, erratum4X, erratum4y]
    have hi_le : ((i : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast i.isLt
    have hprod_le : |((i : ℝ) + 1) * β' 0| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.1])]
      calc ((i : ℝ) + 1) * |β' 0| ≤ (n : ℝ) * rB :=
            mul_le_mul hi_le hβ' (abs_nonneg _) (by positivity)
        _ = 1 / 4 := by dsimp [rB]; field_simp
    rw [hri_eq]; exact ⟨by linarith [(abs_le.mp hprod_le).2], by linarith [(abs_le.mp hprod_le).1]⟩
  have hcoord_att : ∀ i : Fin n, ∃ q : ℝ × ℝ × ℝ × ℝ,
      IsPhi1DFeasible (residual (erratum4X n) (erratum4y n) β i) (1 / 2)
        (b.lM i) (b.lP i) (b.uM i) (b.uP i) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      (q.2.2.1 = 0 → q.1 = 0) ∧ (q.2.2.2 = 0 → q.2.1 = 0) ∧
      phi1DObj (residual (erratum4X n) (erratum4y n) β i) (1 / 2) (1 / 4)
        q.1 q.2.1 q.2.2.1 q.2.2.2 =
        ((term i (residual (erratum4X n) (erratum4y n) β i) : ℝ) : EReal) := by
    intro i
    set r := residual (erratum4X n) (erratum4y n) β i
    have hr_bd := hres_bounds β hβ_mem.1 i
    rcases (hb i).2.2.2.1 with hl0 | hl1 <;> rcases (hb i).2.2.2.2.1 with hu0 | hu1
    · have hr_le : r ≤ 1 := hβ_mem.2.2 i hu0
      refine ⟨(0, 0, 0, 0), ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
      · refine ⟨le_rfl, le_rfl, by simp, by simp, ?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl, by norm_num⟩
        · rwa [sub_zero, add_zero, sub_zero, sub_zero, mul_one, hsqrt, abs_of_nonneg (by linarith)]
        all_goals linarith [(hlM_zero i).1, (hlM_zero i).2, hl0, hu0]
      · simp [term, hl0, hu0, zero_ne_one, phi1DObj_def, perspSq_zero_zero]
    · obtain ⟨wP, zP, hf, hz0, hz1, hobj⟩ := erratum4_phi1D_mid_attain hr_bd.1 hr_bd.2
      refine ⟨(0, wP, 0, zP), ?_, fun _ ↦ rfl, fun h ↦ absurd h hz0.ne', ?_⟩
      · rwa [(hlM_zero i).1, (hlM_zero i).2, hl0, hu1]
      · dsimp only [term]; rwa [ite_eq_right (by linarith [hl0]), ite_eq_right (by linarith [hu1])]
    · exfalso; linarith [(hb i).2.2.2.2.2]
    · have hr_ge : 1 ≤ r := hβ_mem.2.1 i hl1
      refine ⟨(0, r, 0, 1), ?_, fun _ ↦ rfl, fun h ↦ absurd h one_ne_zero, ?_⟩
      · refine ⟨le_rfl, by linarith, by simp, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, zero_le_one,
          by norm_num⟩
        · simpa [hsqrt] using hr_ge
        · simp
        all_goals linarith [(hlM_zero i).1, (hlM_zero i).2, hl1, hu1]
      · simp only [term, hl1, ↓reduceIte, phi1DObj_def, perspSq_zero_zero,
          perspSq_of_pos zero_lt_one]
        norm_cast; ring
  let q : Fin n → ℝ × ℝ × ℝ × ℝ := fun i ↦ (hcoord_att i).choose
  let wM : Fin n → ℝ := fun i ↦ (q i).1
  let wP : Fin n → ℝ := fun i ↦ (q i).2.1
  let zM : Fin n → ℝ := fun i ↦ (q i).2.2.1
  let zP : Fin n → ℝ := fun i ↦ (q i).2.2.2
  let w : Fin n → ℝ := fun i ↦ wP i - wM i
  let z : Fin n → ℝ := fun i ↦ zP i + zM i
  have hq_spec := fun i ↦ (hcoord_att i).choose_spec
  have hfeas : IsPerspHARelaxFeasible (erratum4X n) (erratum4y n) (1 / 2) β w z wM wP zM zP := by
    refine ⟨fun i ↦ ?_, fun i ↦ ⟨(hq_spec i).1.1, (hq_spec i).1.2.1⟩,
      fun i ↦ ⟨(hq_spec i).1.2.2.1, (hq_spec i).1.2.2.2.1⟩, fun i ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩
    · rcases (hq_spec i).1 with ⟨_, _, _, _, _, _, _, _, _, hzM0, hzP0, hzsum⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨hzM0, by linarith⟩, ⟨hzP0, by linarith⟩⟩
    · rcases (hq_spec i).1 with ⟨_, _, _, _, hband, _⟩
      have h1 : residual (erratum4X n) (erratum4y n) β i - w i =
          residual (erratum4X n) (erratum4y n) β i - wP i + wM i := by dsimp [w]; ring
      rw [h1]; exact hband
  have hbox : InBox b zM zP := fun i ↦ by
    rcases (hq_spec i).1 with ⟨_, _, _, _, _, hlM, huM, hlP, huP, _⟩
    exact ⟨hlM, huM, hlP, huP⟩
  have hM0 : ∀ i, zM i = 0 → wM i = 0 := fun i ↦ (hq_spec i).2.1
  have hP0 : ∀ i, zP i = 0 → wP i = 0 := fun i ↦ (hq_spec i).2.2.1
  have hobj_real_sum : ∀ (β' : EuclideanSpace ℝ (Fin 1)) (w' z' wM' wP' zM' zP' : Fin n → ℝ),
      (∀ i, z' i = zP' i + zM' i) → (∀ i, w' i = wP' i - wM' i) →
      (∀ i, 0 ≤ zP' i) → (∀ i, 0 ≤ zM' i) →
      (∀ i, zM' i = 0 → wM' i = 0) → (∀ i, zP' i = 0 → wP' i = 0) →
      perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d β' w' z' wM' wP' zM' zP' =
        (((lam / 2) * ‖β'‖ ^ 2 + ∑ i : Fin n,
          ((1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β' i - wP' i + wM' i) ^ 2 +
            (1 / 2 : ℝ) * (zM' i + zP' i) - (1 / 4 : ℝ) * (wP' i - wM' i) ^ 2 +
            (1 / 4 : ℝ) * (if zP' i = 0 then 0 else (wP' i) ^ 2 / zP' i) +
            (1 / 4 : ℝ) * (if zM' i = 0 then 0 else (wM' i) ^ 2 / zM' i)) : ℝ) : EReal) := by
    intro β' w' z' wM' wP' zM' zP' hz' hw' hzP' hzM' hM0' hP0'
    rw [perspHAObj_eq_coe_real (erratum4X n) (erratum4y n) lam (1 / 2) d β' w' z' wM' wP' zM' zP'
      hzP' hzM' hP0' hM0']
    congr 1
    have htq' : tildeQuadPart (erratum4X n) (erratum4y n) lam d β' w' = (lam / 2) * ‖β'‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i, (residual (erratum4X n) (erratum4y n) β' i - w' i) ^ 2 -
        ∑ i, d i * (w' i) ^ 2 := by
      linarith [tildeQuadPart_add_sum_sq (erratum4X n) (erratum4y n) lam d β' w']
    rw [perspHAObjReal_def, htq', Finset.mul_sum, add_sub_assoc, add_assoc,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz' i, hw' i, hd_eq]; dsimp only; ring
  have hobj_eq : perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d β w z wM wP zM zP =
      ((g β : ℝ) : EReal) := by
    rw [hobj_real_sum β w z wM wP zM zP (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun i ↦ (hfeas.1 i).2.2.1) (fun i ↦ (hfeas.1 i).2.1.1) hM0 hP0]
    congr 1; dsimp only [g]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := (hq_spec i).2.2.2
    have hp1 : perspSq (wP i) (zP i) =
        ((if zP i = 0 then 0 else (wP i) ^ 2 / zP i : ℝ) : EReal) := by
      rcases eq_or_lt_of_le (hfeas.1 i).2.2.1 with h0 | hp
      · simp [← h0, hP0 i h0.symm]
      · simp [hp.ne', perspSq_of_pos hp]
    have hm1 : perspSq (wM i) (zM i) =
        ((if zM i = 0 then 0 else (wM i) ^ 2 / zM i : ℝ) : EReal) := by
      rcases eq_or_lt_of_le (hfeas.1 i).2.1.1 with h0 | hp
      · simp [← h0, hM0 i h0.symm]
      · simp [hp.ne', perspSq_of_pos hp]
    rw [phi1DObj_def, hp1, hm1] at hi; norm_cast at hi
  refine ⟨β, w, z, wM, wP, zM, zP, hfeas, hbox, hM0, hP0, fun β' w' z' wM' wP' zM' zP' hf' hb' ↦ ?_⟩
  by_cases hfin' : (∀ i, zM' i = 0 → wM' i = 0) ∧ (∀ i, zP' i = 0 → wP' i = 0)
  · rw [hobj_eq, hobj_real_sum β' w' z' wM' wP' zM' zP' (fun i ↦ (hf'.2.2.2.2 i).1)
      (fun i ↦ (hf'.2.2.2.2 i).2) (fun i ↦ (hf'.1 i).2.2.1) (fun i ↦ (hf'.1 i).2.1.1)
      hfin'.1 hfin'.2, EReal.coe_le_coe_iff]
    by_cases hball : |β' 0| ≤ rB
    · have hr_bd' := hres_bounds β' hball
      have hβ'_mem : β' ∈ K := by
        refine ⟨hball, fun i hl1 ↦ ?_, fun i hu0 ↦ ?_⟩
        · have hzP1 : zP' i = 1 := le_antisymm (hf'.1 i).2.2.2 (by linarith [(hb' i).2.2.1, hl1])
          have hzM0 : zM' i = 0 := by
            linarith [(hf'.1 i).2.1.1, (hf'.1 i).1.2, (hf'.2.2.2.2 i).1]
          have hband := hf'.2.2.2.1 i
          rw [(hf'.2.2.2.2 i).2, hfin'.1 i hzM0, sub_zero, hzP1, hzM0, sub_zero, sub_self,
            mul_zero, abs_nonpos_iff, sub_eq_zero] at hband
          have hwP_ge := (hf'.2.2.1 i).2; rw [hsqrt, hzP1, mul_one] at hwP_ge; linarith
        · have hzP0 : zP' i = 0 := le_antisymm (by linarith [(hb' i).2.2.2, hu0]) (hf'.1 i).2.2.1
          have hband := (abs_le.mp (hf'.2.2.2.1 i)).2
          rw [hsqrt, (hf'.2.2.2.2 i).2, hfin'.2 i hzP0, zero_sub, sub_neg_eq_add,
            hzP0, sub_zero] at hband
          nlinarith [(hf'.2.1 i).1, (hf'.1 i).2.1.1]
      have hterm_le : ∀ i : Fin n, term i (residual (erratum4X n) (erratum4y n) β' i) ≤
          (1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β' i - wP' i + wM' i) ^ 2 +
            (1 / 2 : ℝ) * (zM' i + zP' i) - (1 / 4 : ℝ) * (wP' i - wM' i) ^ 2 +
            (1 / 4 : ℝ) * (if zP' i = 0 then 0 else (wP' i) ^ 2 / zP' i) +
            (1 / 4 : ℝ) * (if zM' i = 0 then 0 else (wM' i) ^ 2 / zM' i) := fun i ↦ by
        have hzsum : zM' i + zP' i ≤ 1 := by linarith [(hf'.1 i).1.2, (hf'.2.2.2.2 i).1]
        have hq := (real_persp_quad_sub_nonneg_shared (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (hf'.1 i).2.1.1 (hf'.1 i).2.2.1 hzsum (hfin'.1 i) (hfin'.2 i)).1
        rcases (hb i).2.2.2.1 with hl0 | hl1 <;> rcases (hb i).2.2.2.2.1 with hu0 | hu1
        · have hzP0 : zP' i = 0 := le_antisymm (by linarith [(hb' i).2.2.2, hu0]) (hf'.1 i).2.2.1
          have hwP0 : wP' i = 0 := hfin'.2 i hzP0
          dsimp only [term]
          rw [ite_eq_right (by linarith [hl0]), ite_eq_left hu0]
          simp [hzP0, hwP0] at hq ⊢
          nlinarith [mul_nonneg (by linarith [(hr_bd' i).1] :
            0 ≤ residual (erratum4X n) (erratum4y n) β' i) (hf'.2.1 i).1,
            sq_nonneg (wM' i), (hf'.1 i).2.1.1]
        · dsimp only [term]
          rw [ite_eq_right (by linarith [hl0]), ite_eq_right (by linarith [hu1])]
          exact phiBar_real_lower (by norm_num) (by norm_num) (by norm_num)
            (hf'.1 i).2.1.1 (hf'.1 i).2.2.1 hzsum (hfin'.2 i) (hfin'.1 i)
        · exfalso; linarith [(hb i).2.2.2.2.2]
        · have hzP1 : zP' i = 1 := le_antisymm (hf'.1 i).2.2.2 (by linarith [(hb' i).2.2.1, hl1])
          have hzM0 : zM' i = 0 := by
            linarith [(hf'.1 i).2.1.1, (hf'.1 i).1.2, (hf'.2.2.2.2 i).1]
          dsimp only [term]; rw [ite_eq_left hl1, hzP1, hzM0, hfin'.1 i hzM0]
          simp only [zero_add, mul_one, div_one, sub_zero, add_zero, one_ne_zero, ↓reduceIte]
          nlinarith [sq_nonneg (residual (erratum4X n) (erratum4y n) β' i - wP' i)]
      exact (hβ_min hβ'_mem).trans
        (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hterm_le i))
    · have hrB_lt : rB < |β' 0| := not_le.mp hball
      have hnorm_ge : rB ^ 2 ≤ ‖β'‖ ^ 2 := by
        have hnorm : ‖β'‖ ^ 2 = |β' 0| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [sq]
        rw [hnorm]; exact pow_le_pow_left₀ (by dsimp [rB]; positivity) hrB_lt.le 2
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hlam_lb : (n : ℝ) / 2 ≤ (lam / 2) * ‖β'‖ ^ 2 := by
        have h1 : (n : ℝ) ≤ lam * rB ^ 2 := by
          have hlam_ge : 16 * (n : ℝ) ^ 4 ≤ lam := by dsimp [lam, tildeLam]; linarith
          calc (n : ℝ) ≤ (n : ℝ) ^ 2 := hn3
            _ = (16 * (n : ℝ) ^ 4) * rB ^ 2 := by dsimp [rB]; field_simp; norm_num
            _ ≤ lam * rB ^ 2 := mul_le_mul_of_nonneg_right hlam_ge (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left hnorm_ge (by positivity : 0 ≤ lam / 2)]
      have hsum_nn : 0 ≤ ∑ i : Fin n,
          ((1 / 2 : ℝ) * (residual (erratum4X n) (erratum4y n) β' i - wP' i + wM' i) ^ 2 +
            (1 / 2 : ℝ) * (zM' i + zP' i) - (1 / 4 : ℝ) * (wP' i - wM' i) ^ 2 +
            (1 / 4 : ℝ) * (if zP' i = 0 then 0 else (wP' i) ^ 2 / zP' i) +
            (1 / 4 : ℝ) * (if zM' i = 0 then 0 else (wM' i) ^ 2 / zM' i)) := by
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hzsum : zM' i + zP' i ≤ 1 := by linarith [(hf'.1 i).1.2, (hf'.2.2.2.2 i).1]
        have hq := (real_persp_quad_sub_nonneg_shared (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (hf'.1 i).2.1.1 (hf'.1 i).2.2.1 hzsum (hfin'.1 i) (hfin'.2 i)).1
        nlinarith [sq_nonneg (residual (erratum4X n) (erratum4y n) β' i - wP' i + wM' i),
          (hf'.1 i).2.1.1, (hf'.1 i).2.2.1, hq]
      have hg0_le : g 0 ≤ (n : ℝ) / 2 := by
        dsimp only [g, term]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add, residual_def, inner_rowVec_left, erratum4y, PiLp.zero_apply,
          Finset.sum_const_zero, sub_zero]
        have hphi1 : phiBar (1 / 2 : ℝ) (1 / 4) 1 ≤ 1 / 2 := by
          have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hle : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
          linarith [erratum4_phiBar_mid_eq (by norm_num : (3 / 4 : ℝ) ≤ 1) (by norm_num)]
        have h1 : ∀ i : Fin n, (if b.lP i = 1 then (1 / 2 : ℝ)
            else if b.uP i = 0 then (1 / 2 : ℝ) * 1 ^ 2 else phiBar (1 / 2) (1 / 4) 1) ≤
            (1 / 2 : ℝ) := fun i ↦ by split_ifs <;> linarith [hphi1]
        calc ∑ i : Fin n, (if b.lP i = 1 then (1 / 2 : ℝ)
              else if b.uP i = 0 then (1 / 2 : ℝ) * 1 ^ 2 else phiBar (1 / 2) (1 / 4) 1)
            ≤ ∑ _ : Fin n, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ h1 i
          _ = (n : ℝ) / 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h0_le : g β ≤ g 0 := hβ_min h0_mem; linarith
  · have htop : perspHAObj (erratum4X n) (erratum4y n) lam (1 / 2) d
        β' w' z' wM' wP' zM' zP' = ⊤ := by
      by_contra hnt
      exact hfin' (perspHAObj_ne_top_imp_zero (erratum4X n) (erratum4y n) lam (1 / 2) (by norm_num)
        hd_pos (fun i ↦ (hf'.1 i).1.1) hnt)
    rw [htop]; exact le_top

/-- Non-vacuity witness for `erratum4_bnb_exponential`: for every `n ≥ 1`, there exists an
optimal variable-dichotomy branch-and-bound tree `T` satisfying `IsOptimalBnBTree` on
`(erratum4X n, erratum4y n)` starting from `rootBox n`. -/
theorem erratum4_exists_optimalBnBTree (n : ℕ) [NeZero n] :
    let S : ℝ := ∑ i : Fin n, ((i : ℝ) + 1) ^ 2
    let tildeLam : ℝ := 16 * (n : ℝ) ^ 4
    let lam : ℝ := tildeLam + S
    let d : Fin n → ℝ := minEigWeight (erratum4X n) lam tildeLam
    ∃ T : BnBTree n,
      IsOptimalBnBTree (erratum4X n) (erratum4y n) lam (1 / 2) d T (rootBox n) := by
  classical
  intro S tildeLam lam d
  have hind : ∀ (k : ℕ) (b : NodeBox n),
      IsBinaryBox b → (∀ i, b.lM i = 0 ∧ b.uM i = 1) → unfixedPCount b = k →
      ∃ T : BnBTree n, IsOptimalBnBTree (erratum4X n) (erratum4y n) lam (1 / 2) d T b := by
    intro k; induction k with
    | zero =>
      intro b hb hlM hk
      obtain ⟨β, w, z, wM, wP, zM, zP, hfeas, hbox, hM0, hP0, hopt⟩ :=
        erratum4_exists_node_opt hb hlM
      have hnp := (erratum4_node_props hb hlM).2 hfeas hbox hM0 hP0 hopt
      have hzP_bin : IsBinaryVec zP := fun i ↦ by
        have hnot : ¬ (b.lP i = 0 ∧ b.uP i = 1) := fun hi ↦
          absurd (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
            (by change ¬ 0 < unfixedPCount b; omega)
        rcases (hb i).2.2.2.1 with hl0 | hl1 <;> rcases (hb i).2.2.2.2.1 with hu0 | hu1
        · exact Or.inl (le_antisymm (by linarith [(hbox i).2.2.2, hu0]) (hfeas.1 i).2.2.1)
        · exact absurd ⟨hl0, hu1⟩ hnot
        · exfalso; linarith [(hb i).2.2.2.2.2]
        · exact Or.inr (le_antisymm (hfeas.1 i).2.2.2 (by linarith [(hbox i).2.2.1, hl1]))
      exact ⟨.leaf b true, .leaf_true hfeas hbox (fun i ↦ Or.inl (hnp i).1) hzP_bin hM0 hP0 hopt⟩
    | succ k ih =>
      intro b hb hlM hk
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < unfixedPCount b by omega)
      have hunf : b.lP i₀ = 0 ∧ b.uP i₀ = 1 := (Finset.mem_filter.mp hi₀).2
      obtain ⟨l, hl⟩ := ih (fixZero b (i₀, true)) (hb.fixZero hunf)
        (fun i ↦ by rw [fixZero_true]; exact hlM i)
        (by have := unfixedPCount_fixZero_true hunf; omega)
      obtain ⟨r, hr⟩ := ih (fixOne b (i₀, true)) (hb.fixOne hunf)
        (fun i ↦ by rw [fixOne_true]; exact hlM i)
        (by have := unfixedPCount_fixOne_true hunf; omega)
      obtain ⟨β, w, z, wM, wP, zM, zP, hfeas, hbox, hM0, hP0, hopt⟩ :=
        erratum4_exists_node_opt hb hlM
      have hnp := (erratum4_node_props hb hlM).2 hfeas hbox hM0 hP0 hopt
      exact ⟨.branch b (i₀, true) l r,
        .branch hfeas hbox hM0 hP0 hopt ((hnp i₀).2 hunf) hunf hl hr⟩
  exact hind n (rootBox n) (isBinaryBox_rootBox n)
    (fun _ ↦ by rw [rootBox_def]; exact ⟨rfl, rfl⟩) (unfixedPCount_rootBox n)

attribute [nolint defsWithUnderscore] erratum4X erratum4y

end Papers.arxiv_2604_11584
