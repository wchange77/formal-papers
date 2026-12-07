module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples and Non-Vacuity Witnesses for Appendix Derivations

This module formalizes standard-Lean-axioms counterexamples and joint non-vacuity witnesses for
five intermediate derivation steps in `main.tex`
(`arXiv:2511.02329v1`):

1. **Claim 1 (`main.tex:513`)**: in Case 1 of Theorem A.1's proof, even when all standing and
   local hypotheses of Case 1 hold simultaneously (witnessed by `claim1_setup_nonvacuity_witness`),
   the unnormalized cone-coordinate bound $x^* - y^* z^* < -\sin \alpha^*$ fails when
   $\gamma_{ij}^*$ is nearly orthogonal to $\gamma_{ki}^*$
   (`claim1_cone_coord_bound_counterexample`).
2. **Equation (`eqn:gamma_diff`) (`main.tex:518`)**: the chordal-distance bound omits a factor of
   $\pi$ and asserts $\|\gamma - \gamma^*\| \le \tilde s^*$ for unit vectors, which fails on
   antipodal unit vectors (`eqn_gamma_diff_chordal_bound_counterexample`).
3. **Equation (`eq:lower`) (`main.tex:717`)**: the intermediate denominator step asserts
   $\frac{1}{2\sqrt{K(2+K)}} \le \frac{1}{1 + K + \sqrt{K(2+K)}}$ for all $K > 0$, which reverses
   the true inequality (`eq_lower_intermediate_step_counterexample`).
4. **Equation (`eq:lambdaN`) (`main.tex:698`)**: the asymptotic tail bound asserts
   $\exp\!\left(-\frac{2c_1}{3}\frac{x}{\log x}\right) < \exp\!\left(-\frac{c_1}{4} x\right)$
   for large $x$, which fails for all $x \ge e^{8/3}$ (`eq_lambdaN_exponent_counterexample`).
5. **Equations (`eq:order_p`), (`eq:lambdaN`), and Table 1 (`main.tex:654, 698, 728–735`)**:
   with the true single-edge Chernoff exponent $-\frac{c_1}{3\sqrt{\log n}} n p^2$ from
   `eq:lambdaij`, at $p = c_0 \sqrt{\log n / n}$ the $n^2$-pair union-bound term
   $n^2 \exp\!\left(-\frac{c_1}{3\sqrt{\log n}} n p^2\right)$ exceeds $1$ for arbitrarily large
   $n$ for every $c_0, c_1 > 0$ (`eq_order_p_union_bound_counterexample`); polynomial union-bound
   concentration holds in the sharp regime $p \ge c_0 n^{-1/2} (\log n)^{3/4}$
   (`taab_erdos_renyi_sample_complexity`).

## Main declarations

- `Papers.arxiv_2511_02329.claim1_setup_nonvacuity_witness`
- `Papers.arxiv_2511_02329.claim1_cone_coord_bound_counterexample`
- `Papers.arxiv_2511_02329.eqn_gamma_diff_chordal_bound_counterexample`
- `Papers.arxiv_2511_02329.eq_lower_intermediate_step_counterexample`
- `Papers.arxiv_2511_02329.eq_lambdaN_exponent_counterexample`
- `Papers.arxiv_2511_02329.eq_order_p_union_bound_counterexample`

## Source correspondence

Formalized from `main.tex` (`arXiv:2511.02329v1`), Appendix
"Proofs of theory" (`main.tex:513`, `main.tex:518`) and Appendix "Explanation of the Order of
Complexity for T-AAB in Table~\ref{tab:complexity}" (`main.tex:654`, `main.tex:698`,
`main.tex:717`, `main.tex:728–735`).

## Formalization Notes

Documents and refutes the five intermediate appendix derivation steps listed above (`main.tex:513`,
`main.tex:518`, `main.tex:654`, `main.tex:698`, `main.tex:717`, `main.tex:728–735`); see
`Papers/arxiv_2511_02329/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_02329

open Real WithLp
open scoped InnerProductSpace

private lemma euc3_norm_sq_eq (x y z : ℝ) :
    ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma euc3_inner_eq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪WithLp.toLp 2 (![x₁, y₁, z₁] : Fin 3 → ℝ),
      WithLp.toLp 2 (![x₂, y₂, z₂] : Fin 3 → ℝ)⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma euc3_norm_eq_one_of_sq {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := by
  nlinarith [norm_nonneg v]

private lemma angularCorruption_self_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) : angularCorruption u u = 0 := by
  have hne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  rw [angularCorruption_def, InnerProductGeometry.angle_self hne, zero_div]

private lemma angularCorruption_le_half_norm_sub {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    angularCorruption u v ≤ ‖u - v‖ / 2 := by
  rw [angularCorruption_def, InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hu hv]
  have h0 : 0 ≤ InnerProductGeometry.angle u v / 2 :=
    div_nonneg (InnerProductGeometry.angle_nonneg u v) zero_le_two
  have hpi : InnerProductGeometry.angle u v / 2 ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_pi u v) zero_le_two
  have hjordan : (2 / Real.pi) * (InnerProductGeometry.angle u v / 2) ≤
      Real.sin (InnerProductGeometry.angle u v / 2) :=
    Real.mul_le_sin h0 hpi
  have hdiv : InnerProductGeometry.angle u v / Real.pi =
      (2 / Real.pi) * (InnerProductGeometry.angle u v / 2) := by
    field_simp [Real.pi_ne_zero]
  linarith

private lemma stabilityConst_pi_div_six_eq :
    stabilityConst (Real.pi / 6) = 4 * (Real.sqrt 3 + 2 * Real.sqrt 2) := by
  rw [stabilityConst_def, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hsqrt : Real.sqrt (5 - 4 * (Real.sqrt 3 / 2) ^ 2) = Real.sqrt 2 := by
    congr 1
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linarith
  rw [hsqrt]
  ring

private lemma stabilityConst_pi_div_six_bounds :
    18 < stabilityConst (Real.pi / 6) ∧ stabilityConst (Real.pi / 6) < 20 := by
  rw [stabilityConst_pi_div_six_eq]
  have h3_lo : (17 / 10 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3_hi : Real.sqrt 3 < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2_lo : (7 / 5 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2_hi : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

private lemma exists_claim1_counterexample_tuple :
    ∃ (α αStar : ℝ)
      (γijStar γik γkj γikStar γkjStar : EuclideanSpace ℝ (Fin 3)),
      0 < α ∧ α < Real.pi / 2 ∧
      ‖γijStar‖ = 1 ∧ ‖γik‖ = 1 ∧ ‖γkj‖ = 1 ∧ ‖γikStar‖ = 1 ∧ ‖γkjStar‖ = 1 ∧
      γijStar ∈ aabConeSet (-γkjStar) (-γikStar) ∧
      α < InnerProductGeometry.angle γik (-γkj) ∧
      InnerProductGeometry.angle γik (-γkj) < Real.pi - α ∧
      max (angularCorruption γik γikStar) (angularCorruption (-γkj) (-γkjStar)) <
        1 / stabilityConst α ∧
      0 < ⟪γijStar, -γik⟫_ℝ - ⟪γijStar, -γkj⟫_ℝ * ⟪-γkj, -γik⟫_ℝ ∧
      0 < αStar ∧ αStar < Real.pi ∧
      Real.cos αStar = Real.cos α + 2 / stabilityConst α ∧
      ¬ (⟪γijStar, -γikStar⟫_ℝ - ⟪γijStar, -γkjStar⟫_ℝ * ⟪-γkjStar, -γikStar⟫_ℝ <
        -Real.sin αStar) := by
  let α : ℝ := Real.pi / 6
  let γikStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
  let γkjStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 0]
  let γijStar : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![-(1 / 100), -(Real.sqrt 9999 / 100), 0]
  let γik : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
  let γkj : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![-(3 / 100), -(Real.sqrt 9991 / 100), 0]
  let c : ℝ := Real.cos α + 2 / stabilityConst α
  let αStar : ℝ := Real.arccos c
  have hα_pos : 0 < α := by dsimp [α]; linarith [Real.pi_pos]
  have hα_lt : α < Real.pi / 2 := by dsimp [α]; linarith [Real.pi_pos]
  have hγijStar_norm : ‖γijStar‖ = 1 := by
    refine euc3_norm_eq_one_of_sq ?_
    rw [euc3_norm_sq_eq]
    have h9999 : Real.sqrt 9999 ^ 2 = 9999 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h9999]
    norm_num
  have hγik_norm : ‖γik‖ = 1 := by
    refine euc3_norm_eq_one_of_sq ?_
    rw [euc3_norm_sq_eq]
    norm_num
  have hγkj_norm : ‖γkj‖ = 1 := by
    refine euc3_norm_eq_one_of_sq ?_
    rw [euc3_norm_sq_eq]
    have h9991 : Real.sqrt 9991 ^ 2 = 9991 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h9991]
    norm_num
  have hγikStar_norm : ‖γikStar‖ = 1 := hγik_norm
  have hγkjStar_norm : ‖γkjStar‖ = 1 := by
    refine euc3_norm_eq_one_of_sq ?_
    rw [euc3_norm_sq_eq]
    norm_num
  have hneg_kjStar : -γkjStar = WithLp.toLp 2 ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [γkjStar]
  have hneg_ikStar : -γikStar = WithLp.toLp 2 ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [γikStar]
  have hneg_kj : -γkj = WithLp.toLp 2 ![3 / 100, Real.sqrt 9991 / 100, 0] := by
    ext i; fin_cases i <;> simp [γkj]
  have hneg_ik : -γik = WithLp.toLp 2 ![1, 0, 0] := hneg_ikStar
  have hcone : γijStar ∈ aabConeSet (-γkjStar) (-γikStar) := by
    rw [mem_aabConeSet_iff]
    refine ⟨hγijStar_norm, 100, Real.sqrt 9999, 1, by norm_num,
      Real.sqrt_pos.mpr (by norm_num), by norm_num, ?_⟩
    rw [hneg_kjStar, hneg_ikStar]
    ext i
    fin_cases i <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp [γijStar]
    ring
  have hneg_kj_norm : ‖-γkj‖ = 1 := by rw [norm_neg, hγkj_norm]
  have hneg_kjStar_norm : ‖-γkjStar‖ = 1 := by rw [norm_neg, hγkjStar_norm]
  have hinner_ik_jk : ⟪γik, -γkj⟫_ℝ = -(3 / 100) := by
    rw [hneg_kj, euc3_inner_eq]
    ring
  have hcos_ik_jk : Real.cos (InnerProductGeometry.angle γik (-γkj)) = -(3 / 100) := by
    rw [InnerProductGeometry.cos_angle, hγik_norm, hneg_kj_norm, mul_one, div_one, hinner_ik_jk]
  have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hθ_lo : α < InnerProductGeometry.angle γik (-γkj) := by
    have hcos_lt : Real.cos (InnerProductGeometry.angle γik (-γkj)) < Real.cos α := by
      rw [hcos_ik_jk]
      dsimp [α]
      rw [Real.cos_pi_div_six]
      linarith
    have hα_mem : α ∈ Set.Icc 0 Real.pi :=
      ⟨hα_pos.le, by dsimp [α]; linarith [Real.pi_pos]⟩
    have hang_mem : InnerProductGeometry.angle γik (-γkj) ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    exact (Real.strictAntiOn_cos.lt_iff_gt hang_mem hα_mem).mp hcos_lt
  have hθ_hi : InnerProductGeometry.angle γik (-γkj) < Real.pi - α := by
    have hcos_lt : Real.cos (Real.pi - α) < Real.cos (InnerProductGeometry.angle γik (-γkj)) := by
      rw [Real.cos_pi_sub, hcos_ik_jk]
      dsimp [α]
      rw [Real.cos_pi_div_six]
      linarith
    have hang_mem : InnerProductGeometry.angle γik (-γkj) ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hpi_mem : Real.pi - α ∈ Set.Icc 0 Real.pi :=
      ⟨by dsimp [α]; linarith [Real.pi_pos], by dsimp [α]; linarith [Real.pi_pos]⟩
    exact (Real.strictAntiOn_cos.lt_iff_gt hpi_mem hang_mem).mp hcos_lt
  obtain ⟨hC_lo, hC_hi⟩ := stabilityConst_pi_div_six_bounds
  have hC_pos : 0 < stabilityConst α := by dsimp [α]; linarith
  have hcorr1 : angularCorruption γik γikStar = 0 :=
    angularCorruption_self_of_norm_eq_one hγik_norm
  have hcorr2 : angularCorruption (-γkj) (-γkjStar) < 1 / stabilityConst α := by
    have hsub : -γkj - -γkjStar =
        WithLp.toLp 2 ![3 / 100, Real.sqrt 9991 / 100 - 1, 0] := by
      rw [hneg_kj, hneg_kjStar]
      ext i
      fin_cases i <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp
    have h9991_lo : (999 / 10 : ℝ) < Real.sqrt 9991 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h9991_sq : Real.sqrt 9991 ^ 2 = 9991 := Real.sq_sqrt (by norm_num)
    have hnorm_sq : ‖-γkj - -γkjStar‖ ^ 2 = 2 - 2 * Real.sqrt 9991 / 100 := by
      rw [hsub, euc3_norm_sq_eq]
      ring_nf
      rw [h9991_sq]
      ring
    have hnorm_lt : ‖-γkj - -γkjStar‖ < 1 / 20 := by
      have hsq_lt : ‖-γkj - -γkjStar‖ ^ 2 < (1 / 20 : ℝ) ^ 2 := by
        rw [hnorm_sq]
        linarith
      nlinarith [norm_nonneg (-γkj - -γkjStar)]
    have hle := angularCorruption_le_half_norm_sub hneg_kj_norm hneg_kjStar_norm
    have hinv : (1 / 20 : ℝ) < 1 / stabilityConst α :=
      one_div_lt_one_div_of_lt hC_pos (by dsimp [α]; exact hC_hi)
    linarith
  have hcorr_max :
      max (angularCorruption γik γikStar) (angularCorruption (-γkj) (-γkjStar)) <
        1 / stabilityConst α := by
    rw [hcorr1, max_lt_iff]
    exact ⟨div_pos one_pos hC_pos, hcorr2⟩
  have hcase1 : 0 < ⟪γijStar, -γik⟫_ℝ - ⟪γijStar, -γkj⟫_ℝ * ⟪-γkj, -γik⟫_ℝ := by
    rw [hneg_ik, hneg_kj]
    have hx : ⟪γijStar, WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫_ℝ = -(1 / 100) := by
      rw [euc3_inner_eq]; ring
    have hy : ⟪γijStar, WithLp.toLp 2 (![3 / 100, Real.sqrt 9991 / 100, 0] : Fin 3 → ℝ)⟫_ℝ =
        -(3 + Real.sqrt 9999 * Real.sqrt 9991) / 10000 := by
      rw [euc3_inner_eq]; ring
    have hz : ⟪WithLp.toLp 2 (![3 / 100, Real.sqrt 9991 / 100, 0] : Fin 3 → ℝ),
        WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫_ℝ = 3 / 100 := by
      rw [euc3_inner_eq]; ring
    rw [hx, hy, hz]
    have hprod_gt : (9991 : ℝ) < Real.sqrt 9999 * Real.sqrt 9991 := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have h3_hi : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc_pos : 0 < c := by
    dsimp [c, α]
    rw [Real.cos_pi_div_six]
    have hdiv_pos : 0 < 2 / stabilityConst (Real.pi / 6) := by positivity
    linarith
  have hc_lt : c < 71 / 72 := by
    dsimp [c, α]
    rw [Real.cos_pi_div_six]
    have hdiv_lt : 2 / stabilityConst (Real.pi / 6) < 1 / 9 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hc_lt_one : c < 1 := by linarith
  have hαStar_pos : 0 < αStar := Real.arccos_pos.mpr hc_lt_one
  have hαStar_lt : αStar < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos_αStar : Real.cos αStar = c := Real.cos_arccos (by linarith) hc_lt_one.le
  have hsin_αStar_gt : (1 / 100 : ℝ) < Real.sin αStar := by
    rw [Real.sin_arccos]
    have hsq : (1 / 100 : ℝ) ^ 2 < 1 - c ^ 2 := by nlinarith
    exact Real.lt_sqrt_of_sq_lt hsq
  have hcoordStar :
      ⟪γijStar, -γikStar⟫_ℝ - ⟪γijStar, -γkjStar⟫_ℝ * ⟪-γkjStar, -γikStar⟫_ℝ = -(1 / 100) := by
    rw [hneg_ikStar, hneg_kjStar]
    have hx : ⟪γijStar, WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫_ℝ = -(1 / 100) := by
      rw [euc3_inner_eq]; ring
    have hy : ⟪γijStar, WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ)⟫_ℝ = -(Real.sqrt 9999 / 100) := by
      rw [euc3_inner_eq]; ring
    have hz : ⟪WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ),
        WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫_ℝ = 0 := by
      rw [euc3_inner_eq]; ring
    rw [hx, hy, hz]
    ring
  refine ⟨α, αStar, γijStar, γik, γkj, γikStar, γkjStar, hα_pos, hα_lt,
    hγijStar_norm, hγik_norm, hγkj_norm, hγikStar_norm, hγkjStar_norm,
    hcone, hθ_lo, hθ_hi, hcorr_max, hcase1, hαStar_pos, hαStar_lt, hcos_αStar, ?_⟩
  rw [hcoordStar]
  linarith

/-- Non-vacuity witness for Claim 1 (`main.tex:513`): all standing and local hypotheses of
Case 1 in Theorem A.1's proof are jointly satisfiable on unit vectors in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem claim1_setup_nonvacuity_witness :
    ∃ (α αStar : ℝ)
      (γijStar γik γkj γikStar γkjStar : EuclideanSpace ℝ (Fin 3)),
      0 < α ∧ α < Real.pi / 2 ∧
      ‖γijStar‖ = 1 ∧ ‖γik‖ = 1 ∧ ‖γkj‖ = 1 ∧ ‖γikStar‖ = 1 ∧ ‖γkjStar‖ = 1 ∧
      γijStar ∈ aabConeSet (-γkjStar) (-γikStar) ∧
      α < InnerProductGeometry.angle γik (-γkj) ∧
      InnerProductGeometry.angle γik (-γkj) < Real.pi - α ∧
      max (angularCorruption γik γikStar) (angularCorruption (-γkj) (-γkjStar)) <
        1 / stabilityConst α ∧
      0 < ⟪γijStar, -γik⟫_ℝ - ⟪γijStar, -γkj⟫_ℝ * ⟪-γkj, -γik⟫_ℝ ∧
      0 < αStar ∧ αStar < Real.pi ∧
      Real.cos αStar = Real.cos α + 2 / stabilityConst α := by
  obtain ⟨α, αStar, γijStar, γik, γkj, γikStar, γkjStar,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ :=
    exists_claim1_counterexample_tuple
  exact ⟨α, αStar, γijStar, γik, γkj, γikStar, γkjStar,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- Counterexample refuting Claim 1 (`main.tex:513`): even under all standing and Case 1
hypotheses of Theorem A.1's proof, the unnormalized cone-coordinate inequality
`⟪γijStar, -γikStar⟫_ℝ - ⟪γijStar, -γkjStar⟫_ℝ * ⟪-γkjStar, -γikStar⟫_ℝ < -Real.sin αStar`
is false. -/
theorem claim1_cone_coord_bound_counterexample :
    ¬ (∀ (α αStar : ℝ)
      (γijStar γik γkj γikStar γkjStar : EuclideanSpace ℝ (Fin 3)),
      0 < α → α < Real.pi / 2 →
      ‖γijStar‖ = 1 → ‖γik‖ = 1 → ‖γkj‖ = 1 → ‖γikStar‖ = 1 → ‖γkjStar‖ = 1 →
      γijStar ∈ aabConeSet (-γkjStar) (-γikStar) →
      α < InnerProductGeometry.angle γik (-γkj) →
      InnerProductGeometry.angle γik (-γkj) < Real.pi - α →
      max (angularCorruption γik γikStar) (angularCorruption (-γkj) (-γkjStar)) <
        1 / stabilityConst α →
      0 < ⟪γijStar, -γik⟫_ℝ - ⟪γijStar, -γkj⟫_ℝ * ⟪-γkj, -γik⟫_ℝ →
      0 < αStar → αStar < Real.pi →
      Real.cos αStar = Real.cos α + 2 / stabilityConst α →
      ⟪γijStar, -γikStar⟫_ℝ - ⟪γijStar, -γkjStar⟫_ℝ * ⟪-γkjStar, -γikStar⟫_ℝ <
        -Real.sin αStar) := by
  intro hall
  obtain ⟨α, αStar, γijStar, γik, γkj, γikStar, γkjStar,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hnot⟩ :=
    exists_claim1_counterexample_tuple
  exact hnot (hall α αStar γijStar γik γkj γikStar γkjStar
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)

/-- Counterexample refuting Eq. (`eqn:gamma_diff`) (`main.tex:518`), which omits $\pi$ and
asserts `‖γ - γStar‖ ≤ angularCorruption γ γStar` for unit vectors (`γ = ![1, 0, 0]`,
`γStar = ![-1, 0, 0]` yields `2 ≤ 1`). -/
theorem eqn_gamma_diff_chordal_bound_counterexample :
    ¬ (∀ γ γStar : EuclideanSpace ℝ (Fin 3),
      ‖γ‖ = 1 → ‖γStar‖ = 1 → ‖γ - γStar‖ ≤ angularCorruption γ γStar) := by
  intro hall
  let γ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hγ : ‖γ‖ = 1 := euc3_norm_eq_one_of_sq (by rw [euc3_norm_sq_eq]; norm_num)
  have hnegγ : ‖-γ‖ = 1 := by rw [norm_neg, hγ]
  have hle := hall γ (-γ) hγ hnegγ
  have hsub : γ - -γ = WithLp.toLp 2 ![2, 0, 0] := by
    ext i
    fin_cases i <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp [γ]
    norm_num
  have hnorm_sub : ‖γ - -γ‖ = 2 := by
    have hsq : ‖γ - -γ‖ ^ 2 = 2 ^ 2 := by
      rw [hsub, euc3_norm_sq_eq]
      norm_num
    nlinarith [norm_nonneg (γ - -γ)]
  have hne : γ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hγ; norm_num at hγ
  have hcorr : angularCorruption γ (-γ) = 1 := by
    rw [angularCorruption_def, InnerProductGeometry.angle_neg_right,
      InnerProductGeometry.angle_self hne, sub_zero, div_self Real.pi_ne_zero]
  linarith

/-- Counterexample refuting the intermediate inequality in Eq. (`eq:lower`) (`main.tex:717`):
`¬ (∀ K : ℝ, 0 < K → 1 / (2 * Real.sqrt (K * (2 + K))) ≤ 1 / (1 + K + Real.sqrt (K * (2 + K))))`
(witness `K = 1`). -/
theorem eq_lower_intermediate_step_counterexample :
    ¬ (∀ K : ℝ, 0 < K →
      1 / (2 * Real.sqrt (K * (2 + K))) ≤ 1 / (1 + K + Real.sqrt (K * (2 + K)))) := by
  intro hall
  have hle := hall 1 one_pos
  have hsimp : (1 : ℝ) * (2 + 1) = 3 := by norm_num
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [hsimp, h11] at hle
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlt : 1 / (2 + Real.sqrt 3) < 1 / (2 * Real.sqrt 3) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  linarith

/-- Counterexample refuting the asymptotic exponent inequality in Eq. (`eq:lambdaN`)
(`main.tex:698`): for `c₁ = 1` and `x = Real.exp 3`,
`Real.exp (-(2 * c₁ / 3) * (x / Real.log x)) < Real.exp (-(c₁ / 4) * x)` fails. -/
theorem eq_lambdaN_exponent_counterexample :
    ¬ (∀ c₁ x : ℝ, 0 < c₁ → 2 < x →
      Real.exp (-(2 * c₁ / 3) * (x / Real.log x)) < Real.exp (-(c₁ / 4) * x)) := by
  intro hall
  have hexp_gt : 2 < Real.exp 3 := by
    have h1 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 < Real.exp 3 := Real.exp_lt_exp.mpr (by norm_num)
    exact h1.trans h2
  have hlt := hall 1 (Real.exp 3) one_pos hexp_gt
  rw [Real.exp_lt_exp, Real.log_exp] at hlt
  have hexp_pos : 0 < Real.exp 3 := Real.exp_pos 3
  nlinarith

/-- Counterexample refuting the Appendix Section B / Table 1 union-bound decay at
`p = c₀ * Real.sqrt (Real.log n / n)` (`eq:order_p`, `main.tex:654, 698, 728–735`): with the
true single-edge Chernoff exponent `-(c₁ / (3 * Real.sqrt (Real.log n))) * (n * p ^ 2)` from
`eq:lambdaij` (`badCycleRatio_tail_le`), for any `c₀ > 0` and `c₁ > 0` there is no threshold `N`
beyond which the `n ^ 2`-pair union-bound term stays below `1` (witnessed at `n = 2 ^ (m ^ 2)`
for large `m`). -/
theorem eq_order_p_union_bound_counterexample :
    ¬ (∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let p : ℝ := c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      (n : ℝ) ^ 2 *
        Real.exp (-(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) * ((n : ℝ) * p ^ 2)) < 1) := by
  intro ⟨c₀, c₁, hc0, hc1, N, hN⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (c₁ * c₀ ^ 2)
  let m : ℕ := N + k + 2
  let n : ℕ := 2 ^ (m ^ 2)
  have hm_ge_two : 2 ≤ m := by omega
  have hm_le_sq : m ≤ m ^ 2 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm_sq_lt_n : m ^ 2 < n := Nat.lt_two_pow_self
  have hN_le_n : N ≤ n := by omega
  have hlt := hN n hN_le_n
  dsimp only at hlt
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (m ^ 2) := by
    dsimp [n]
    push_cast
    rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_cast]; positivity
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog_n_eq : Real.log (n : ℝ) = (m : ℝ) ^ 2 * Real.log 2 := by
    rw [hn_cast, Real.log_pow]
    push_cast
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by
    rw [hlog_n_eq]
    exact mul_pos (sq_pos_of_pos hm_pos) hlog2_pos
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  have hsqrt_log2_lt : Real.sqrt (Real.log 2) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by simpa using hlog2_lt)
  have hsqrt_log_n_eq : Real.sqrt (Real.log (n : ℝ)) = (m : ℝ) * Real.sqrt (Real.log 2) := by
    rw [hlog_n_eq, Real.sqrt_mul (sq_nonneg (m : ℝ)), Real.sqrt_sq hm_pos.le]
  have hp_sq : (n : ℝ) * (c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 =
      c₀ ^ 2 * ((m : ℝ) ^ 2 * Real.log 2) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_n_pos.le hn_pos.le), hlog_n_eq]
    field_simp [hn_pos.ne']
  have hexp_arg :
      -(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) *
          ((n : ℝ) * (c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2) =
        -(c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ) := by
    rw [hp_sq, hsqrt_log_n_eq]
    calc -(c₁ / (3 * ((m : ℝ) * Real.sqrt (Real.log 2)))) *
          (c₀ ^ 2 * ((m : ℝ) ^ 2 * Real.log 2))
        = -(c₁ / (3 * ((m : ℝ) * Real.sqrt (Real.log 2)))) *
            (c₀ ^ 2 * ((m : ℝ) ^ 2 * Real.sqrt (Real.log 2) ^ 2)) := by
          rw [Real.sq_sqrt hlog2_pos.le]
      _ = -(c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ) := by
          field_simp [hm_pos.ne', hsqrt_log2_pos.ne']
  have hn_sq_exp : (n : ℝ) ^ 2 = Real.exp (2 * ((m : ℝ) ^ 2 * Real.log 2)) := by
    rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul, Nat.cast_ofNat, hlog_n_eq]
  have hprod_exp :
      (n : ℝ) ^ 2 *
          Real.exp (-(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) *
            ((n : ℝ) * (c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2)) =
        Real.exp (2 * ((m : ℝ) ^ 2 * Real.log 2) +
          -(c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ)) := by
    rw [hn_sq_exp, hexp_arg, ← Real.exp_add]
  have hk_lt_m : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < m)
  have hcoeff_lt : c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3 < (m : ℝ) := by
    have hprod_pos : 0 < c₁ * c₀ ^ 2 := mul_pos hc1 (sq_pos_of_pos hc0)
    have h1 : c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) < c₁ * c₀ ^ 2 := by
      simpa using mul_lt_mul_of_pos_left hsqrt_log2_lt hprod_pos
    linarith
  have hlin_le : (c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hcoeff_lt.le hm_pos.le
  have hquad_le : (m : ℝ) * (m : ℝ) ≤ 2 * ((m : ℝ) ^ 2 * Real.log 2) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    have h2 : (m : ℝ) ^ 2 * 1 ≤ (m : ℝ) ^ 2 * (2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ))
    linarith
  have harg_nonneg :
      0 ≤ 2 * ((m : ℝ) ^ 2 * Real.log 2) +
        -(c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ) := by
    linarith
  have hone_le :
      (1 : ℝ) ≤
        (n : ℝ) ^ 2 *
          Real.exp (-(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) *
            ((n : ℝ) * (c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2)) := by
    rw [hprod_exp]
    exact Real.one_le_exp harg_nonneg
  linarith

end Papers.arxiv_2511_02329

end
