module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ery Arias-Castro, Jue Wang, "RANSAC
   Algorithms for Subspace Recovery and Subspace Clustering", arXiv:1711.11220v5,
   https://arxiv.org/abs/1711.11220. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_11220.Defs
import Papers.arxiv_1711_11220.RansacRecovery
import Papers.arxiv_1711_11220.HardtMoitraRecovery
import Papers.arxiv_1711_11220.HardtMoitraConstBound
import Papers.arxiv_1711_11220.SubspaceClustering
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Counterexamples and Non-Vacuity Witnesses

Machine-checked counterexamples for the compiled-statement discrepancies in Arias-Castro and Wang,
*RANSAC Algorithms for Subspace Recovery and Subspace Clustering* (`arXiv:1711.11220v5`), together
with joint non-vacuity witnesses showing that the standing assumptions and repaired theorems are
non-trivially inhabited on genuine Euclidean point configurations.

## Main declarations

- `withoutReplacement_worstCase_typo_counterexample`: Refutes the literal worst-case formula
  $\binom{n}{d+1} - \binom{n}{d+1} + 1 = 1$ in Remark 2 (`paper-v5.tex:189`)
  and confirms the sharp bound $\binom{n}{d+1} - \binom{m}{d+1} + 1$.
- `hardtMoitra_corollary_zero_dim_counterexample`: Refutes the literal statement of
  Corollary 1 to Proposition 2 (`paper-v5.tex:227-229`) and the `1 / (2 p² n)`
  bound (`paper-v5.tex:223`) without `1 ≤ d`, exhibiting a valid instance at `d = 0`, `m = 0`
  where `n > p`, `m / n ≥ d / p`, `d / p ≤ τ`, and `p / n ≤ τ` all hold for any `τ ∈ (0, 1)`,
  yet `hardtMoitraRecoveryProb n 0 p 0 = 0`.
- `unknownDim_zero_dim_degenerate_pair`: Edge-case witness for Remark 3
  (`paper-v5.tex:192-194`) when `d = 0`, `m ≥ 1`.
- `nonvacuous_subspaceRecoverySetting`: Concrete non-degenerate `IsSubspaceRecoverySetting`
  witness in `ℝ^4` with a `2`-dimensional subspace `L` and `m = 4` inliers out of `n = 6` points.
- `nonvacuous_subspaceClusteringSetting`, `nonvacuous_hardtMoitraClustering_params`: Concrete
  non-degenerate `IsSubspaceClusteringSetting` witnesses in `ℝ^3` with `K = 2` distinct
  `1`-dimensional subspaces, `m = 2` inliers each, and `4` outliers `(1, t, t²)` (`n = 8`).

## Source correspondence

- Section 2.1 (`paper-v5.tex:189`, Remark 2):
  `withoutReplacement_worstCase_typo_counterexample`.
- Section 2.1 (`paper-v5.tex:192-194`, Remark 3):
  `unknownDim_zero_dim_degenerate_pair`.
- Section 2.2 (`paper-v5.tex:223, 227-229`, Corollary 1 to Proposition 2):
  `hardtMoitra_corollary_zero_dim_counterexample`.
- Non-vacuity checks for Sections 1–3: `nonvacuous_subspaceRecoverySetting`,
  `nonvacuous_subspaceClusteringSetting`, `nonvacuous_hardtMoitraClustering_params`.
-/

public section

noncomputable section

namespace Papers.arxiv_1711_11220

open MeasureTheory ProbabilityTheory TauCeti.Probability

private def basisVec (p : ℕ) (k : Fin p) : EuclideanSpace ℝ (Fin p) :=
  EuclideanSpace.single k (1 : ℝ)

private lemma basisVec_apply (p : ℕ) (k j : Fin p) :
    basisVec p k j = if j = k then 1 else 0 := by
  simp [basisVec, eq_comm]

private lemma linearIndependent_basisVec {p m : ℕ} {f : Fin m → Fin p}
    (hf : Function.Injective f) : LinearIndependent ℝ (fun i : Fin m ↦ basisVec p (f i)) := by
  have hb : Orthonormal ℝ (fun k : Fin p ↦ basisVec p k) := by
    simpa [basisVec] using (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p))
  exact hb.linearIndependent.comp f hf

private lemma sum_apply_eq_coord {n p : ℕ} {s : Finset (Fin n)}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {g : s → ℝ} (hg : ∑ i : s, g i • x i.1 = 0) (j : Fin p) :
    ∑ i : s, g i * x i.1 j = 0 := by
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) hg
  simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hj

/-- Counterexample to the literal worst-case bound `choose n (d + 1) - choose n (d + 1) + 1 = 1`
in Remark 2 (`paper-v5.tex:189`): taking `p = 3`, `d = 1`, `m = 2`, `n = 4`
gives a valid general-position subspace recovery instance with `choose n (d + 1) = 6`,
`choose m (d + 1) = 1`, and a sequence of `6 - 1 + 1 = 6` distinct `(d + 1)`-subsets whose first
`5` draws are linearly independent (not `1`). -/
theorem withoutReplacement_worstCase_typo_counterexample :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (inliers : Finset (Fin 4)),
      IsSubspaceRecoverySetting x L inliers 1 2 ∧
      (4 : ℕ).choose 2 - (4 : ℕ).choose 2 + 1 = 1 ∧
      (4 : ℕ).choose 2 - (2 : ℕ).choose 2 + 1 = 6 ∧
      ∃ seq : Fin 6 → Finset (Fin 4),
        Function.Injective seq ∧
        (∀ i, (seq i).card = 2) ∧
        ∀ i : Fin 6, i.val < 5 → ¬ IsTupleLinearlyDependent x (seq i) := by
  let e0 := basisVec 3 0
  let e1 := basisVec 3 1
  let e2 := basisVec 3 2
  let x : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![e0, (2 : ℝ) • e0, e1, e2]
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e0}
  let inliers : Finset (Fin 4) := {0, 1}
  have hx0_eval : ∀ k : Fin 4, x k 0 = ![1, 2, 0, 0] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, basisVec_apply]
  have hx1_eval : ∀ k : Fin 4, x k 1 = ![0, 0, 1, 0] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, basisVec_apply]
  have hx2_eval : ∀ k : Fin 4, x k 2 = ![0, 0, 0, 1] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, basisVec_apply]
  have hset : IsSubspaceRecoverySetting x L inliers 1 2 := by
    rw [isSubspaceRecoverySetting_iff]
    refine ⟨?_, by decide, ?_, ?_⟩
    · have hli0 : LinearIndependent ℝ (fun _ : Fin 1 ↦ e0) := by
        simpa [e0] using linearIndependent_basisVec (f := fun _ : Fin 1 ↦ (0 : Fin 3))
          (fun a b _ ↦ Subsingleton.elim a b)
      have hsp : Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e0)) = L := by
        simp [L]
      rw [← hsp, finrank_span_eq_card hli0]
      simp
    · intro i
      fin_cases i
      · simp [inliers, x, L]
      · simp [inliers, x, L, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))]
      · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
        have hspan : x 2 ∈ Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 3))) := h
        rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
        simp [x, e0, e1, basisVec_apply] at h1
      · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
        have hspan : x 3 ∈ Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 3))) := h
        rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
        simp [x, e0, e2, basisVec_apply] at h2
    · intro s _ hsd
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hc0 := sum_apply_eq_coord hg 0
      have hc1 := sum_apply_eq_coord hg 1
      have hc2 := sum_apply_eq_coord hg 2
      let c (k : Fin 4) : ℝ := if hk : k ∈ s then g ⟨k, hk⟩ else 0
      have hsum_split : ∀ f : Fin 4 → ℝ, ∑ i : s, g i * f i.1 =
          c 0 * f 0 + c 1 * f 1 + c 2 * f 2 + c 3 * f 3 := by
        intro f
        have hbi : ∑ i : s, g i * f i.1 = ∑ k ∈ s, c k * f k := by
          rw [← Finset.sum_coe_sort s (fun k ↦ c k * f k)]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [c, i.2]
        have hsub_sum : ∑ k ∈ s, c k * f k = ∑ k : Fin 4, c k * f k :=
          Finset.sum_subset (Finset.subset_univ s) (fun k _ hks ↦ by simp [c, hks])
        rw [hbi, hsub_sum, Fin.sum_univ_four]
      have h0 : c 0 + 2 * c 1 = 0 := by
        have h := hsum_split (fun k ↦ x k 0)
        rw [hc0] at h
        have hv : ∀ k : Fin 4, x k 0 = ![1, 2, 0, 0] k := hx0_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h2 : c 2 = 0 := by
        have h := hsum_split (fun k ↦ x k 1)
        rw [hc1] at h
        have hv : ∀ k : Fin 4, x k 1 = ![0, 0, 1, 0] k := hx1_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h3 : c 3 = 0 := by
        have h := hsum_split (fun k ↦ x k 2)
        rw [hc2] at h
        have hv : ∀ k : Fin 4, x k 2 = ![0, 0, 0, 1] k := hx2_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have hnot01 : ¬ ((0 : Fin 4) ∈ s ∧ (1 : Fin 4) ∈ s) := by
        rintro ⟨h0m, h1m⟩
        have hsub : ({0, 1} : Finset (Fin 4)) ⊆ s ∩ inliers := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [inliers, h0m, h1m]
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_pair (by decide : (0 : Fin 4) ≠ 1)] at hle
        omega
      have hc01 : c 0 = 0 ∧ c 1 = 0 := by
        by_cases hm0 : (0 : Fin 4) ∈ s
        · have hm1 : (1 : Fin 4) ∉ s := fun h1m ↦ hnot01 ⟨hm0, h1m⟩
          have hc1_zero : c 1 = 0 := by simp [c, hm1]
          exact ⟨by linarith, hc1_zero⟩
        · have hc0_zero : c 0 = 0 := by simp [c, hm0]
          exact ⟨hc0_zero, by linarith⟩
      intro ⟨k, hk⟩
      have hck : c k = g ⟨k, hk⟩ := by simp [c, hk]
      rw [← hck]
      fin_cases k
      · exact hc01.1
      · exact hc01.2
      · exact h2
      · exact h3
  obtain ⟨seq, hinj, hcard, hdep⟩ := withoutReplacement_worstCase_sharp hset (by decide) (by decide)
  refine ⟨x, L, inliers, hset, by decide, by decide, seq, hinj, hcard, fun i hi ↦ ?_⟩
  rw [hdep i]
  have hval : (4 : ℕ).choose (1 + 1) - (2 : ℕ).choose (1 + 1) = 5 := by decide
  intro heq
  have := heq.trans hval
  omega

/-- Counterexample to the literal Corollary 1 to Proposition 2
(`paper-v5.tex:227-229`) and the `1 / (2 p² n)` bound (`paper-v5.tex:223`) without `1 ≤ d`: for any
`τ ∈ (0, 1)`, taking `p = 2` and `n = ⌈2 / τ⌉ + 3`, `d = 0`, `m = 0` yields a valid general-position
subspace recovery instance where `n > p`, `m / n ≥ d / p`, `d / p ≤ τ`, and `p / n ≤ τ`, yet
`hardtMoitraRecoveryProb n 0 p 0 = 0` (so no positive lower bound holds). -/
theorem hardtMoitra_corollary_zero_dim_counterexample {τ : ℝ} (hτ0 : 0 < τ) (_hτ1 : τ < 1) :
    ∃ (n p d m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin p))
      (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (inliers : Finset (Fin n)),
      IsSubspaceRecoverySetting x L inliers d m ∧
      p < n ∧
      (d : ℝ) / (p : ℝ) ≤ (m : ℝ) / (n : ℝ) ∧
      (d : ℝ) / (p : ℝ) ≤ τ ∧
      (p : ℝ) / (n : ℝ) ≤ τ ∧
      hardtMoitraRecoveryProb n m p d = 0 := by
  let N : ℕ := Nat.ceil (2 / τ) + 3
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2τ_le : 2 / τ ≤ (N : ℝ) := (Nat.le_ceil (2 / τ)).trans (by exact_mod_cast (by omega :
    Nat.ceil (2 / τ) ≤ N))
  have h2N_le_τ : (2 : ℝ) / (N : ℝ) ≤ τ := by
    rw [div_le_iff₀ hN_pos]
    have hmul : 2 ≤ τ * (N : ℝ) := (div_le_iff₀' hτ0).mp h2τ_le
    linarith
  have h2_lt_N : 2 < N := by omega
  let x : Fin N → EuclideanSpace ℝ (Fin 2) := fun i ↦
    basisVec 2 0 + ((i.val : ℝ) + 1) • basisVec 2 1
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
  let inliers : Finset (Fin N) := ∅
  have hx0_eval : ∀ i : Fin N, x i 0 = 1 := fun i ↦ by
    simp [x, basisVec_apply]
  have hx1_eval : ∀ i : Fin N, x i 1 = (i.val : ℝ) + 1 := fun i ↦ by
    simp [x, basisVec_apply]
  have hset : IsSubspaceRecoverySetting x L inliers 0 0 := by
    rw [isSubspaceRecoverySetting_iff]
    refine ⟨by simp [L], rfl, ?_, ?_⟩
    · intro i
      simp only [inliers, Finset.notMem_empty, false_iff, L, Submodule.mem_bot]
      intro hx0
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx0
      rw [hx0_eval] at h0
      simp at h0
    · intro s hsp _
      rw [Fintype.linearIndependent_iff]
      intro g hg a
      have hc0 : ∑ i : s, g i = 0 := by
        simpa [hx0_eval] using sum_apply_eq_coord hg 0
      have hc1 : ∑ i : s, g i * ((i.1.val : ℝ) + 1) = 0 := by
        simpa [hx1_eval] using sum_apply_eq_coord hg 1
      have hcard_cases : s.card = 1 ∨ s.card = 2 := by
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a.1, a.2⟩
        omega
      rcases hcard_cases with hs1 | hs2
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hs1
        have hmem_eq : ∀ z : s, z.1 = i₀ := fun z ↦
          Finset.mem_singleton.mp (hi₀ ▸ z.2)
        have ha_eq : a = ⟨i₀, by simp [hi₀]⟩ := Subtype.ext (hmem_eq a)
        have hsum1 : ∑ i : s, g i = g ⟨i₀, by simp [hi₀]⟩ := by
          rw [Finset.sum_eq_single ⟨i₀, by simp [hi₀]⟩]
          · intro b _ hb
            exact False.elim (hb (Subtype.ext (hmem_eq b)))
          · simp
        rw [ha_eq]
        linarith
      · obtain ⟨i₀, i₁, hne, hi_eq⟩ := Finset.card_eq_two.mp hs2
        let b₀ : s := ⟨i₀, by rw [hi_eq]; simp⟩
        let b₁ : s := ⟨i₁, by rw [hi_eq]; simp⟩
        have hbb : b₀ ≠ b₁ := fun h ↦ hne (congrArg Subtype.val h)
        have hmem2 : ∀ z : s, z.1 = i₀ ∨ z.1 = i₁ := fun z ↦ by
          have hz : z.1 ∈ ({i₀, i₁} : Finset (Fin N)) := hi_eq ▸ z.2
          simpa using hz
        have huniv : (Finset.univ : Finset s) = {b₀, b₁} := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
            Subtype.ext_iff, b₀, b₁]
          exact hmem2 b
        rw [huniv, Finset.sum_pair hbb] at hc0 hc1
        have hne_r : (i₀.val : ℝ) ≠ (i₁.val : ℝ) :=
          Nat.cast_injective.ne (Fin.val_ne_of_ne hne)
        have hg0 : g b₀ = 0 := by
          have hmul : g b₀ * ((i₀.val : ℝ) - (i₁.val : ℝ)) = 0 := by
            linear_combination hc1 - ((i₁.val : ℝ) + 1) * hc0
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne_r)
        have hg1 : g b₁ = 0 := by linarith
        have ha_mem : a ∈ ({b₀, b₁} : Finset s) := by rw [← huniv]; exact Finset.mem_univ a
        rcases Finset.mem_insert.mp ha_mem with rfl | ha1
        · exact hg0
        · rw [Finset.mem_singleton.mp ha1]
          exact hg1
  have hprob : hardtMoitraRecoveryProb N 0 2 0 = 0 := by
    rw [hardtMoitraRecoveryProb_eq_sum (Nat.zero_le N) h2_lt_N.le]
    have hsum0 : ∑ k ∈ Finset.Icc (0 + 1) 2, ((0 : ℕ).choose k : ℝ) *
        (((N - 0 : ℕ).choose (2 - k)) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Nat.choose_eq_zero_of_lt hk1, Nat.cast_zero, zero_mul]
    rw [hsum0, zero_div]
  refine ⟨N, 2, 0, 0, x, L, inliers, hset, h2_lt_N, by simp, by simp [hτ0.le], ?_, hprob⟩
  simpa using h2N_le_τ

/-- Non-vacuity witness for single subspace recovery (`IsSubspaceRecoverySetting` and all
theorems of Sections 2.1–2.2): in `ℝ^4`, `L = span{e₀, e₁}` has dimension `d = 2`, `m = 4`
inliers `{0, 1, 2, 3}`, and `2` outliers `{4, 5}` (`n = 6`), with `d + 1 ≤ p`, `d + 1 ≤ m`,
`p < n`, `1 ≤ d`, `d < p`, and `d / p ≤ m / n`. -/
theorem nonvacuous_subspaceRecoverySetting :
    ∃ (x : Fin 6 → EuclideanSpace ℝ (Fin 4)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (inliers : Finset (Fin 6)),
      IsSubspaceRecoverySetting x L inliers 2 4 ∧
      (2 : ℝ) / (4 : ℝ) ≤ (4 : ℝ) / (6 : ℝ) ∧
      0 < ransacRecoveryProb 6 4 2 ∧
      0 < hardtMoitraRecoveryProb 6 4 4 2 := by
  let e0 := basisVec 4 0
  let e1 := basisVec 4 1
  let e2 := basisVec 4 2
  let e3 := basisVec 4 3
  let v2 : EuclideanSpace ℝ (Fin 4) := e0 + e1
  let v3 : EuclideanSpace ℝ (Fin 4) := e0 + (2 : ℝ) • e1
  let x : Fin 6 → EuclideanSpace ℝ (Fin 4) := ![e0, e1, v2, v3, e2, e3]
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := Submodule.span ℝ {e0, e1}
  let inliers : Finset (Fin 6) := {0, 1, 2, 3}
  have hli01 : LinearIndependent ℝ ![e0, e1] := by
    have h := linearIndependent_basisVec (p := 4) (m := 2) (f := ![0, 1])
      (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
    convert h using 1
    ext i j
    fin_cases i <;> simp [e0, e1]
  have hx0_4 : ∀ k : Fin 6, x k 0 = ![1, 0, 1, 1, 0, 0] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, e3, v2, v3, basisVec_apply]
  have hx1_4 : ∀ k : Fin 6, x k 1 = ![0, 1, 1, 2, 0, 0] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, e3, v2, v3, basisVec_apply]
  have hx2_4 : ∀ k : Fin 6, x k 2 = ![0, 0, 0, 0, 1, 0] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, e3, v2, v3, basisVec_apply]
  have hx3_4 : ∀ k : Fin 6, x k 3 = ![0, 0, 0, 0, 0, 1] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, e3, v2, v3, basisVec_apply]
  have hset : IsSubspaceRecoverySetting x L inliers 2 4 := by
    rw [isSubspaceRecoverySetting_iff]
    refine ⟨?_, by decide, ?_, ?_⟩
    · have hsp : Submodule.span ℝ (Set.range ![e0, e1]) = L := by
        refine le_antisymm ?_ ?_
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i <;> exact Submodule.subset_span (by simp)
        · rw [Submodule.span_le]
          rintro v (rfl | rfl)
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
      rw [← hsp, finrank_span_eq_card hli01]
      simp
    · intro i
      have he0L : e0 ∈ L := Submodule.subset_span (by simp)
      have he1L : e1 ∈ L := Submodule.subset_span (by simp)
      fin_cases i
      · simp [inliers, x, he0L]
      · simp [inliers, x, he1L]
      · simp [inliers, x, v2, L.add_mem he0L he1L]
      · simp [inliers, x, v3, L.add_mem he0L (L.smul_mem 2 he1L)]
      · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
        have hspan : x 4 ∈ Submodule.span ℝ ({e0, e1} : Set (EuclideanSpace ℝ (Fin 4))) := h
        rcases Submodule.mem_span_pair.mp hspan with ⟨a, b, hab⟩
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hab
        simp [x, e0, e1, e2, basisVec_apply] at h2
      · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
        have hspan : x 5 ∈ Submodule.span ℝ ({e0, e1} : Set (EuclideanSpace ℝ (Fin 4))) := h
        rcases Submodule.mem_span_pair.mp hspan with ⟨a, b, hab⟩
        have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hab
        simp [x, e0, e1, e3, basisVec_apply] at h3
    · intro s _ hsd
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hc0 := sum_apply_eq_coord hg 0
      have hc1 := sum_apply_eq_coord hg 1
      have hc2 := sum_apply_eq_coord hg 2
      have hc3 := sum_apply_eq_coord hg 3
      let c (k : Fin 6) : ℝ := if hk : k ∈ s then g ⟨k, hk⟩ else 0
      have hsum_split : ∀ f : Fin 6 → ℝ, ∑ i : s, g i * f i.1 =
          c 0 * f 0 + c 1 * f 1 + c 2 * f 2 + c 3 * f 3 + c 4 * f 4 + c 5 * f 5 := by
        intro f
        have hbi : ∑ i : s, g i * f i.1 = ∑ k ∈ s, c k * f k := by
          rw [← Finset.sum_coe_sort s (fun k ↦ c k * f k)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [c, i.2]
        have hsub_sum : ∑ k ∈ s, c k * f k = ∑ k : Fin 6, c k * f k :=
          Finset.sum_subset (Finset.subset_univ s) (fun k _ hks ↦ by simp [c, hks])
        rw [hbi, hsub_sum, Fin.sum_univ_six]
      have h0 : c 0 + c 2 + c 3 = 0 := by
        have h := hsum_split (fun k ↦ x k 0)
        rw [hc0] at h
        have hv : ∀ k : Fin 6, x k 0 = ![1, 0, 1, 1, 0, 0] k := hx0_4
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h1 : c 1 + c 2 + 2 * c 3 = 0 := by
        have h := hsum_split (fun k ↦ x k 1)
        rw [hc1] at h
        have hv : ∀ k : Fin 6, x k 1 = ![0, 1, 1, 2, 0, 0] k := hx1_4
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h4 : c 4 = 0 := by
        have h := hsum_split (fun k ↦ x k 2)
        rw [hc2] at h
        have hv : ∀ k : Fin 6, x k 2 = ![0, 0, 0, 0, 1, 0] k := hx2_4
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h5 : c 5 = 0 := by
        have h := hsum_split (fun k ↦ x k 3)
        rw [hc3] at h
        have hv : ∀ k : Fin 6, x k 3 = ![0, 0, 0, 0, 0, 1] k := hx3_4
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have hzero_of_notMem : ∀ k, k ∉ s → c k = 0 := fun k hk ↦ by simp [c, hk]
      have hcard_aux : ∀ a b d : Fin 6, a ≠ b → a ≠ d → b ≠ d →
          a ∈ s ∩ inliers → b ∈ s ∩ inliers → d ∈ s ∩ inliers → False := by
        intro a b d hab had hbd ha hb hd
        have : ({a, b, d} : Finset (Fin 6)) ⊆ s ∩ inliers := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card this
        rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd] at hle
        omega
      have h0123 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
        by_cases hm0 : (0 : Fin 6) ∈ s <;> by_cases hm1 : (1 : Fin 6) ∈ s <;>
          by_cases hm2 : (2 : Fin 6) ∈ s <;> by_cases hm3 : (3 : Fin 6) ∈ s
        all_goals
          first
          | exact False.elim (hcard_aux 0 1 2 (by decide) (by decide) (by decide)
              (Finset.mem_inter.mpr ⟨hm0, by simp [inliers]⟩)
              (Finset.mem_inter.mpr ⟨hm1, by simp [inliers]⟩)
              (Finset.mem_inter.mpr ⟨hm2, by simp [inliers]⟩))
          | exact False.elim (hcard_aux 0 1 3 (by decide) (by decide) (by decide)
              (Finset.mem_inter.mpr ⟨hm0, by simp [inliers]⟩)
              (Finset.mem_inter.mpr ⟨hm1, by simp [inliers]⟩)
              (Finset.mem_inter.mpr ⟨hm3, by simp [inliers]⟩))
          | exact False.elim (hcard_aux 0 2 3 (by decide) (by decide) (by decide)
              (Finset.mem_inter.mpr ⟨hm0, by simp [inliers]⟩)
              (Finset.mem_inter.mpr ⟨hm2, by simp [inliers]⟩)
              (Finset.mem_inter.mpr ⟨hm3, by simp [inliers]⟩))
          | exact False.elim (hcard_aux 1 2 3 (by decide) (by decide) (by decide)
              (Finset.mem_inter.mpr ⟨hm1, by simp [inliers]⟩)
              (Finset.mem_inter.mpr ⟨hm2, by simp [inliers]⟩)
              (Finset.mem_inter.mpr ⟨hm3, by simp [inliers]⟩))
          | (try (have := hzero_of_notMem 0 hm0)
             try (have := hzero_of_notMem 1 hm1)
             try (have := hzero_of_notMem 2 hm2)
             try (have := hzero_of_notMem 3 hm3)
             refine ⟨by linarith, by linarith, by linarith, by linarith⟩)
      intro ⟨k, hk⟩
      have hck : c k = g ⟨k, hk⟩ := by simp [c, hk]
      rw [← hck]
      fin_cases k
      · exact h0123.1
      · exact h0123.2.1
      · exact h0123.2.2.1
      · exact h0123.2.2.2
      · exact h4
      · exact h5
  refine ⟨x, L, inliers, hset, by norm_num, ransacRecoveryProb_pos (by decide) (by decide), ?_⟩
  rw [hardtMoitraRecoveryProb_eq_sum (by decide) (by decide)]
  have hcho : (6 : ℕ).choose 4 = 15 := by decide
  have hsum_pos : (0 : ℝ) < ∑ k ∈ Finset.Icc (2 + 1) 4,
      ((4 : ℕ).choose k : ℝ) * (((6 - 4 : ℕ).choose (4 - k)) : ℝ) := by
    norm_num [Finset.sum_Icc_succ_top]
  exact div_pos hsum_pos (by rw [hcho]; norm_num)

private lemma three_vars_vandermonde {u v w A B C : ℝ}
    (h0 : u + v + w = 0)
    (h1 : A * u + B * v + C * w = 0)
    (h2 : A ^ 2 * u + B ^ 2 * v + C ^ 2 * w = 0)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hw : (C - A) * (C - B) * w = 0 := by
    linear_combination h2 - (A + B) * h1 + A * B * h0
  have hw0 : w = 0 := (mul_eq_zero.mp hw).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hAC.symm) (sub_ne_zero.mpr hBC.symm))
  have hv : (B - A) * v = 0 := by linear_combination h1 - A * h0 - (C - A) * hw0
  have hv0 : v = 0 := (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hAB.symm)
  have hu0 : u = 0 := by linarith
  exact ⟨hu0, hv0, hw0⟩

private lemma two_vars_vandermonde {a b t₁ t₂ : ℝ} (hne : t₁ ≠ t₂)
    (ha : a + b = 0) (hb : t₁ * a + t₂ * b = 0) : a = 0 ∧ b = 0 := by
  have hmul : (t₂ - t₁) * b = 0 := by linear_combination hb - t₁ * ha
  have hb0 : b = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)
  exact ⟨by linarith, hb0⟩

private lemma clustering_linear_system_zero
    {c : Fin 8 → ℝ}
    (h0 : c 0 + 2 * c 1 + c 4 + c 5 + c 6 + c 7 = 0)
    (h1 : c 2 + 2 * c 3 + c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7 = 0)
    (h2 : c 4 + 4 * c 5 + 9 * c 6 + 16 * c 7 = 0)
    (hc01 : c 0 = 0 ∨ c 1 = 0) (hc23 : c 2 = 0 ∨ c 3 = 0)
    (hsupp : (if c 0 ≠ 0 ∨ c 1 ≠ 0 then 1 else 0) +
      (if c 2 ≠ 0 ∨ c 3 ≠ 0 then 1 else 0) +
      (if c 4 ≠ 0 then 1 else 0) + (if c 5 ≠ 0 then 1 else 0) +
      (if c 6 ≠ 0 then 1 else 0) + (if c 7 ≠ 0 then 1 else 0) ≤ 3) :
    ∀ k : Fin 8, c k = 0 := by
  have hne1 : ∀ {P : Prop} [Decidable P], P → (if P then (1 : ℕ) else 0) = 1 :=
    fun hP ↦ ite_eq_left_iff.mpr (fun hn ↦ absurd hP hn)
  have h47 : c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 7 = 0 := by
    by_cases z01 : c 0 = 0 ∧ c 1 = 0 <;> by_cases z23 : c 2 = 0 ∧ c 3 = 0
    · have hc00 : c 4 + c 5 + c 6 + c 7 = 0 := by linarith
      have hc01' : c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7 = 0 := by linarith
      by_cases z4 : c 4 = 0
      · have hv := three_vars_vandermonde (u := c 5) (v := c 6) (w := c 7)
          (A := 2) (B := 3) (C := 4) (by linarith) (by linarith) (by linarith)
          (by norm_num) (by norm_num) (by norm_num)
        exact ⟨z4, hv.1, hv.2.1, hv.2.2⟩
      · have z7 : c 7 = 0 := by
          by_contra h7
          by_cases z5 : c 5 = 0
          · have hv := three_vars_vandermonde (u := c 4) (v := c 6) (w := c 7)
              (A := 1) (B := 3) (C := 4) (by linarith) (by linarith) (by linarith)
              (by norm_num) (by norm_num) (by norm_num)
            exact z4 hv.1
          · by_cases z6 : c 6 = 0
            · have hv := three_vars_vandermonde (u := c 4) (v := c 5) (w := c 7)
                (A := 1) (B := 2) (C := 4) (by linarith) (by linarith) (by linarith)
                (by norm_num) (by norm_num) (by norm_num)
              exact z4 hv.1
            · rw [hne1 z4, hne1 z5, hne1 z6, hne1 h7] at hsupp
              omega
        have hv := three_vars_vandermonde (u := c 4) (v := c 5) (w := c 6)
          (A := 1) (B := 2) (C := 3) (by linarith) (by linarith) (by linarith)
          (by norm_num) (by norm_num) (by norm_num)
        exact ⟨hv.1, hv.2.1, hv.2.2, z7⟩
    · have h12 : (if c 2 ≠ 0 ∨ c 3 ≠ 0 then 1 else 0) = 1 := hne1 (not_and_or.mp z23)
      have hc00 : c 4 + c 5 + c 6 + c 7 = 0 := by linarith
      have hc02 : c 4 + 4 * c 5 + 9 * c 6 + 16 * c 7 = 0 := h2
      by_cases z4 : c 4 = 0
      · by_cases z5 : c 5 = 0
        · have hz := two_vars_vandermonde (a := c 6) (b := c 7) (t₁ := 9) (t₂ := 16)
            (by norm_num) (by linarith) (by linarith)
          exact ⟨z4, z5, hz.1, hz.2⟩
        · by_cases z6 : c 6 = 0
          · have hz := two_vars_vandermonde (a := c 5) (b := c 7) (t₁ := 4) (t₂ := 16)
              (by norm_num) (by linarith) (by linarith)
            exact ⟨z4, hz.1, z6, hz.2⟩
          · have z7 : c 7 = 0 := by
              by_contra h7
              rw [h12, hne1 z5, hne1 z6, hne1 h7] at hsupp
              omega
            have hz := two_vars_vandermonde (a := c 5) (b := c 6) (t₁ := 4) (t₂ := 9)
              (by norm_num) (by linarith) (by linarith)
            exact ⟨z4, hz.1, hz.2, z7⟩
      · by_cases z5 : c 5 = 0
        · by_cases z6 : c 6 = 0
          · have hz := two_vars_vandermonde (a := c 4) (b := c 7) (t₁ := 1) (t₂ := 16)
              (by norm_num) (by linarith) (by linarith)
            exact ⟨hz.1, z5, z6, hz.2⟩
          · have z7 : c 7 = 0 := by
              by_contra h7
              rw [h12, hne1 z4, hne1 z6, hne1 h7] at hsupp
              omega
            have hz := two_vars_vandermonde (a := c 4) (b := c 6) (t₁ := 1) (t₂ := 9)
              (by norm_num) (by linarith) (by linarith)
            exact ⟨hz.1, z5, hz.2, z7⟩
        · have z6 : c 6 = 0 := by
            by_contra h6
            rw [h12, hne1 z4, hne1 z5, hne1 h6] at hsupp
            omega
          have z7 : c 7 = 0 := by
            by_contra h7
            rw [h12, hne1 z4, hne1 z5, hne1 h7] at hsupp
            omega
          have hz := two_vars_vandermonde (a := c 4) (b := c 5) (t₁ := 1) (t₂ := 4)
            (by norm_num) (by linarith) (by linarith)
          exact ⟨hz.1, hz.2, z6, z7⟩
    · have h10 : (if c 0 ≠ 0 ∨ c 1 ≠ 0 then 1 else 0) = 1 := hne1 (not_and_or.mp z01)
      have hc01' : c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7 = 0 := by linarith
      have hc02 : c 4 + 4 * c 5 + 9 * c 6 + 16 * c 7 = 0 := h2
      by_cases z4 : c 4 = 0
      · by_cases z5 : c 5 = 0
        · have hz := two_vars_vandermonde (a := 3 * c 6) (b := 4 * c 7) (t₁ := 3) (t₂ := 4)
            (by norm_num) (by linarith) (by linarith)
          exact ⟨z4, z5, by linarith, by linarith⟩
        · by_cases z6 : c 6 = 0
          · have hz := two_vars_vandermonde (a := 2 * c 5) (b := 4 * c 7) (t₁ := 2) (t₂ := 4)
              (by norm_num) (by linarith) (by linarith)
            exact ⟨z4, by linarith, z6, by linarith⟩
          · have z7 : c 7 = 0 := by
              by_contra h7
              rw [h10, hne1 z5, hne1 z6, hne1 h7] at hsupp
              omega
            have hz := two_vars_vandermonde (a := 2 * c 5) (b := 3 * c 6) (t₁ := 2) (t₂ := 3)
              (by norm_num) (by linarith) (by linarith)
            exact ⟨z4, by linarith, by linarith, z7⟩
      · by_cases z5 : c 5 = 0
        · by_cases z6 : c 6 = 0
          · have hz := two_vars_vandermonde (a := c 4) (b := 4 * c 7) (t₁ := 1) (t₂ := 4)
              (by norm_num) (by linarith) (by linarith)
            exact ⟨hz.1, z5, z6, by linarith⟩
          · have z7 : c 7 = 0 := by
              by_contra h7
              rw [h10, hne1 z4, hne1 z6, hne1 h7] at hsupp
              omega
            have hz := two_vars_vandermonde (a := c 4) (b := 3 * c 6) (t₁ := 1) (t₂ := 3)
              (by norm_num) (by linarith) (by linarith)
            exact ⟨hz.1, z5, by linarith, z7⟩
        · have z6 : c 6 = 0 := by
            by_contra h6
            rw [h10, hne1 z4, hne1 z5, hne1 h6] at hsupp
            omega
          have z7 : c 7 = 0 := by
            by_contra h7
            rw [h10, hne1 z4, hne1 z5, hne1 h7] at hsupp
            omega
          have hz := two_vars_vandermonde (a := c 4) (b := 2 * c 5) (t₁ := 1) (t₂ := 2)
            (by norm_num) (by linarith) (by linarith)
          exact ⟨hz.1, by linarith, z6, z7⟩
    · have h10 : (if c 0 ≠ 0 ∨ c 1 ≠ 0 then 1 else 0) = 1 := hne1 (not_and_or.mp z01)
      have h12 : (if c 2 ≠ 0 ∨ c 3 ≠ 0 then 1 else 0) = 1 := hne1 (not_and_or.mp z23)
      by_cases z4 : c 4 = 0
      · by_cases z5 : c 5 = 0
        · by_cases z6 : c 6 = 0
          · exact ⟨z4, z5, z6, by linarith⟩
          · have z7 : c 7 = 0 := by
              by_contra h7
              rw [h10, h12, hne1 z6, hne1 h7] at hsupp
              omega
            exact ⟨z4, z5, by linarith, z7⟩
        · have z6 : c 6 = 0 := by
            by_contra h6
            rw [h10, h12, hne1 z5, hne1 h6] at hsupp
            omega
          have z7 : c 7 = 0 := by
            by_contra h7
            rw [h10, h12, hne1 z5, hne1 h7] at hsupp
            omega
          exact ⟨z4, by linarith, z6, z7⟩
      · have z5 : c 5 = 0 := by
          by_contra h5
          rw [h10, h12, hne1 z4, hne1 h5] at hsupp
          omega
        have z6 : c 6 = 0 := by
          by_contra h6
          rw [h10, h12, hne1 z4, hne1 h6] at hsupp
          omega
        have z7 : c 7 = 0 := by
          by_contra h7
          rw [h10, h12, hne1 z4, hne1 h7] at hsupp
          omega
        exact ⟨by linarith, z5, z6, z7⟩
  rcases h47 with ⟨h4, h5, h6, h7⟩
  rcases hc01 with hz0 | hz1 <;> rcases hc23 with hz2 | hz3 <;>
    · intro k; fin_cases k <;> simp <;> linarith

/-- Non-vacuity witness for subspace clustering (`IsSubspaceClusteringSetting` and all theorems of
Section 3): in `ℝ^3`, `K = 2` distinct `1`-dimensional subspaces `L 0 = span{e₀}` and
`L 1 = span{e₁}`, each with `m = 2` inliers (`x 0 = e₀`, `x 1 = 2e₀`; `x 2 = e₁`, `x 3 = 2e₁`),
plus `4` outliers `(1, t, t²)` for `t = 1, 2, 3, 4` (`n = 8`), satisfying general position for all
triples not containing both points of a line, as well as `d + 1 ≤ p`, `d + 1 ≤ m`, `K * m ≤ n`,
and `p < n - K * m`. -/
theorem nonvacuous_subspaceClusteringSetting :
    ∃ (x : Fin 8 → EuclideanSpace ℝ (Fin 3))
      (L : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (inliers : Fin 2 → Finset (Fin 8)),
      IsSubspaceClusteringSetting x L inliers (fun _ ↦ 1) (fun _ ↦ 2) ∧
      L 0 ≠ L 1 := by
  let e0 := basisVec 3 0
  let e1 := basisVec 3 1
  let e2 := basisVec 3 2
  let mc (t : ℝ) : EuclideanSpace ℝ (Fin 3) := e0 + t • e1 + (t ^ 2) • e2
  let x : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
    ![e0, (2 : ℝ) • e0, e1, (2 : ℝ) • e1, mc 1, mc 2, mc 3, mc 4]
  let L : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ![Submodule.span ℝ {e0}, Submodule.span ℝ {e1}]
  let inliers : Fin 2 → Finset (Fin 8) := ![{0, 1}, {2, 3}]
  have he_eval : ∀ (k j : Fin 3), basisVec 3 k j = if j = k then 1 else 0 := basisVec_apply 3
  have hx0_eval : ∀ k : Fin 8, x k 0 = ![1, 2, 0, 0, 1, 1, 1, 1] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, mc, he_eval]
  have hx1_eval : ∀ k : Fin 8, x k 1 = ![0, 0, 1, 2, 1, 2, 3, 4] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, mc, he_eval]
  have hx2_eval : ∀ k : Fin 8, x k 2 = ![0, 0, 0, 0, 1, 4, 9, 16] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, mc, he_eval] <;> norm_num
  have hmem_check : ∀ k : Fin 2, ∀ i : Fin 8, i ∈ inliers k ↔ x i ∈ L k := by
    intro k i
    have hnotL0 : ∀ u : Fin 8, x u 2 ≠ 0 → x u ∉ L 0 := by
      intro u hu2 hmem
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using hmem) with ⟨c, hc⟩
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e0, he_eval] at h2
      norm_num at h2
      exact hu2 h2.symm
    have hnotL1 : ∀ u : Fin 8, x u 2 ≠ 0 → x u ∉ L 1 := by
      intro u hu2 hmem
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using hmem) with ⟨c, hc⟩
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e1, he_eval] at h2
      norm_num at h2
      exact hu2 h2.symm
    have hx4 : x 4 2 ≠ 0 := by rw [hx2_eval 4]; norm_num
    have hx5 : x 5 2 ≠ 0 := by rw [hx2_eval 5]; norm_num
    have hx6 : x 6 2 ≠ 0 := by rw [hx2_eval 6]; norm_num
    have hx7 : x 7 2 ≠ 0 := by rw [hx2_eval 7]; norm_num
    fin_cases k <;> fin_cases i
    · refine ⟨fun _ ↦ by simp [x, L], fun _ ↦ by simp [inliers]⟩
    · refine ⟨fun _ ↦ by
          simp [x, L, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))],
        fun _ ↦ by simp [inliers]⟩
    · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using h) with ⟨c, hc⟩
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e0, he_eval] at h1
      have hv := hx1_eval 2
      norm_num [Matrix.cons_val] at h1 hv
      linarith
    · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using h) with ⟨c, hc⟩
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e0, he_eval] at h1
      have hv := hx1_eval 3
      norm_num [Matrix.cons_val] at h1 hv
      linarith
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL0 4 hx4 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL0 5 hx5 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL0 6 hx6 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL0 7 hx7 h)⟩
    · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using h) with ⟨c, hc⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e1, he_eval] at h0
      have hv := hx0_eval 0
      norm_num [Matrix.cons_val_zero] at h0 hv
      linarith
    · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using h) with ⟨c, hc⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e1, he_eval] at h0
      have hv := hx0_eval 1
      norm_num [Matrix.cons_val_one, Matrix.cons_val_zero] at h0 hv
      linarith
    · refine ⟨fun _ ↦ by simp [x, L], fun _ ↦ by simp [inliers]⟩
    · refine ⟨fun _ ↦ by
          simp [x, L, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e1))],
        fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL1 4 hx4 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL1 5 hx5 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL1 6 hx6 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL1 7 hx7 h)⟩
  refine ⟨x, L, inliers, ?_, ?_⟩
  · rw [isSubspaceClusteringSetting_iff]
    refine ⟨?_, ?_, hmem_check, ?_, ?_⟩
    · intro k
      fin_cases k
      · have hli0 : LinearIndependent ℝ (fun _ : Fin 1 ↦ e0) := by
          simpa [e0] using linearIndependent_basisVec (f := fun _ : Fin 1 ↦ (0 : Fin 3))
            (by intro a b _; exact Subsingleton.elim a b)
        have hsp : Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e0)) = L 0 := by simp [L]
        change Module.finrank ℝ (L 0) = 1
        rw [← hsp, finrank_span_eq_card hli0]; simp
      · have hli1 : LinearIndependent ℝ (fun _ : Fin 1 ↦ e1) := by
          simpa [e1] using linearIndependent_basisVec (f := fun _ : Fin 1 ↦ (1 : Fin 3))
            (by intro a b _; exact Subsingleton.elim a b)
        have hsp : Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e1)) = L 1 := by simp [L]
        change Module.finrank ℝ (L 1) = 1
        rw [← hsp, finrank_span_eq_card hli1]; simp
    · intro k
      fin_cases k <;> decide
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · simp [Function.onFun, inliers]
      · simp [Function.onFun, inliers]
      · exact absurd rfl hab
    · intro s hsp hsd
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hcoord0 := sum_apply_eq_coord hg 0
      have hcoord1 := sum_apply_eq_coord hg 1
      have hcoord2 := sum_apply_eq_coord hg 2
      let c (k : Fin 8) : ℝ := if hk : k ∈ s then g ⟨k, hk⟩ else 0
      have hsum_split : ∀ f : Fin 8 → ℝ, ∑ i : s, g i * f i.1 =
          c 0 * f 0 + c 1 * f 1 + c 2 * f 2 + c 3 * f 3 +
          c 4 * f 4 + c 5 * f 5 + c 6 * f 6 + c 7 * f 7 := by
        intro f
        have hbi : ∑ i : s, g i * f i.1 = ∑ k ∈ s, c k * f k := by
          rw [← Finset.sum_coe_sort s (fun k ↦ c k * f k)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [c, i.2]
        have hsub_sum : ∑ k ∈ s, c k * f k = ∑ k : Fin 8, c k * f k :=
          Finset.sum_subset (Finset.subset_univ s) (fun k _ hks ↦ by simp [c, hks])
        rw [hbi, hsub_sum, Fin.sum_univ_eight]
      have h0 : c 0 + 2 * c 1 + c 4 + c 5 + c 6 + c 7 = 0 := by
        have h := hsum_split (fun k ↦ x k 0)
        rw [hcoord0] at h
        have hv : ∀ k : Fin 8, x k 0 = ![1, 2, 0, 0, 1, 1, 1, 1] k := hx0_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h1 : c 2 + 2 * c 3 + c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7 = 0 := by
        have h := hsum_split (fun k ↦ x k 1)
        rw [hcoord1] at h
        have hv : ∀ k : Fin 8, x k 1 = ![0, 0, 1, 2, 1, 2, 3, 4] k := hx1_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h2 : c 4 + 4 * c 5 + 9 * c 6 + 16 * c 7 = 0 := by
        have h := hsum_split (fun k ↦ x k 2)
        rw [hcoord2] at h
        have hv : ∀ k : Fin 8, x k 2 = ![0, 0, 0, 0, 1, 4, 9, 16] k := hx2_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have hnot01 : ¬ ((0 : Fin 8) ∈ s ∧ (1 : Fin 8) ∈ s) := by
        rintro ⟨h0m, h1m⟩
        have hsub : ({0, 1} : Finset (Fin 8)) ⊆ s ∩ inliers 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [inliers, h0m, h1m]
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_pair (by decide : (0 : Fin 8) ≠ 1)] at hle
        have := hsd 0
        omega
      have hnot23 : ¬ ((2 : Fin 8) ∈ s ∧ (3 : Fin 8) ∈ s) := by
        rintro ⟨h2m, h3m⟩
        have hsub : ({2, 3} : Finset (Fin 8)) ⊆ s ∩ inliers 1 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [inliers, h2m, h3m]
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_pair (by decide : (2 : Fin 8) ≠ 3)] at hle
        have := hsd 1
        omega
      have hsub_zero : ∀ k : Fin 8, k ∉ s → c k = 0 := fun k hk ↦ by simp [c, hk]
      have hc01 : c 0 = 0 ∨ c 1 = 0 := by
        by_cases hm0 : (0 : Fin 8) ∈ s
        · exact Or.inr (hsub_zero 1 (fun hm1 ↦ hnot01 ⟨hm0, hm1⟩))
        · exact Or.inl (hsub_zero 0 hm0)
      have hc23 : c 2 = 0 ∨ c 3 = 0 := by
        by_cases hm2 : (2 : Fin 8) ∈ s
        · exact Or.inr (hsub_zero 3 (fun hm3 ↦ hnot23 ⟨hm2, hm3⟩))
        · exact Or.inl (hsub_zero 2 hm2)
      have hsupp : (if c 0 ≠ 0 ∨ c 1 ≠ 0 then 1 else 0) +
          (if c 2 ≠ 0 ∨ c 3 ≠ 0 then 1 else 0) +
          (if c 4 ≠ 0 then 1 else 0) + (if c 5 ≠ 0 then 1 else 0) +
          (if c 6 ≠ 0 then 1 else 0) + (if c 7 ≠ 0 then 1 else 0) ≤ 3 := by
        have hmem_of_ne : ∀ k : Fin 8, c k ≠ 0 → k ∈ s := fun k hk ↦ by
          by_contra hns
          exact hk (hsub_zero k hns)
        have hcard_le : ∀ (T : Finset (Fin 8)), T ⊆ s → T.card ≤ 3 :=
          fun T hT ↦ (Finset.card_le_card hT).trans hsp
        let T : Finset (Fin 8) := (Finset.univ : Finset (Fin 8)).filter (fun k ↦ c k ≠ 0)
        have hTs : T ⊆ s := fun k hk ↦ hmem_of_ne k (Finset.mem_filter.mp hk).2
        have hTle : T.card ≤ 3 := hcard_le T hTs
        have hsum_T : T.card = ∑ k : Fin 8, if c k ≠ 0 then 1 else 0 := by
          rw [Finset.card_filter]
        rw [Fin.sum_univ_eight] at hsum_T
        have h01_le : (if c 0 ≠ 0 ∨ c 1 ≠ 0 then 1 else 0) ≤
            (if c 0 ≠ 0 then 1 else 0) + (if c 1 ≠ 0 then 1 else 0) := by
          by_cases a0 : c 0 = 0 <;> by_cases a1 : c 1 = 0 <;> simp [a0, a1]
        have h23_le : (if c 2 ≠ 0 ∨ c 3 ≠ 0 then 1 else 0) ≤
            (if c 2 ≠ 0 then 1 else 0) + (if c 3 ≠ 0 then 1 else 0) := by
          by_cases a2 : c 2 = 0 <;> by_cases a3 : c 3 = 0 <;> simp [a2, a3]
        omega
      have hc_zero := clustering_linear_system_zero h0 h1 h2 hc01 hc23 hsupp
      intro ⟨k, hk⟩
      have hck : c k = g ⟨k, hk⟩ := by simp [c, hk]
      rw [← hck]
      exact hc_zero k
  · intro heq
    have he0_in_L0 : e0 ∈ L 0 := Submodule.subset_span (by simp)
    have he0 : e0 ∈ L 1 := heq ▸ he0_in_L0
    have he0_span : e0 ∈ Submodule.span ℝ ({e1} : Set (EuclideanSpace ℝ (Fin 3))) := he0
    rcases Submodule.mem_span_singleton.mp he0_span with ⟨c, hc⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
    simp [e0, e1, basisVec_apply] at h0

/-- Joint non-vacuity witness for Section 3.2 (`hardtMoitraClustering_expected_iterations_le`):
in `ℝ^3`, `K = 2` distinct `1`-dimensional subspaces `L 0 = span{e₀}` and `L 1 = span{e₁}`, each
with `m = 4` inliers (`e₀, 2e₀, 3e₀, 4e₀` and `e₁, 2e₁, 3e₁, 4e₁`), and `4` outliers on the
moment curve `(1, t, t²)` for `t = 1, 2, 3, 4` (`n = 12`), jointly satisfying
`IsSubspaceClusteringSetting`, `1 ≤ d k`, `d k < p`, `p < n - ∑ k, m k`, `d k / p ≤ m k / n`,
and distinctness `L j ≠ L k`. -/
theorem nonvacuous_hardtMoitraClustering_params :
    ∃ (n p K : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin p))
      (L : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin p)))
      (inliers : Fin K → Finset (Fin n)) (d m : Fin K → ℕ),
      IsSubspaceClusteringSetting x L inliers d m ∧
      (∀ k, 1 ≤ d k) ∧
      (∀ k, d k < p) ∧
      p < n - ∑ k : Fin K, m k ∧
      (∀ k, (d k : ℝ) / (p : ℝ) ≤ (m k : ℝ) / (n : ℝ)) ∧
      (∀ j k, j ≠ k → L j ≠ L k) := by
  let e0 := basisVec 3 0
  let e1 := basisVec 3 1
  let e2 := basisVec 3 2
  let mc (t : ℝ) : EuclideanSpace ℝ (Fin 3) := e0 + t • e1 + (t ^ 2) • e2
  let x : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
    ![e0, (2 : ℝ) • e0, (3 : ℝ) • e0, (4 : ℝ) • e0,
      e1, (2 : ℝ) • e1, (3 : ℝ) • e1, (4 : ℝ) • e1,
      mc 1, mc 2, mc 3, mc 4]
  let L : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ![Submodule.span ℝ {e0}, Submodule.span ℝ {e1}]
  let inliers : Fin 2 → Finset (Fin 12) := ![{0, 1, 2, 3}, {4, 5, 6, 7}]
  have he_eval : ∀ (k j : Fin 3), basisVec 3 k j = if j = k then 1 else 0 := basisVec_apply 3
  have hx0_eval : ∀ k : Fin 12, x k 0 = ![1, 2, 3, 4, 0, 0, 0, 0, 1, 1, 1, 1] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, mc, he_eval]
  have hx1_eval : ∀ k : Fin 12, x k 1 = ![0, 0, 0, 0, 1, 2, 3, 4, 1, 2, 3, 4] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, mc, he_eval]
  have hx2_eval : ∀ k : Fin 12, x k 2 = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 9, 16] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, mc, he_eval] <;> norm_num
  have hmem_check : ∀ k : Fin 2, ∀ i : Fin 12, i ∈ inliers k ↔ x i ∈ L k := by
    intro k i
    have hnotL0 : ∀ u : Fin 12, x u 2 ≠ 0 → x u ∉ L 0 := by
      intro u hu2 hmem
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using hmem) with ⟨c, hc⟩
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e0, he_eval] at h2
      norm_num at h2
      exact hu2 h2.symm
    have hnotL1 : ∀ u : Fin 12, x u 2 ≠ 0 → x u ∉ L 1 := by
      intro u hu2 hmem
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using hmem) with ⟨c, hc⟩
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e1, he_eval] at h2
      norm_num at h2
      exact hu2 h2.symm
    have hx8 : x 8 2 ≠ 0 := by rw [hx2_eval 8]; norm_num
    have hx9 : x 9 2 ≠ 0 := by rw [hx2_eval 9]; norm_num
    have hx10 : x 10 2 ≠ 0 := by rw [hx2_eval 10]; norm_num
    have hx11 : x 11 2 ≠ 0 := by rw [hx2_eval 11]; norm_num
    have hinL0 : ∀ a : ℝ, a • e0 ∈ L 0 := fun a ↦ by
      simp [L, Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton e0))]
    have hinL1 : ∀ a : ℝ, a • e1 ∈ L 1 := fun a ↦ by
      simp [L, Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton e1))]
    have hnot_in_L0_of_x1 : ∀ u : Fin 12, x u 1 ≠ 0 → x u ∉ L 0 := by
      intro u hu1 hmem
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using hmem) with ⟨c, hc⟩
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e0, he_eval] at h1
      norm_num at h1
      exact hu1 h1.symm
    have hnot_in_L1_of_x0 : ∀ u : Fin 12, x u 0 ≠ 0 → x u ∉ L 1 := by
      intro u hu0 hmem
      rcases Submodule.mem_span_singleton.mp (by simpa [L] using hmem) with ⟨c, hc⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
      simp only [PiLp.smul_apply, smul_eq_mul, e1, he_eval] at h0
      norm_num at h0
      exact hu0 h0.symm
    fin_cases k <;> fin_cases i
    · exact ⟨fun _ ↦ by simpa [x] using hinL0 1, fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun _ ↦ by simpa [x] using hinL0 2, fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun _ ↦ by simpa [x] using hinL0 3, fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun _ ↦ by simpa [x] using hinL0 4, fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun h ↦ by simp [inliers] at h,
        fun h ↦ False.elim (hnot_in_L0_of_x1 4 (by rw [hx1_eval 4]; norm_num) h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h,
        fun h ↦ False.elim (hnot_in_L0_of_x1 5 (by rw [hx1_eval 5]; norm_num) h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h,
        fun h ↦ False.elim (hnot_in_L0_of_x1 6 (by rw [hx1_eval 6]; norm_num) h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h,
        fun h ↦ False.elim (hnot_in_L0_of_x1 7 (by rw [hx1_eval 7]; norm_num) h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL0 8 hx8 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL0 9 hx9 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL0 10 hx10 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL0 11 hx11 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h,
        fun h ↦ False.elim (hnot_in_L1_of_x0 0 (by rw [hx0_eval 0]; norm_num) h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h,
        fun h ↦ False.elim (hnot_in_L1_of_x0 1 (by rw [hx0_eval 1]; norm_num) h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h,
        fun h ↦ False.elim (hnot_in_L1_of_x0 2 (by rw [hx0_eval 2]; norm_num) h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h,
        fun h ↦ False.elim (hnot_in_L1_of_x0 3 (by rw [hx0_eval 3]; norm_num) h)⟩
    · exact ⟨fun _ ↦ by simpa [x] using hinL1 1, fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun _ ↦ by simpa [x] using hinL1 2, fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun _ ↦ by simpa [x] using hinL1 3, fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun _ ↦ by simpa [x] using hinL1 4, fun _ ↦ by simp [inliers]⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL1 8 hx8 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL1 9 hx9 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL1 10 hx10 h)⟩
    · exact ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim (hnotL1 11 hx11 h)⟩
  have hset : IsSubspaceClusteringSetting x L inliers (fun _ ↦ 1) (fun _ ↦ 4) := by
    rw [isSubspaceClusteringSetting_iff]
    refine ⟨?_, ?_, hmem_check, ?_, ?_⟩
    · intro k
      fin_cases k
      · have hli0 : LinearIndependent ℝ (fun _ : Fin 1 ↦ e0) := by
          simpa [e0] using linearIndependent_basisVec (f := fun _ : Fin 1 ↦ (0 : Fin 3))
            (by intro a b _; exact Subsingleton.elim a b)
        have hsp : Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e0)) = L 0 := by simp [L]
        change Module.finrank ℝ (L 0) = 1
        rw [← hsp, finrank_span_eq_card hli0]; simp
      · have hli1 : LinearIndependent ℝ (fun _ : Fin 1 ↦ e1) := by
          simpa [e1] using linearIndependent_basisVec (f := fun _ : Fin 1 ↦ (1 : Fin 3))
            (by intro a b _; exact Subsingleton.elim a b)
        have hsp : Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e1)) = L 1 := by simp [L]
        change Module.finrank ℝ (L 1) = 1
        rw [← hsp, finrank_span_eq_card hli1]; simp
    · intro k
      fin_cases k <;> decide
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · simp [Function.onFun, inliers]
      · simp [Function.onFun, inliers]
      · exact absurd rfl hab
    · intro s hsp hsd
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hcoord0 := sum_apply_eq_coord hg 0
      have hcoord1 := sum_apply_eq_coord hg 1
      have hcoord2 := sum_apply_eq_coord hg 2
      let c (k : Fin 12) : ℝ := if hk : k ∈ s then g ⟨k, hk⟩ else 0
      have hsum_split : ∀ f : Fin 12 → ℝ, ∑ i : s, g i * f i.1 =
          c 0 * f 0 + c 1 * f 1 + c 2 * f 2 + c 3 * f 3 +
          c 4 * f 4 + c 5 * f 5 + c 6 * f 6 + c 7 * f 7 +
          c 8 * f 8 + c 9 * f 9 + c 10 * f 10 + c 11 * f 11 := by
        intro f
        have hbi : ∑ i : s, g i * f i.1 = ∑ k ∈ s, c k * f k := by
          rw [← Finset.sum_coe_sort s (fun k ↦ c k * f k)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [c, i.2]
        have hsub_sum : ∑ k ∈ s, c k * f k = ∑ k : Fin 12, c k * f k :=
          Finset.sum_subset (Finset.subset_univ s) (fun k _ hks ↦ by simp [c, hks])
        rw [hbi, hsub_sum]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, add_zero]
        ring
      have h0 : (c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3) + c 8 + c 9 + c 10 + c 11 = 0 := by
        have h := hsum_split (fun k ↦ x k 0)
        rw [hcoord0] at h
        have hv : ∀ k : Fin 12, x k 0 = ![1, 2, 3, 4, 0, 0, 0, 0, 1, 1, 1, 1] k := hx0_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h1 : (c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7) + c 8 + 2 * c 9 + 3 * c 10 + 4 * c 11 = 0 := by
        have h := hsum_split (fun k ↦ x k 1)
        rw [hcoord1] at h
        have hv : ∀ k : Fin 12, x k 1 = ![0, 0, 0, 0, 1, 2, 3, 4, 1, 2, 3, 4] k := hx1_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have h2 : c 8 + 4 * c 9 + 9 * c 10 + 16 * c 11 = 0 := by
        have h := hsum_split (fun k ↦ x k 2)
        rw [hcoord2] at h
        have hv : ∀ k : Fin 12, x k 2 = ![0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 9, 16] k := hx2_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have hsub_zero : ∀ k : Fin 12, k ∉ s → c k = 0 := fun k hk ↦ by simp [c, hk]
      have hat_most_one_0 : ∀ u v : Fin 12, u ∈ inliers 0 → v ∈ inliers 0 → u ≠ v →
          c u = 0 ∨ c v = 0 := by
        intro u v hu hv huv
        by_cases huc : c u = 0
        · exact Or.inl huc
        · refine Or.inr (hsub_zero v fun hvs ↦ ?_)
          have hus : u ∈ s := by by_contra huns; exact huc (hsub_zero u huns)
          have hsub : ({u, v} : Finset (Fin 12)) ⊆ s ∩ inliers 0 := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair huv] at hle
          have := hsd 0
          omega
      have hat_most_one_1 : ∀ u v : Fin 12, u ∈ inliers 1 → v ∈ inliers 1 → u ≠ v →
          c u = 0 ∨ c v = 0 := by
        intro u v hu hv huv
        by_cases huc : c u = 0
        · exact Or.inl huc
        · refine Or.inr (hsub_zero v fun hvs ↦ ?_)
          have hus : u ∈ s := by by_contra huns; exact huc (hsub_zero u huns)
          have hsub : ({u, v} : Finset (Fin 12)) ⊆ s ∩ inliers 1 := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair huv] at hle
          have := hsd 1
          omega
      have hsupp : (if c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3 ≠ 0 then 1 else 0) +
          (if c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7 ≠ 0 then 1 else 0) +
          (if c 8 ≠ 0 then 1 else 0) + (if c 9 ≠ 0 then 1 else 0) +
          (if c 10 ≠ 0 then 1 else 0) + (if c 11 ≠ 0 then 1 else 0) ≤ 3 := by
        have hmem_of_ne : ∀ k : Fin 12, c k ≠ 0 → k ∈ s := fun k hk ↦ by
          by_contra hns; exact hk (hsub_zero k hns)
        let T : Finset (Fin 12) := (Finset.univ : Finset (Fin 12)).filter (fun k ↦ c k ≠ 0)
        have hTs : T ⊆ s := fun k hk ↦ hmem_of_ne k (Finset.mem_filter.mp hk).2
        have hTle : T.card ≤ 3 := (Finset.card_le_card hTs).trans hsp
        have hsum_T : T.card = ∑ k : Fin 12, if c k ≠ 0 then 1 else 0 := by rw [Finset.card_filter]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, add_zero] at hsum_T
        have hb0 : (if c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3 ≠ 0 then 1 else 0) ≤
            (if c 0 ≠ 0 then 1 else 0) + (if c 1 ≠ 0 then 1 else 0) +
            (if c 2 ≠ 0 then 1 else 0) + (if c 3 ≠ 0 then 1 else 0) := by
          by_cases a0 : c 0 = 0 <;> by_cases a1 : c 1 = 0 <;>
            by_cases a2 : c 2 = 0 <;> by_cases a3 : c 3 = 0 <;>
            simp [a0, a1, a2, a3] <;> split_ifs <;> omega
        have hb1 : (if c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7 ≠ 0 then 1 else 0) ≤
            (if c 4 ≠ 0 then 1 else 0) + (if c 5 ≠ 0 then 1 else 0) +
            (if c 6 ≠ 0 then 1 else 0) + (if c 7 ≠ 0 then 1 else 0) := by
          by_cases a4 : c 4 = 0 <;> by_cases a5 : c 5 = 0 <;>
            by_cases a6 : c 6 = 0 <;> by_cases a7 : c 7 = 0 <;>
            simp [a4, a5, a6, a7] <;> split_ifs <;> omega
        omega
      let dvec : Fin 8 → ℝ := fun i ↦ match i with
        | 0 => c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3
        | 1 => 0
        | 2 => c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7
        | 3 => 0
        | 4 => c 8
        | 5 => c 9
        | 6 => c 10
        | 7 => c 11
      have hd_zero := clustering_linear_system_zero (c := dvec)
        (by dsimp [dvec]; linarith) (by dsimp [dvec]; linarith)
        (by dsimp [dvec]; linarith) (Or.inr rfl) (Or.inr rfl)
        (by dsimp [dvec]; simp only [not_true_eq_false, or_false]; exact hsupp)
      have hs0 : c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3 = 0 := hd_zero 0
      have hs1 : c 4 + 2 * c 5 + 3 * c 6 + 4 * c 7 = 0 := hd_zero 2
      have hc8 : c 8 = 0 := hd_zero 4
      have hc9 : c 9 = 0 := hd_zero 5
      have hc10 : c 10 = 0 := hd_zero 6
      have hc11 : c 11 = 0 := hd_zero 7
      have h03_zero : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
        have h01 := hat_most_one_0 0 1 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h02 := hat_most_one_0 0 2 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h03 := hat_most_one_0 0 3 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h12 := hat_most_one_0 1 2 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h13 := hat_most_one_0 1 3 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h23 := hat_most_one_0 2 3 (by simp [inliers]) (by simp [inliers]) (by decide)
        by_cases a0 : c 0 = 0
        · by_cases a1 : c 1 = 0
          · by_cases a2 : c 2 = 0
            · exact ⟨a0, a1, a2, by linarith⟩
            · have a3 := h23.resolve_left a2
              exact ⟨a0, a1, by linarith, a3⟩
          · have a2 := h12.resolve_left a1
            have a3 := h13.resolve_left a1
            exact ⟨a0, by linarith, a2, a3⟩
        · have a1 := h01.resolve_left a0
          have a2 := h02.resolve_left a0
          have a3 := h03.resolve_left a0
          exact ⟨by linarith, a1, a2, a3⟩
      have h47_zero : c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 7 = 0 := by
        have h45 := hat_most_one_1 4 5 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h46 := hat_most_one_1 4 6 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h47 := hat_most_one_1 4 7 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h56 := hat_most_one_1 5 6 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h57 := hat_most_one_1 5 7 (by simp [inliers]) (by simp [inliers]) (by decide)
        have h67 := hat_most_one_1 6 7 (by simp [inliers]) (by simp [inliers]) (by decide)
        by_cases a4 : c 4 = 0
        · by_cases a5 : c 5 = 0
          · by_cases a6 : c 6 = 0
            · exact ⟨a4, a5, a6, by linarith⟩
            · have a7 := h67.resolve_left a6
              exact ⟨a4, a5, by linarith, a7⟩
          · have a6 := h56.resolve_left a5
            have a7 := h57.resolve_left a5
            exact ⟨a4, by linarith, a6, a7⟩
        · have a5 := h45.resolve_left a4
          have a6 := h46.resolve_left a4
          have a7 := h47.resolve_left a4
          exact ⟨by linarith, a5, a6, a7⟩
      intro ⟨k, hk⟩
      have hck : c k = g ⟨k, hk⟩ := by simp [c, hk]
      rw [← hck]
      fin_cases k <;> simp [h03_zero, h47_zero, hc8, hc9, hc10, hc11]
  refine ⟨12, 3, 2, x, L, inliers, (fun _ ↦ 1), (fun _ ↦ 4), hset,
    fun _ ↦ le_rfl, fun _ ↦ by norm_num, by simp, fun u ↦ by fin_cases u <;> norm_num, ?_⟩
  intro j k hjk heq
  have he0_in_L0 : e0 ∈ L 0 := Submodule.subset_span (by simp)
  have he1_in_L1 : e1 ∈ L 1 := Submodule.subset_span (by simp)
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · have he0 : e0 ∈ L 1 := heq ▸ he0_in_L0
    dsimp [L] at he0
    rcases Submodule.mem_span_singleton.mp he0 with ⟨c, hc⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
    simp [e0, e1, basisVec_apply] at h0
  · have he1 : e1 ∈ L 0 := heq ▸ he1_in_L1
    dsimp [L] at he1
    rcases Submodule.mem_span_singleton.mp he1 with ⟨c, hc⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
    simp [e0, e1, basisVec_apply] at h1
  · exact absurd rfl hjk

/-- Edge-case witness for Remark 3 (`paper-v5.tex:192-194`) when `d = 0` and
`m ≥ 1`: every inlier on the zero subspace `L = ⊥` is the zero vector, so sweeping starting from
`d' = 1` triggers linear dependence immediately on the pair `{0, 1}` containing that inlier and
an outlier (`tupleSpan x {0, 1} ≠ ⊥ = L`, spanning a `1`-dimensional line containing the outlier
rather than `L`). -/
theorem unknownDim_zero_dim_degenerate_pair :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (inliers : Finset (Fin 4)),
      IsSubspaceRecoverySetting x L inliers 0 1 ∧
      IsTupleLinearlyDependent x ({0, 1} : Finset (Fin 4)) ∧
      tupleSpan x ({0, 1} : Finset (Fin 4)) ≠ L := by
  let e0 := basisVec 3 0
  let e1 := basisVec 3 1
  let e2 := basisVec 3 2
  let x : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![0, e0, e1, e2]
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ⊥
  let inliers : Finset (Fin 4) := {0}
  have hx0_eval : ∀ k : Fin 4, x k 0 = ![0, 1, 0, 0] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, basisVec_apply]
  have hx1_eval : ∀ k : Fin 4, x k 1 = ![0, 0, 1, 0] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, basisVec_apply]
  have hx2_eval : ∀ k : Fin 4, x k 2 = ![0, 0, 0, 1] k := fun k ↦ by
    fin_cases k <;> simp [x, e0, e1, e2, basisVec_apply]
  have hset : IsSubspaceRecoverySetting x L inliers 0 1 := by
    rw [isSubspaceRecoverySetting_iff]
    refine ⟨by simp [L], by decide, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp [inliers, x, L]
      · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
        rw [Submodule.mem_bot] at h
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
        simp [x, e0, basisVec_apply] at h0
      · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
        rw [Submodule.mem_bot] at h
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
        simp [x, e1, basisVec_apply] at h1
      · refine ⟨fun h ↦ by simp [inliers] at h, fun h ↦ False.elim ?_⟩
        rw [Submodule.mem_bot] at h
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
        simp [x, e2, basisVec_apply] at h2
    · intro s _ hsd
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hc0 := sum_apply_eq_coord hg 0
      have hc1 := sum_apply_eq_coord hg 1
      have hc2 := sum_apply_eq_coord hg 2
      have h0ns : (0 : Fin 4) ∉ s := by
        intro h0
        have hsub : ({0} : Finset (Fin 4)) ⊆ s ∩ inliers := by
          intro k hk
          rw [Finset.mem_singleton] at hk
          subst hk
          simp [inliers, h0]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      let c (k : Fin 4) : ℝ := if hk : k ∈ s then g ⟨k, hk⟩ else 0
      have hsum_split : ∀ f : Fin 4 → ℝ, ∑ i : s, g i * f i.1 =
          c 0 * f 0 + c 1 * f 1 + c 2 * f 2 + c 3 * f 3 := by
        intro f
        have hbi : ∑ i : s, g i * f i.1 = ∑ k ∈ s, c k * f k := by
          rw [← Finset.sum_coe_sort s (fun k ↦ c k * f k)]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [c, i.2]
        have hsub_sum : ∑ k ∈ s, c k * f k = ∑ k : Fin 4, c k * f k :=
          Finset.sum_subset (Finset.subset_univ s) (fun k _ hks ↦ by simp [c, hks])
        rw [hbi, hsub_sum, Fin.sum_univ_four]
      have hc0_z : c 0 = 0 := by simp [c, h0ns]
      have hc1_z : c 1 = 0 := by
        have h := hsum_split (fun k ↦ x k 0)
        rw [hc0] at h
        have hv : ∀ k : Fin 4, x k 0 = ![0, 1, 0, 0] k := hx0_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have hc2_z : c 2 = 0 := by
        have h := hsum_split (fun k ↦ x k 1)
        rw [hc1] at h
        have hv : ∀ k : Fin 4, x k 1 = ![0, 0, 1, 0] k := hx1_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      have hc3_z : c 3 = 0 := by
        have h := hsum_split (fun k ↦ x k 2)
        rw [hc2] at h
        have hv : ∀ k : Fin 4, x k 2 = ![0, 0, 0, 1] k := hx2_eval
        simp only [hv] at h
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith
      intro ⟨k, hk⟩
      have hck : c k = g ⟨k, hk⟩ := by simp [c, hk]
      rw [← hck]
      fin_cases k <;> assumption
  have hdep : IsTupleLinearlyDependent x ({0, 1} : Finset (Fin 4)) := by
    rw [isTupleLinearlyDependent_iff]
    intro hli
    have h0mem : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by simp
    have hx0_zero : x (⟨0, h0mem⟩ : ({0, 1} : Finset (Fin 4))).1 = 0 := by simp [x]
    have hne0 := hli.ne_zero (⟨0, h0mem⟩ : ({0, 1} : Finset (Fin 4)))
    exact hne0 hx0_zero
  have hspan_ne : tupleSpan x ({0, 1} : Finset (Fin 4)) ≠ L := by
    intro heq
    have hx1_in : x 1 ∈ tupleSpan x ({0, 1} : Finset (Fin 4)) :=
      apply_mem_tupleSpan x (by simp)
    rw [heq, Submodule.mem_bot] at hx1_in
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx1_in
    simp [x, e0, basisVec_apply] at h0
  exact ⟨x, L, inliers, hset, hdep, hspan_ne⟩

end Papers.arxiv_1711_11220
