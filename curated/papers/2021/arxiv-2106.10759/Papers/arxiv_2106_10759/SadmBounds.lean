module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armin Moharrer, Khashayar Kamran, Edmund
   Yeh, Stratis Ioannidis, "Robust Regression via Model Based Methods", arXiv:2106.10759 (v1),
   https://arxiv.org/abs/2106.10759. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10759.OadmConvergence

/-!
# Single-Sample and Mini-Batch SADM Deterministic Bounds

This module specializes the general OADM convergence theory (`OadmConvergence.lean`) to both
single-sample SADM and mini-batch SADM (``), proves existence and uniqueness
of the inner consensus optimum $\theta^*$ of Problem ``, and establishes the
pathwise objective residual decomposition (``) and deterministic $O(\log T / T)$
feasibility bounds (``) for Moharrer, Kamran, Yeh, and Ioannidis, *Robust
Regression via Model Based Methods* (`arXiv:2106.10759v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10759.sadmIterates`, `Papers.arxiv_2106_10759.sadmTheta1`,
  `Papers.arxiv_2106_10759.sadmTheta2`, `Papers.arxiv_2106_10759.sadmAvgTheta1`,
  `Papers.arxiv_2106_10759.sadmAvgTheta2`, `Papers.arxiv_2106_10759.sadmResidual`, and
  `Papers.arxiv_2106_10759.sadmSampleDelta`: single-sample SADM iterates, residual $R^T$, and
  martingale difference terms $\delta_t$.
- `Papers.arxiv_2106_10759.existsUnique_isMinOn_sadmAvgObj_add_g`: unique consensus solution
  $\theta^*$ on closed convex $\mathcal{C}$.
- `Papers.arxiv_2106_10759.sadm_lemma1_obj_bound`,
  `Papers.arxiv_2106_10759.sadm_avg_feasibility_sq_le`, and
  `Papers.arxiv_2106_10759.sadm_residual_le_obj_bound_add_martingale`: deterministic regret,
  feasibility, and pathwise residual decomposition for single-sample SADM.
- `Papers.arxiv_2106_10759.sadmBatchIterates`, `Papers.arxiv_2106_10759.sadmBatchTheta1`,
  `Papers.arxiv_2106_10759.sadmBatchTheta2`, `Papers.arxiv_2106_10759.sadmBatchAvgTheta1`,
  `Papers.arxiv_2106_10759.sadmBatchAvgTheta2`, `Papers.arxiv_2106_10759.sadmBatchDelta`,
  `Papers.arxiv_2106_10759.sadmBatch_avg_feasibility_sq_le`, and
  `Papers.arxiv_2106_10759.sadmBatch_residual_le_obj_bound_add_martingale`: mini-batch
  counterparts (``).

## Source correspondence

- Lemma 1 specialization and pathwise decomposition (``): `suppl.tex`, lines
  55--95.
- Mini-batch SADM (``): `suppl.tex`, lines 245--261.

## Formalization notes

- Uses the repaired `` bound and unscaled dual constrained OADM from
  `Papers/arxiv_2106_10759/OadmConvergence.lean`; see `Papers/arxiv_2106_10759/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2106_10759

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Single-Sample SADM Definitions and Pathwise Bounds -/

/-- Single-sample SADM iterate sequence driven by sample indices `sampleIdx : ℕ → Fin n`. -/
noncomputable def sadmIterates (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  oadmIterates h β (fun s ↦ sadmSampleObj p h F θk (x (sampleIdx s))) g C t

/-- First primal iterate $\theta_1^t$ of single-sample SADM. -/
noncomputable def sadmTheta1 (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (sadmIterates p h β F θk x g C sampleIdx t).1

/-- Second primal iterate $\theta_2^t$ of single-sample SADM. -/
noncomputable def sadmTheta2 (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (sadmIterates p h β F θk x g C sampleIdx t).2.1

/-- Time-averaged first primal iterate $\bar{\theta}_1^T$ of single-sample SADM. -/
noncomputable def sadmAvgTheta1 (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  oadmAvgTheta1 h β (fun s ↦ sadmSampleObj p h F θk (x (sampleIdx s))) g C T

/-- Time-averaged second primal iterate $\bar{\theta}_2^T$ of single-sample SADM. -/
noncomputable def sadmAvgTheta2 (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  oadmAvgTheta2 h β (fun s ↦ sadmSampleObj p h F θk (x (sampleIdx s))) g C T

theorem sadmTheta1_eq_oadmTheta1 (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (t : ℕ) :
    sadmTheta1 p h β F θk x g C sampleIdx t =
      oadmTheta1 h β (fun s ↦ sadmSampleObj p h F θk (x (sampleIdx s))) g C t := by
  rw [sadmTheta1, sadmIterates, oadmTheta1_def]

theorem sadmTheta2_eq_oadmTheta2 (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (t : ℕ) :
    sadmTheta2 p h β F θk x g C sampleIdx t =
      oadmTheta2 h β (fun s ↦ sadmSampleObj p h F θk (x (sampleIdx s))) g C t := by
  rw [sadmTheta2, sadmIterates, oadmTheta2_def]

theorem sadmAvgTheta1_eq_oadmAvgTheta1 (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (T : ℕ) :
    sadmAvgTheta1 p h β F θk x g C sampleIdx T =
      oadmAvgTheta1 h β (fun s ↦ sadmSampleObj p h F θk (x (sampleIdx s))) g C T := by
  rfl

theorem sadmAvgTheta2_eq_oadmAvgTheta2 (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (T : ℕ) :
    sadmAvgTheta2 p h β F θk x g C sampleIdx T =
      oadmAvgTheta2 h β (fun s ↦ sadmSampleObj p h F θk (x (sampleIdx s))) g C T := by
  rfl

theorem sadmAvgTheta1_def (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (T : ℕ) :
    sadmAvgTheta1 p h β F θk x g C sampleIdx T =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, sadmTheta1 p h β F θk x g C sampleIdx t := by
  rw [sadmAvgTheta1_eq_oadmAvgTheta1, oadmAvgTheta1_def]
  simp_rw [sadmTheta1_eq_oadmTheta1]

theorem sadmAvgTheta2_def (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (sampleIdx : ℕ → Fin n) (T : ℕ) :
    sadmAvgTheta2 p h β F θk x g C sampleIdx T =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, sadmTheta2 p h β F θk x g C sampleIdx (t + 1) := by
  rw [sadmAvgTheta2_eq_oadmAvgTheta2, oadmAvgTheta2_def]
  simp_rw [sadmTheta2_eq_oadmTheta2]

/-- Objective residual $R^T = F^{(k)}(\bar{\theta}_1^T) + g(\bar{\theta}_2^T) -
F^{(k)}(\theta^*) - g(\theta^*)$ on $\mathcal{C}$ (`main.tex`, line 570). -/
noncomputable def sadmResidual (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θk θStar θ₁Bar θ₂Bar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sadmAvgObj p h F x θk θ₁Bar + g θ₂Bar - (sadmAvgObj p h F x θk θStar + g θStar)

theorem sadmResidual_def (p h : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θk θStar θ₁Bar θ₂Bar : EuclideanSpace ℝ (Fin d)) :
    sadmResidual p h F x g θk θStar θ₁Bar θ₂Bar =
      sadmAvgObj p h F x θk θ₁Bar + g θ₂Bar - (sadmAvgObj p h F x θk θStar + g θStar) := by
  rfl

/-- Martingale difference term $\delta_t = F^{(k)}(\theta_1^t) - F^{(k)}(\theta_1^t; x_t) -
F^{(k)}(\theta^*) + F^{(k)}(\theta^*; x_t)$ (`suppl.tex`, line 95). -/
noncomputable def sadmSampleDelta (p h : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θStar θ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (i : Fin n) : ℝ :=
  sadmAvgObj p h F x θk θ - sadmSampleObj p h F θk (x i) θ -
    (sadmAvgObj p h F x θk θStar - sadmSampleObj p h F θk (x i) θStar)

theorem sadmSampleDelta_def (p h : ℝ) {d m N : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θStar θ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin m))
    (i : Fin n) :
    sadmSampleDelta p h F θk θStar θ x i =
      sadmAvgObj p h F x θk θ - sadmSampleObj p h F θk (x i) θ -
        (sadmAvgObj p h F x θk θStar - sadmSampleObj p h F θk (x i) θStar) := by
  rfl

theorem sadmTheta1_congr (p h β : ℝ) {d m N n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (idx₁ idx₂ : ℕ → Fin n) (t : ℕ) (hidx : ∀ s < t, idx₁ s = idx₂ s) :
    sadmTheta1 p h β F θk x g C idx₁ t = sadmTheta1 p h β F θk x g C idx₂ t := by
  rw [sadmTheta1_eq_oadmTheta1, sadmTheta1_eq_oadmTheta1]
  exact oadmTheta1_congr h β _ _ g C t fun s hs ↦ by rw [hidx s hs]

theorem sadmTheta1_mem {p h β : ℝ} {d m N n : ℕ} (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C)
    (sampleIdx : ℕ → Fin n) (t : ℕ) :
    sadmTheta1 p h β F θk x g C sampleIdx t ∈ C := by
  rw [sadmTheta1_eq_oadmTheta1]
  exact oadmTheta1_mem hh hβ hC_closed h0
    (fun s _ ↦ (continuous_sadmSampleObj hp h F θk (x (sampleIdx s))).continuousOn)
    (fun s _ ↦ strongConvexOn_sadmSampleObj hp h F θk (x (sampleIdx s)) hC_conv)

theorem sadmTheta2_mem {p h β : ℝ} {d m N n : ℕ} (hβ : 0 < β)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_closed : IsClosed C) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (sampleIdx : ℕ → Fin n) (t : ℕ) :
    sadmTheta2 p h β F θk x g C sampleIdx t ∈ C := by
  rw [sadmTheta2_eq_oadmTheta2]
  exact oadmTheta2_mem hβ hC_closed h0 hg_cont hg_sc t

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Existence and uniqueness of the optimal solution $\theta^*$ of Problem `` on
a nonempty closed convex set $\mathcal{C}$. -/
theorem existsUnique_isMinOn_sadmAvgObj_add_g {p h β : ℝ} {d m N n : ℕ} (hp : 1 ≤ p)
    (hh : 0 < h) (hβ : 0 < β) (hn : 0 < n)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (θk : EuclideanSpace ℝ (Fin d)) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g) :
    ∃! θStar : EuclideanSpace ℝ (Fin d), θStar ∈ C ∧
      ∀ θ ∈ C, sadmAvgObj p h F x θk θStar + g θStar ≤ sadmAvgObj p h F x θk θ + g θ := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ sadmAvgObj p h F x θk θ + g θ
  have hcont : ContinuousOn φ C := by
    have havg : Continuous (sadmAvgObj p h F x θk) := by
      rw [sadmAvgObj_def]
      refine continuous_const.mul (continuous_finset_sum_real _ fun i _ ↦ ?_)
      exact continuous_sadmSampleObj hp h F θk (x i)
    exact havg.continuousOn.add hg_cont
  have hsc : StrongConvexOn C (h + β) φ := by
    have havg_sc : StrongConvexOn C h (sadmAvgObj p h F x θk) := by
      rw [strongConvexOn_iff_convex]
      refine ⟨hC_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩
      simp only [sadmAvgObj_apply, smul_eq_mul]
      have hsc_i : ∀ i : Fin n,
          sadmSampleObj p h F θk (x i) (a • u + b • v) - (h / 2) * ‖a • u + b • v‖ ^ 2 ≤
            a * (sadmSampleObj p h F θk (x i) u - (h / 2) * ‖u‖ ^ 2) +
              b * (sadmSampleObj p h F θk (x i) v - (h / 2) * ‖v‖ ^ 2) := fun i ↦ by
        have hi := (strongConvexOn_iff_convex.mp
          (strongConvexOn_sadmSampleObj hp h F θk (x i) hC_conv)).2 hu hv ha hb hab
        simpa [smul_eq_mul] using hi
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsc_i i
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum hinv_nn
      have hlin :
          (1 / (n : ℝ)) * ((n : ℝ) * ((h / 2) * ‖a • u + b • v‖ ^ 2)) =
            (h / 2) * ‖a • u + b • v‖ ^ 2 := by field_simp [hn']
      have hlin2 :
          (1 / (n : ℝ)) * (a * (n : ℝ) * ((h / 2) * ‖u‖ ^ 2)) =
            a * ((h / 2) * ‖u‖ ^ 2) := by field_simp [hn']
      have hlin3 :
          (1 / (n : ℝ)) * (b * (n : ℝ) * ((h / 2) * ‖v‖ ^ 2)) =
            b * ((h / 2) * ‖v‖ ^ 2) := by field_simp [hn']
      linarith
    rw [strongConvexOn_iff_convex]
    have hsum_cvx := (strongConvexOn_iff_convex.mp havg_sc).add (strongConvexOn_iff_convex.mp hg_sc)
    convert hsum_cvx using 1
    ext θ
    dsimp [φ]
    ring
  exact oadm_existsUnique_isMinOn_of_strongConvexOn hC_ne hC_closed hcont hsc (by positivity)

/-- Lemma 1 (``) objective regret bound `` specialized to
single-sample SADM (`suppl.tex`, lines 58--61). -/
theorem sadm_lemma1_obj_bound {p h β MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMD : 0 ≤ MD)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} (T : ℕ)
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) (sampleIdx : ℕ → Fin n) :
    ∑ t ∈ Finset.range T,
        (sadmSampleObj p h F θk (x (sampleIdx t)) (sadmTheta1 p h β F θk x g C sampleIdx t) +
          g (sadmTheta2 p h β F θk x g C sampleIdx (t + 1)) -
          (sadmSampleObj p h F θk (x (sampleIdx t)) θStar + g θStar)) ≤
      ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h) *
          Real.log ((T : ℝ) + 1) +
        ((β + h) / 2) * (Metric.diam C) ^ 2 := by
  have heq :
      Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C =
        (N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C := by
    rw [sqrt_mul_oadmLipConst]
  rw [← heq]
  simp_rw [sadmTheta1_eq_oadmTheta1, sadmTheta2_eq_oadmTheta2]
  exact oadm_regret_sum_le T hh hβ hC_closed hC_bdd h0 hθS
    (fun t _ ↦ (continuous_sadmSampleObj hp h F θk (x (sampleIdx t))).continuousOn)
    (fun t _ ↦ strongConvexOn_sadmSampleObj hp h F θk (x (sampleIdx t)) hC_conv)
    (fun t _ θ₁ hθ₁ θ₂ hθ₂ ↦
      abs_sadmSampleObj_sub_le hp hh.le hMD hC_bdd hθk (hJac (sampleIdx t)) hθ₁ hθ₂)
    hg_cont hg_sc hg0 hg_nonneg

/-- Repaired Lemma 1 (``) feasibility bound `` and
deterministic $O(\log T / T)$ feasibility convergence `` for single-sample
SADM. -/
theorem sadm_avg_feasibility_sq_le {p h β MD LG : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMD : 0 ≤ MD)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |g θ₁ - g θ₂| ≤ LG * ‖θ₁ - θ₂‖)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) (sampleIdx : ℕ → Fin n) :
    ‖sadmAvgTheta1 p h β F θk x g C sampleIdx T -
        sadmAvgTheta2 p h β F θk x g C sampleIdx T‖ ^ 2 ≤
      (2 / (T : ℝ)) *
        ((2 / β) * (Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C + LG) *
            Metric.diam C * (1 + Real.log (T : ℝ)) +
          (1 + h / β) * (Metric.diam C) ^ 2) :=
  oadm_avg_feasibility_sq_le hT hh hβ hC_closed hC_bdd h0 hθS
    (fun t _ ↦ (continuous_sadmSampleObj hp h F θk (x (sampleIdx t))).continuousOn)
    (fun t _ ↦ strongConvexOn_sadmSampleObj hp h F θk (x (sampleIdx t)) hC_conv)
    (fun t _ _ hθ₁ _ hθ₂ ↦
      abs_sadmSampleObj_sub_le hp hh.le hMD hC_bdd hθk (hJac (sampleIdx t)) hθ₁ hθ₂)
    hg_cont hg_sc hg_lip hg0 hg_nonneg

private theorem sadmAvgObj_convexOn {p h : ℝ} {d m N n : ℕ} (hp : 1 ≤ p) (hh : 0 ≤ h)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (x : Fin n → EuclideanSpace ℝ (Fin m)) (θk : EuclideanSpace ℝ (Fin d))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) :
    ConvexOn ℝ C (sadmAvgObj p h F x θk) := by
  refine ⟨hC, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [sadmAvgObj_apply, smul_eq_mul]
  have hi : ∀ i : Fin n,
      sadmSampleObj p h F θk (x i) (a • u + b • v) ≤
        a * sadmSampleObj p h F θk (x i) u + b * sadmSampleObj p h F θk (x i) v := fun i ↦ by
    have hsc := (strongConvexOn_sadmSampleObj hp h F θk (x i) hC).convexOn (fun _ ↦ by positivity)
    simpa [smul_eq_mul] using hsc.2 hu hv ha hb hab
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  nlinarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

/-- Deterministic pathwise residual inequality (``, `suppl.tex`, lines 88--95)
bounding $R^T$ by the Lemma 1 deterministic regret rate plus the sample average of $\delta_t$. -/
theorem sadm_residual_le_obj_bound_add_martingale {p h β MD : ℝ} {d m N n : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMD : 0 ≤ MD)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) (sampleIdx : ℕ → Fin n) :
    sadmResidual p h F x g θk θStar (sadmAvgTheta1 p h β F θk x g C sampleIdx T)
        (sadmAvgTheta2 p h β F θk x g C sampleIdx T) ≤
      ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
          Real.log ((T : ℝ) + 1) +
        ((β + h) / (2 * T)) * (Metric.diam C) ^ 2 +
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          sadmSampleDelta p h F θk θStar (sadmTheta1 p h β F θk x g C sampleIdx t) x
            (sampleIdx t) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ₁_mem : ∀ t ∈ Finset.range T, sadmTheta1 p h β F θk x g C sampleIdx t ∈ C :=
    fun t _ ↦ sadmTheta1_mem hp hh hβ F θk x g hC_conv hC_closed h0 sampleIdx t
  have hθ₂_mem : ∀ t ∈ Finset.range T, sadmTheta2 p h β F θk x g C sampleIdx (t + 1) ∈ C :=
    fun t _ ↦ sadmTheta2_mem hβ F θk x g hC_closed h0 hg_cont hg_sc sampleIdx (t + 1)
  have hF_jensen :
      sadmAvgObj p h F x θk (sadmAvgTheta1 p h β F θk x g C sampleIdx T) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          sadmAvgObj p h F x θk (sadmTheta1 p h β F θk x g C sampleIdx t) := by
    have hc := (sadmAvgObj_convexOn hp hh.le F x θk hC_conv).map_sum_le
      (t := Finset.range T) (w := fun _ ↦ (1 / (T : ℝ)))
      (p := fun t ↦ sadmTheta1 p h β F θk x g C sampleIdx t)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hTpos.ne'])
      hθ₁_mem
    rw [sadmAvgTheta1_def]
    simpa [Finset.smul_sum, smul_eq_mul, Finset.mul_sum] using hc
  have hg_jensen :
      g (sadmAvgTheta2 p h β F θk x g C sampleIdx T) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          g (sadmTheta2 p h β F θk x g C sampleIdx (t + 1)) := by
    have hc := (hg_sc.convexOn (fun _ ↦ by positivity)).map_sum_le
      (t := Finset.range T) (w := fun _ ↦ (1 / (T : ℝ)))
      (p := fun t ↦ sadmTheta2 p h β F θk x g C sampleIdx (t + 1))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hTpos.ne'])
      hθ₂_mem
    rw [sadmAvgTheta2_def]
    simpa [Finset.smul_sum, smul_eq_mul, Finset.mul_sum] using hc
  have hsplit :
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (sadmAvgObj p h F x θk (sadmTheta1 p h β F θk x g C sampleIdx t) +
            g (sadmTheta2 p h β F θk x g C sampleIdx (t + 1)) -
            (sadmAvgObj p h F x θk θStar + g θStar)) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (sadmSampleObj p h F θk (x (sampleIdx t)) (sadmTheta1 p h β F θk x g C sampleIdx t) +
            g (sadmTheta2 p h β F θk x g C sampleIdx (t + 1)) -
            (sadmSampleObj p h F θk (x (sampleIdx t)) θStar + g θStar)) +
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          sadmSampleDelta p h F θk θStar (sadmTheta1 p h β F θk x g C sampleIdx t) x
            (sampleIdx t) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sadmSampleDelta_def]
    ring
  have hres_le :
      sadmResidual p h F x g θk θStar (sadmAvgTheta1 p h β F θk x g C sampleIdx T)
          (sadmAvgTheta2 p h β F θk x g C sampleIdx T) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (sadmAvgObj p h F x θk (sadmTheta1 p h β F θk x g C sampleIdx t) +
            g (sadmTheta2 p h β F θk x g C sampleIdx (t + 1)) -
            (sadmAvgObj p h F x θk θStar + g θStar)) := by
    rw [sadmResidual_def]
    have hconst :
        sadmAvgObj p h F x θk θStar + g θStar =
          (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, (sadmAvgObj p h F x θk θStar + g θStar) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hTpos.ne']
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
    linarith [hF_jensen, hg_jensen]
  have hlem := mul_le_mul_of_nonneg_left
    (sadm_lemma1_obj_bound hp hh hβ hMD T hC_conv hC_closed hC_bdd h0 hθk hθS hJac hg_cont
      hg_sc hg0 hg_nonneg sampleIdx)
    (by positivity : 0 ≤ 1 / (T : ℝ))
  have hid :
      (1 / (T : ℝ)) *
          (((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h) *
            Real.log ((T : ℝ) + 1) + ((β + h) / 2) * (Metric.diam C) ^ 2) =
        ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
            Real.log ((T : ℝ) + 1) + ((β + h) / (2 * T)) * (Metric.diam C) ^ 2 := by
    field_simp [hh.ne', hTpos.ne']
  linarith [hres_le, hsplit, hlem, hid]

/-! ### Mini-Batch SADM Definitions and Pathwise Bounds (`append:corbatch`) -/

/-- Mini-batch SADM iterate sequence driven by batch indices `batchIdx : ℕ → Fin J → Fin n`
(Appendix ``). -/
noncomputable def sadmBatchIterates (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  oadmIterates h β (fun s ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx s j))) g C t

/-- First primal iterate $\theta_1^t$ of mini-batch SADM. -/
noncomputable def sadmBatchTheta1 (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (sadmBatchIterates p h β F θk x g C batchIdx t).1

/-- Second primal iterate $\theta_2^t$ of mini-batch SADM. -/
noncomputable def sadmBatchTheta2 (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (sadmBatchIterates p h β F θk x g C batchIdx t).2.1

/-- Time-averaged first primal iterate $\bar{\theta}_1^T$ of mini-batch SADM. -/
noncomputable def sadmBatchAvgTheta1 (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  oadmAvgTheta1 h β (fun s ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx s j))) g C T

/-- Time-averaged second primal iterate $\bar{\theta}_2^T$ of mini-batch SADM. -/
noncomputable def sadmBatchAvgTheta2 (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  oadmAvgTheta2 h β (fun s ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx s j))) g C T

theorem sadmBatchTheta1_eq_oadmTheta1 (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (t : ℕ) :
    sadmBatchTheta1 p h β F θk x g C batchIdx t =
      oadmTheta1 h β (fun s ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx s j))) g C t := by
  rw [sadmBatchTheta1, sadmBatchIterates, oadmTheta1_def]

theorem sadmBatchTheta2_eq_oadmTheta2 (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (t : ℕ) :
    sadmBatchTheta2 p h β F θk x g C batchIdx t =
      oadmTheta2 h β (fun s ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx s j))) g C t := by
  rw [sadmBatchTheta2, sadmBatchIterates, oadmTheta2_def]

theorem sadmBatchAvgTheta1_eq_oadmAvgTheta1 (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (T : ℕ) :
    sadmBatchAvgTheta1 p h β F θk x g C batchIdx T =
      oadmAvgTheta1 h β (fun s ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx s j)))
        g C T := by
  rfl

theorem sadmBatchAvgTheta2_eq_oadmAvgTheta2 (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (T : ℕ) :
    sadmBatchAvgTheta2 p h β F θk x g C batchIdx T =
      oadmAvgTheta2 h β (fun s ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx s j)))
        g C T := by
  rfl

theorem sadmBatchAvgTheta1_def (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (T : ℕ) :
    sadmBatchAvgTheta1 p h β F θk x g C batchIdx T =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, sadmBatchTheta1 p h β F θk x g C batchIdx t := by
  rw [sadmBatchAvgTheta1_eq_oadmAvgTheta1, oadmAvgTheta1_def]
  simp_rw [sadmBatchTheta1_eq_oadmTheta1]

theorem sadmBatchAvgTheta2_def (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (batchIdx : ℕ → Fin J → Fin n) (T : ℕ) :
    sadmBatchAvgTheta2 p h β F θk x g C batchIdx T =
      (1 / (T : ℝ)) •
        ∑ t ∈ Finset.range T, sadmBatchTheta2 p h β F θk x g C batchIdx (t + 1) := by
  rw [sadmBatchAvgTheta2_eq_oadmAvgTheta2, oadmAvgTheta2_def]
  simp_rw [sadmBatchTheta2_eq_oadmTheta2]

/-- Mini-batch martingale difference term $\delta_t^{\mathrm{batch}}$. -/
noncomputable def sadmBatchDelta (p h : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θStar θ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (batch : Fin J → Fin n) : ℝ :=
  sadmAvgObj p h F x θk θ - sadmBatchSampleObj p h F θk (fun j ↦ x (batch j)) θ -
    (sadmAvgObj p h F x θk θStar - sadmBatchSampleObj p h F θk (fun j ↦ x (batch j)) θStar)

theorem sadmBatchDelta_def (p h : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θStar θ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (batch : Fin J → Fin n) :
    sadmBatchDelta p h F θk θStar θ x batch =
      sadmAvgObj p h F x θk θ - sadmBatchSampleObj p h F θk (fun j ↦ x (batch j)) θ -
        (sadmAvgObj p h F x θk θStar -
          sadmBatchSampleObj p h F θk (fun j ↦ x (batch j)) θStar) := by
  rfl

theorem sadmBatchDelta_eq_avg {p h : ℝ} {d m N n J : ℕ} (hJ : 0 < J)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk θStar θ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (batch : Fin J → Fin n) :
    sadmBatchDelta p h F θk θStar θ x batch =
      (1 / (J : ℝ)) * ∑ j : Fin J, sadmSampleDelta p h F θk θStar θ x (batch j) := by
  have hJ' : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [sadmBatchDelta_def, sadmBatchSampleObj_eq_avg_sadmSampleObj hJ,
    sadmBatchSampleObj_eq_avg_sadmSampleObj hJ]
  simp only [sadmSampleDelta_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hJ']

theorem sadmBatchTheta1_congr (p h β : ℝ) {d m N n J : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (idx₁ idx₂ : ℕ → Fin J → Fin n) (t : ℕ) (hidx : ∀ s < t, idx₁ s = idx₂ s) :
    sadmBatchTheta1 p h β F θk x g C idx₁ t = sadmBatchTheta1 p h β F θk x g C idx₂ t := by
  rw [sadmBatchTheta1_eq_oadmTheta1, sadmBatchTheta1_eq_oadmTheta1]
  exact oadmTheta1_congr h β _ _ g C t fun s hs ↦ by rw [hidx s hs]

theorem sadmBatchTheta1_mem {p h β : ℝ} {d m N n J : ℕ} (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N))
    (θk : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C)
    (batchIdx : ℕ → Fin J → Fin n) (t : ℕ) :
    sadmBatchTheta1 p h β F θk x g C batchIdx t ∈ C := by
  rw [sadmBatchTheta1_eq_oadmTheta1]
  exact oadmTheta1_mem hh hβ hC_closed h0
    (fun s _ ↦ (continuous_sadmBatchSampleObj hp h F θk _).continuousOn)
    (fun s _ ↦ strongConvexOn_sadmBatchSampleObj hp h F θk _ hC_conv)

/-- Mini-batch deterministic $O(\log T / T)$ feasibility convergence
(``). -/
theorem sadmBatch_avg_feasibility_sq_le {p h β MD LG : ℝ} {d m N n J : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMD : 0 ≤ MD) (hJ : 0 < J)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg_lip : ∀ θ₁ ∈ C, ∀ θ₂ ∈ C, |g θ₁ - g θ₂| ≤ LG * ‖θ₁ - θ₂‖)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) (batchIdx : ℕ → Fin J → Fin n) :
    ‖sadmBatchAvgTheta1 p h β F θk x g C batchIdx T -
        sadmBatchAvgTheta2 p h β F θk x g C batchIdx T‖ ^ 2 ≤
      (2 / (T : ℝ)) *
        ((2 / β) * (Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C + LG) *
            Metric.diam C * (1 + Real.log (T : ℝ)) +
          (1 + h / β) * (Metric.diam C) ^ 2) :=
  oadm_avg_feasibility_sq_le hT hh hβ hC_closed hC_bdd h0 hθS
    (fun t _ ↦ (continuous_sadmBatchSampleObj hp h F θk (fun j ↦ x (batchIdx t j))).continuousOn)
    (fun t _ ↦ strongConvexOn_sadmBatchSampleObj hp h F θk (fun j ↦ x (batchIdx t j)) hC_conv)
    (fun t _ _ hθ₁ _ hθ₂ ↦
      abs_sadmBatchSampleObj_sub_le hp hh.le hMD hJ hC_bdd hθk (fun j ↦ hJac (batchIdx t j))
        hθ₁ hθ₂)
    hg_cont hg_sc hg_lip hg0 hg_nonneg

/-- Mini-batch pathwise residual inequality (``). -/
theorem sadmBatch_residual_le_obj_bound_add_martingale {p h β MD : ℝ} {d m N n J : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hβ : 0 < β) (hMD : 0 ≤ MD) (hJ : 0 < J)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)}
    {x : Fin n → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} {θk θStar : EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hT : 1 ≤ T) (hC_conv : Convex ℝ C) (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ C) (hθk : θk ∈ C) (hθS : θStar ∈ C)
    (hJac : ∀ i : Fin n, ∀ r : Fin N, ∀ j : Fin d, |jacobianEntry F (x i) θk r j| ≤ MD)
    (hg_cont : ContinuousOn g C) (hg_sc : StrongConvexOn C β g)
    (hg0 : g 0 = 0) (hg_nonneg : ∀ θ ∈ C, 0 ≤ g θ) (batchIdx : ℕ → Fin J → Fin n) :
    sadmResidual p h F x g θk θStar (sadmBatchAvgTheta1 p h β F θk x g C batchIdx T)
        (sadmBatchAvgTheta2 p h β F θk x g C batchIdx T) ≤
      ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
          Real.log ((T : ℝ) + 1) +
        ((β + h) / (2 * T)) * (Metric.diam C) ^ 2 +
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          sadmBatchDelta p h F θk θStar (sadmBatchTheta1 p h β F θk x g C batchIdx t) x
            (batchIdx t) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hθ₁_mem : ∀ t ∈ Finset.range T, sadmBatchTheta1 p h β F θk x g C batchIdx t ∈ C :=
    fun t _ ↦ sadmBatchTheta1_mem hp hh hβ F θk x g hC_conv hC_closed h0 batchIdx t
  have hθ₂_mem : ∀ t ∈ Finset.range T, sadmBatchTheta2 p h β F θk x g C batchIdx (t + 1) ∈ C := by
    intro t _
    rw [sadmBatchTheta2_eq_oadmTheta2]
    exact oadmTheta2_mem hβ hC_closed h0 hg_cont hg_sc (t + 1)
  have hF_jensen :
      sadmAvgObj p h F x θk (sadmBatchAvgTheta1 p h β F θk x g C batchIdx T) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          sadmAvgObj p h F x θk (sadmBatchTheta1 p h β F θk x g C batchIdx t) := by
    have hc := (sadmAvgObj_convexOn hp hh.le F x θk hC_conv).map_sum_le
      (t := Finset.range T) (w := fun _ ↦ (1 / (T : ℝ)))
      (p := fun t ↦ sadmBatchTheta1 p h β F θk x g C batchIdx t)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hTpos.ne'])
      hθ₁_mem
    rw [sadmBatchAvgTheta1_def]
    simpa [Finset.smul_sum, smul_eq_mul, Finset.mul_sum] using hc
  have hg_jensen :
      g (sadmBatchAvgTheta2 p h β F θk x g C batchIdx T) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          g (sadmBatchTheta2 p h β F θk x g C batchIdx (t + 1)) := by
    have hc := (hg_sc.convexOn (fun _ ↦ by positivity)).map_sum_le
      (t := Finset.range T) (w := fun _ ↦ (1 / (T : ℝ)))
      (p := fun t ↦ sadmBatchTheta2 p h β F θk x g C batchIdx (t + 1))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hTpos.ne'])
      hθ₂_mem
    rw [sadmBatchAvgTheta2_def]
    simpa [Finset.smul_sum, smul_eq_mul, Finset.mul_sum] using hc
  have hregret := oadm_regret_sum_le
    (ft := fun t ↦ sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx t j)))
    (g := g) (C := C) (θStar := θStar)
    (LF := Real.sqrt d * oadmLipConst p N d MD + h * Metric.diam C) T
    hh hβ hC_closed hC_bdd h0 hθS
    (fun t _ ↦ (continuous_sadmBatchSampleObj hp h F θk _).continuousOn)
    (fun t _ ↦ strongConvexOn_sadmBatchSampleObj hp h F θk _ hC_conv)
    (fun t _ θ₁ hθ₁ θ₂ hθ₂ ↦
      abs_sadmBatchSampleObj_sub_le hp hh.le hMD hJ hC_bdd hθk (fun j ↦ hJac (batchIdx t j))
        hθ₁ hθ₂)
    hg_cont hg_sc hg0 hg_nonneg
  rw [sqrt_mul_oadmLipConst] at hregret
  simp_rw [← sadmBatchTheta1_eq_oadmTheta1, ← sadmBatchTheta2_eq_oadmTheta2] at hregret
  have hsplit :
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (sadmAvgObj p h F x θk (sadmBatchTheta1 p h β F θk x g C batchIdx t) +
            g (sadmBatchTheta2 p h β F θk x g C batchIdx (t + 1)) -
            (sadmAvgObj p h F x θk θStar + g θStar)) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx t j))
              (sadmBatchTheta1 p h β F θk x g C batchIdx t) +
            g (sadmBatchTheta2 p h β F θk x g C batchIdx (t + 1)) -
            (sadmBatchSampleObj p h F θk (fun j ↦ x (batchIdx t j)) θStar + g θStar)) +
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          sadmBatchDelta p h F θk θStar (sadmBatchTheta1 p h β F θk x g C batchIdx t) x
            (batchIdx t) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sadmBatchDelta_def]
    ring
  have hres_le :
      sadmResidual p h F x g θk θStar (sadmBatchAvgTheta1 p h β F θk x g C batchIdx T)
          (sadmBatchAvgTheta2 p h β F θk x g C batchIdx T) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (sadmAvgObj p h F x θk (sadmBatchTheta1 p h β F θk x g C batchIdx t) +
            g (sadmBatchTheta2 p h β F θk x g C batchIdx (t + 1)) -
            (sadmAvgObj p h F x θk θStar + g θStar)) := by
    rw [sadmResidual_def]
    have hconst :
        sadmAvgObj p h F x θk θStar + g θStar =
          (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, (sadmAvgObj p h F x θk θStar + g θStar) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hTpos.ne']
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
    linarith [hF_jensen, hg_jensen]
  have hlem := mul_le_mul_of_nonneg_left hregret (by positivity : 0 ≤ 1 / (T : ℝ))
  have hid :
      (1 / (T : ℝ)) *
          (((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h) *
            Real.log ((T : ℝ) + 1) + ((β + h) / 2) * (Metric.diam C) ^ 2) =
        ((N : ℝ) ^ (1 / p) * (d : ℝ) * MD + h * Metric.diam C) ^ 2 / (2 * h * T) *
            Real.log ((T : ℝ) + 1) + ((β + h) / (2 * T)) * (Metric.diam C) ^ 2 := by
    field_simp [hh.ne', hTpos.ne']
  linarith [hres_le, hsplit, hlem, hid]

end Papers.arxiv_2106_10759
