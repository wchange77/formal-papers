module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Suraj Srinivas, Simon
   Lacoste-Julien, "Data-Efficient Structured Pruning via Submodular Optimization",
   arXiv:2203.04940 (v1), https://arxiv.org/abs/2203.04940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2203_04940.PruningObjectives

/-!
# Layerwise and Multilayer Pruning Error Convergence Bounds

Extended greedy target-size approximation bounds, layerwise symmetric and asymmetric pruning
error bounds, and single-layer and multilayer global network output error bounds for
`arXiv:2203.04940v1` under standard Lean axioms:

* **Extended greedy target-size guarantee**: `greedy_approx_card_target` proves the
  `(1 - exp(-γ_{S_hat, k*} * k / k*))` greedy approximation ratio against target subsets `T` of
  size at most `k*`, using the step-gain engine `greedy_approx_of_step_gain`.
* **Layerwise error bounds**: `layerError_pruningObj` and `layerError_asymPruningObj` bound the
  Frobenius squared input change after `k`-step greedy neuron selection and optimal reweighting at
  exponential rate `exp(-γ_{S_hat, |V|} * k / |V|)`.
* **Single-layer and multilayer global error bounds**: `FeedforwardNet`, `globalError_onelayer`,
  `globalError_multilayer_seq_norm` (unsquared telescope bound), `globalError_multilayer_seq`
  (Cauchy–Schwarz squared bound with factor `L` and `‖B_ℓ * W_ℓ‖_F^2`),
  `globalError_multilayer_asym_step`, `globalError_multilayer_asym`, and
  `globalError_multilayer_asym_of_mul_lip` (recovering the recursive asymmetric display when
  suffix Lipschitz constants factor multiplicatively).

## Main declarations

* `Papers.arxiv_2203_04940.greedy_approx_card_target`
* `Papers.arxiv_2203_04940.layerError_pruningObj`
* `Papers.arxiv_2203_04940.layerError_asymPruningObj`
* `Papers.arxiv_2203_04940.globalError_onelayer`
* `Papers.arxiv_2203_04940.FeedforwardNet`
* `Papers.arxiv_2203_04940.globalError_multilayer_seq_norm`
* `Papers.arxiv_2203_04940.globalError_multilayer_seq`
* `Papers.arxiv_2203_04940.globalError_multilayer_asym_step`
* `Papers.arxiv_2203_04940.globalError_multilayer_asym`
* `Papers.arxiv_2203_04940.globalError_multilayer_asym_of_mul_lip`

## Source correspondence

* `error-bounds.tex` (,  Proposition 5.1,
   Corollary 5.2,
  Corollary 5.3) and `appendix-proofs.tex` (, lines 241–284).

## Formalization Notes

* **Sequential multilayer bound (`arXiv:2203.04940v1`, `error-bounds.tex` line 29,
  `appendix-proofs.tex` lines 266–270)**: the proof applies the triangle inequality to the norm
  telescope `‖y - y^{\hat{S}_L}‖_2 ≤ ∑_{ℓ=1}^L ‖y^{\hat{S}_ℓ} - y^{\hat{S}_{ℓ-1}}‖_2`, whose
  square introduces a Cauchy–Schwarz factor `L` (`(∑_{ℓ=1}^L u_ℓ)^2 ≤ L ∑_{ℓ=1}^L u_ℓ^2`), not
  `∑_{ℓ=1}^L u_ℓ^2`; moreover, sequential greedy pruning acts on the updated activations `B^ℓ`,
  giving factors `‖B^ℓ W^{ℓ+1}‖_F^2` rather than `‖A^ℓ W^{ℓ+1}‖_F^2` (as written in line 29 of
  `error-bounds.tex`). Formalized sharply in `globalError_multilayer_seq_norm` and
  `globalError_multilayer_seq` (counterexamples in `ErrorBoundsCounterexamples`).
* **Asymmetric multilayer bound (`arXiv:2203.04940v1`, `error-bounds.tex` line 31,
  `appendix-proofs.tex` lines 278–282)**: the statement assumes Lipschitz continuity only for each
  suffix map `H_ℓ`, whereas the proof assumes that `H_{L-1} = H_L ∘ H_{L-1}^L` satisfies
  `‖H_{L-1}‖_{Lip} = ‖H_L‖_{Lip} ‖H_{L-1}^L‖_{Lip}` with `A^L W^{L+1} = H_{L-1}^L(A^{L-1} W^L)`
  and `B^L W^{L+1} = H_{L-1}^L(B^{L-1}_{\tilde{S}_{L-1}} \tilde{W}^L)`. For composite maps,
  `‖H_1‖_{Lip}` can vanish even when `‖H_2‖_{Lip} > 0` and `‖H_1^2‖_{Lip} > 0`. Formalized sharply
  in `globalError_multilayer_asym_step`, `globalError_multilayer_asym`, and
  `globalError_multilayer_asym_of_mul_lip` (counterexample in `ErrorBoundsCounterexamples`).
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Extended Greedy Target-Size Bound and Layerwise Error Bounds -/

/-- Extended greedy weak-submodular approximation bound against an arbitrary target cardinality cap
`kStar ≥ 1`: for any non-negative (`0 ≤ F ∅`) monotone `F` and any `T` with `T.card ≤ kStar`,
`(1 - exp (-submodularityRatio F (greedyPrune F k) kStar * k / kStar)) * F T ≤
F (greedyPrune F k)`. -/
theorem greedy_approx_card_target {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) (k : ℕ) {kStar : ℕ}
    (hkStar : 1 ≤ kStar) {T : Finset E} (hTk : T.card ≤ kStar) :
    (1 - Real.exp
          (-submodularityRatio F (greedyPrune F k) kStar * (k : ℝ) / (kStar : ℝ))) * F T ≤
      F (greedyPrune F k) := by
  have hP : 0 ≤ F T - F ∅ := sub_nonneg.mpr (hm (Finset.empty_subset T))
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [h0]
  · let score : E → Finset E → ℝ := fun x S ↦ F (insert x S)
    let S_hat := greedyPrune F k
    let seq := greedyPoolSeq score Finset.univ
    let A : ℕ → ℝ := fun i ↦ F (seq (i + 1)) - F (seq i)
    let γ := submodularityRatio F S_hat kStar
    let α : ℝ := γ * (k : ℝ) / (kStar : ℝ)
    have hγ0 : 0 ≤ γ := hm.submodularityRatio_nonneg S_hat kStar
    have hγ1 : γ ≤ 1 := submodularityRatio_le_one F S_hat hkStar
    have hkStar_pos : (0 : ℝ) < kStar := Nat.cast_pos.mpr hkStar
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hα_le : α ≤ k := by
      dsimp only [α]
      rw [div_le_iff₀ hkStar_pos]
      have h1 : γ * (k : ℝ) ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hγ1 hk_r.le
      have h2 : (1 : ℝ) * k ≤ k * (kStar : ℝ) := by
        rw [one_mul]
        exact le_mul_of_one_le_right hk_r.le (by exact_mod_cast hkStar)
      exact h1.trans h2
    have hS_hat_eq : S_hat = greedyPoolSet score Finset.univ k := greedyPrune_def F k
    have hsum_seq : ∀ i : ℕ, ∑ j ∈ Finset.range i, A j = F (seq i) - F ∅ := fun i ↦ by
      induction i with
      | zero => simp [seq]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [A]
        ring
    have hstep : ∀ i < k, α / k * ((F T - F ∅) - ∑ j ∈ Finset.range i, A j) ≤ A i := by
      intro i hi
      rw [hsum_seq i]
      have hAi_nonneg : 0 ≤ A i :=
        sub_nonneg.mpr (hm (subset_greedyPoolStep score Finset.univ (seq i)))
      have hrem_eq : (F T - F ∅) - (F (seq i) - F ∅) = F T - F (seq i) := by ring
      rw [hrem_eq]
      by_cases hrem : F T - F (seq i) ≤ 0
      · have hα0 : 0 ≤ α := div_nonneg (mul_nonneg hγ0 hk_r.le) hkStar_pos.le
        exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hα0 hk_r.le) hrem).trans hAi_nonneg
      · push Not at hrem
        let Ri := T \ seq i
        have hRi_ne : Ri.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hRi0
          linarith [hm (Finset.sdiff_eq_empty_iff_subset.mp hRi0)]
        have hU_ne : (Finset.univ : Finset E).Nonempty := hRi_ne.mono (Finset.subset_univ Ri)
        obtain ⟨m, _, hm_eq, hm_max⟩ :=
          exists_mem_greedyPoolStep (score := score) (S := seq i) hU_ne
        have hseq_sub : seq i ⊆ S_hat := by
          rw [hS_hat_eq]
          exact greedyPoolSeq_mono score Finset.univ (Nat.le_of_lt hi)
        have hRi_card : Ri.card ≤ kStar := (Finset.card_le_card Finset.sdiff_subset).trans hTk
        have hdisj : Disjoint (seq i) Ri := Finset.disjoint_sdiff
        have hmul := hm.submodularityRatio_mul_contractSetFn_le hseq_sub hRi_card hdisj
        have hT_le : F T - F (seq i) ≤ contractSetFn F (seq i) Ri := by
          rw [contractSetFn_def]
          have hsubT : T ⊆ Ri ∪ seq i := by
            intro x hx
            by_cases hx_seq : x ∈ seq i
            · exact Finset.mem_union_right _ hx_seq
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_seq⟩)
          linarith [hm hsubT]
        have hsum_le : ∑ x ∈ Ri, marginalReturn F x (seq i) ≤ (kStar : ℝ) * A i := by
          have hterm : ∀ x ∈ Ri, marginalReturn F x (seq i) ≤ A i := by
            intro x _
            have hsc := hm_max x (Finset.mem_univ x)
            dsimp [A, seq]
            rw [greedyPoolSeq_succ, hm_eq, marginalReturn_def]
            exact sub_le_sub_right hsc (F (seq i))
          calc ∑ x ∈ Ri, marginalReturn F x (seq i)
              ≤ ∑ _x ∈ Ri, A i := Finset.sum_le_sum hterm
            _ = (Ri.card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (kStar : ℝ) * A i :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hRi_card) hAi_nonneg
        have hmain : γ * (F T - F (seq i)) ≤ (kStar : ℝ) * A i := by
          calc γ * (F T - F (seq i))
              ≤ γ * contractSetFn F (seq i) Ri := mul_le_mul_of_nonneg_left hT_le hγ0
            _ ≤ ∑ x ∈ Ri, marginalReturn F x (seq i) := hmul
            _ ≤ (kStar : ℝ) * A i := hsum_le
        have hdiv : γ / (kStar : ℝ) * (F T - F (seq i)) ≤ A i := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hkStar_pos]
          linarith
        have hcoeff : α / k = γ / (kStar : ℝ) := by
          dsimp [α]
          field_simp [hk_r.ne', hkStar_pos.ne']
        rwa [hcoeff]
    have htot : ∑ j ∈ Finset.range k, A j = F S_hat - F ∅ := by
      rw [hS_hat_eq, greedyPoolSet_def]
      exact hsum_seq k
    have hbound := (greedy_approx_of_step_gain hk_pos hP hα_le hstep).2
    rw [htot] at hbound
    have hexp_pos : 0 ≤ Real.exp (-α) := (Real.exp_pos (-α)).le
    have hshift : (1 - Real.exp (-α)) * F T ≤ F S_hat := by
      linarith [mul_nonneg hexp_pos h0]
    simpa [α, S_hat, neg_div] using hshift

/-- Layerwise exponential error decay for the symmetric pruning objective with greedy selection and
optimal next-layer reweighting. -/
theorem layerError_pruningObj {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (k : ℕ) :
    let S_hat := greedyPrune (pruningObj A W) k
    ‖A * W - colRestrict A S_hat * optWeights A W S_hat‖ ^ 2 ≤
      Real.exp (-submodularityRatio (pruningObj A W) S_hat (Fintype.card V) *
        (k : ℝ) / (Fintype.card V : ℝ)) * ‖A * W‖ ^ 2 := by
  intro S_hat
  have happrox := greedy_approx_card_target (pruningObj_empty A W).ge (monotone_pruningObj A W)
    k (Fintype.card_pos (α := V)) (Finset.card_le_univ Finset.univ)
  rw [pruningObj_univ] at happrox
  rw [norm_sq_sub_optWeights_eq]
  change (1 - Real.exp (-submodularityRatio (pruningObj A W) S_hat (Fintype.card V) *
    (k : ℝ) / (Fintype.card V : ℝ))) * ‖A * W‖ ^ 2 ≤ pruningObj A W S_hat at happrox
  linarith

/-- Layerwise exponential error decay for the asymmetric pruning objective with greedy selection and
optimal next-layer reweighting. -/
theorem layerError_asymPruningObj {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (k : ℕ) :
    let S_hat := greedyPrune (asymPruningObj A B W) k
    let e := Real.exp (-submodularityRatio (asymPruningObj A B W) S_hat (Fintype.card V) *
      (k : ℝ) / (Fintype.card V : ℝ))
    ‖A * W - colRestrict B S_hat * asymOptWeights A B W S_hat‖ ^ 2 ≤
      e * ‖A * W‖ ^ 2 +
        (1 - e) * sInf ((fun Wtilde : Matrix V M ℝ ↦ ‖A * W - B * Wtilde‖ ^ 2) '' Set.univ) := by
  intro S_hat e
  have happrox := greedy_approx_card_target (asymPruningObj_empty A B W).ge
    (monotone_asymPruningObj A B W) k (Fintype.card_pos (α := V))
    (Finset.card_le_univ Finset.univ)
  rw [asymPruningObj_univ] at happrox
  rw [norm_sq_sub_asymOptWeights_eq]
  change (1 - e) * (‖A * W‖ ^ 2 -
      sInf ((fun Wtilde : Matrix V M ℝ ↦ ‖A * W - B * Wtilde‖ ^ 2) '' Set.univ)) ≤
    asymPruningObj A B W S_hat at happrox
  linarith

/-- Single-layer global output error bound under Lipschitz continuity of all subsequent layers
`H : Matrix N M ℝ → Y`. -/
theorem globalError_onelayer {N V M Y : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype M] [SeminormedAddCommGroup Y] (A : Matrix N V ℝ) (W : Matrix V M ℝ)
    {H : Matrix N M ℝ → Y} {K : NNReal} (hH : LipschitzWith K H) (k : ℕ) :
    let S_hat := greedyPrune (pruningObj A W) k
    ‖H (A * W) - H (colRestrict A S_hat * optWeights A W S_hat)‖ ^ 2 ≤
      Real.exp (-submodularityRatio (pruningObj A W) S_hat (Fintype.card V) *
        (k : ℝ) / (Fintype.card V : ℝ)) * (K : ℝ) ^ 2 * ‖A * W‖ ^ 2 := by
  intro S_hat
  have hdist : ‖H (A * W) - H (colRestrict A S_hat * optWeights A W S_hat)‖ ≤
      (K : ℝ) * ‖A * W - colRestrict A S_hat * optWeights A W S_hat‖ := by
    simpa [dist_eq_norm] using hH.dist_le_mul (A * W) (colRestrict A S_hat * optWeights A W S_hat)
  have hsq : ‖H (A * W) - H (colRestrict A S_hat * optWeights A W S_hat)‖ ^ 2 ≤
      (K : ℝ) ^ 2 * ‖A * W - colRestrict A S_hat * optWeights A W S_hat‖ ^ 2 := by
    calc ‖H (A * W) - H (colRestrict A S_hat * optWeights A W S_hat)‖ ^ 2
        ≤ ((K : ℝ) * ‖A * W - colRestrict A S_hat * optWeights A W S_hat‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist 2
      _ = (K : ℝ) ^ 2 * ‖A * W - colRestrict A S_hat * optWeights A W S_hat‖ ^ 2 := by ring
  have hlayer := mul_le_mul_of_nonneg_left (layerError_pruningObj A W k) (sq_nonneg (K : ℝ))
  have hlin : (K : ℝ) ^ 2 * (Real.exp (-submodularityRatio (pruningObj A W) S_hat
      (Fintype.card V) * (k : ℝ) / (Fintype.card V : ℝ)) * ‖A * W‖ ^ 2) =
      Real.exp (-submodularityRatio (pruningObj A W) S_hat (Fintype.card V) *
        (k : ℝ) / (Fintype.card V : ℝ)) * (K : ℝ) ^ 2 * ‖A * W‖ ^ 2 := by ring
  exact hsq.trans (hlayer.trans_eq hlin)

/-! ### 2. Multilayer Feedforward Network Model and Sequential / Asymmetric Error Bounds -/

/-- An `L`-layer feedforward network on `N`-sample batches with per-layer neuron dimensions
`n : Fin (L + 1) → Type*`, activations `σ ℓ`, weights `W ℓ`, and final readout `head` into `Y`. -/
structure FeedforwardNet (L : ℕ) (N : Type*) (n : Fin (L + 1) → Type*) (Y : Type*) where
  /-- Initial input activation matrix entering the first prunable layer. -/
  input : Matrix N (n 0) ℝ
  /-- Weight matrices of the `L` layers. -/
  W : ∀ ℓ : Fin L, Matrix (n ℓ.castSucc) (n ℓ.succ) ℝ
  /-- Nonlinear activation maps following each linear transformation. -/
  σ : ∀ ℓ : Fin L, Matrix N (n ℓ.succ) ℝ → Matrix N (n ℓ.succ) ℝ
  /-- Remaining network / readout head mapping layer-`L` post-activations to output space `Y`. -/
  head : Matrix N (n (Fin.last L)) ℝ → Y

section FeedforwardNetPure
variable {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}

private def castMat {N : Type*} {L : ℕ} {n : Fin (L + 1) → Type*}
    {r₁ r₂ : Fin (L + 1)} (h : r₁ = r₂) (M : Matrix N (n r₁) ℝ) : Matrix N (n r₂) ℝ :=
  cast (congrArg (fun idx ↦ Matrix N (n idx) ℝ) h) M

@[simp]
private theorem castMat_rfl {N : Type*} {L : ℕ} {n : Fin (L + 1) → Type*}
    {r : Fin (L + 1)} (h : r = r) (M : Matrix N (n r) ℝ) :
    castMat h M = M := rfl

private def feedCleanAux [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y) :
    ∀ r : ℕ, (hr : r ≤ L) → Matrix N (n ⟨r, Nat.lt_succ_of_le hr⟩) ℝ
  | 0, _ => net.input
  | r + 1, hr =>
    let ℓ : Fin L := ⟨r, hr⟩
    let prev : Matrix N (n ℓ.castSucc) ℝ :=
      castMat (Fin.ext rfl) (feedCleanAux net r (Nat.le_of_lt hr))
    castMat (Fin.ext rfl) (net.σ ℓ (prev * net.W ℓ))

/-- Unpruned forward pass post-activations at stage `r : Fin (L + 1)`. -/
def FeedforwardNet.cleanAct [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y)
    (r : Fin (L + 1)) : Matrix N (n r) ℝ :=
  castMat (Fin.ext rfl) (feedCleanAux net r.1 (Nat.lt_succ_iff.mp r.2))

@[simp]
theorem FeedforwardNet.cleanAct_zero [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y) :
    net.cleanAct 0 = net.input := by
  simp [FeedforwardNet.cleanAct, feedCleanAux]

theorem FeedforwardNet.cleanAct_succ [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y)
    (ℓ : Fin L) :
    net.cleanAct ℓ.succ = net.σ ℓ (net.cleanAct ℓ.castSucc * net.W ℓ) := by
  rcases ℓ with ⟨r, hr⟩
  have hL : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (L + 1)) = (⟨r, hr⟩ : Fin L).succ :=
    Fin.ext rfl
  have hC : (⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ : Fin (L + 1)) =
      (⟨r, hr⟩ : Fin L).castSucc := Fin.ext rfl
  simp [FeedforwardNet.cleanAct, feedCleanAux]

private def postActSuffixAux [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y) :
    ∀ m : ℕ, ∀ r : Fin (L + 1), r.1 + m = L → Matrix N (n r) ℝ → Y
  | 0, r, hr, Z =>
    net.head (castMat (Fin.ext (by simpa [Fin.last] using hr)) Z)
  | m + 1, r, hr, Z =>
    let ℓ : Fin L := ⟨r.1, by omega⟩
    let Z' : Matrix N (n ℓ.castSucc) ℝ := castMat (Fin.ext rfl) Z
    postActSuffixAux net m ℓ.succ (by simp [ℓ, Fin.succ]; omega) (net.σ ℓ (Z' * net.W ℓ))

private theorem postActSuffixAux_irrel [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y)
    {m : ℕ} {r : Fin (L + 1)} (h1 h2 : r.1 + m = L) (Z : Matrix N (n r) ℝ) :
    postActSuffixAux net m r h1 Z = postActSuffixAux net m r h2 Z := rfl

/-- Forward-propagation suffix map from post-activations at stage `r : Fin (L + 1)` to final
output `Y`. -/
def FeedforwardNet.postActSuffix [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y)
    (r : Fin (L + 1)) (Z : Matrix N (n r) ℝ) : Y :=
  postActSuffixAux net (L - r.1) r (by have := Nat.lt_succ_iff.mp r.2; omega) Z

@[simp]
theorem FeedforwardNet.postActSuffix_last [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y)
    (Z : Matrix N (n (Fin.last L)) ℝ) :
    net.postActSuffix (Fin.last L) Z = net.head Z := by
  have hsub : L - (Fin.last L).1 = 0 := by simp [Fin.last]
  rw [FeedforwardNet.postActSuffix]
  have hr : ∀ (m : ℕ) (hm : m = 0) (h : (Fin.last L).1 + m = L),
      postActSuffixAux net m (Fin.last L) h Z = net.head Z := by
    intro m hm h
    subst hm
    simp [postActSuffixAux]
  exact hr _ hsub _

theorem FeedforwardNet.postActSuffix_castSucc [∀ r, Fintype (n r)]
    (net : FeedforwardNet L N n Y) (ℓ : Fin L) (Z : Matrix N (n ℓ.castSucc) ℝ) :
    net.postActSuffix ℓ.castSucc Z = net.postActSuffix ℓ.succ (net.σ ℓ (Z * net.W ℓ)) := by
  have hsub1 : L - ℓ.castSucc.1 = (L - ℓ.succ.1) + 1 := by
    simp [Fin.castSucc, Fin.succ]
    omega
  rw [FeedforwardNet.postActSuffix, FeedforwardNet.postActSuffix]
  have hgen : ∀ (m : ℕ) (hm : m = (L - ℓ.succ.1) + 1) (h : ℓ.castSucc.1 + m = L),
      postActSuffixAux net m ℓ.castSucc h Z =
        postActSuffixAux net (L - ℓ.succ.1) ℓ.succ
          (by have := Nat.lt_succ_iff.mp ℓ.succ.2; omega) (net.σ ℓ (Z * net.W ℓ)) := by
    intro m hm h
    subst hm
    rfl
  exact hgen _ hsub1 _

/-- Suffix map `H_ℓ` from the pre-activation linear input of layer `ℓ + 1` to the final output
`Y`. -/
def FeedforwardNet.suffixMap [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y) (ℓ : Fin L)
    (Z : Matrix N (n ℓ.succ) ℝ) : Y :=
  net.postActSuffix ℓ.succ (net.σ ℓ Z)

theorem FeedforwardNet.suffixMap_def [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y)
    (ℓ : Fin L) (Z : Matrix N (n ℓ.succ) ℝ) :
    net.suffixMap ℓ Z = net.postActSuffix ℓ.succ (net.σ ℓ Z) := by rfl

theorem FeedforwardNet.postActSuffix_cleanAct [∀ r, Fintype (n r)]
    (net : FeedforwardNet L N n Y) (r : Fin (L + 1)) :
    net.postActSuffix r (net.cleanAct r) = net.head (net.cleanAct (Fin.last L)) := by
  rcases r with ⟨r, hr⟩
  have hrec : ∀ m : ℕ, ∀ (r : ℕ) (hrm : r ≤ L), L - r ≤ m →
      net.postActSuffix ⟨r, Nat.lt_succ_of_le hrm⟩
        (net.cleanAct ⟨r, Nat.lt_succ_of_le hrm⟩) =
        net.head (net.cleanAct (Fin.last L)) := by
    intro m
    induction m with
    | zero =>
      intro r hrm hm
      have hrl : r = L := by omega
      subst hrl
      change net.postActSuffix (Fin.last r) (net.cleanAct (Fin.last r)) = _
      exact net.postActSuffix_last _
    | succ m ih =>
      intro r hrm hm
      by_cases hlast : r = L
      · subst hlast
        change net.postActSuffix (Fin.last r) (net.cleanAct (Fin.last r)) = _
        exact net.postActSuffix_last _
      · have hl : r < L := Nat.lt_of_le_of_ne hrm hlast
        let ℓ : Fin L := ⟨r, hl⟩
        have heq : (⟨r, Nat.lt_succ_of_le hrm⟩ : Fin (L + 1)) = ℓ.castSucc := rfl
        rw [heq, net.postActSuffix_castSucc, ← net.cleanAct_succ]
        exact ih (r + 1) hl (by simp [ℓ] at *; omega)
  exact hrec (L - r) r (Nat.lt_succ_iff.mp hr) le_rfl

theorem FeedforwardNet.clean_output_eq_suffixMap [∀ r, Fintype (n r)]
    (net : FeedforwardNet L N n Y) (ℓ : Fin L) :
    net.suffixMap ℓ (net.cleanAct ℓ.castSucc * net.W ℓ) = net.head (net.cleanAct (Fin.last L)) := by
  rw [net.suffixMap_def, ← net.cleanAct_succ]
  exact net.postActSuffix_cleanAct ℓ.succ

/-- Full original model output `y = head(cleanAct(last L))`. -/
def FeedforwardNet.cleanOut [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y) : Y :=
  net.head (net.cleanAct (Fin.last L))

theorem FeedforwardNet.cleanOut_def [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y) :
    net.cleanOut = net.head (net.cleanAct (Fin.last L)) := by rfl

end FeedforwardNetPure

section FeedforwardNetDefs
variable {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
variable [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]

private noncomputable def feedSeqAux (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) :
    ∀ r : ℕ, (hr : r ≤ L) → Matrix N (n ⟨r, Nat.lt_succ_of_le hr⟩) ℝ
  | 0, _ => net.input
  | r + 1, hr =>
    let ℓ : Fin L := ⟨r, hr⟩
    let B : Matrix N (n ℓ.castSucc) ℝ :=
      castMat (Fin.ext rfl) (feedSeqAux net k r (Nat.le_of_lt hr))
    let S := greedyPrune (pruningObj B (net.W ℓ)) (k ℓ)
    castMat (Fin.ext rfl) (net.σ ℓ (colRestrict B S * optWeights B (net.W ℓ) S))

/-- Sequentially pruned forward pass post-activations using `greedyPrune` and `optWeights` on the
updated activations `B_ℓ = seqAct ℓ.castSucc`. -/
noncomputable def FeedforwardNet.seqAct (net : FeedforwardNet L N n Y) (k : Fin L → ℕ)
    (r : Fin (L + 1)) : Matrix N (n r) ℝ :=
  castMat (Fin.ext rfl) (feedSeqAux net k r.1 (Nat.lt_succ_iff.mp r.2))

@[simp]
theorem FeedforwardNet.seqAct_zero (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) :
    net.seqAct k 0 = net.input := by
  simp [FeedforwardNet.seqAct, feedSeqAux]

theorem FeedforwardNet.seqAct_succ (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) (ℓ : Fin L) :
    let B := net.seqAct k ℓ.castSucc
    let S := greedyPrune (pruningObj B (net.W ℓ)) (k ℓ)
    net.seqAct k ℓ.succ = net.σ ℓ (colRestrict B S * optWeights B (net.W ℓ) S) := by
  rcases ℓ with ⟨r, hr⟩
  simp [FeedforwardNet.seqAct, feedSeqAux]

private noncomputable def feedAsymAux (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) :
    ∀ r : ℕ, (hr : r ≤ L) → Matrix N (n ⟨r, Nat.lt_succ_of_le hr⟩) ℝ
  | 0, _ => net.input
  | r + 1, hr =>
    let ℓ : Fin L := ⟨r, hr⟩
    let A := net.cleanAct ℓ.castSucc
    let B : Matrix N (n ℓ.castSucc) ℝ :=
      castMat (Fin.ext rfl) (feedAsymAux net k r (Nat.le_of_lt hr))
    let S := greedyPrune (asymPruningObj A B (net.W ℓ)) (k ℓ)
    castMat (Fin.ext rfl) (net.σ ℓ (colRestrict B S * asymOptWeights A B (net.W ℓ) S))

/-- Asymmetrically pruned forward pass post-activations using `greedyPrune` and `asymOptWeights`
targeting the original unpruned next-layer input `cleanAct ℓ.castSucc * W ℓ`. -/
noncomputable def FeedforwardNet.asymAct (net : FeedforwardNet L N n Y) (k : Fin L → ℕ)
    (r : Fin (L + 1)) : Matrix N (n r) ℝ :=
  castMat (Fin.ext rfl) (feedAsymAux net k r.1 (Nat.lt_succ_iff.mp r.2))

@[simp]
theorem FeedforwardNet.asymAct_zero (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) :
    net.asymAct k 0 = net.input := by
  simp [FeedforwardNet.asymAct, feedAsymAux]

theorem FeedforwardNet.asymAct_succ (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) (ℓ : Fin L) :
    let A := net.cleanAct ℓ.castSucc
    let B := net.asymAct k ℓ.castSucc
    let S := greedyPrune (asymPruningObj A B (net.W ℓ)) (k ℓ)
    net.asymAct k ℓ.succ = net.σ ℓ (colRestrict B S * asymOptWeights A B (net.W ℓ) S) := by
  rcases ℓ with ⟨r, hr⟩
  simp [FeedforwardNet.asymAct, feedAsymAux]

/-- Output `y^{\hat{S}_r}` after sequentially pruning layers `0, ..., r - 1` and leaving layers
`r, ..., L - 1` unpruned. -/
noncomputable def FeedforwardNet.seqPartialOut (net : FeedforwardNet L N n Y) (k : Fin L → ℕ)
    (r : Fin (L + 1)) : Y :=
  net.postActSuffix r (net.seqAct k r)

theorem FeedforwardNet.seqPartialOut_zero (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) :
    net.seqPartialOut k 0 = net.head (net.cleanAct (Fin.last L)) := by
  rw [FeedforwardNet.seqPartialOut, FeedforwardNet.seqAct_zero, ← FeedforwardNet.cleanAct_zero]
  exact net.postActSuffix_cleanAct 0

theorem FeedforwardNet.seqPartialOut_last (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) :
    net.seqPartialOut k (Fin.last L) = net.head (net.seqAct k (Fin.last L)) := by
  rw [FeedforwardNet.seqPartialOut, FeedforwardNet.postActSuffix_last]

/-- Full sequentially pruned model output `y^{\hat{S}_L} = head(seqAct(last L))`. -/
noncomputable def FeedforwardNet.seqOut (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) : Y :=
  net.head (net.seqAct k (Fin.last L))

theorem FeedforwardNet.seqOut_def (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) :
    net.seqOut k = net.head (net.seqAct k (Fin.last L)) := by rfl

/-- Full asymmetrically pruned model output `y^{\tilde{S}_L} = head(asymAct(last L))`. -/
noncomputable def FeedforwardNet.asymOut (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) : Y :=
  net.head (net.asymAct k (Fin.last L))

theorem FeedforwardNet.asymOut_def (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) :
    net.asymOut k = net.head (net.asymAct k (Fin.last L)) := by rfl

end FeedforwardNetDefs

/-- Helper relating a `Fin (L + 1)` telescope sum of norms to `‖f 0 - f (Fin.last L)‖`. -/
private theorem norm_sub_last_le_sum_fin {L : ℕ} {Y : Type*} [SeminormedAddCommGroup Y]
    (f : Fin (L + 1) → Y) :
    ‖f 0 - f (Fin.last L)‖ ≤ ∑ ℓ : Fin L, ‖f ℓ.castSucc - f ℓ.succ‖ := by
  have hteles : ∀ m : ℕ, (hm : m ≤ L) →
      ‖f 0 - f ⟨m, Nat.lt_succ_of_le hm⟩‖ ≤
        ∑ r ∈ Finset.range m,
          if hr : r < L then ‖f ⟨r, Nat.lt_succ_of_lt hr⟩ - f ⟨r + 1, Nat.succ_lt_succ hr⟩‖
          else 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      have hr : r < L := hm
      have h1 := ih (Nat.le_of_lt hr)
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (f 0) (f ⟨r, Nat.lt_succ_of_lt hr⟩) (f ⟨r + 1, Nat.succ_lt_succ hr⟩)
      rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hr)]
      linarith
  have hfin : (∑ ℓ : Fin L, ‖f ℓ.castSucc - f ℓ.succ‖) =
      ∑ r ∈ Finset.range L,
        if hr : r < L then ‖f ⟨r, Nat.lt_succ_of_lt hr⟩ - f ⟨r + 1, Nat.succ_lt_succ hr⟩‖
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦
      if hr : r < L then ‖f ⟨r, Nat.lt_succ_of_lt hr⟩ - f ⟨r + 1, Nat.succ_lt_succ hr⟩‖
      else 0)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true ℓ.isLt)]
    rfl
  rw [hfin]
  simpa [Fin.last] using hteles L le_rfl

/-- Cauchy–Schwarz bound `(∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2` for real finset sums. -/
private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hdiff :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hid :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hsub : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun i j ↦ by
      ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Unsquared triangle-inequality multilayer error bound for sequential pruning (`Seq`):
`‖cleanOut - seqOut k‖ ≤ ∑ ℓ, √(exp(-γ_{S_ℓ, n_ℓ} * k_ℓ / n_ℓ)) * K_ℓ * ‖B_ℓ * W_ℓ‖_F`. -/
theorem globalError_multilayer_seq_norm {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    [∀ ℓ : Fin L, Nonempty (n ℓ.castSucc)] [SeminormedAddCommGroup Y]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) {K : Fin L → NNReal}
    (hK : ∀ ℓ : Fin L, LipschitzWith (K ℓ) (net.suffixMap ℓ)) :
    ‖net.cleanOut - net.seqOut k‖ ≤
      ∑ ℓ : Fin L,
        Real.sqrt (Real.exp (-submodularityRatio
          (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ))
          (greedyPrune (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))
          (Fintype.card (n ℓ.castSucc)) *
          (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))) *
          (K ℓ : ℝ) * ‖net.seqAct k ℓ.castSucc * net.W ℓ‖ := by
  have htele := norm_sub_last_le_sum_fin (net.seqPartialOut k)
  rw [net.seqPartialOut_zero, net.seqPartialOut_last, ← FeedforwardNet.cleanOut_def,
    ← FeedforwardNet.seqOut_def] at htele
  refine htele.trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  let B := net.seqAct k ℓ.castSucc
  let S := greedyPrune (pruningObj B (net.W ℓ)) (k ℓ)
  have hdiff : net.seqPartialOut k ℓ.castSucc - net.seqPartialOut k ℓ.succ =
      net.suffixMap ℓ (B * net.W ℓ) -
        net.suffixMap ℓ (colRestrict B S * optWeights B (net.W ℓ) S) := by
    rw [FeedforwardNet.seqPartialOut, FeedforwardNet.seqPartialOut,
      FeedforwardNet.postActSuffix_castSucc, FeedforwardNet.suffixMap_def,
      FeedforwardNet.seqAct_succ, FeedforwardNet.suffixMap_def]
  rw [hdiff]
  have hdist : ‖net.suffixMap ℓ (B * net.W ℓ) -
      net.suffixMap ℓ (colRestrict B S * optWeights B (net.W ℓ) S)‖ ≤
      (K ℓ : ℝ) * ‖B * net.W ℓ - colRestrict B S * optWeights B (net.W ℓ) S‖ := by
    simpa [dist_eq_norm] using (hK ℓ).dist_le_mul (B * net.W ℓ)
      (colRestrict B S * optWeights B (net.W ℓ) S)
  have hlayer : ‖B * net.W ℓ - colRestrict B S * optWeights B (net.W ℓ) S‖ ≤
      Real.sqrt (Real.exp (-submodularityRatio (pruningObj B (net.W ℓ)) S
        (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))) *
        ‖B * net.W ℓ‖ := by
    have hsq : ‖B * net.W ℓ - colRestrict B S * optWeights B (net.W ℓ) S‖ ^ 2 ≤
        Real.exp (-submodularityRatio (pruningObj B (net.W ℓ)) S
          (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ)) *
          ‖B * net.W ℓ‖ ^ 2 := layerError_pruningObj B (net.W ℓ) (k ℓ)
    have hrhs_eq : Real.exp (-submodularityRatio (pruningObj B (net.W ℓ)) S
        (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ)) *
          ‖B * net.W ℓ‖ ^ 2 =
        (Real.sqrt (Real.exp (-submodularityRatio (pruningObj B (net.W ℓ)) S
          (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))) *
          ‖B * net.W ℓ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
    rw [hrhs_eq, sq, sq] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq
  calc ‖net.suffixMap ℓ (B * net.W ℓ) -
          net.suffixMap ℓ (colRestrict B S * optWeights B (net.W ℓ) S)‖
      ≤ (K ℓ : ℝ) * ‖B * net.W ℓ - colRestrict B S * optWeights B (net.W ℓ) S‖ := hdist
    _ ≤ (K ℓ : ℝ) * (Real.sqrt (Real.exp (-submodularityRatio (pruningObj B (net.W ℓ)) S
          (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))) *
          ‖B * net.W ℓ‖) := mul_le_mul_of_nonneg_left hlayer (K ℓ).coe_nonneg
    _ = Real.sqrt (Real.exp (-submodularityRatio (pruningObj B (net.W ℓ)) S
          (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))) *
          (K ℓ : ℝ) * ‖B * net.W ℓ‖ := by ring

/-- Squared multilayer error bound for sequential pruning (`Seq`), incorporating the Cauchy–Schwarz
depth factor `(L : ℝ)` and updated pre-activation norms `‖B_ℓ * W_ℓ‖_F^2`. -/
theorem globalError_multilayer_seq {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    [∀ ℓ : Fin L, Nonempty (n ℓ.castSucc)] [SeminormedAddCommGroup Y]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) {K : Fin L → NNReal}
    (hK : ∀ ℓ : Fin L, LipschitzWith (K ℓ) (net.suffixMap ℓ)) :
    ‖net.cleanOut - net.seqOut k‖ ^ 2 ≤
      (L : ℝ) * ∑ ℓ : Fin L,
        Real.exp (-submodularityRatio
          (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ))
          (greedyPrune (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))
          (Fintype.card (n ℓ.castSucc)) *
          (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ)) *
          (K ℓ : ℝ) ^ 2 * ‖net.seqAct k ℓ.castSucc * net.W ℓ‖ ^ 2 := by
  have hnorm := globalError_multilayer_seq_norm net k hK
  have hsq1 : ‖net.cleanOut - net.seqOut k‖ ^ 2 ≤
      (∑ ℓ : Fin L,
        Real.sqrt (Real.exp (-submodularityRatio
          (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ))
          (greedyPrune (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))
          (Fintype.card (n ℓ.castSucc)) *
          (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))) *
          (K ℓ : ℝ) * ‖net.seqAct k ℓ.castSucc * net.W ℓ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin L))
    (fun ℓ : Fin L ↦
      Real.sqrt (Real.exp (-submodularityRatio
        (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ))
        (greedyPrune (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))
        (Fintype.card (n ℓ.castSucc)) *
        (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))) *
        (K ℓ : ℝ) * ‖net.seqAct k ℓ.castSucc * net.W ℓ‖)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hrhs : ∑ ℓ : Fin L, (Real.sqrt (Real.exp (-submodularityRatio
        (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ))
        (greedyPrune (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))
        (Fintype.card (n ℓ.castSucc)) *
        (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))) *
        (K ℓ : ℝ) * ‖net.seqAct k ℓ.castSucc * net.W ℓ‖) ^ 2 =
      ∑ ℓ : Fin L, Real.exp (-submodularityRatio
        (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ))
        (greedyPrune (pruningObj (net.seqAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))
        (Fintype.card (n ℓ.castSucc)) *
        (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ)) *
        (K ℓ : ℝ) ^ 2 * ‖net.seqAct k ℓ.castSucc * net.W ℓ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
  exact hsq1.trans (hcs.trans_eq (by rw [hrhs]))


/-- Layer-`ℓ` asymmetric exponential error factor
`exp(-γ_{\tilde{S}_ℓ, n_ℓ} * k_ℓ / n_ℓ)`. -/
noncomputable def asymExpFactor {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) (ℓ : Fin L) : ℝ :=
  let A := net.cleanAct ℓ.castSucc
  let B := net.asymAct k ℓ.castSucc
  let S := greedyPrune (asymPruningObj A B (net.W ℓ)) (k ℓ)
  Real.exp (-submodularityRatio (asymPruningObj A B (net.W ℓ)) S
    (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))

theorem asymExpFactor_def {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) (ℓ : Fin L) :
    asymExpFactor net k ℓ =
      Real.exp (-submodularityRatio
        (asymPruningObj (net.cleanAct ℓ.castSucc) (net.asymAct k ℓ.castSucc) (net.W ℓ))
        (greedyPrune (asymPruningObj (net.cleanAct ℓ.castSucc) (net.asymAct k ℓ.castSucc)
          (net.W ℓ)) (k ℓ))
        (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ)) := by rfl

private theorem asymExpFactor_pos {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) (ℓ : Fin L) :
    0 < asymExpFactor net k ℓ :=
  Real.exp_pos _

private theorem asymExpFactor_le_one {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) (ℓ : Fin L) :
    asymExpFactor net k ℓ ≤ 1 := by
  dsimp [asymExpFactor]
  rw [Real.exp_le_one_iff, div_nonpos_iff]
  right
  refine ⟨?_, Nat.cast_nonneg _⟩
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ?_) (Nat.cast_nonneg _)
  exact (monotone_asymPruningObj _ _ _).submodularityRatio_nonneg _ _

/-- Single-layer inductive recurrence for asymmetric multilayer pruning: bounding the squared
input discrepancy at layer `ℓ` in terms of `e_ℓ * ‖A_ℓ W_ℓ‖_F^2` and the preceding layer's
input discrepancy weighted by `1 - e_ℓ`. -/
theorem globalError_multilayer_asym_step {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    [∀ ℓ : Fin L, Nonempty (n ℓ.castSucc)]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ) (ℓ : Fin L) :
    let A := net.cleanAct ℓ.castSucc
    let B := net.asymAct k ℓ.castSucc
    let S := greedyPrune (asymPruningObj A B (net.W ℓ)) (k ℓ)
    let e := Real.exp (-submodularityRatio (asymPruningObj A B (net.W ℓ)) S
      (Fintype.card (n ℓ.castSucc)) * (k ℓ : ℝ) / (Fintype.card (n ℓ.castSucc) : ℝ))
    ‖A * net.W ℓ - colRestrict B S * asymOptWeights A B (net.W ℓ) S‖ ^ 2 ≤
      e * ‖A * net.W ℓ‖ ^ 2 + (1 - e) * ‖A * net.W ℓ - B * net.W ℓ‖ ^ 2 := by
  intro A B S e
  have hlayer := layerError_asymPruningObj A B (net.W ℓ) (k ℓ)
  have h1e : 0 ≤ 1 - e := sub_nonneg.mpr (asymExpFactor_le_one net k ℓ)
  have hsInf : sInf ((fun Wtilde ↦ ‖A * net.W ℓ - B * Wtilde‖ ^ 2) '' Set.univ) ≤
      ‖A * net.W ℓ - B * net.W ℓ‖ ^ 2 :=
    csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ sq_nonneg _⟩ ⟨net.W ℓ, Set.mem_univ _, rfl⟩
  have h2 := add_le_add_left (mul_le_mul_of_nonneg_left hsInf h1e) (e * ‖A * net.W ℓ‖ ^ 2)
  exact hlayer.trans (by dsimp only [A, B, S, e]; linarith)

private theorem eq_castMat_of_eq {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*}
    {r₁ r₂ : Fin (L + 1)} (h : r₁ = r₂) (f : ∀ r, Matrix N (n r) ℝ) :
    castMat h (f r₁) = f r₂ := by
  subst h
  rfl

private theorem postActSuffix_eq_head_of_eq {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*}
    {Y : Type*} [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y) {r : Fin (L + 1)}
    (hr : r = Fin.last L) (Z : Matrix N (n r) ℝ) :
    net.postActSuffix r Z = net.head (castMat hr Z) := by
  subst hr
  exact net.postActSuffix_last Z

/-- Inter-layer transition map `H_{ℓ}^{ℓ+1} : Z ↦ σ ℓ (Z) * W (ℓ + 1)` mapping pre-activation inputs
at layer `ℓ` to pre-activation inputs at layer `ℓ + 1`. -/
def FeedforwardNet.layerTrans {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [∀ r, Fintype (n r)] (net : FeedforwardNet L N n Y) (ℓ : Fin (L - 1))
    (Z : Matrix N (n (⟨ℓ.1, by omega⟩ : Fin L).succ) ℝ) :
    Matrix N (n (⟨ℓ.1 + 1, by omega⟩ : Fin L).succ) ℝ :=
  let ℓ0 : Fin L := ⟨ℓ.1, by omega⟩
  let ℓ1 : Fin L := ⟨ℓ.1 + 1, by omega⟩
  let σZ : Matrix N (n ℓ1.castSucc) ℝ :=
    castMat (Fin.ext (by simp [ℓ0, ℓ1])) (net.σ ℓ0 Z)
  σZ * net.W ℓ1

/-- Inter-layer induction theorem for asymmetric multilayer pruning (`Asym`): assuming a
Lipschitz bound `K_last` on the final suffix map `suffixMap ⟨L - 1, _⟩` and inter-layer
transition Lipschitz bounds `K_step ℓ` for `net.layerTrans ℓ`, bounds `‖cleanOut - asymOut k‖ ^ 2`
by the telescoping product of `(1 - e_r)` and `K_step r ^ 2` times `‖A_ℓ W_ℓ‖_F^2`. -/
theorem globalError_multilayer_asym {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*} {Y : Type*}
    [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    [∀ ℓ : Fin L, Nonempty (n ℓ.castSucc)] [SeminormedAddCommGroup Y]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ)
    {K_last : NNReal}
    (hlast : (hL : 0 < L) → LipschitzWith K_last (net.suffixMap ⟨L - 1, Nat.sub_lt hL one_pos⟩))
    {K_step : Fin (L - 1) → NNReal}
    (hstep : ∀ ℓ : Fin (L - 1), LipschitzWith (K_step ℓ) (net.layerTrans ℓ)) :
    ‖net.cleanOut - net.asymOut k‖ ^ 2 ≤
      ∑ ℓ : Fin L,
        (∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r),
          (1 - asymExpFactor net k r)) *
          asymExpFactor net k ℓ *
          ((K_last : ℝ) ^ 2 *
            ∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1),
              (K_step r : ℝ) ^ 2) *
          ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [FeedforwardNet.cleanOut, FeedforwardNet.asymOut, Fin.last]
  · let gap : ∀ m : ℕ, m ≤ L → ℝ := fun m hm ↦
      if hm0 : m = 0 then 0
      else
        let ℓ : Fin L := ⟨m - 1, by omega⟩
        let A := net.cleanAct ℓ.castSucc
        let B := net.asymAct k ℓ.castSucc
        let S := greedyPrune (asymPruningObj A B (net.W ℓ)) (k ℓ)
        ‖A * net.W ℓ - colRestrict B S * asymOptWeights A B (net.W ℓ) S‖ ^ 2
    have hrec : ∀ (m : ℕ) (hm : m ≤ L) (hm_pos : 0 < m),
        gap m hm ≤
          ∑ ℓ ∈ (Finset.univ : Finset (Fin L)).filter (fun ℓ ↦ ℓ.1 < m),
            (∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r ∧ r.1 < m),
              (1 - asymExpFactor net k r)) *
              asymExpFactor net k ℓ *
              (∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter
                  (fun r ↦ ℓ.1 ≤ r.1 ∧ r.1 + 1 < m),
                (K_step r : ℝ) ^ 2) *
              ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 := by
      intro m
      induction m with
      | zero => intro _ h0; exact (Nat.not_lt_zero 0 h0).elim
      | succ m' ih =>
        intro hm _
        let ℓ : Fin L := ⟨m', hm⟩
        have hstep_gap := globalError_multilayer_asym_step net k ℓ
        have hgap_eq : gap (m' + 1) hm =
            ‖net.cleanAct ℓ.castSucc * net.W ℓ -
              colRestrict (net.asymAct k ℓ.castSucc)
                (greedyPrune (asymPruningObj (net.cleanAct ℓ.castSucc)
                  (net.asymAct k ℓ.castSucc) (net.W ℓ)) (k ℓ)) *
                asymOptWeights (net.cleanAct ℓ.castSucc) (net.asymAct k ℓ.castSucc)
                  (net.W ℓ)
                  (greedyPrune (asymPruningObj (net.cleanAct ℓ.castSucc)
                    (net.asymAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))‖ ^ 2 := by
          simp [gap, ℓ]
        rw [hgap_eq]
        rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
        · have hdiff0 : net.cleanAct ℓ.castSucc * net.W ℓ - net.asymAct k ℓ.castSucc * net.W ℓ =
              0 := by
            have hℓ0 : ℓ.castSucc = 0 := Fin.ext rfl
            have hc0 : net.cleanAct ℓ.castSucc = castMat hℓ0.symm net.input := by
              rw [← FeedforwardNet.cleanAct_zero (net := net)]
              exact (eq_castMat_of_eq hℓ0.symm net.cleanAct).symm
            have ha0 : net.asymAct k ℓ.castSucc = castMat hℓ0.symm net.input := by
              rw [← FeedforwardNet.asymAct_zero (net := net) k]
              exact (eq_castMat_of_eq hℓ0.symm (net.asymAct k)).symm
            rw [hc0, ha0, sub_self]
          have hstep_gap0 :
              ‖net.cleanAct ℓ.castSucc * net.W ℓ -
                colRestrict (net.asymAct k ℓ.castSucc)
                  (greedyPrune (asymPruningObj (net.cleanAct ℓ.castSucc)
                    (net.asymAct k ℓ.castSucc) (net.W ℓ)) (k ℓ)) *
                  asymOptWeights (net.cleanAct ℓ.castSucc) (net.asymAct k ℓ.castSucc)
                    (net.W ℓ)
                    (greedyPrune (asymPruningObj (net.cleanAct ℓ.castSucc)
                      (net.asymAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))‖ ^ 2 ≤
                asymExpFactor net k ℓ * ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 := by
            dsimp only [asymExpFactor]
            dsimp only at hstep_gap
            rw [hdiff0, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hstep_gap
            exact hstep_gap
          have hℓv : ℓ.1 = 0 := rfl
          have hfilter_eq : (Finset.univ : Finset (Fin L)).filter (fun j ↦ j.1 < 1) = {ℓ} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, hℓv]
            omega
          rw [hfilter_eq, Finset.sum_singleton]
          have h1 : (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r ∧ r.1 < 1) = ∅ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hℓv,
              Finset.notMem_empty, iff_false]
            omega
          have h2 : (Finset.univ : Finset (Fin (L - 1))).filter
              (fun r ↦ ℓ.1 ≤ r.1 ∧ r.1 + 1 < 1) = ∅ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hℓv, Finset.notMem_empty,
              iff_false]
            omega
          rw [h1, h2, Finset.prod_empty, Finset.prod_empty, one_mul, mul_one]
          exact hstep_gap0
        · have hm'L : m' ≤ L := Nat.le_of_lt hm
          let ℓ_prev : Fin (L - 1) := ⟨m' - 1, by omega⟩
          let ℓ0 : Fin L := ⟨ℓ_prev.1, by omega⟩
          let ℓ1 : Fin L := ⟨ℓ_prev.1 + 1, by omega⟩
          have hℓ1_eq : ℓ1 = ℓ := Fin.ext (by simp [ℓ1, ℓ_prev, ℓ]; omega)
          have hℓ0_succ : ℓ0.succ = ℓ1.castSucc := Fin.ext (by simp [ℓ0, ℓ1])
          have hAB_prev : ‖net.cleanAct ℓ.castSucc * net.W ℓ -
                net.asymAct k ℓ.castSucc * net.W ℓ‖ ^ 2 ≤
              (K_step ℓ_prev : ℝ) ^ 2 * gap m' hm'L := by
            have hlip := (hstep ℓ_prev).dist_le_mul
              (net.cleanAct ℓ0.castSucc * net.W ℓ0)
              (colRestrict (net.asymAct k ℓ0.castSucc)
                (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                  (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0)) *
                asymOptWeights (net.cleanAct ℓ0.castSucc) (net.asymAct k ℓ0.castSucc)
                  (net.W ℓ0)
                  (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                    (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0)))
            rw [dist_eq_norm, dist_eq_norm] at hlip
            have hclean_trans : net.cleanAct ℓ1.castSucc * net.W ℓ1 =
                net.layerTrans ℓ_prev (net.cleanAct ℓ0.castSucc * net.W ℓ0) := by
              rw [FeedforwardNet.layerTrans, ← net.cleanAct_succ]
              have hc : castMat (Fin.ext (by simp [ℓ0, ℓ1]))
                  (net.cleanAct ℓ0.succ) = net.cleanAct ℓ1.castSucc :=
                eq_castMat_of_eq hℓ0_succ net.cleanAct
              rw [hc]
            have hasym_trans : net.asymAct k ℓ1.castSucc * net.W ℓ1 =
                net.layerTrans ℓ_prev
                  (colRestrict (net.asymAct k ℓ0.castSucc)
                    (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                      (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0)) *
                    asymOptWeights (net.cleanAct ℓ0.castSucc) (net.asymAct k ℓ0.castSucc)
                      (net.W ℓ0)
                      (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                        (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0))) := by
              rw [FeedforwardNet.layerTrans, ← net.asymAct_succ]
              have ha : castMat (Fin.ext (by simp [ℓ0, ℓ1]))
                  (net.asymAct k ℓ0.succ) = net.asymAct k ℓ1.castSucc :=
                eq_castMat_of_eq hℓ0_succ (net.asymAct k)
              rw [ha]
            have hcongr : ∀ {a b : Fin L}, a = b →
                ‖net.cleanAct a.castSucc * net.W a - net.asymAct k a.castSucc * net.W a‖ =
                  ‖net.cleanAct b.castSucc * net.W b - net.asymAct k b.castSucc * net.W b‖ := by
              rintro a b rfl; rfl
            have hnorm_trans :
                ‖net.cleanAct ℓ.castSucc * net.W ℓ - net.asymAct k ℓ.castSucc * net.W ℓ‖ =
                  ‖net.layerTrans ℓ_prev (net.cleanAct ℓ0.castSucc * net.W ℓ0) -
                    net.layerTrans ℓ_prev
                      (colRestrict (net.asymAct k ℓ0.castSucc)
                        (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                          (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0)) *
                        asymOptWeights (net.cleanAct ℓ0.castSucc) (net.asymAct k ℓ0.castSucc)
                          (net.W ℓ0)
                          (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                            (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0)))‖ := by
              rw [← hcongr hℓ1_eq, hclean_trans, hasym_trans]
            have hnorm_le : ‖net.cleanAct ℓ.castSucc * net.W ℓ -
                net.asymAct k ℓ.castSucc * net.W ℓ‖ ≤
                (K_step ℓ_prev : ℝ) *
                  ‖net.cleanAct ℓ0.castSucc * net.W ℓ0 -
                    colRestrict (net.asymAct k ℓ0.castSucc)
                      (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                        (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0)) *
                      asymOptWeights (net.cleanAct ℓ0.castSucc) (net.asymAct k ℓ0.castSucc)
                        (net.W ℓ0)
                        (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                          (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0))‖ := by
              rw [hnorm_trans]
              exact hlip
            have hgap_m' : gap m' hm'L =
                ‖net.cleanAct ℓ0.castSucc * net.W ℓ0 -
                  colRestrict (net.asymAct k ℓ0.castSucc)
                    (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                      (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0)) *
                    asymOptWeights (net.cleanAct ℓ0.castSucc) (net.asymAct k ℓ0.castSucc)
                      (net.W ℓ0)
                      (greedyPrune (asymPruningObj (net.cleanAct ℓ0.castSucc)
                        (net.asymAct k ℓ0.castSucc) (net.W ℓ0)) (k ℓ0))‖ ^ 2 := by
              simp [gap, hm'_pos.ne', ℓ0, ℓ_prev]
            rw [hgap_m']
            calc ‖net.cleanAct ℓ.castSucc * net.W ℓ - net.asymAct k ℓ.castSucc * net.W ℓ‖ ^ 2
                ≤ ((K_step ℓ_prev : ℝ) * ‖net.cleanAct ℓ0.castSucc * net.W ℓ0 -
                    colRestrict (net.asymAct k ℓ0.castSucc) _ * _‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
              _ = (K_step ℓ_prev : ℝ) ^ 2 * _ := by ring
          have h1e : 0 ≤ 1 - asymExpFactor net k ℓ :=
            sub_nonneg.mpr (asymExpFactor_le_one net k ℓ)
          have hcomb : ‖net.cleanAct ℓ.castSucc * net.W ℓ -
                colRestrict (net.asymAct k ℓ.castSucc)
                  (greedyPrune (asymPruningObj (net.cleanAct ℓ.castSucc)
                    (net.asymAct k ℓ.castSucc) (net.W ℓ)) (k ℓ)) *
                  asymOptWeights (net.cleanAct ℓ.castSucc) (net.asymAct k ℓ.castSucc)
                    (net.W ℓ)
                    (greedyPrune (asymPruningObj (net.cleanAct ℓ.castSucc)
                      (net.asymAct k ℓ.castSucc) (net.W ℓ)) (k ℓ))‖ ^ 2 ≤
              asymExpFactor net k ℓ * ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 +
                (1 - asymExpFactor net k ℓ) * (K_step ℓ_prev : ℝ) ^ 2 *
                  (∑ j ∈ (Finset.univ : Finset (Fin L)).filter (fun j ↦ j.1 < m'),
                    (∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ j < r ∧ r.1 < m'),
                      (1 - asymExpFactor net k r)) *
                      asymExpFactor net k j *
                      (∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter
                          (fun r ↦ j.1 ≤ r.1 ∧ r.1 + 1 < m'),
                        (K_step r : ℝ) ^ 2) *
                      ‖net.cleanAct j.castSucc * net.W j‖ ^ 2) := by
            have hih := ih hm'L hm'_pos
            have h1 := mul_le_mul_of_nonneg_left (hAB_prev.trans
              (mul_le_mul_of_nonneg_left hih (sq_nonneg _))) h1e
            dsimp only [asymExpFactor] at *
            nlinarith
          have hfilter_split :
              (Finset.univ : Finset (Fin L)).filter (fun j ↦ j.1 < m' + 1) =
                insert ℓ ((Finset.univ : Finset (Fin L)).filter (fun j ↦ j.1 < m')) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ℓ]
            omega
          have hnot : ℓ ∉ (Finset.univ : Finset (Fin L)).filter (fun j ↦ j.1 < m') := by
            simp [ℓ]
          rw [hfilter_split, Finset.sum_insert hnot]
          have hterm_ℓ :
              (∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r ∧ r.1 < m' + 1),
                (1 - asymExpFactor net k r)) *
                asymExpFactor net k ℓ *
                (∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter
                    (fun r ↦ ℓ.1 ≤ r.1 ∧ r.1 + 1 < m' + 1),
                  (K_step r : ℝ) ^ 2) *
                ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 =
              asymExpFactor net k ℓ * ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 := by
            have h1 : (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r ∧ r.1 < m' + 1) = ∅ := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, ℓ,
                Finset.notMem_empty, iff_false]
              omega
            have h2 : (Finset.univ : Finset (Fin (L - 1))).filter
                (fun r ↦ ℓ.1 ≤ r.1 ∧ r.1 + 1 < m' + 1) = ∅ := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓ, Finset.notMem_empty,
                iff_false]
              omega
            rw [h1, h2, Finset.prod_empty, Finset.prod_empty, one_mul, mul_one]
          rw [hterm_ℓ]
          rw [Finset.mul_sum] at hcomb
          refine hcomb.trans_eq ?_
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j.1 < m' := (Finset.mem_filter.mp hj).2
          have hprod1 :
              (Finset.univ : Finset (Fin L)).filter (fun r ↦ j < r ∧ r.1 < m' + 1) =
                insert ℓ ((Finset.univ : Finset (Fin L)).filter (fun r ↦ j < r ∧ r.1 < m')) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.lt_def, Fin.ext_iff, ℓ]
            omega
          have hnot1 : ℓ ∉ (Finset.univ : Finset (Fin L)).filter (fun r ↦ j < r ∧ r.1 < m') := by
            simp [ℓ]
          have hprod2 :
              (Finset.univ : Finset (Fin (L - 1))).filter
                  (fun r ↦ j.1 ≤ r.1 ∧ r.1 + 1 < m' + 1) =
                insert ℓ_prev ((Finset.univ : Finset (Fin (L - 1))).filter
                  (fun r ↦ j.1 ≤ r.1 ∧ r.1 + 1 < m')) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ℓ_prev]
            omega
          have hnot2 : ℓ_prev ∉ (Finset.univ : Finset (Fin (L - 1))).filter
              (fun r ↦ j.1 ≤ r.1 ∧ r.1 + 1 < m') := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓ_prev]
            omega
          rw [hprod1, Finset.prod_insert hnot1, hprod2, Finset.prod_insert hnot2]
          ring
    let ℓ_last : Fin L := ⟨L - 1, Nat.sub_lt hL one_pos⟩
    have hlast_succ : ℓ_last.succ = Fin.last L := Fin.ext (by simp [ℓ_last, Fin.last]; omega)
    let A_last := net.cleanAct ℓ_last.castSucc
    let B_last := net.asymAct k ℓ_last.castSucc
    let S_last := greedyPrune (asymPruningObj A_last B_last (net.W ℓ_last)) (k ℓ_last)
    have hclean_out : net.cleanOut = net.suffixMap ℓ_last (A_last * net.W ℓ_last) := by
      rw [FeedforwardNet.cleanOut_def, FeedforwardNet.suffixMap_def, ← net.cleanAct_succ,
        postActSuffix_eq_head_of_eq net hlast_succ, eq_castMat_of_eq hlast_succ net.cleanAct]
    have hasym_out : net.asymOut k =
        net.suffixMap ℓ_last (colRestrict B_last S_last * asymOptWeights A_last B_last
          (net.W ℓ_last) S_last) := by
      rw [FeedforwardNet.asymOut_def, FeedforwardNet.suffixMap_def, ← net.asymAct_succ,
        postActSuffix_eq_head_of_eq net hlast_succ, eq_castMat_of_eq hlast_succ (net.asymAct k)]
    have hsuf_last : LipschitzWith K_last (net.suffixMap ℓ_last) := hlast hL
    have hdist : ‖net.cleanOut - net.asymOut k‖ ≤
        (K_last : ℝ) * ‖A_last * net.W ℓ_last -
          colRestrict B_last S_last * asymOptWeights A_last B_last (net.W ℓ_last) S_last‖ := by
      rw [hclean_out, hasym_out]
      simpa [dist_eq_norm] using hsuf_last.dist_le_mul (A_last * net.W ℓ_last)
        (colRestrict B_last S_last * asymOptWeights A_last B_last (net.W ℓ_last) S_last)
    have hsq : ‖net.cleanOut - net.asymOut k‖ ^ 2 ≤
        (K_last : ℝ) ^ 2 * gap L le_rfl := by
      have hgap_L : gap L le_rfl =
          ‖A_last * net.W ℓ_last -
            colRestrict B_last S_last *
              asymOptWeights A_last B_last (net.W ℓ_last) S_last‖ ^ 2 := by
        simp [gap, hL.ne', ℓ_last, A_last, B_last, S_last]
      rw [hgap_L]
      calc ‖net.cleanOut - net.asymOut k‖ ^ 2
          ≤ ((K_last : ℝ) * ‖A_last * net.W ℓ_last -
              colRestrict B_last S_last *
                asymOptWeights A_last B_last (net.W ℓ_last) S_last‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hdist 2
        _ = (K_last : ℝ) ^ 2 * _ := by ring
    have hrecL := mul_le_mul_of_nonneg_left (hrec L le_rfl hL) (sq_nonneg (K_last : ℝ))
    have hfilt_L : (Finset.univ : Finset (Fin L)).filter (fun ℓ ↦ ℓ.1 < L) = Finset.univ := by
      ext ℓ; simp
    rw [hfilt_L, Finset.mul_sum] at hrecL
    refine (hsq.trans hrecL).trans_eq ?_
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hprod1 :
        (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r ∧ r.1 < L) =
          (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r) := by
      ext r; simp
    have hprod2 :
        (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1 ∧ r.1 + 1 < L) =
          (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr : r.1 < L - 1 := r.isLt
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, by omega⟩
    rw [hprod1, hprod2]
    ring

/-- Recursive asymmetric multilayer bound in terms of suffix Lipschitz constants `K ℓ`, holding
when the suffix Lipschitz constants factor multiplicatively across intermediate layer transitions
(matching the intended statement of Corollary 5.3 for `Asym`). -/
theorem globalError_multilayer_asym_of_mul_lip {L : ℕ} {N : Type*} {n : Fin (L + 1) → Type*}
    {Y : Type*} [Fintype N] [∀ r, Fintype (n r)] [∀ ℓ : Fin L, DecidableEq (n ℓ.castSucc)]
    [∀ ℓ : Fin L, Nonempty (n ℓ.castSucc)] [SeminormedAddCommGroup Y]
    (net : FeedforwardNet L N n Y) (k : Fin L → ℕ)
    {K : Fin L → NNReal}
    (hlast : ∀ hL : 0 < L, LipschitzWith (K ⟨L - 1, Nat.sub_lt hL one_pos⟩)
      (net.suffixMap ⟨L - 1, Nat.sub_lt hL one_pos⟩))
    {K_step : Fin (L - 1) → NNReal}
    (hstep : ∀ ℓ : Fin (L - 1), LipschitzWith (K_step ℓ) (net.layerTrans ℓ))
    (hmul : ∀ (hL : 0 < L) (ℓ : Fin L),
      (K ⟨L - 1, Nat.sub_lt hL one_pos⟩ : ℝ) *
        ∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1),
          (K_step r : ℝ) ≤ (K ℓ : ℝ)) :
    ‖net.cleanOut - net.asymOut k‖ ^ 2 ≤
      ∑ ℓ : Fin L,
        (∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r),
          (1 - asymExpFactor net k r)) *
          asymExpFactor net k ℓ * (K ℓ : ℝ) ^ 2 *
          ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [FeedforwardNet.cleanOut, FeedforwardNet.asymOut, Fin.last]
  · have hbound := globalError_multilayer_asym net k (K_last := K ⟨L - 1, Nat.sub_lt hL one_pos⟩)
      (fun _ ↦ hlast hL) hstep
    refine hbound.trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    have h1e : 0 ≤ ∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r),
        (1 - asymExpFactor net k r) :=
      Finset.prod_nonneg fun r _ ↦ sub_nonneg.mpr (asymExpFactor_le_one net k r)
    have hK_sq : (K ⟨L - 1, Nat.sub_lt hL one_pos⟩ : ℝ) ^ 2 *
        ∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1),
          (K_step r : ℝ) ^ 2 ≤ (K ℓ : ℝ) ^ 2 := by
      have hprod_sq : (∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1),
            (K_step r : ℝ) ^ 2) =
          (∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1),
            (K_step r : ℝ)) ^ 2 := by
        rw [Finset.prod_pow]
      rw [hprod_sq, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hmul hL ℓ) 2
    have hfac_nonneg : 0 ≤
        (∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r),
          (1 - asymExpFactor net k r)) * asymExpFactor net k ℓ :=
      mul_nonneg h1e (asymExpFactor_pos net k ℓ).le
    have hW_nonneg : 0 ≤ ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 := sq_nonneg _
    have hmul1 := mul_le_mul_of_nonneg_left hK_sq hfac_nonneg
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 hW_nonneg
    calc (∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r),
            (1 - asymExpFactor net k r)) * asymExpFactor net k ℓ *
          ((K ⟨L - 1, Nat.sub_lt hL one_pos⟩ : ℝ) ^ 2 *
            ∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1),
              (K_step r : ℝ) ^ 2) *
          ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2
        ≤ (∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r),
            (1 - asymExpFactor net k r)) * asymExpFactor net k ℓ * (K ℓ : ℝ) ^ 2 *
          ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 := by
          calc _ = ((∏ r ∈ (Finset.univ : Finset (Fin L)).filter (fun r ↦ ℓ < r),
                      (1 - asymExpFactor net k r)) * asymExpFactor net k ℓ) *
                    ((K ⟨L - 1, Nat.sub_lt hL one_pos⟩ : ℝ) ^ 2 *
                      ∏ r ∈ (Finset.univ : Finset (Fin (L - 1))).filter (fun r ↦ ℓ.1 ≤ r.1),
                        (K_step r : ℝ) ^ 2) *
                    ‖net.cleanAct ℓ.castSucc * net.W ℓ‖ ^ 2 := by ring
            _ ≤ _ := hmul2

end Papers.arxiv_2203_04940

