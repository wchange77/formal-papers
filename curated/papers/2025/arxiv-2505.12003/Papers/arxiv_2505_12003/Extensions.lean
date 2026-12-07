module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Takashi Furuya,
   Carola-Bibiane Schönlieb, "Approximation theory for 1-Lipschitz ResNets", arXiv:2505.12003
   (v1), https://arxiv.org/abs/2505.12003. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12003.GroupSort

/-!
# Extended GroupSort Fixed-Width Networks, Multivalued ResNets, and Witnesses

Formalizes the remainder of Section 5 and Appendices D–E of Murari, Furuya, and Schönlieb,
*Approximation theory for 1-Lipschitz ResNets* (`arXiv:2505.12003v1`), together with concrete
intended-domain witnesses on $[0, 1]^2 \subset \mathbb{R}^2$.

## Main declarations

- `groupSortBlocks`, `groupSortEquiv`, `toGroupSortVec`, `ofGroupSortVec`: block indexing for
  $m = (1, \dots, 1, h_0)$ of total dimension $h_0 + k$.
- `groupSortGradFlowLayerSet`, `groupSortFixedWidthResNetSet`,
  `extendedGradFlowLayerSet_subset_groupSort`, `fixedWidthResNetSet_subset_groupSort`,
  `groupSortFixedWidthResNetSet_lipschitzWith`, `groupSortFixedWidthResNetSet_universalApprox`:
  GroupSort-extended layer and fixed-width network classes $\overline{\mathcal{E}}_{h_0,k,\sigma}$
  and $\overline{\mathcal{G}}_{d,\sigma,h_0+k}(\mathcal{X}, \mathbb{R})$, 1-Lipschitz bound
  (Appendix D Lemma 1), and universal approximation at width $h = d + 3$ (Appendix D Lemma 2).
- `matrixTwoInfNorm`, `multivaluedResNetSet`, `multivaluedResNetSet_universalApprox`:
  multivalued ResNet class $\mathcal{G}_{c,d,\sigma}(\mathcal{X}, \mathbb{R}^c)$ and universal
  approximation of $\mathcal{C}_1(\mathcal{X}, \mathbb{R}^c)$ (Lemma 4.3 / Appendix E).
- `unitSquare2`, `targetMax2`, `targetMax2_mem_fixedWidthResNetSet`,
  `targetMax2_mem_groupSortFixedWidthResNetSet`: non-vacuity witnesses on $[0, 1]^2 \subset
  \mathbb{R}^2$.

## Source correspondence

- `mainArxiv.tex` (Section 5, Appendix D `\label{app:extensionE}`,
  Appendix E `\label{app:multivaluedExtension}`, `arXiv:2505.12003v1`):
  - GroupSort-extended layers & fixed-width networks: `groupSortGradFlowLayerSet`,
    `groupSortFixedWidthResNetSet`, `extendedGradFlowLayerSet_subset_groupSort`,
    `fixedWidthResNetSet_subset_groupSort`.
  - Appendix D Lemma 1 & Lemma 2: `groupSortFixedWidthResNetSet_lipschitzWith`,
    `groupSortFixedWidthResNetSet_universalApprox`.
  - Lemma 4.3 / Appendix E: `multivaluedResNetSet`,
    `multivaluedResNetSet_universalApprox`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix Set TopologicalSpace Topology WithLp
open scoped Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2505_12003

/-! ### GroupSort-Extended Fixed-Width Networks (Appendix D) -/

section GroupSortExtension

/-- Block partition $m = (1, \dots, 1, h_0)$ of total dimension $h_0 + k$ for Appendix D. -/
@[expose] def groupSortBlocks (h₀ k : ℕ) : Fin (k + 1) → ℕ :=
  Fin.lastCases h₀ (fun _ ↦ 1)

@[simp]
lemma groupSortBlocks_last (h₀ k : ℕ) : groupSortBlocks h₀ k (Fin.last k) = h₀ := by
  simp [groupSortBlocks]

@[simp]
lemma groupSortBlocks_castSucc (h₀ k : ℕ) (j : Fin k) :
    groupSortBlocks h₀ k j.castSucc = 1 := by
  simp [groupSortBlocks]

/-- Canonical index equivalence between `(Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i))` and
`Fin (h₀ + k)`. -/
@[expose] def groupSortEquiv (h₀ k : ℕ) :
    (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)) ≃ Fin (h₀ + k) where
  toFun p :=
    if hlt : p.1.1 < k then
      Fin.castLE (Nat.le_add_left k h₀) ⟨p.1.1, hlt⟩
    else
      Fin.addNat ⟨p.2.1, by
        have hp1 : p.1 = Fin.last k :=
          Fin.ext (le_antisymm (Nat.lt_succ_iff.mp p.1.isLt) (not_lt.mp hlt))
        have hblk : groupSortBlocks h₀ k p.1 = h₀ := by rw [hp1, groupSortBlocks_last]
        exact lt_of_lt_of_eq p.2.isLt hblk⟩ k
  invFun idx :=
    if hlt : idx.1 < k then
      ⟨(⟨idx.1, hlt⟩ : Fin k).castSucc, ⟨0, by rw [groupSortBlocks_castSucc]; exact zero_lt_one⟩⟩
    else
      ⟨Fin.last k, ⟨idx.1 - k, by rw [groupSortBlocks_last]; omega⟩⟩
  left_inv := by
    rintro ⟨i, j⟩
    revert j
    refine Fin.lastCases ?_ ?_ i
    · intro j
      have hnot1 : ¬ (Fin.last k).1 < k := by simp
      have hnot2 : ¬ j.1 + k < k := by omega
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hnot1)]
      simp only [Fin.val_addNat, hnot2, ↓reduceDIte]
      refine Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr ?_)
      simp
    · intro r j
      have hr : r.castSucc.1 < k := r.isLt
      have hj_lt : j.1 < 1 := by simpa [groupSortBlocks_castSucc] using j.isLt
      have hlt_cast : (Fin.castLE (Nat.le_add_left k h₀) ⟨r.castSucc.1, hr⟩).1 < k := hr
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hlt_cast)]
      refine Sigma.ext (Fin.ext (by simp)) ((Fin.heq_ext_iff (by simp)).mpr ?_)
      exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj_lt)).symm
  right_inv := by
    rintro ⟨n, hn⟩
    dsimp only
    by_cases hlt : n < k
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      dsimp only
      have hcast : ((⟨n, hlt⟩ : Fin k).castSucc : Fin (k + 1)).1 < k := hlt
      rw [dite_eq_left_of_eq_true (eq_true hcast)]
      rfl
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      dsimp only
      have hnot : ¬ (Fin.last k).1 < k := by simp
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      ext
      dsimp only [Fin.val_addNat]
      omega

@[simp]
lemma groupSortEquiv_symm_castLE (h₀ k : ℕ) (j : Fin k) :
    (groupSortEquiv h₀ k).symm (Fin.castLE (Nat.le_add_left k h₀) j) =
      ⟨j.castSucc, ⟨0, by rw [groupSortBlocks_castSucc]; exact zero_lt_one⟩⟩ := by
  change (if hlt : (Fin.castLE (Nat.le_add_left k h₀) j).1 < k then _ else _) = _
  simp only [Fin.val_castLE, j.isLt, ↓reduceDIte]

@[simp]
lemma groupSortEquiv_symm_addNat (h₀ k : ℕ) (r : Fin h₀) :
    (groupSortEquiv h₀ k).symm (Fin.addNat r k) =
      ⟨Fin.last k, ⟨r.1, by rw [groupSortBlocks_last]; exact r.isLt⟩⟩ := by
  have hnot : ¬ r.1 + k < k := by omega
  change (if hlt : (Fin.addNat r k).1 < k then _ else _) = _
  simp only [Fin.val_addNat, hnot, ↓reduceDIte]
  refine Sigma.ext rfl ((Fin.heq_ext_iff (by simp)).mpr ?_)
  simp

@[simp]
lemma groupSortEquiv_last (h₀ k : ℕ) (j : Fin (groupSortBlocks h₀ k (Fin.last k))) :
    groupSortEquiv h₀ k ⟨Fin.last k, j⟩ =
      Fin.addNat ⟨j.1, by simpa [groupSortBlocks_last] using j.isLt⟩ k := by
  have hnot : ¬ (Fin.last k).1 < k := by simp
  change (if hlt : (Fin.last k).1 < k then _ else _) = _
  exact dite_eq_right_of_eq_false (eq_false hnot)

@[simp]
lemma groupSortEquiv_castSucc (h₀ k : ℕ) (r : Fin k)
    (j : Fin (groupSortBlocks h₀ k r.castSucc)) :
    groupSortEquiv h₀ k ⟨r.castSucc, j⟩ =
      Fin.castLE (Nat.le_add_left k h₀) r := by
  have hr : r.castSucc.1 < k := r.isLt
  change (if hlt : r.castSucc.1 < k then _ else _) = _
  exact (dite_eq_left_of_eq_true (eq_true hr)).trans rfl

/-- Reindex a block-partitioned vector in $\mathbb{R}^{1+\cdots+1+h_0}$ as a vector in
$\mathbb{R}^{h_0+k}$. -/
@[expose] noncomputable def toGroupSortVec {h₀ k : ℕ}
    (u : EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i))) :
    EuclideanSpace ℝ (Fin (h₀ + k)) :=
  toLp 2 (fun idx ↦ u.ofLp ((groupSortEquiv h₀ k).symm idx))

@[simp]
lemma toGroupSortVec_apply {h₀ k : ℕ}
    (u : EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)))
    (idx : Fin (h₀ + k)) :
    (toGroupSortVec u).ofLp idx = u.ofLp ((groupSortEquiv h₀ k).symm idx) := rfl

/-- Reindex a vector in $\mathbb{R}^{h_0+k}$ as a block-partitioned vector in
$\mathbb{R}^{1+\cdots+1+h_0}$. -/
@[expose] noncomputable def ofGroupSortVec {h₀ k : ℕ} (u : EuclideanSpace ℝ (Fin (h₀ + k))) :
    EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)) :=
  toLp 2 (fun p ↦ u.ofLp (groupSortEquiv h₀ k p))

@[simp]
lemma ofGroupSortVec_apply {h₀ k : ℕ} (u : EuclideanSpace ℝ (Fin (h₀ + k)))
    (p : Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)) :
    (ofGroupSortVec u).ofLp p = u.ofLp (groupSortEquiv h₀ k p) := rfl

/-- The GroupSort-extended residual layer set $\overline{\mathcal{E}}_{h_0,k,\sigma}$
acting on $\mathbb{R}^{h_0+k}$ via $\mathrm{GroupSort}(\cdot; g)$ on the first $k$ coordinates
and an element of $\mathcal{E}_{h_0,\sigma}$ on the trailing $h_0$ coordinates
(Equation (D.1)). -/
noncomputable def groupSortGradFlowLayerSet (h₀ k : ℕ) (σ : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin (h₀ + k)) → EuclideanSpace ℝ (Fin (h₀ + k))) :=
  {Φ | ∃ (g : ℕ) (Φtilde : EuclideanSpace ℝ (Fin h₀) → EuclideanSpace ℝ (Fin h₀)),
    Φtilde ∈ gradFlowLayerSet h₀ σ ∧
    1 ≤ g ∧ g ≤ k ∧
    ∀ x : EuclideanSpace ℝ (Fin (h₀ + k)),
      (∀ r : Fin k, (Φ x).ofLp (Fin.castLE (Nat.le_add_left k h₀) r) =
        (groupSort g (toLp 2 fun j : Fin k ↦
          x.ofLp (Fin.castLE (Nat.le_add_left k h₀) j))).ofLp r) ∧
      ∀ j : Fin h₀, (Φ x).ofLp (Fin.addNat j k) =
        (Φtilde (toLp 2 fun r : Fin h₀ ↦ x.ofLp (Fin.addNat r k))).ofLp j}

/-- The GroupSort-extended fixed-width 1-Lipschitz ResNet class
$\overline{\mathcal{G}}_{d,\sigma,h_0+k}(\mathcal{X}, \mathbb{R})$ of width $h = h_0 + k$
(Appendix D). -/
noncomputable def groupSortFixedWidthResNetSet (d : ℕ) (σ : ℝ → ℝ) (h₀ k : ℕ)
    (_X : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {g | ∃ (L : ℕ)
    (Q : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)))
    (v : EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)))
    (A : Fin (L - 1) →
      EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)) →
      EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)))
    (Φ : Fin L → EuclideanSpace ℝ (Fin (h₀ + k)) → EuclideanSpace ℝ (Fin (h₀ + k))),
    Q ∈ BlockLiftAffineConstrained d (groupSortBlocks h₀ k) ∧
    (∑ p : Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i), |v.ofLp p|) ≤ 1 ∧
    (∀ l, A l ∈ BlockAffineConstrained (groupSortBlocks h₀ k)) ∧
    (∀ l, Φ l ∈ groupSortGradFlowLayerSet h₀ k σ) ∧
    g = fun x ↦ inner ℝ v
      (ofGroupSortVec (composeAlternating L Φ
        (fun l u ↦ toGroupSortVec (A l (ofGroupSortVec u)))
        (toGroupSortVec (Q x))))}

/-- $\widetilde{\mathcal{E}}_{h_0,\sigma} \subseteq \overline{\mathcal{E}}_{h_0,3,\sigma}$
(Appendix D). -/
theorem extendedGradFlowLayerSet_subset_groupSort (h₀ : ℕ) (σ : ℝ → ℝ) :
    extendedGradFlowLayerSet h₀ σ ⊆ groupSortGradFlowLayerSet h₀ 3 σ := by
  intro Φ hΦ
  obtain ⟨Φtilde, hΦtilde, hΦ_act⟩ := hΦ
  refine ⟨2, Φtilde, hΦtilde, by omega, by omega, fun x ↦ ?_⟩
  obtain ⟨h0, h1, h2, htail⟩ := hΦ_act x
  have hgs := groupSort2_three_eq
    (toLp 2 fun j : Fin 3 ↦ x.ofLp (Fin.castLE (Nat.le_add_left 3 h₀) j))
  refine ⟨fun r ↦ ?_, htail⟩
  have hcongr := congr_arg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp r) hgs
  rcases r with ⟨_ | _ | _ | _, hr⟩
  · have hidx : Fin.castLE (Nat.le_add_left 3 h₀) ⟨0, hr⟩ = ⟨0, by omega⟩ := rfl
    rw [hidx]; exact h0.trans hcongr.symm
  · have hidx : Fin.castLE (Nat.le_add_left 3 h₀) ⟨1, hr⟩ = ⟨1, by omega⟩ := rfl
    rw [hidx]; exact h1.trans hcongr.symm
  · have hidx : Fin.castLE (Nat.le_add_left 3 h₀) ⟨2, hr⟩ = ⟨2, by omega⟩ := rfl
    rw [hidx]; exact h2.trans hcongr.symm
  · omega

private lemma composeAlternating_succ_zero {α : Type*} (Φ : Fin (0 + 1) → α → α)
    (A : Fin (0 + 1 - 1) → α → α) (x : α) :
    composeAlternating (0 + 1) Φ A x = Φ 0 x := rfl

private lemma l2_opNorm_matrix_reindex_le {m₁ m₂ n₁ n₂ : ℕ}
    (em : Fin m₁ ≃ Fin m₂) (en : Fin n₁ ≃ Fin n₂)
    (M : Matrix (Fin m₁) (Fin n₁) ℝ)
    (M' : Matrix (Fin m₂) (Fin n₂) ℝ)
    (hM' : ∀ r c, M' r c = M (em.symm r) (en.symm c)) :
    ‖M'‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u ↦ ?_
  let u₀ : EuclideanSpace ℝ (Fin n₁) := toLp 2 (fun c ↦ u.ofLp (en c))
  have hu_norm : ‖u₀‖ = ‖u‖ := by
    refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
    · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, u₀]
      exact (Equiv.sum_comp en (fun c ↦ u.ofLp c ^ 2)).le
    · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, u₀]
      exact (Equiv.sum_comp en (fun c ↦ u.ofLp c ^ 2)).ge
  have hout_sq : ‖toLp 2 (M' *ᵥ u.ofLp)‖ ^ 2 = ‖toLp 2 (M *ᵥ u₀.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hrow : ∀ r : Fin m₂, (M' *ᵥ u.ofLp) r = (M *ᵥ u₀.ofLp) (em.symm r) := by
      intro r
      simp only [Matrix.mulVec, dotProduct, hM', u₀]
      exact (Equiv.sum_comp en
        (fun c₂ ↦ M (em.symm r) (en.symm c₂) * u.ofLp c₂)).symm.trans
        (Finset.sum_congr rfl fun c₁ _ ↦ by simp)
    simp_rw [hrow]
    exact Equiv.sum_comp em.symm (fun r ↦ (M *ᵥ u₀.ofLp) r ^ 2)
  have hbound : ‖toLp 2 (M *ᵥ u₀.ofLp)‖ ≤ ‖M‖ * ‖u₀‖ := Matrix.l2_opNorm_mulVec M u₀
  rw [hu_norm] at hbound
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg M) (norm_nonneg u))
  change ‖toLp 2 (M' *ᵥ u.ofLp)‖ ^ 2 ≤ (‖M‖ * ‖u‖) ^ 2
  rw [hout_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

private lemma fixedWidthBlocks_eq_groupSortBlocks (h₀ : ℕ) (i : Fin 4) :
    fixedWidthBlocks h₀ i = groupSortBlocks h₀ 3 i := by
  fin_cases i <;> rfl

/-- $\widetilde{\mathcal{G}}_{d,\sigma,h_0+3}(\mathcal{X},\mathbb{R}) \subseteq
\overline{\mathcal{G}}_{d,\sigma,h_0+3}(\mathcal{X},\mathbb{R})$ (Appendix D). -/
theorem fixedWidthResNetSet_subset_groupSort (d h₀ : ℕ) (σ : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    fixedWidthResNetSet d σ h₀ X ⊆ groupSortFixedWidthResNetSet d σ h₀ 3 X := by
  intro g hg
  obtain ⟨L, Q, v, A, Φ, hQ, hv, hA, hΦ, rfl⟩ := hg
  let eIdx : (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)) ≃
      (Σ i : Fin 4, Fin (groupSortBlocks h₀ 3 i)) :=
    (fixedWidthEquiv h₀).trans (groupSortEquiv h₀ 3).symm
  let reidx : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Σ i : Fin 4, Fin (groupSortBlocks h₀ 3 i)) :=
    { toFun := fun u ↦ toLp 2 (fun p ↦ u.ofLp (eIdx.symm p))
      invFun := fun u ↦ toLp 2 (fun p ↦ u.ofLp (eIdx p))
      left_inv := fun u ↦ by ext p; simp
      right_inv := fun u ↦ by ext p; simp
      map_add' := fun u w ↦ by ext p; simp
      map_smul' := fun c u ↦ by ext p; simp
      norm_map' := fun u ↦ by
        simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
        congr 1
        exact Equiv.sum_comp eIdx.symm (fun p ↦ u.ofLp p ^ 2) }
  have heIdx_symm :
      ∀ p, eIdx.symm p = (fixedWidthEquiv h₀).symm (groupSortEquiv h₀ 3 p) := by
    intro p; rfl
  have hreidx_to : ∀ u, toGroupSortVec (reidx u) = toFixedWidthVec u := by
    intro u
    ext idx
    rw [toGroupSortVec_apply, toFixedWidthVec_apply]
    change u.ofLp (eIdx.symm ((groupSortEquiv h₀ 3).symm idx)) =
      u.ofLp ((fixedWidthEquiv h₀).symm idx)
    rw [heIdx_symm, Equiv.apply_symm_apply]
  have hreidx_of : ∀ z, reidx (ofFixedWidthVec z) = ofGroupSortVec z := by
    intro z
    ext p
    rw [ofGroupSortVec_apply]
    change (ofFixedWidthVec z).ofLp (eIdx.symm p) = z.ofLp (groupSortEquiv h₀ 3 p)
    rw [ofFixedWidthVec_apply, heIdx_symm, Equiv.apply_symm_apply]
  let bEquiv : ∀ (i : Fin 4), Fin (fixedWidthBlocks h₀ i) ≃ Fin (groupSortBlocks h₀ 3 i) :=
    fun i ↦ finCongr (fixedWidthBlocks_eq_groupSortBlocks h₀ i)
  have hbEquiv_symm_block : ∀ (i : Fin 4) (r : Fin (groupSortBlocks h₀ 3 i)),
      eIdx.symm ⟨i, r⟩ = ⟨i, (bEquiv i).symm r⟩ := by
    intro i
    refine Fin.lastCases (motive := fun i ↦ ∀ r : Fin (groupSortBlocks h₀ 3 i),
        eIdx.symm ⟨i, r⟩ = ⟨i, (bEquiv i).symm r⟩) ?_ (fun j r ↦ ?_) i
    · intro r
      rw [heIdx_symm]
      apply (fixedWidthEquiv h₀).injective
      rw [Equiv.apply_symm_apply, groupSortEquiv_last]
      have hfw : fixedWidthEquiv h₀ ⟨Fin.last 3, (bEquiv (Fin.last 3)).symm r⟩ =
          Fin.addNat ((bEquiv (Fin.last 3)).symm r) 3 := rfl
      rw [hfw]
      ext
      simp only [Fin.val_addNat, bEquiv, finCongr_symm, finCongr_apply, Fin.val_cast]
    · rw [heIdx_symm]
      apply (fixedWidthEquiv h₀).injective
      rw [Equiv.apply_symm_apply, groupSortEquiv_castSucc]
      fin_cases j
      · rfl
      · rfl
      · rfl
  obtain ⟨Qhat, hQhat, qhat, hQ_eq⟩ := hQ
  let Q'hat : Matrix (Σ i : Fin 4, Fin (groupSortBlocks h₀ 3 i)) (Fin d) ℝ :=
    Matrix.of fun p c ↦ Qhat (eIdx.symm p) c
  have hQ'hat : Q'hat ∈ BlockLiftLinearConstrained d (groupSortBlocks h₀ 3) := by
    intro i
    let Qi : Matrix (Fin (fixedWidthBlocks h₀ i)) (Fin d) ℝ :=
      Matrix.of fun r c ↦ Qhat ⟨i, r⟩ c
    let Q'i : Matrix (Fin (groupSortBlocks h₀ 3 i)) (Fin d) ℝ :=
      Matrix.of fun r c ↦ Q'hat ⟨i, r⟩ c
    have hnorm := l2_opNorm_matrix_reindex_le (bEquiv i) (Equiv.refl (Fin d)) Qi Q'i (fun r c ↦ by
      change Q'hat ⟨i, r⟩ c = Qhat ⟨i, (bEquiv i).symm r⟩ c
      rw [← hbEquiv_symm_block i r]
      rfl)
    exact hnorm.trans (hQhat i)
  have hQ' : (fun x ↦ reidx (Q x)) ∈ BlockLiftAffineConstrained d (groupSortBlocks h₀ 3) := by
    refine ⟨Q'hat, hQ'hat, reidx qhat, ?_⟩
    ext x p
    rw [hQ_eq]
    simp only [reidx, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.add_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Q'hat,
      Matrix.of_apply]
  have hv' : (∑ p : Σ i : Fin 4, Fin (groupSortBlocks h₀ 3 i), |(reidx v).ofLp p|) ≤ 1 := by
    have hcomp := Equiv.sum_comp eIdx.symm (fun p ↦ |v.ofLp p|)
    simpa [reidx] using hcomp.le.trans hv
  have hA' : ∀ l, (fun u ↦ reidx (A l (reidx.symm u))) ∈
      BlockAffineConstrained (groupSortBlocks h₀ 3) := by
    intro l
    obtain ⟨Ahat, hAhat, ahat, hA_eq⟩ := hA l
    let A'hat : Matrix (Σ i : Fin 4, Fin (groupSortBlocks h₀ 3 i))
        (Σ j : Fin 4, Fin (groupSortBlocks h₀ 3 j)) ℝ :=
      Matrix.of fun p q ↦ Ahat (eIdx.symm p) (eIdx.symm q)
    have hbnorm : ∀ (i j : Fin 4),
        ‖blockEntry (groupSortBlocks h₀ 3) A'hat i j‖ ≤
        ‖blockEntry (fixedWidthBlocks h₀) Ahat i j‖ := by
      intro i j
      refine l2_opNorm_matrix_reindex_le (bEquiv i) (bEquiv j)
        (blockEntry (fixedWidthBlocks h₀) Ahat i j)
        (blockEntry (groupSortBlocks h₀ 3) A'hat i j) (fun r c ↦ ?_)
      simp only [blockEntry_apply, A'hat, Matrix.of_apply, hbEquiv_symm_block]
    have hA'hat : A'hat ∈ BlockLinearConstrained (groupSortBlocks h₀ 3) := by
      intro i
      exact (Finset.sum_le_sum fun j _ ↦ hbnorm i j).trans (hAhat i)
    refine ⟨A'hat, hA'hat, reidx ahat, ?_⟩
    ext u p
    rw [hA_eq]
    simp only [reidx, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.add_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, A'hat,
      Matrix.of_apply]
    congr 1
    change ∑ q, Ahat (eIdx.symm p) q * u.ofLp (eIdx q) =
      ∑ i, Ahat (eIdx.symm p) (eIdx.symm i) * u.ofLp i
    simpa only [Equiv.apply_symm_apply] using
      (Equiv.sum_comp eIdx.symm (fun q ↦ Ahat (eIdx.symm p) q * u.ofLp (eIdx q))).symm
  refine ⟨L, fun x ↦ reidx (Q x), reidx v, fun l u ↦ reidx (A l (reidx.symm u)), Φ,
    hQ', hv', hA', fun l ↦ extendedGradFlowLayerSet_subset_groupSort h₀ σ (hΦ l), ?_⟩
  ext x
  have hcomp : ∀ (M : ℕ)
      (Ψ : Fin M → EuclideanSpace ℝ (Fin (h₀ + 3)) → EuclideanSpace ℝ (Fin (h₀ + 3)))
      (B : Fin (M - 1) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)) →
        EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i)))
      (u₀ : EuclideanSpace ℝ (Σ i : Fin 4, Fin (fixedWidthBlocks h₀ i))),
      composeAlternating M Ψ
        (fun l u ↦ toGroupSortVec (reidx (B l (reidx.symm (ofGroupSortVec u)))))
        (toGroupSortVec (reidx u₀)) =
      composeAlternating M Ψ
        (fun l u ↦ toFixedWidthVec (B l (ofFixedWidthVec u)))
        (toFixedWidthVec u₀) := by
    intro M
    induction M with
    | zero => intro Ψ B u₀; simp [hreidx_to]
    | succ M' ih =>
      rcases M' with _ | M''
      · intro Ψ B u₀
        rw [composeAlternating_succ_zero, composeAlternating_succ_zero, hreidx_to]
      · intro Ψ B u₀
        simp only [composeAlternating_succ_succ]
        rw [ih]
        congr 2
        have h1 : ofGroupSortVec (composeAlternating (M'' + 1) (fun i ↦ Ψ i.castSucc)
            (fun i u ↦ toFixedWidthVec (B i.castSucc (ofFixedWidthVec u)))
            (toFixedWidthVec u₀)) =
            reidx (ofFixedWidthVec (composeAlternating (M'' + 1) (fun i ↦ Ψ i.castSucc)
              (fun i u ↦ toFixedWidthVec (B i.castSucc (ofFixedWidthVec u)))
              (toFixedWidthVec u₀))) := (hreidx_of _).symm
        rw [h1, LinearIsometryEquiv.symm_apply_apply, hreidx_to]
  rw [hcomp, ← hreidx_of]
  exact (reidx.inner_map_map v _).symm

/-- **Appendix D (Lemma 1)**: every network in
$\overline{\mathcal{G}}_{d,\mathrm{ReLU},h_0+k}(\mathcal{X}, \mathbb{R})$ is 1-Lipschitz on
$\mathbb{R}^d$. -/
theorem groupSortFixedWidthResNetSet_lipschitzWith (d h₀ k : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ groupSortFixedWidthResNetSet d Real.relu h₀ k X) :
    LipschitzWith 1 g := by
  obtain ⟨L, Q, v, A, Φ, hQ, hv, hA, hΦ, rfl⟩ := hg
  have hΦtilde_lip_of : ∀ {Φtilde : EuclideanSpace ℝ (Fin h₀) → EuclideanSpace ℝ (Fin h₀)},
      Φtilde ∈ gradFlowLayerSet h₀ Real.relu → LipschitzWith 1 Φtilde :=
    gradFlowLayerSet_subset_lipschitzWith Real.lipschitzWith_relu Real.relu_mono
  have hlayer : ∀ {F : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i))}
      {Ψ : EuclideanSpace ℝ (Fin (h₀ + k)) → EuclideanSpace ℝ (Fin (h₀ + k))},
      F ∈ BlockLip1MapSet d (groupSortBlocks h₀ k) →
      Ψ ∈ groupSortGradFlowLayerSet h₀ k Real.relu →
      (fun x ↦ ofGroupSortVec (Ψ (toGroupSortVec (F x)))) ∈
        BlockLip1MapSet d (groupSortBlocks h₀ k) := by
    intro F Ψ hF hΨ
    obtain ⟨g_sz, Φtilde, hΦtilde, _, _, hΨ_act⟩ := hΨ
    have hΦtilde_lip : LipschitzWith 1 Φtilde := hΦtilde_lip_of hΦtilde
    intro i
    refine Fin.lastCases ?_ ?_ i
    · have hlast_dim : groupSortBlocks h₀ k (Fin.last k) = h₀ := groupSortBlocks_last h₀ k
      have hlast : (fun x ↦ blockProj (groupSortBlocks h₀ k) (Fin.last k)
          (ofGroupSortVec (Ψ (toGroupSortVec (F x))))) =
          fun x ↦ toLp 2 fun r : Fin (groupSortBlocks h₀ k (Fin.last k)) ↦
            (Φtilde (toLp 2 fun s : Fin h₀ ↦
              (blockProj (groupSortBlocks h₀ k) (Fin.last k) (F x)).ofLp
                ⟨s.1, by simp [s.isLt]⟩)).ofLp
              ⟨r.1, by simpa [groupSortBlocks_last] using r.isLt⟩ := by
        ext x j
        have hj_lt : j.1 < h₀ := by simpa using j.isLt
        have hact := (hΨ_act (toGroupSortVec (F x))).2 ⟨j.1, hj_lt⟩
        have harg : (toLp 2 fun r : Fin h₀ ↦
            (toGroupSortVec (F x)).ofLp (Fin.addNat r k)) =
            (toLp 2 fun s : Fin h₀ ↦
              (blockProj (groupSortBlocks h₀ k) (Fin.last k) (F x)).ofLp
                ⟨s.1, by simp [s.isLt]⟩) := by
          ext r
          simp [toGroupSortVec]
        rw [harg] at hact
        simpa [ofGroupSortVec] using hact
      change LipschitzWith 1 (fun x ↦ blockProj (groupSortBlocks h₀ k) (Fin.last k)
        (ofGroupSortVec (Ψ (toGroupSortVec (F x)))))
      rw [hlast, lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      let inVec := fun z : EuclideanSpace ℝ (Fin d) ↦
        (toLp 2 fun s : Fin h₀ ↦
          (blockProj (groupSortBlocks h₀ k) (Fin.last k) (F z)).ofLp
            ⟨s.1, by simp [s.isLt]⟩)
      have hΦt : ‖Φtilde (inVec x) - Φtilde (inVec y)‖ ≤ ‖inVec x - inVec y‖ := by
        simpa [dist_eq_norm] using hΦtilde_lip.dist_le_mul (inVec x) (inVec y)
      have hFx : ‖blockProj (groupSortBlocks h₀ k) (Fin.last k) (F x) -
          blockProj (groupSortBlocks h₀ k) (Fin.last k) (F y)‖ ≤ ‖x - y‖ := by
        simpa [dist_eq_norm] using (hF (Fin.last k)).dist_le_mul x y
      have hnorm_out :
          ‖(toLp 2 fun r : Fin (groupSortBlocks h₀ k (Fin.last k)) ↦
              (Φtilde (inVec x)).ofLp ⟨r.1, by simpa [groupSortBlocks_last] using r.isLt⟩) -
            (toLp 2 fun r : Fin (groupSortBlocks h₀ k (Fin.last k)) ↦
              (Φtilde (inVec y)).ofLp ⟨r.1, by simpa [groupSortBlocks_last] using r.isLt⟩)‖ ≤
          ‖Φtilde (inVec x) - Φtilde (inVec y)‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hcomp := Equiv.sum_comp (finCongr hlast_dim)
          (fun s : Fin h₀ ↦ ((Φtilde (inVec x)).ofLp s - (Φtilde (inVec y)).ofLp s) ^ 2)
        exact hcomp.le
      have hnorm_in : ‖inVec x - inVec y‖ ≤
          ‖blockProj (groupSortBlocks h₀ k) (Fin.last k) (F x) -
            blockProj (groupSortBlocks h₀ k) (Fin.last k) (F y)‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, inVec]
        have hcomp := Equiv.sum_comp (finCongr hlast_dim).symm
          (fun r : Fin (groupSortBlocks h₀ k (Fin.last k)) ↦
            ((blockProj (groupSortBlocks h₀ k) (Fin.last k) (F x)).ofLp r -
              (blockProj (groupSortBlocks h₀ k) (Fin.last k) (F y)).ofLp r) ^ 2)
        exact hcomp.le
      exact hnorm_out.trans (hΦt.trans (hnorm_in.trans hFx))
    · intro r
      have hr : (fun x ↦ blockProj (groupSortBlocks h₀ k) r.castSucc
          (ofGroupSortVec (Ψ (toGroupSortVec (F x))))) =
          fun x ↦ toLp 2 fun _ : Fin (groupSortBlocks h₀ k r.castSucc) ↦
            (groupSort g_sz (toLp 2 fun j : Fin k ↦
              (blockProj (groupSortBlocks h₀ k) j.castSucc (F x)).ofLp ⟨0, by simp⟩)).ofLp r := by
        ext x s
        have hs0 : s = ⟨0, by simp⟩ := Fin.ext (by have := s.isLt; simp at this; omega)
        subst hs0
        have hact := (hΨ_act (toGroupSortVec (F x))).1 r
        have harg : (toLp 2 fun j : Fin k ↦
            (toGroupSortVec (F x)).ofLp (Fin.castLE (Nat.le_add_left k h₀) j)) =
            (toLp 2 fun j : Fin k ↦
              (blockProj (groupSortBlocks h₀ k) j.castSucc (F x)).ofLp ⟨0, by simp⟩) := by
          ext j
          simp [toGroupSortVec]
        rw [harg] at hact
        simpa [ofGroupSortVec] using hact
      change LipschitzWith 1 (fun x ↦ blockProj (groupSortBlocks h₀ k) r.castSucc
        (ofGroupSortVec (Ψ (toGroupSortVec (F x)))))
      rw [hr, lipschitzWith_iff_dist_le_mul]
      intro x y
      have hdim_r : groupSortBlocks h₀ k r.castSucc = 1 := groupSortBlocks_castSucc h₀ k r
      have hnorm1 : ∀ {n : ℕ} (hn : n = 1) (z : EuclideanSpace ℝ (Fin n)),
          ‖z‖ = |z.ofLp ⟨0, by omega⟩| := by
        intro n hn z
        subst hn
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hnorm1 hdim_r]
      simp only [PiLp.sub_apply]
      let ux : EuclideanSpace ℝ (Fin k) :=
        toLp 2 fun j : Fin k ↦
          (blockProj (groupSortBlocks h₀ k) j.castSucc (F x)).ofLp ⟨0, by simp⟩
      let uy : EuclideanSpace ℝ (Fin k) :=
        toLp 2 fun j : Fin k ↦
          (blockProj (groupSortBlocks h₀ k) j.castSucc (F y)).ofLp ⟨0, by simp⟩
      refine abs_sub_groupSort_le_of_coord_le g_sz k ux uy ‖x - y‖ (fun j ↦ ?_) r
      have hFj : ‖blockProj (groupSortBlocks h₀ k) j.castSucc (F x) -
          blockProj (groupSortBlocks h₀ k) j.castSucc (F y)‖ ≤ ‖x - y‖ := by
        simpa [dist_eq_norm] using (hF j.castSucc).dist_le_mul x y
      have hcoord_le : |ux.ofLp j - uy.ofLp j| ≤
          ‖blockProj (groupSortBlocks h₀ k) j.castSucc (F x) -
            blockProj (groupSortBlocks h₀ k) j.castSucc (F y)‖ := by
        simpa [ux, uy, Real.norm_eq_abs] using
          PiLp.norm_apply_le (blockProj (groupSortBlocks h₀ k) j.castSucc (F x) -
            blockProj (groupSortBlocks h₀ k) j.castSucc (F y)) ⟨0, by simp⟩
      exact hcoord_le.trans hFj
  have hQ0 : (fun x ↦ ofGroupSortVec (toGroupSortVec (Q x))) = Q := by
    ext x p
    simp [ofGroupSortVec, toGroupSortVec]
  have hiter : ∀ (L : ℕ)
      (Φ : Fin L → EuclideanSpace ℝ (Fin (h₀ + k)) → EuclideanSpace ℝ (Fin (h₀ + k)))
      (A : Fin (L - 1) →
        EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i)) →
        EuclideanSpace ℝ (Σ i : Fin (k + 1), Fin (groupSortBlocks h₀ k i))),
      (∀ l, Φ l ∈ groupSortGradFlowLayerSet h₀ k Real.relu) →
      (∀ l, A l ∈ BlockAffineConstrained (groupSortBlocks h₀ k)) →
      (fun x ↦ ofGroupSortVec (composeAlternating L Φ
        (fun l u ↦ toGroupSortVec (A l (ofGroupSortVec u)))
        (toGroupSortVec (Q x)))) ∈ BlockLip1MapSet d (groupSortBlocks h₀ k) := by
    intro L
    induction L with
    | zero =>
      intro Φ A _ _
      simp only [composeAlternating_zero]
      rw [hQ0]
      exact blockLift_mem_blockLip1 hQ
    | succ L' ih =>
      rcases L' with _ | L''
      · intro Φ A hΦ' _
        simp_rw [composeAlternating_succ_zero]
        exact hlayer (blockLift_mem_blockLip1 hQ) (hΦ' 0)
      · intro Φ A hΦ' hA'
        have hprev := ih (fun i ↦ Φ i.castSucc) (fun i ↦ A i.castSucc)
          (fun i ↦ hΦ' i.castSucc) (fun i ↦ hA' i.castSucc)
        have hafter := blockAffine_maps_blockLip1 hprev (hA' (Fin.last L''))
        have hstep := hlayer hafter (hΦ' (Fin.last (L'' + 1)))
        simpa [composeAlternating_succ_succ] using hstep
  exact l1Proj_lipschitzWith_of_blockLip1 (hiter L Φ A hΦ hA) hv

/-- **Appendix D (Lemma 2)**: on any compact set $\mathcal{X} \subset \mathbb{R}^d$, the
GroupSort-extended fixed-width class $\overline{\mathcal{G}}_{d,\mathrm{ReLU},d+3}(\mathcal{X},
\mathbb{R})$ ($h_0 = d, k = 3$, width $h = d + 3$) is uniformly dense in
$\mathcal{C}_1(\mathcal{X}, \mathbb{R})$. -/
theorem groupSortFixedWidthResNetSet_universalApprox (d : ℕ)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X) :
    HasUniversalApprox X (groupSortFixedWidthResNetSet d Real.relu d 3 X) := by
  intro f hf ε hε
  obtain ⟨g, hg, hfg⟩ := fixedWidthResNetSet_universalApprox d hX_comp f hf ε hε
  exact ⟨g, fixedWidthResNetSet_subset_groupSort d d Real.relu X hg, hfg⟩

end GroupSortExtension

/-! ### Extension to Multivalued 1-Lipschitz Functions (Lemma 4.3 / Appendix E) -/

section MultivaluedExtension

/-- The $(2, \infty)$-norm $\|P\|_{2,\infty} = \max_{i=1,\dots,c} \|e_i^\top P\|_2$ of a matrix
$P \in \mathbb{R}^{c \times h}$ (Appendix E). -/
noncomputable def matrixTwoInfNorm {c h : ℕ} (P : Matrix (Fin c) (Fin h) ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin c ↦ ‖toLp 2 (P i)‖₊ : ℝ≥0) : ℝ)

/-- The multivalued 1-Lipschitz ResNet class $\mathcal{G}_{c,d,\sigma}(\mathcal{X}, \mathbb{R}^c)$
with row-normalized linear readout $\|P\|_{2,\infty} = 1$ (Equation (E.1)). -/
noncomputable def multivaluedResNetSet (c d : ℕ) (σ : ℝ → ℝ)
    (_X : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c)) :=
  {g | ∃ (h L : ℕ) (Qhat : Matrix (Fin h) (Fin d) ℝ) (qhat : EuclideanSpace ℝ (Fin h))
    (P : Matrix (Fin c) (Fin h) ℝ)
    (Φ : Fin L → EuclideanSpace ℝ (Fin h) → EuclideanSpace ℝ (Fin h)),
    matrixTwoInfNorm P = 1 ∧
    (∀ l, Φ l ∈ gradFlowLayerSet h σ) ∧
    g = fun x ↦ toLp 2 (P *ᵥ (composeLayers L Φ (affineLift Qhat qhat x)).ofLp)}

private lemma gradFlowStep_rescale_tau_ext {h k : ℕ} (W₀ : Matrix (Fin k) (Fin h) ℝ)
    (b₀ : EuclideanSpace ℝ (Fin k)) {τ₀ τ : ℝ} (hτ₀0 : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ τ)
    (hW₀ : ‖W₀‖ ≤ 1) :
    ∃ (W : Matrix (Fin k) (Fin h) ℝ) (b : EuclideanSpace ℝ (Fin k)),
      ‖W‖ ≤ 1 ∧ gradFlowStep Real.relu W₀ b₀ τ₀ = gradFlowStep Real.relu W b τ := by
  have hτ0 : 0 ≤ τ := hτ₀0.trans hτ₀_le
  by_cases hτ_zero : τ = 0
  · subst hτ_zero
    have hτ₀_zero : τ₀ = 0 := le_antisymm hτ₀_le hτ₀0
    refine ⟨0, 0, by simp, ?_⟩
    rw [hτ₀_zero]
    ext x j
    simp
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_zero)
    let γ : ℝ := Real.sqrt (τ₀ / τ)
    have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
    have hγ_le_one : γ ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hτ_pos).mpr hτ₀_le)
    have hγ_sq : γ ^ 2 = τ₀ / τ := Real.sq_sqrt (div_nonneg hτ₀0 hτ_pos.le)
    refine ⟨γ • W₀, γ • b₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
      exact (mul_le_mul_of_nonneg_left hW₀ hγ0).trans (by linarith)
    · ext x j
      simp only [gradFlowStep_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
      congr 1
      have hsum : ∑ i : Fin k,
          (γ * W₀ i j) * Real.relu ((∑ l : Fin h, (γ * W₀ i l) * x.ofLp l) + γ * b₀.ofLp i) =
          γ ^ 2 * ∑ i : Fin k,
            W₀ i j * Real.relu ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlin : (∑ l : Fin h, (γ * W₀ i l) * x.ofLp l) + γ * b₀.ofLp i =
            γ * ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        have hrelu := Real.relu_smul_of_nonneg hγ0
          ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i)
        change Real.relu _ = γ * Real.relu _ at hrelu
        rw [hlin, hrelu]
        ring
      rw [hsum, hγ_sq]
      have hττ₀ : τ * (τ₀ / τ) = τ₀ := mul_div_cancel₀ _ hτ_pos.ne'
      calc
        τ₀ * ∑ i : Fin k, W₀ i j * Real.relu ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i) =
            (τ * (τ₀ / τ)) *
              ∑ i : Fin k, W₀ i j * Real.relu ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i) := by
          rw [hττ₀]
        _ = τ * ((τ₀ / τ) *
              ∑ i : Fin k, W₀ i j * Real.relu ((∑ l : Fin h, W₀ i l * x.ofLp l) + b₀.ofLp i)) := by
          ring

private lemma pair_gradFlowLayerSet_parallel_ext {h₁ h₂ : ℕ}
    {Φ₁ : EuclideanSpace ℝ (Fin h₁) → EuclideanSpace ℝ (Fin h₁)}
    {Φ₂ : EuclideanSpace ℝ (Fin h₂) → EuclideanSpace ℝ (Fin h₂)}
    (hΦ₁ : Φ₁ ∈ gradFlowLayerSet h₁ Real.relu) (hΦ₂ : Φ₂ ∈ gradFlowLayerSet h₂ Real.relu) :
    ∃ Φ ∈ gradFlowLayerSet (h₁ + h₂) Real.relu,
      ∀ (u₁ : EuclideanSpace ℝ (Fin h₁)) (u₂ : EuclideanSpace ℝ (Fin h₂)),
        let u : EuclideanSpace ℝ (Fin (h₁ + h₂)) :=
          toLp 2 (Fin.addCases u₁.ofLp u₂.ofLp)
        (∀ i : Fin h₁, (Φ u).ofLp (Fin.castAdd h₂ i) = (Φ₁ u₁).ofLp i) ∧
        (∀ j : Fin h₂, (Φ u).ofLp (Fin.natAdd h₁ j) = (Φ₂ u₂).ofLp j) := by
  obtain ⟨k₁, W₁₀, b₁₀, τ₁, hτ₁0, hτ₁2, hW₁₀, hΦ₁_eq⟩ := hΦ₁
  obtain ⟨k₂, W₂₀, b₂₀, τ₂, hτ₂0, hτ₂2, hW₂₀, hΦ₂_eq⟩ := hΦ₂
  let τ : ℝ := max τ₁ τ₂
  have hτ_le2 : τ ≤ 2 := max_le hτ₁2 hτ₂2
  have hτ_ge0 : 0 ≤ τ := le_max_of_le_left hτ₁0
  obtain ⟨W₁, b₁, hW₁, hΦ₁_τ⟩ :=
    gradFlowStep_rescale_tau_ext W₁₀ b₁₀ hτ₁0 (le_max_left τ₁ τ₂) hW₁₀
  obtain ⟨W₂, b₂, hW₂, hΦ₂_τ⟩ :=
    gradFlowStep_rescale_tau_ext W₂₀ b₂₀ hτ₂0 (le_max_right τ₁ τ₂) hW₂₀
  let W : Matrix (Fin (k₁ + k₂)) (Fin (h₁ + h₂)) ℝ := blockDiagMatrix W₁ W₂
  let b : EuclideanSpace ℝ (Fin (k₁ + k₂)) := toLp 2 (Fin.addCases b₁.ofLp b₂.ofLp)
  refine ⟨gradFlowStep Real.relu W b τ,
    ⟨k₁ + k₂, W, b, τ, hτ_ge0, hτ_le2, l2_opNorm_blockDiag_le hW₁ hW₂, rfl⟩, ?_⟩
  intro u₁ u₂ u
  rw [hΦ₁_eq, hΦ₁_τ, hΦ₂_eq, hΦ₂_τ]
  constructor
  · intro i
    simp only [gradFlowStep_apply, u, W, b, τ, Fin.addCases_left, Fin.sum_univ_add,
      blockDiagMatrix_apply_left_left, blockDiagMatrix_apply_left_right,
      blockDiagMatrix_apply_right_left, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  · intro j
    simp only [gradFlowStep_apply, u, W, b, τ, Fin.addCases_right, Fin.sum_univ_add,
      blockDiagMatrix_apply_left_right, blockDiagMatrix_apply_right_left,
      blockDiagMatrix_apply_right_right, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

private lemma stack_unboundedResNets {d L : ℕ} :
    ∀ (m : ℕ) (h : Fin (m + 1) → ℕ)
      (Q : ∀ i : Fin (m + 1), Matrix (Fin (h i)) (Fin d) ℝ)
      (q : ∀ i : Fin (m + 1), EuclideanSpace ℝ (Fin (h i)))
      (Φ : ∀ i : Fin (m + 1), Fin L →
        EuclideanSpace ℝ (Fin (h i)) → EuclideanSpace ℝ (Fin (h i)))
      (v : ∀ i : Fin (m + 1), EuclideanSpace ℝ (Fin (h i))),
      (∀ i, ‖v i‖ = 1) →
      (∀ i l, Φ i l ∈ gradFlowLayerSet (h i) Real.relu) →
      ∃ (H : ℕ) (Qhat : Matrix (Fin H) (Fin d) ℝ) (qhat : EuclideanSpace ℝ (Fin H))
        (P : Matrix (Fin (m + 1)) (Fin H) ℝ)
        (Ψ : Fin L → EuclideanSpace ℝ (Fin H) → EuclideanSpace ℝ (Fin H)),
        matrixTwoInfNorm P = 1 ∧
        (∀ l, Ψ l ∈ gradFlowLayerSet H Real.relu) ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin (m + 1)),
          (P *ᵥ (composeLayers L Ψ (affineLift Qhat qhat x)).ofLp) i =
            evalUnboundedResNet Real.relu (Q i) (q i) (Φ i) (v i) x
  | 0, h, Q, q, Φ, v, hv, hΦ => by
    let P : Matrix (Fin 1) (Fin (h 0)) ℝ := Matrix.of fun _ j ↦ (v 0).ofLp j
    refine ⟨h 0, Q 0, q 0, P, Φ 0, ?_, hΦ 0, ?_⟩
    · have hp : ‖toLp 2 (P 0)‖₊ = 1 := by
        apply NNReal.coe_injective
        have hpv : toLp 2 (P 0) = v 0 := by ext j; simp [P]
        simp [hpv, hv 0]
      simp only [matrixTwoInfNorm, NNReal.coe_eq_one]
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun r _ ↦ ?_
        fin_cases r
        exact hp.le
      · exact hp ▸ Finset.le_sup (f := fun r : Fin 1 ↦ ‖toLp 2 (P r)‖₊)
          (Finset.mem_univ (0 : Fin 1))
    · intro x i
      fin_cases i
      rw [evalUnboundedResNet_def]
      simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  | m + 1, h, Q, q, Φ, v, hv, hΦ => by
    obtain ⟨H₁, Q₁, q₁, P₁, Ψ₁, hP₁, hΨ₁, hspec₁⟩ :=
      stack_unboundedResNets m (fun i ↦ h i.castSucc) (fun i ↦ Q i.castSucc)
        (fun i ↦ q i.castSucc) (fun i ↦ Φ i.castSucc) (fun i ↦ v i.castSucc)
        (fun i ↦ hv i.castSucc) (fun i ↦ hΦ i.castSucc)
    let ilast : Fin (m + 2) := Fin.last (m + 1)
    let h₂ := h ilast
    let Q₂ := Q ilast
    let q₂ := q ilast
    let Φ₂ := Φ ilast
    let v₂ := v ilast
    choose Ψ hΨ_mem hΨ_act using fun l ↦ pair_gradFlowLayerSet_parallel_ext (hΨ₁ l) (hΦ ilast l)
    let Qhat : Matrix (Fin (H₁ + h₂)) (Fin d) ℝ :=
      Matrix.of fun r c ↦ Fin.addCases (fun i ↦ Q₁ i c) (fun j ↦ Q₂ j c) r
    let qhat : EuclideanSpace ℝ (Fin (H₁ + h₂)) := toLp 2 (Fin.addCases q₁.ofLp q₂.ofLp)
    let P₂ : Matrix (Fin 1) (Fin h₂) ℝ := Matrix.of fun _ j ↦ v₂.ofLp j
    let P : Matrix (Fin ((m + 1) + 1)) (Fin (H₁ + h₂)) ℝ := blockDiagMatrix P₁ P₂
    have hP_norm : matrixTwoInfNorm P = 1 := by
      simp only [matrixTwoInfNorm, NNReal.coe_eq_one] at hP₁ ⊢
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun r _ ↦ ?_
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · have hrow : ‖toLp 2 (P (Fin.castAdd 1 i))‖₊ = ‖toLp 2 (P₁ i)‖₊ := by
            apply NNReal.coe_injective
            simp only [coe_nnNorm]
            refine le_antisymm ?_ ?_ <;>
            · refine le_of_sq_le_sq ?_ (norm_nonneg _)
              simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, P]
          rw [hrow, ← hP₁]
          exact Finset.le_sup (f := fun i : Fin (m + 1) ↦ ‖toLp 2 (P₁ i)‖₊) (Finset.mem_univ i)
        · fin_cases j
          have hrow : ‖toLp 2 (P (Fin.natAdd (m + 1) 0))‖₊ = 1 := by
            apply NNReal.coe_injective
            simp only [coe_nnNorm, NNReal.coe_one, ← hv ilast]
            refine le_antisymm ?_ ?_ <;>
            · refine le_of_sq_le_sq ?_ (norm_nonneg _)
              simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
                Fin.sum_univ_add, P, P₂, blockDiagMatrix_apply_right_left,
                blockDiagMatrix_apply_right_right, Matrix.of_apply, zero_pow two_ne_zero,
                Finset.sum_const_zero, zero_add]
              exact le_rfl
          exact hrow.le
      · have hrow : ‖toLp 2 (P (Fin.natAdd (m + 1) 0))‖₊ = 1 := by
          apply NNReal.coe_injective
          simp only [coe_nnNorm, NNReal.coe_one, ← hv ilast]
          refine le_antisymm ?_ ?_ <;>
          · refine le_of_sq_le_sq ?_ (norm_nonneg _)
            simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
              Fin.sum_univ_add, P, P₂, blockDiagMatrix_apply_right_left,
              blockDiagMatrix_apply_right_right, Matrix.of_apply, zero_pow two_ne_zero,
              Finset.sum_const_zero, zero_add]
            exact le_rfl
        exact hrow ▸ Finset.le_sup (f := fun r : Fin ((m + 1) + 1) ↦ ‖toLp 2 (P r)‖₊)
          (Finset.mem_univ (Fin.natAdd (m + 1) 0))
    have hcomp : ∀ (k : ℕ) (hk : k ≤ L) (x : EuclideanSpace ℝ (Fin d)),
        (∀ r : Fin H₁,
          (composeLayers k (fun l : Fin k ↦ Ψ ⟨l, lt_of_lt_of_le l.isLt hk⟩)
            (affineLift Qhat qhat x)).ofLp (Fin.castAdd h₂ r) =
          (composeLayers k (fun l : Fin k ↦ Ψ₁ ⟨l, lt_of_lt_of_le l.isLt hk⟩)
            (affineLift Q₁ q₁ x)).ofLp r) ∧
        (∀ s : Fin h₂,
          (composeLayers k (fun l : Fin k ↦ Ψ ⟨l, lt_of_lt_of_le l.isLt hk⟩)
            (affineLift Qhat qhat x)).ofLp (Fin.natAdd H₁ s) =
          (composeLayers k (fun l : Fin k ↦ Φ₂ ⟨l, lt_of_lt_of_le l.isLt hk⟩)
            (affineLift Q₂ q₂ x)).ofLp s) := by
      intro k hk x
      induction k with
      | zero =>
        exact ⟨fun r ↦ by simp [Qhat, qhat, affineLift_apply],
          fun s ↦ by simp [Qhat, qhat, affineLift_apply]⟩
      | succ k ih =>
        have hk' : k ≤ L := Nat.le_of_succ_le hk
        obtain ⟨ih₁, ih₂⟩ := ih hk'
        let idx : Fin L := ⟨k, hk⟩
        let u₁ := composeLayers k (fun l : Fin k ↦ Ψ₁ ⟨l, lt_of_lt_of_le l.isLt hk'⟩)
          (affineLift Q₁ q₁ x)
        let u₂ := composeLayers k (fun l : Fin k ↦ Φ₂ ⟨l, lt_of_lt_of_le l.isLt hk'⟩)
          (affineLift Q₂ q₂ x)
        let u := composeLayers k (fun l : Fin k ↦ Ψ ⟨l, lt_of_lt_of_le l.isLt hk'⟩)
          (affineLift Qhat qhat x)
        have hu_eq : u = toLp 2 (Fin.addCases u₁.ofLp u₂.ofLp) := by
          ext r
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
          · simpa [u, u₁] using ih₁ i
          · simpa [u, u₂] using ih₂ j
        obtain ⟨hact₁, hact₂⟩ := hΨ_act idx u₁ u₂
        rw [← hu_eq] at hact₁ hact₂
        exact ⟨hact₁, hact₂⟩
    refine ⟨H₁ + h₂, Qhat, qhat, P, Ψ, hP_norm, hΨ_mem, ?_⟩
    intro x i
    obtain ⟨hc₁, hc₂⟩ := hcomp L le_rfl x
    refine Fin.lastCases ?_ ?_ i
    · have hlast_eq : (Fin.last (m + 1) : Fin ((m + 1) + 1)) = Fin.natAdd (m + 1) 0 := by
        ext; simp
      rw [hlast_eq, evalUnboundedResNet_def]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, P, P₂,
        blockDiagMatrix_apply_right_left, blockDiagMatrix_apply_right_right,
        Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hc₂ s, mul_comm]
      rfl
    · intro i'
      have hcast_eq : i'.castSucc = Fin.castAdd 1 i' := rfl
      rw [← hspec₁ x i', hcast_eq]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, P,
        blockDiagMatrix_apply_left_left, blockDiagMatrix_apply_left_right,
        zero_mul, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hc₁ r]

/-- **Lemma 4.3 / Appendix E (`lemma:extensionG`)**: for any $c, d \in \mathbb{N}$ with $0 < c$,
compact $\mathcal{X} \subset \mathbb{R}^d$, $\sigma = \mathrm{ReLU}$, 1-Lipschitz map
$f : \mathbb{R}^d \to \mathbb{R}^c$ on $\mathcal{X}$, and $\varepsilon > 0$, there exists
$g \in \mathcal{G}_{c,d,\mathrm{ReLU}}(\mathcal{X}, \mathbb{R}^c)$ such that
$\|f(x) - g(x)\|_2 \le \varepsilon$ for all $x \in \mathcal{X}$. -/
theorem multivaluedResNetSet_universalApprox {c d : ℕ} (hc : 0 < c)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX_comp : IsCompact X)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c)}
    (hf : LipschitzOnWith 1 f X) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ multivaluedResNetSet c d Real.relu X, ∀ x ∈ X, ‖f x - g x‖ ≤ ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have hc_pos : (0 : ℝ) < Real.sqrt (m + 1 : ℕ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
  let δ : ℝ := ε / Real.sqrt (m + 1 : ℕ)
  have hδ : 0 < δ := div_pos hε hc_pos
  have hcoord_lip : ∀ i : Fin (m + 1), (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x).ofLp i) ∈
      lipschitzUnitSet X := by
    intro i
    rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hi : |(f x).ofLp i - (f y).ofLp i| ≤ ‖f x - f y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f x - f y) i
    have hxy := hf.dist_le_mul x hx y hy
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hxy
    exact hi.trans hxy
  have happrox_i : ∀ i : Fin (m + 1), ∃ g_i ∈ unboundedResNetSet d Real.relu X,
      ∀ x ∈ X, |(f x).ofLp i - g_i x| < δ := fun i ↦
    unboundedResNetSet_universalApprox d hX_comp δ hδ (fun x ↦ (f x).ofLp i) (hcoord_lip i)
  choose g_i hg_i_mem hg_i_close using happrox_i
  have hg_i_data : ∀ i : Fin (m + 1),
      ∃ (h_i L_i : ℕ) (Q_i : Matrix (Fin h_i) (Fin d) ℝ) (q_i : EuclideanSpace ℝ (Fin h_i))
        (Φ_i : Fin L_i → EuclideanSpace ℝ (Fin h_i) → EuclideanSpace ℝ (Fin h_i))
        (v_i : EuclideanSpace ℝ (Fin h_i)),
        ‖v_i‖ = 1 ∧
        (∀ l, Φ_i l ∈ gradFlowLayerSet h_i Real.relu) ∧
        g_i i = evalUnboundedResNet Real.relu Q_i q_i Φ_i v_i := by
    intro i
    obtain ⟨_, h_i, L_i, Q_i, q_i, Φ_i, v_i, hv_i, hΦ_i, hg_eq⟩ := hg_i_mem i
    exact ⟨h_i, L_i, Q_i, q_i, Φ_i, v_i, hv_i, hΦ_i, hg_eq⟩
  choose h_i L_i Q_i q_i Φ_i v_i hv_i hΦ_i hg_i_eq using hg_i_data
  let L : ℕ := Finset.univ.sup L_i
  let Φ'_i : ∀ i : Fin (m + 1), Fin L →
      EuclideanSpace ℝ (Fin (h_i i)) → EuclideanSpace ℝ (Fin (h_i i)) :=
    fun i ↦ padLayers (Φ_i i) L
  have hΦ'_i : ∀ i l, Φ'_i i l ∈ gradFlowLayerSet (h_i i) Real.relu := fun i ↦
    padLayers_mem_gradFlowLayerSet (hΦ_i i) L
  obtain ⟨H, Qhat, qhat, P, Ψ, hP, hΨ, hstack⟩ :=
    stack_unboundedResNets m h_i Q_i q_i Φ'_i v_i hv_i hΦ'_i
  refine ⟨fun x ↦ toLp 2 (P *ᵥ (composeLayers L Ψ (affineLift Qhat qhat x)).ofLp),
    ⟨H, L, Qhat, qhat, P, Ψ, hP, hΨ, rfl⟩, ?_⟩
  intro x hx
  refine le_of_sq_le_sq ?_ hε.le
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ i : Fin (m + 1),
      ((f x).ofLp i - (P *ᵥ (composeLayers L Ψ (affineLift Qhat qhat x)).ofLp) i) ^ 2 ≤ δ ^ 2 := by
    intro i
    have hval : (P *ᵥ (composeLayers L Ψ (affineLift Qhat qhat x)).ofLp) i = g_i i x := by
      rw [hstack x i, hg_i_eq i, evalUnboundedResNet_def, evalUnboundedResNet_def]
      dsimp only [Φ'_i]
      rw [composeLayers_padLayers_eq (Φ_i i) (Finset.le_sup (Finset.mem_univ i))]
    rw [hval]
    have hlt := (hg_i_close i x hx).le
    have habs : |(f x).ofLp i - g_i i x| ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hlt 2
    simpa [sq_abs] using habs
  calc
    ∑ i : Fin (m + 1),
        ((f x).ofLp i - (P *ᵥ (composeLayers L Ψ (affineLift Qhat qhat x)).ofLp) i) ^ 2 ≤
        ∑ _i : Fin (m + 1), δ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((m + 1 : ℕ) : ℝ) * δ ^ 2 := by simp
    _ = ε ^ 2 := by
      simp only [δ, div_pow, Real.sq_sqrt (Nat.cast_nonneg (m + 1))]
      field_simp [hc_pos.ne']

end MultivaluedExtension

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The compact unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc 0 1}

/-- The 1-Lipschitz max-coordinate target $f(x_0, x_1) = \max(x_0, x_1)$ on $\mathbb{R}^2$. -/
noncomputable def targetMax2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (x.ofLp 0) (x.ofLp 1)

lemma nonempty_unitSquare2 : unitSquare2.Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

lemma isCompact_unitSquare2 : IsCompact unitSquare2 := by
  have heq : unitSquare2 =
      (WithLp.equiv 2 (Fin 2 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitSquare2, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, WithLp.equiv_apply]
  rw [heq]
  exact (Homeomorph.isCompact_preimage
    { toEquiv := WithLp.equiv 2 (Fin 2 → ℝ)
      continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)
      continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ) }).mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

lemma targetMax2_mem_lipschitzUnitSet : targetMax2 ∈ lipschitzUnitSet unitSquare2 := by
  rw [mem_lipschitzUnitSet_iff, lipschitzOnWith_iff_dist_le_mul]
  intro x _ y _
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, targetMax2]
  have h0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have h1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  rw [abs_le] at h0 h1
  rw [Real.norm_eq_abs, abs_le]
  rcases le_total (x.ofLp 0) (x.ofLp 1) with hx | hx <;>
    rcases le_total (y.ofLp 0) (y.ofLp 1) with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]; exact h1
  · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · rw [max_eq_left hx, max_eq_left hy]; exact h0

/-- Concrete membership witness: `targetMax2` lies in the fixed-width class
$\widetilde{\mathcal{G}}_{2,\mathrm{ReLU},5}(\mathbb{R}^2, \mathbb{R})$ of width $d + 3 = 5$,
and hence in $\overline{\mathcal{G}}_{2,\mathrm{ReLU},5}(\mathbb{R}^2, \mathbb{R})$. -/
theorem targetMax2_mem_fixedWidthResNetSet :
    targetMax2 ∈ fixedWidthResNetSet 2 Real.relu 2 Set.univ := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![toLp 2 ![1, 0], toLp 2 ![0, 1]]
  have ha : ∀ j : Fin 2, ‖a j‖ ≤ 1 := by
    intro j
    fin_cases j <;>
      (refine le_of_sq_le_sq ?_ zero_le_one;
       simp [a, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two])
  have heq : targetMax2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ inner ℝ (a j) x + 0 := by
    ext x
    apply le_antisymm
    · refine max_le ?_ ?_
      · have h0 : x.ofLp 0 = inner ℝ (a 0) x + 0 := by
          simp [a, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        rw [h0]
        exact Finset.le_sup' (fun j : Fin 2 ↦ inner ℝ (a j) x + 0)
          (Finset.mem_univ (0 : Fin 2))
      · have h1 : x.ofLp 1 = inner ℝ (a 1) x + 0 := by
          simp [a, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        rw [h1]
        exact Finset.le_sup' (fun j : Fin 2 ↦ inner ℝ (a j) x + 0)
          (Finset.mem_univ (1 : Fin 2))
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;>
        simp [targetMax2, a, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact maxAffine_mem_fixedWidthResNetSet Set.univ 1 a ha (fun _ ↦ 0)

theorem targetMax2_mem_groupSortFixedWidthResNetSet :
    targetMax2 ∈ groupSortFixedWidthResNetSet 2 Real.relu 2 3 Set.univ :=
  fixedWidthResNetSet_subset_groupSort 2 2 Real.relu Set.univ targetMax2_mem_fixedWidthResNetSet

end NonVacuityWitnesses

end Papers.arxiv_2505_12003
