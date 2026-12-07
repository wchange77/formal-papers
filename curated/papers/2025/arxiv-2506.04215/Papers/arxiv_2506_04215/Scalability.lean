module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex DeWeese, Guannan Qu, "Thinking Beyond
   Visibility: A Near-Optimal Policy Framework for Locally Interdependent Multi-Agent MDPs",
   arXiv:2506.04215 (v1), https://arxiv.org/abs/2506.04215. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04215.Partitions
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Group-State Scalability Bounds on Chebyshev Square Grids

Metric-chain diameter bounds for distance-chain agent partitions, the discrete $L \times L$
square grid `ChebyshevGrid L` equipped with the induced $\ell_\infty$ (`PiLp ⊤`) Chebyshev metric,
closed Chebyshev box cardinality bounds, and binomial group-state counting bounds for Locally
Interdependent Multi-Agent MDPs (`arXiv:2506.04215v1`, Section 2.2) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04215.stateDist_le_card_sub_one_mul_of_mem_groupDistPartition`,
  `stateDist_le_card_sub_one_mul_of_mem_parts`: in any threshold-$V$ partition block $z$
  ($V \ge 0$), every pair of agents in $z$ has environment distance at most $(|z| - 1) V$.
- `Papers.arxiv_2506_04215.ChebyshevGrid`, `toPiLp`, `card_chebyshevGrid`,
  `dist_chebyshevGrid_eq`, `card_jointState_chebyshevGrid`, `card_filter_dist_le_chebyshevGrid`:
  the $L \times L$ grid carrier with Chebyshev metric induced from `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`,
  joint state space cardinality $(L^2)^n$, and $(2 R + 1)^2$ closed-box cardinality bound.
- `Papers.arxiv_2506_04215.execGroupStateFinset`, `mem_execGroupStateFinset_iff`:
  the finite set $\{s_z : z \in Z(s),\, s \in \mathcal S\}$ of reachable visibility group states.
- `Papers.arxiv_2506_04215.card_execGroupStateFinset_chebyshevGrid_le_sum`,
  `card_execGroupStateFinset_chebyshevGrid_le_mul_pow_pred`,
  `card_execGroupStateFinset_chebyshevGrid_le`,
  `chebyshevBox_pow_le_inv_pow_mul_grid_pow`,
  `chebyshevBox_pow_le_inv_pow_mul_card_jointState`:
  the full binomial upper-bound chain up to $M (m + 1)^n$ (for $V \ge 1/2$) and exponential
  $(1 / r)^{2n}$ comparison against $M^n = |\mathcal S|$.

## Source correspondence

- Section 2.2 (`main.tex:198-205`, Figure 1b `main.tex:189-191`):
  `execGroupStateFinset`, `stateDist_le_card_sub_one_mul_of_mem_parts`, `ChebyshevGrid`,
  `card_chebyshevGrid`, `dist_chebyshevGrid_eq`, `card_jointState_chebyshevGrid`,
  `card_filter_dist_le_chebyshevGrid`, `card_execGroupStateFinset_chebyshevGrid_le_sum`,
  `card_execGroupStateFinset_chebyshevGrid_le_mul_pow_pred`,
  `card_execGroupStateFinset_chebyshevGrid_le`, `chebyshevBox_pow_le_inv_pow_mul_grid_pow`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_04215

/-! ### General Metric-Chain Diameter Bound -/

section MetricChainDiameter

/-- In any block $z$ of `groupDistPartition V g s` with $0 \le V$, every pair of agents
$i_0, j \in z$ has environment distance at most $(|z| - 1) V$. -/
theorem stateDist_le_card_sub_one_mul_of_mem_groupDistPartition
    {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
    {V : ℝ} (hV : 0 ≤ V) {g : Finset N} {s : GroupState X Y g}
    {z : Finset N} (hz : z ∈ (groupDistPartition V g s).parts)
    {i₀ j : N} (hi₀ : i₀ ∈ z) (hj : j ∈ z) :
    stateDist (s ⟨i₀, (groupDistPartition V g s).subset hz hi₀⟩)
      (s ⟨j, (groupDistPartition V g s).subset hz hj⟩) ≤ ((z.card - 1 : ℕ) : ℝ) * V := by
  classical
  let s_z : GroupState X Y z := restrictGroupState ((groupDistPartition V g s).subset hz) s
  let u₀ : z := ⟨i₀, hi₀⟩
  let v₀ : z := ⟨j, hj⟩
  let step : Finset z → Finset z := fun S ↦
    S ∪ Finset.univ.filter fun v : z ↦ ∃ u ∈ S, stateDist (s_z u) (s_z v) ≤ V
  let reach : ℕ → Finset z := fun t ↦ step^[t] {u₀}
  have hreach_succ (t : ℕ) : reach (t + 1) = step (reach t) :=
    Function.iterate_succ_apply' step t {u₀}
  have hsub_step (t : ℕ) : reach t ⊆ reach (t + 1) := by
    rw [hreach_succ]; exact Finset.subset_union_left
  have hu₀_mem (t : ℕ) : u₀ ∈ reach t := by
    induction t with
    | zero => simp [reach]
    | succ t ih => exact hsub_step t ih
  have hdist_le (t : ℕ) : ∀ v ∈ reach t, stateDist (s_z u₀) (s_z v) ≤ (t : ℝ) * V := by
    induction t with
    | zero =>
      intro v hv; rw [show reach 0 = {u₀} from rfl, Finset.mem_singleton] at hv; subst hv; simp
    | succ t ih =>
      intro v hv
      rw [hreach_succ, Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact (ih v hv).trans (by push_cast; linarith)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨u, hu, huv⟩
        exact (stateDist_triangle _ _ _).trans
          ((add_le_add (ih u hu) huv).trans_eq (by push_cast; ring))
  have huniv_of_fix (t : ℕ) (hfix : reach (t + 1) = reach t) :
      (Finset.univ : Finset z) ⊆ reach t := by
    intro v _
    let closedSet : Set N := { x : N | ∃ hx : x ∈ z, (⟨x, hx⟩ : z) ∈ reach t }
    have hdir {a b : N} (hab : DistStepRel V s a b) (ha : a ∈ closedSet) : b ∈ closedSet := by
      rcases ha with ⟨ha_z, ha_reach⟩
      rcases distStepRel_iff.1 hab with ⟨_, hb_g, hd⟩
      have hb_z : b ∈ z := same_part_of_stateDist_le hz ha_z hb_g hd
      refine ⟨hb_z, ?_⟩
      rw [← hfix, hreach_succ]
      refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a, ha_z⟩,
        ha_reach, ?_⟩)
      simpa only [s_z, restrictGroupState_apply] using hd
    have hclosed_eqv {a b : N} (hrel : Relation.EqvGen (DistStepRel V s) a b) :
        a ∈ closedSet ↔ b ∈ closedSet := by
      induction hrel with
      | rel _ _ h =>
        rcases distStepRel_iff.1 h with ⟨ha_g, hb_g, hd⟩
        exact ⟨hdir h, hdir (distStepRel_iff.2 ⟨hb_g, ha_g, (stateDist_comm _ _).trans_le hd⟩)⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hrel := ((same_part_groupDistPartition_iff hz hi₀).1 v.2).2
    exact ((hclosed_eqv hrel).1 ⟨hi₀, hu₀_mem t⟩).2
  have hprog (t : ℕ) : (Finset.univ : Finset z) ⊆ reach t ∨ t + 1 ≤ (reach t).card := by
    induction t with
    | zero => exact Or.inr (by simp [reach])
    | succ t ih =>
      rcases ih with huniv | hcard
      · exact Or.inl (huniv.trans (hsub_step t))
      · by_cases hfix : reach (t + 1) = reach t
        · exact Or.inl ((huniv_of_fix t hfix).trans (hsub_step t))
        · have hlt := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨hsub_step t, Ne.symm hfix⟩)
          exact Or.inr (by omega)
  have hz_pos : 1 ≤ z.card := Finset.one_le_card.2 ⟨i₀, hi₀⟩
  have hv₀_mem : v₀ ∈ reach (z.card - 1) := by
    rcases hprog (z.card - 1) with huniv | hcard
    · exact huniv (Finset.mem_univ v₀)
    · have hcard_univ : (Finset.univ : Finset z).card ≤ (reach (z.card - 1)).card := by
        rw [Finset.card_univ, Fintype.card_coe]; omega
      rw [Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_univ]
      exact Finset.mem_univ v₀
  simpa only [s_z, u₀, v₀, restrictGroupState_apply] using hdist_le (z.card - 1) v₀ hv₀_mem

/-- In any visibility partition block $z \in Z(s)$ with $0 \le V$, every pair of agents
$i_0, j \in z$ has environment distance at most $(|z| - 1) V$. -/
theorem stateDist_le_card_sub_one_mul_of_mem_parts
    {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [PseudoMetricSpace X] {Y : N → Type*}
    {V : ℝ} (hV : 0 ≤ V) {s : JointState X Y}
    {z : Finset N} (hz : z ∈ (distPartition V s).parts)
    {i₀ j : N} (hi₀ : i₀ ∈ z) (hj : j ∈ z) :
    stateDist (s i₀) (s j) ≤ ((z.card - 1 : ℕ) : ℝ) * V := by
  rw [distPartition_def] at hz
  simpa only [restrictState_apply] using
    stateDist_le_card_sub_one_mul_of_mem_groupDistPartition hV hz hi₀ hj

end MetricChainDiameter

/-! ### 2D Chebyshev Square Grid Carrier -/

section ChebyshevGrid

/-- Discrete $L \times L$ square grid $\{0, \dots, L - 1\}^2$ equipped with the 2D Chebyshev
($\ell_\infty$) distance metric. -/
@[ext]
structure ChebyshevGrid (L : ℕ) where
  /-- First (horizontal) grid coordinate $c_1 \in \{0, \dots, L - 1\}$. -/
  fst : Fin L
  /-- Second (vertical) grid coordinate $c_2 \in \{0, \dots, L - 1\}$. -/
  snd : Fin L
  deriving DecidableEq

/-- Canonical coordinate equivalence between `ChebyshevGrid L` and `Fin L × Fin L`. -/
def ChebyshevGrid.equivProd (L : ℕ) : ChebyshevGrid L ≃ Fin L × Fin L where
  toFun p := (p.1, p.2)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma ChebyshevGrid.equivProd_apply {L : ℕ} (p : ChebyshevGrid L) :
    ChebyshevGrid.equivProd L p = (p.1, p.2) := by rfl

@[simp]
lemma ChebyshevGrid.equivProd_symm_apply {L : ℕ} (q : Fin L × Fin L) :
    (ChebyshevGrid.equivProd L).symm q = ⟨q.1, q.2⟩ := by rfl

/-- Finite-type instance on `ChebyshevGrid L` transported across `ChebyshevGrid.equivProd`. -/
instance instFintypeChebyshevGrid (L : ℕ) : Fintype (ChebyshevGrid L) :=
  Fintype.ofEquiv (Fin L × Fin L) (ChebyshevGrid.equivProd L).symm

/-- The $L \times L$ grid `ChebyshevGrid L` has exactly $L^2$ grid cells. -/
theorem card_chebyshevGrid (L : ℕ) : Fintype.card (ChebyshevGrid L) = L ^ 2 := by
  rw [Fintype.card_congr (ChebyshevGrid.equivProd L), Fintype.card_prod, Fintype.card_fin, sq]

/-- Coordinate embedding $(c_1, c_2) \mapsto (c_1, c_2) \in \ell_\infty(\{0, 1\}, \mathbb{R})$
of `ChebyshevGrid L` into `PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`. -/
def toPiLp {L : ℕ} (p : ChebyshevGrid L) : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp ⊤ ![((p.1.1 : ℕ) : ℝ), ((p.2.1 : ℕ) : ℝ)]

lemma toPiLp_def {L : ℕ} (p : ChebyshevGrid L) :
    toPiLp p = WithLp.toLp ⊤ ![((p.1.1 : ℕ) : ℝ), ((p.2.1 : ℕ) : ℝ)] := by rfl

@[simp]
lemma toPiLp_apply_zero {L : ℕ} (p : ChebyshevGrid L) : toPiLp p 0 = (p.1.1 : ℝ) := by rfl

@[simp]
lemma toPiLp_apply_one {L : ℕ} (p : ChebyshevGrid L) : toPiLp p 1 = (p.2.1 : ℝ) := by rfl

/-- Injectivity of the real $\ell_\infty$ coordinate embedding `toPiLp`. -/
theorem toPiLp_injective {L : ℕ} : Function.Injective (toPiLp (L := L)) := by
  intro p q hpq
  have h0 : (p.1.1 : ℝ) = (q.1.1 : ℝ) :=
    by simpa using congrArg (fun v : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ v 0) hpq
  have h1 : (p.2.1 : ℝ) = (q.2.1 : ℝ) :=
    by simpa using congrArg (fun v : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ v 1) hpq
  ext <;> [exact Nat.cast_injective h0; exact Nat.cast_injective h1]

/-- Chebyshev ($\ell_\infty$) metric space structure on `ChebyshevGrid L` induced from
`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)` along `toPiLp`. -/
instance instMetricSpaceChebyshevGrid (L : ℕ) : MetricSpace (ChebyshevGrid L) :=
  MetricSpace.induced toPiLp toPiLp_injective inferInstance

/-- Explicit Chebyshev distance formula
$d((c_1, c_2), (c_1', c_2')) = \max(|c_1 - c_1'|, |c_2 - c_2'|)$ on `ChebyshevGrid L`. -/
theorem dist_chebyshevGrid_eq {L : ℕ} (p q : ChebyshevGrid L) :
    dist p q = max |(p.1.1 : ℝ) - q.1.1| |(p.2.1 : ℝ) - q.2.1| := by
  change dist (toPiLp p) (toPiLp q) = _
  rw [PiLp.dist_eq_iSup]
  have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ dist (toPiLp p i) (toPiLp q i)) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm (ciSup_le ?_) (max_le ?_ ?_)
  · rw [Fin.forall_fin_two]
    exact ⟨by simp [Real.dist_eq], by simp [Real.dist_eq]⟩
  · simpa [Real.dist_eq] using le_ciSup hbdd (0 : Fin 2)
  · simpa [Real.dist_eq] using le_ciSup hbdd (1 : Fin 2)

/-- When each agent's internal state space $Y_i$ has a unique inhabitant, the joint state space
$\mathcal S = \prod_{i \in N} (\text{ChebyshevGrid}(L) \times Y_i)$ has cardinality
$(L^2)^{|N|}$. -/
theorem card_jointState_chebyshevGrid {N : Type*} [Fintype N] [DecidableEq N]
    {Y : N → Type*} [∀ i, Unique (Y i)] (L : ℕ) :
    Fintype.card (JointState (ChebyshevGrid L) Y) = (L ^ 2) ^ Fintype.card N := by
  rw [Fintype.card_pi]; simp [Fintype.card_prod, card_chebyshevGrid]

private lemma card_filter_coord_le {L : ℕ} (c₀ : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter fun c : Fin L ↦ |(c.1 : ℝ) - (c₀ : ℝ)| ≤ R).card : ℝ) ≤
      2 * R + 1 := by
  let r : ℕ := ⌊R⌋₊
  let S : Finset (Fin L) := Finset.univ.filter fun c : Fin L ↦ |(c.1 : ℝ) - (c₀ : ℝ)| ≤ R
  have htoInt_inj : Function.Injective (fun c : Fin L ↦ (c.1 : ℤ)) := fun _ _ h ↦
    Fin.ext (Int.ofNat.inj h)
  have himg_sub : S.image (fun c : Fin L ↦ (c.1 : ℤ)) ⊆
      Finset.Icc ((c₀ : ℤ) - (r : ℤ)) ((c₀ : ℤ) + (r : ℤ)) := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨c, hc, rfl⟩
    have habs : |(c.1 : ℝ) - (c₀ : ℝ)| ≤ R := (Finset.mem_filter.1 hc).2
    have hlt_floor : R < (r : ℝ) + 1 := Nat.lt_floor_add_one R
    have hlo : (c₀ : ℤ) - (r : ℤ) - 1 < (c.1 : ℤ) :=
      (Int.cast_lt (R := ℝ)).1 (by push_cast; linarith [(abs_le.1 habs).1])
    have hhi : (c.1 : ℤ) < (c₀ : ℤ) + (r : ℤ) + 1 :=
      (Int.cast_lt (R := ℝ)).1 (by push_cast; linarith [(abs_le.1 habs).2])
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hcard_nat : S.card ≤ 2 * r + 1 := by
    rw [← Finset.card_image_of_injective S htoInt_inj]
    refine (Finset.card_le_card himg_sub).trans ?_
    rw [Int.card_Icc]; omega
  have hr_le : (r : ℝ) ≤ R := Nat.floor_le hR
  exact (Nat.cast_le.2 hcard_nat).trans (by push_cast; linarith)

/-- Any closed Chebyshev ball $\{q \in \text{ChebyshevGrid}(L) \mid d(p_0, q) \le R\}$ of
nonnegative radius $R \ge 0$ contains at most $(2 R + 1)^2$ grid points. -/
theorem card_filter_dist_le_chebyshevGrid {L : ℕ} (p₀ : ChebyshevGrid L) {R : ℝ} (hR : 0 ≤ R) :
    ((Finset.univ.filter fun q : ChebyshevGrid L ↦ dist p₀ q ≤ R).card : ℝ) ≤
      (2 * R + 1) ^ 2 := by
  let S₁ : Finset (Fin L) := Finset.univ.filter fun c : Fin L ↦ |(c.1 : ℝ) - (p₀.1.1 : ℝ)| ≤ R
  let S₂ : Finset (Fin L) := Finset.univ.filter fun c : Fin L ↦ |(c.1 : ℝ) - (p₀.2.1 : ℝ)| ≤ R
  let B : Finset (ChebyshevGrid L) := Finset.univ.filter fun q ↦ dist p₀ q ≤ R
  have himg_sub : B.image (ChebyshevGrid.equivProd L) ⊆ S₁ ×ˢ S₂ := by
    intro q' hq'
    rcases Finset.mem_image.1 hq' with ⟨q, hq, rfl⟩
    have hd : dist p₀ q ≤ R := (Finset.mem_filter.1 hq).2
    rw [dist_chebyshevGrid_eq, max_le_iff] at hd
    rw [ChebyshevGrid.equivProd_apply, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, by dsimp only; rw [abs_sub_comm]; exact hd.1⟩,
      ⟨Finset.mem_univ _, by dsimp only; rw [abs_sub_comm]; exact hd.2⟩⟩
  have hcard_nat : B.card ≤ S₁.card * S₂.card := by
    rw [← Finset.card_image_of_injective B (ChebyshevGrid.equivProd L).injective,
      ← Finset.card_product]
    exact Finset.card_le_card himg_sub
  calc (B.card : ℝ)
      ≤ ((S₁.card * S₂.card : ℕ) : ℝ) := Nat.cast_le.2 hcard_nat
    _ = (S₁.card : ℝ) * (S₂.card : ℝ) := Nat.cast_mul _ _
    _ ≤ (2 * R + 1) * (2 * R + 1) := mul_le_mul (card_filter_coord_le p₀.1.1 hR)
        (card_filter_coord_le p₀.2.1 hR) (Nat.cast_nonneg _) (by linarith)
    _ = (2 * R + 1) ^ 2 := (sq _).symm

end ChebyshevGrid

/-! ### Reachable Visibility Group States and Binomial Upper Bounds -/

section ScalabilityBounds

/-- Finite set $\{(z, s_z) : s \in \mathcal S,\, z \in Z(s)\}$ of all visibility group states
reachable across joint configurations $s \in \mathcal S$ at visibility threshold $V$. -/
def execGroupStateFinset {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    {Y : N → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (V : ℝ) : Finset (Σ z : Finset N, GroupState X Y z) :=
  Finset.univ.biUnion fun s : JointState X Y ↦
    (distPartition V s).parts.attach.image fun z ↦ ⟨z.1, restrictState z.1 s⟩

lemma execGroupStateFinset_def {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    {Y : N → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] (V : ℝ) :
    execGroupStateFinset (N := N) (X := X) (Y := Y) V =
      Finset.univ.biUnion fun s : JointState X Y ↦
        (distPartition V s).parts.attach.image fun z ↦ ⟨z.1, restrictState z.1 s⟩ := by rfl

/-- Membership characterization for `execGroupStateFinset V`. -/
@[simp]
theorem mem_execGroupStateFinset_iff {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    {Y : N → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {V : ℝ} {x : Σ z : Finset N, GroupState X Y z} :
    x ∈ execGroupStateFinset V ↔
      ∃ s : JointState X Y, x.1 ∈ (distPartition V s).parts ∧ x.2 = restrictState x.1 s := by
  rcases x with ⟨z, s_z⟩
  simp only [execGroupStateFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_attach, Subtype.exists, Sigma.mk.injEq]
  exact ⟨fun ⟨s, _, hz', h1, h2⟩ ↦ by subst h1; cases h2; exact ⟨s, hz', rfl⟩,
    fun ⟨s, hz, h⟩ ↦ ⟨s, z, hz, rfl, h ▸ HEq.rfl⟩⟩

/-- Every reachable visibility group state $(z, s_z) \in \text{execGroupStateFinset}(V)$ has a
nonempty agent subset $z$. -/
lemma nonempty_of_mem_execGroupStateFinset {N : Type*} [Fintype N] [DecidableEq N]
    {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    {Y : N → Type*} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {V : ℝ} {x : Σ z : Finset N, GroupState X Y z} (hx : x ∈ execGroupStateFinset V) :
    x.1.Nonempty := by
  obtain ⟨s, hz, _⟩ := mem_execGroupStateFinset_iff.1 hx
  exact (distPartition V s).nonempty_of_mem_parts hz

/-- Binomial sum upper bound on the number of reachable visibility group states on
`ChebyshevGrid L`: for $0 \le V$, $n = |N|$, and $M = L^2$,
$|\text{execGroupStateFinset}(V)| \le n M \sum_{k=0}^{n-1} \binom{n-1}{k} (2 k V + 1)^{2k}$. -/
theorem card_execGroupStateFinset_chebyshevGrid_le_sum
    {N : Type*} [Fintype N] [DecidableEq N] {Y : N → Type*} [∀ i, Unique (Y i)]
    (L : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    let n := Fintype.card N
    let M := L ^ 2
    ((execGroupStateFinset (N := N) (X := ChebyshevGrid L) (Y := Y) V).card : ℝ) ≤
      (n : ℝ) * (M : ℝ) *
        ∑ k ∈ Finset.range n,
          (Nat.choose (n - 1) k : ℝ) * (2 * (k : ℝ) * V + 1) ^ (2 * k) := by
  intro n M
  let B (p₀ : ChebyshevGrid L) (k : ℕ) : Finset (ChebyshevGrid L) :=
    Finset.univ.filter fun q : ChebyshevGrid L ↦ dist p₀ q ≤ (k : ℝ) * V
  let mkSigma (z : Finset N) (pos : N → ChebyshevGrid L) :
      Σ z' : Finset N, GroupState (ChebyshevGrid L) Y z' := ⟨z, fun u ↦ (pos u.1, default)⟩
  let fiber (i₀ : N) (p₀ : ChebyshevGrid L) (k : ℕ) (w : Finset N) :
      Finset (Σ z : Finset N, GroupState (ChebyshevGrid L) Y z) :=
    (Finset.univ : Finset (∀ _ : w, B p₀ k)).image fun f ↦
      mkSigma (insert i₀ w) (fun u ↦ if hu : u ∈ w then (f ⟨u, hu⟩).1 else p₀)
  let cover : Finset (Σ z : Finset N, GroupState (ChebyshevGrid L) Y z) :=
    (Finset.univ : Finset N).biUnion fun i₀ ↦
      (Finset.univ : Finset (ChebyshevGrid L)).biUnion fun p₀ ↦
        (Finset.range n).biUnion fun k ↦
          ((Finset.univ.erase i₀).powersetCard k).biUnion (fiber i₀ p₀ k)
  have hsub : execGroupStateFinset (N := N) (X := ChebyshevGrid L) (Y := Y) V ⊆ cover := by
    rintro ⟨z, s_z⟩ hx
    obtain ⟨s, hz, hs_z⟩ := (mem_execGroupStateFinset_iff (x := ⟨z, s_z⟩)).1 hx
    dsimp only at hz hs_z; subst hs_z
    obtain ⟨i₀, hi₀⟩ := (distPartition V s).nonempty_of_mem_parts hz
    let p₀ : ChebyshevGrid L := (s i₀).1
    let w : Finset N := z.erase i₀
    have hz_pos : 1 ≤ z.card := Finset.one_le_card.2 ⟨i₀, hi₀⟩
    have hk_eq : w.card = z.card - 1 := Finset.card_erase_of_mem hi₀
    have hk_lt : w.card < n := by have := Finset.card_le_univ z; omega
    have hw_mem : w ∈ (Finset.univ.erase i₀).powersetCard w.card :=
      Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase i₀ (Finset.subset_univ z), rfl⟩
    let f : ∀ j : w, B p₀ w.card := fun j ↦
      ⟨(s j.1).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have hd := stateDist_le_card_sub_one_mul_of_mem_parts hV hz hi₀
          (Finset.mem_of_mem_erase j.2)
        simpa only [stateDist_apply, p₀, hk_eq] using hd⟩⟩
    simp only [cover, fiber, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
      Finset.mem_image]
    refine ⟨i₀, p₀, w.card, hk_lt, w, hw_mem, f, ?_⟩
    let pos : N → ChebyshevGrid L := fun u ↦ if hu : u ∈ w then (f ⟨u, hu⟩).1 else p₀
    rw [congrArg (fun z' ↦ mkSigma z' pos) (Finset.insert_erase hi₀)]
    refine congrArg (Sigma.mk z) (funext fun u ↦ Prod.ext ?_ (Subsingleton.elim _ _))
    rw [restrictState_apply]; dsimp only [mkSigma, pos]
    by_cases hu : u.1 ∈ w
    · rw [dite_eq_left hu]
    · have hui₀ : u.1 = i₀ := by by_contra hne; exact hu (Finset.mem_erase.2 ⟨hne, u.2⟩)
      rw [dite_eq_right hu, hui₀]
  have hcard_cover : (execGroupStateFinset (N := N) (X := ChebyshevGrid L) (Y := Y) V).card ≤
      ∑ _i₀ ∈ (Finset.univ : Finset N), ∑ p₀ ∈ (Finset.univ : Finset (ChebyshevGrid L)),
        ∑ k ∈ Finset.range n, Nat.choose (n - 1) k * (B p₀ k).card ^ k := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun i₀ hi₀ ↦ Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun p₀ _ ↦ Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun k _ ↦ Finset.card_biUnion_le.trans ?_
    calc ∑ w ∈ (Finset.univ.erase i₀).powersetCard k, (fiber i₀ p₀ k w).card
        ≤ ∑ _w ∈ (Finset.univ.erase i₀).powersetCard k, (B p₀ k).card ^ k := by
          refine Finset.sum_le_sum fun w hw ↦ Finset.card_image_le.trans ?_
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
            (Finset.mem_powersetCard.1 hw).2]
      _ = Nat.choose (n - 1) k * (B p₀ k).card ^ k := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
            Finset.card_erase_of_mem hi₀, Finset.card_univ]
  refine (Nat.cast_le.2 hcard_cover).trans ?_
  push_cast
  calc ∑ _i₀ ∈ (Finset.univ : Finset N), ∑ p₀ ∈ (Finset.univ : Finset (ChebyshevGrid L)),
          ∑ k ∈ Finset.range n, (Nat.choose (n - 1) k : ℝ) * ((B p₀ k).card : ℝ) ^ k
      ≤ ∑ _i₀ ∈ (Finset.univ : Finset N), ∑ _p₀ ∈ (Finset.univ : Finset (ChebyshevGrid L)),
          ∑ k ∈ Finset.range n,
            (Nat.choose (n - 1) k : ℝ) * (2 * (k : ℝ) * V + 1) ^ (2 * k) := by
        refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun p₀ _ ↦
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hB : ((B p₀ k).card : ℝ) ≤ (2 * (k : ℝ) * V + 1) ^ 2 := by
          simpa [B, mul_assoc] using
            card_filter_dist_le_chebyshevGrid p₀ (mul_nonneg (Nat.cast_nonneg k) hV)
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hB k).trans_eq (pow_mul _ 2 k).symm
    _ = (n : ℝ) * (M : ℝ) * ∑ k ∈ Finset.range n,
          (Nat.choose (n - 1) k : ℝ) * (2 * (k : ℝ) * V + 1) ^ (2 * k) := by
        simp [Finset.sum_const, nsmul_eq_mul, card_chebyshevGrid, n, M, mul_assoc]

/-- Closed-form binomial upper bound on `execGroupStateFinset V` over `ChebyshevGrid L`:
for $0 \le V$, $n = |N|$, $M = L^2$, $\ell = 2 (n - 1) V + 1$, and $m = \ell^2$,
$|\text{execGroupStateFinset}(V)| \le n M (m + 1)^{n - 1}$. -/
theorem card_execGroupStateFinset_chebyshevGrid_le_mul_pow_pred
    {N : Type*} [Fintype N] [DecidableEq N] {Y : N → Type*} [∀ i, Unique (Y i)]
    (L : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    let n := Fintype.card N
    let M := L ^ 2
    let ℓ : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * V + 1
    let m : ℝ := ℓ ^ 2
    ((execGroupStateFinset (N := N) (X := ChebyshevGrid L) (Y := Y) V).card : ℝ) ≤
      (n : ℝ) * (M : ℝ) * (m + 1) ^ (n - 1) := by
  intro n M ℓ m
  have hsum : ((execGroupStateFinset (N := N) (X := ChebyshevGrid L) (Y := Y) V).card : ℝ) ≤
      (n : ℝ) * (M : ℝ) * ∑ k ∈ Finset.range n,
        (Nat.choose (n - 1) k : ℝ) * (2 * (k : ℝ) * V + 1) ^ (2 * k) :=
    card_execGroupStateFinset_chebyshevGrid_le_sum (N := N) (Y := Y) L hV
  refine hsum.trans ?_
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · simp [hn0]
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show Finset.range n = Finset.range ((n - 1) + 1) by rw [Nat.sub_add_cancel hn_pos],
      add_pow m 1 (n - 1)]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have hsq_le : (2 * (k : ℝ) * V + 1) ^ 2 ≤ m :=
      pow_le_pow_left₀ (by positivity) (by dsimp [ℓ]; nlinarith) 2
    have hpow_le : (2 * (k : ℝ) * V + 1) ^ (2 * k) ≤ m ^ k := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hsq_le k
    exact (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Headline group-state scalability bound on `ChebyshevGrid L`: when $1 / 2 \le V$,
$n = |N|$, $M = L^2$, $\ell = 2 (n - 1) V + 1$, and $m = \ell^2$,
$|\text{execGroupStateFinset}(V)| \le M (m + 1)^n$. -/
theorem card_execGroupStateFinset_chebyshevGrid_le
    {N : Type*} [Fintype N] [DecidableEq N] {Y : N → Type*} [∀ i, Unique (Y i)]
    (L : ℕ) {V : ℝ} (hV : 1 / 2 ≤ V) :
    let n := Fintype.card N
    let M := L ^ 2
    let ℓ : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * V + 1
    let m : ℝ := ℓ ^ 2
    ((execGroupStateFinset (N := N) (X := ChebyshevGrid L) (Y := Y) V).card : ℝ) ≤
      (M : ℝ) * (m + 1) ^ n := by
  intro n M ℓ m
  have hpred : ((execGroupStateFinset (N := N) (X := ChebyshevGrid L) (Y := Y) V).card : ℝ) ≤
      (n : ℝ) * (M : ℝ) * (m + 1) ^ (n - 1) :=
    card_execGroupStateFinset_chebyshevGrid_le_mul_pow_pred (N := N) (Y := Y) L (by linarith)
  refine hpred.trans ?_
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · simp [hn0]
  · have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn_pos
    have hn_le_ell : (n : ℝ) ≤ ℓ := by
      have : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      dsimp [ℓ]; nlinarith
    have hn_le_m1 : (n : ℝ) ≤ m + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      dsimp [m]; nlinarith
    have hpow_succ : (m + 1) ^ n = (m + 1) * (m + 1) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn_pos]
      rw [pow_succ, mul_comm]
    rw [hpow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_right hn_le_m1 (by dsimp [m]; positivity)).trans_eq (by ring)

/-- Exponential base-ratio comparison: if $0 \le V$, $0 < r$, and the Chebyshev box side length
$\ell = 2 (n - 1) V + 1$ satisfies $\ell \le L / r$, then $m^n = (\ell^2)^n$ is at most
$(1 / r)^{2n} (L^2)^n$. -/
theorem chebyshevBox_pow_le_inv_pow_mul_grid_pow
    {N : Type*} [Fintype N] (L : ℕ) {V r : ℝ} (hV : 0 ≤ V) (hr : 0 < r)
    (hℓ : 2 * ((Fintype.card N - 1 : ℕ) : ℝ) * V + 1 ≤ (L : ℝ) / r) :
    let n := Fintype.card N
    let ℓ : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * V + 1
    let m : ℝ := ℓ ^ 2
    m ^ n ≤ (1 / r) ^ (2 * n) * ((L ^ 2 : ℕ) : ℝ) ^ n := by
  intro n ℓ m
  have hℓ_nonneg : 0 ≤ ℓ := by dsimp [ℓ]; positivity
  have hmul : ℓ * r ≤ (L : ℝ) := (le_div_iff₀ hr).1 hℓ
  have hsq_mul : m * r ^ 2 ≤ ((L ^ 2 : ℕ) : ℝ) := by
    calc m * r ^ 2 = (ℓ * r) ^ 2 := by dsimp [m]; ring
      _ ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (mul_nonneg hℓ_nonneg hr.le) hmul 2
      _ = ((L ^ 2 : ℕ) : ℝ) := (Nat.cast_pow L 2).symm
  have hm_le : m ≤ (1 / r) ^ 2 * ((L ^ 2 : ℕ) : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm, inv_pow] using (le_div_iff₀ (pow_pos hr 2)).2 hsq_mul
  exact (pow_le_pow_left₀ (by dsimp [m]; positivity) hm_le n).trans_eq (by rw [mul_pow, ← pow_mul])

/-- Exponential ratio comparison directly against the joint state space cardinality
$|\mathcal S| = (L^2)^n$ when each agent's internal state space $Y_i$ is `Unique`. -/
theorem chebyshevBox_pow_le_inv_pow_mul_card_jointState
    {N : Type*} [Fintype N] [DecidableEq N] {Y : N → Type*} [∀ i, Unique (Y i)]
    (L : ℕ) {V r : ℝ} (hV : 0 ≤ V) (hr : 0 < r)
    (hℓ : 2 * ((Fintype.card N - 1 : ℕ) : ℝ) * V + 1 ≤ (L : ℝ) / r) :
    let n := Fintype.card N
    let ℓ : ℝ := 2 * ((n - 1 : ℕ) : ℝ) * V + 1
    let m : ℝ := ℓ ^ 2
    m ^ n ≤ (1 / r) ^ (2 * n) * (Fintype.card (JointState (ChebyshevGrid L) Y) : ℝ) := by
  intro n ℓ m
  rw [card_jointState_chebyshevGrid, Nat.cast_pow]
  exact chebyshevBox_pow_le_inv_pow_mul_grid_pow (N := N) L hV hr hℓ

/-- Concrete non-vacuity witness on a $10 \times 10$ Chebyshev grid ($M = 100$) with $3$ agents,
visibility $V = 1$, and scale ratio $r = 2$ ($\ell = 5 \le 10 / 2$): the reachable group-state set
has cardinality at most $100 \cdot 26^3$ while $m^3 = 25^3 \le (1 / 2)^6 |\mathcal S|$. -/
theorem scalability_chebyshevGrid_ten_three_agents :
    ((execGroupStateFinset (N := Fin 3) (X := ChebyshevGrid 10)
        (Y := fun _ ↦ Unit) 1).card : ℝ) ≤ 100 * 26 ^ 3 ∧
      (25 : ℝ) ^ 3 ≤
        (1 / 2 : ℝ) ^ 6 *
          (Fintype.card (JointState (ChebyshevGrid 10) (fun _ : Fin 3 ↦ Unit)) : ℝ) := by
  refine ⟨(card_execGroupStateFinset_chebyshevGrid_le
      (N := Fin 3) (Y := fun _ ↦ Unit) 10 (V := 1) (by norm_num)).trans_eq ?_, ?_⟩
  · norm_num [Fintype.card_fin]
  · refine (le_of_eq ?_).trans (chebyshevBox_pow_le_inv_pow_mul_card_jointState
      (N := Fin 3) (Y := fun _ ↦ Unit) 10 (V := 1) (r := 2)
      (by norm_num) (by norm_num) (by norm_num [Fintype.card_fin]))
    norm_num [Fintype.card_fin]

end ScalabilityBounds

end Papers.arxiv_2506_04215
