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

public import Papers.arxiv_2506_04215.Trajectories

/-!
# Dependence Time Lemmas for Rewards, Transitions, and Partition Refinements

Multi-step unit-speed movement trajectories, visibility buffer arithmetic
$c = \lfloor (\mathcal V - \mathcal R) / 2 \rfloor$, the Dependence Time Lemma for Rewards
(Appendix F.1, Lemma 4), the Dependence Time Lemma for Transitions (Appendix F.2, Lemma 11),
subgroup counterparts on arbitrary agent subsets $p \subseteq \mathcal N$, and blockwise
partition-refinement bounds for `arXiv:2506.04215v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_04215.visBuffer`, `visBuffer_mono`, `add_two_mul_visBuffer_le`,
  `add_two_mul_le_of_le_visBuffer`: visibility buffer and distance-margin inequalities.
- `Papers.arxiv_2506_04215.IsGroupLocalMovementTraj`, `IsLocalMovementTraj.restrict`,
  `stateDist_le_of_isGroupLocalMovementTraj`, `stateDist_le_of_isLocalMovementTraj`,
  `IsGroupLocalMovementTraj.splice`, `IsLocalMovementTraj.splice`,
  `TrajectoryPrefix.extendStates`: multi-step movement bounds, splicing, and prefix extensions.
- `Papers.arxiv_2506_04215.groupDistPartition_le_of_isGroupLocalMovementTraj`,
  `distPartition_le_of_isLocalMovementTraj`, `GeneralizedLIMDP.dependence_time_reward`,
  `StandardLIMDP.dependence_time_reward`: Dependence Time Lemma for Rewards.
- `Papers.arxiv_2506_04215.GeneralizedLIMDP.dependence_time_transition`,
  `GeneralizedLIMDP.dependence_time_transition_apply`,
  `GeneralizedLIMDP.subgroupTransition_eq_of_isGroupLocalMovementTraj`: Dependence Time Lemma for
  Transitions in `PMF` and pointwise product forms.
- `Papers.arxiv_2506_04215.groupDistPartition_le_bind_of_isGroupLocalMovementTraj`,
  `iterGroupDistPartition`, `iterDistPartition`,
  `distPartition_le_iterated_bind_of_isLocalMovementTraj`: blockwise refinement DTL bounds.

## Source correspondence

- Appendix F.1, Lemma 4 (`\label{dtl}`, `appendix.tex:455-471`): `visBuffer`,
  `groupDistPartition_le_of_isGroupLocalMovementTraj`, `distPartition_le_of_isLocalMovementTraj`,
  `GeneralizedLIMDP.dependence_time_reward`, `StandardLIMDP.dependence_time_reward`.
- Appendix F.1 (`appendix.tex:574, 701, 766-773`): `IsGroupLocalMovementTraj.splice`,
  `IsLocalMovementTraj.splice`, `groupDistPartition_le_bind_of_isGroupLocalMovementTraj`,
  `iterDistPartition`, `distPartition_le_iterated_bind_of_isLocalMovementTraj`.
- Appendix F.2, Lemma 11 (`\label{dtl_transition}`, `appendix.tex:801-808, 845-848, 1042-1058`):
  `GeneralizedLIMDP.dependence_time_transition`,
  `GeneralizedLIMDP.dependence_time_transition_apply`,
  `GeneralizedLIMDP.jointTransition_eq_iterDistPartition`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2506_04215

/-! ### Visibility Buffer Parameter $c = \lfloor (\mathcal V - \mathcal R) / 2 \rfloor$ -/

section VisBuffer

/-- Visibility time-step buffer $c = \lfloor (\mathcal V - \mathcal R) / 2 \rfloor$
(`appendix.tex:458, 804`). -/
def visBuffer (V R : ℝ) : ℕ := ⌊(V - R) / 2⌋₊

lemma visBuffer_def (V R : ℝ) : visBuffer V R = ⌊(V - R) / 2⌋₊ := by rfl

/-- Increasing the visibility radius $V_1 \le V_2$ weakly increases `visBuffer`. -/
lemma visBuffer_mono {V₁ V₂ R : ℝ} (hV : V₁ ≤ V₂) : visBuffer V₁ R ≤ visBuffer V₂ R :=
  Nat.floor_le_floor (by linarith)

/-- Margin inequality $\mathcal R + 2 c \le \mathcal V$ when $\mathcal R \le \mathcal V$
(`appendix.tex:465-467`). -/
lemma add_two_mul_visBuffer_le {V R : ℝ} (hRV : R ≤ V) :
    R + 2 * (visBuffer V R : ℝ) ≤ V := by
  have hfl : (visBuffer V R : ℝ) ≤ (V - R) / 2 := Nat.floor_le (by linarith)
  linarith

/-- For any step count $\delta \le c$ with $\mathcal R \le \mathcal V$,
$\mathcal R + 2 \delta \le \mathcal V$ (`appendix.tex:464-467`). -/
lemma add_two_mul_le_of_le_visBuffer {V R : ℝ} (hRV : R ≤ V) {δ : ℕ} (hδ : δ ≤ visBuffer V R) :
    R + 2 * (δ : ℝ) ≤ V := by
  have hδ' : (δ : ℝ) ≤ (visBuffer V R : ℝ) := Nat.cast_le.2 hδ
  have hbuf := add_two_mul_visBuffer_le hRV
  linarith

end VisBuffer

/-! ### Subgroup and Joint Multi-Step Local Movement Trajectories -/

section ExtendStates

variable {N X : Type*} {Y A : N → Type*}

/-- Infinite-horizon state sequence obtained from a finite `TrajectoryPrefix` $\tau^T$ by repeating
`τ.currentState` for all $u \ge T$. -/
def TrajectoryPrefix.extendStates {T : ℕ} (τ : TrajectoryPrefix N X Y A T) (u : ℕ) :
    JointState X Y :=
  if hu : u ≤ T then τ.states ⟨u, Nat.lt_succ_of_le hu⟩ else τ.currentState

lemma TrajectoryPrefix.extendStates_def {T : ℕ} (τ : TrajectoryPrefix N X Y A T) (u : ℕ) :
    τ.extendStates u =
      if hu : u ≤ T then τ.states ⟨u, Nat.lt_succ_of_le hu⟩ else τ.currentState := by rfl

/-- For $u \le T$, `τ.extendStates u` agrees with the recorded prefix state `τ.states u`. -/
lemma TrajectoryPrefix.extendStates_of_le {T : ℕ} (τ : TrajectoryPrefix N X Y A T)
    {u : ℕ} (hu : u ≤ T) : τ.extendStates u = τ.states ⟨u, Nat.lt_succ_of_le hu⟩ := by
  simp only [TrajectoryPrefix.extendStates_def, hu, ↓reduceDIte]

/-- For $u \ge T$, `τ.extendStates u` stays constant at `τ.currentState`. -/
lemma TrajectoryPrefix.extendStates_of_ge {T : ℕ} (τ : TrajectoryPrefix N X Y A T)
    {u : ℕ} (hu : T ≤ u) : τ.extendStates u = τ.currentState := by
  by_cases hle : u ≤ T
  · obtain rfl : u = T := le_antisymm hle hu
    rw [τ.extendStates_of_le le_rfl, TrajectoryPrefix.currentState_def]
    exact congrArg τ.states (Fin.ext (by simp))
  · simp only [TrajectoryPrefix.extendStates_def, hle, ↓reduceDIte]

@[simp]
lemma TrajectoryPrefix.extendStates_val {T : ℕ} (τ : TrajectoryPrefix N X Y A T)
    (i : Fin (T + 1)) : τ.extendStates i.1 = τ.states i :=
  τ.extendStates_of_le (Nat.le_of_lt_succ i.2)

end ExtendStates

section MovementTrajectories

variable {N X : Type*} [PseudoMetricSpace X] {Y A : N → Type*}

/-- Subgroup local movement trajectory $(s_p(0), \dots, s_p(\mathcal T))$ obeying
$d(s_i(t), s_i(t + 1)) \le 1$ for all $t < \mathcal T$ and $i \in p$. -/
def IsGroupLocalMovementTraj (p : Finset N) (T : ℕ) (s : ℕ → GroupState X Y p) : Prop :=
  ∀ t < T, ∀ i : p, stateDist (s t i) (s (t + 1) i) ≤ 1

lemma isGroupLocalMovementTraj_iff {p : Finset N} {T : ℕ} {s : ℕ → GroupState X Y p} :
    IsGroupLocalMovementTraj p T s ↔
      ∀ t < T, ∀ i : p, stateDist (s t i) (s (t + 1) i) ≤ 1 := Iff.rfl

/-- Restricting a joint local movement trajectory to $p$ yields a subgroup local movement
trajectory. -/
lemma IsLocalMovementTraj.restrict {T : ℕ} {s : ℕ → JointState X Y}
    (hs : IsLocalMovementTraj T s) (p : Finset N) :
    IsGroupLocalMovementTraj p T (fun t ↦ restrictState p (s t)) := by
  rw [isLocalMovementTraj_iff] at hs
  intro t ht i
  simpa only [restrictState_apply] using hs t ht i.1

/-- Restricting a subgroup local movement trajectory along $q \subseteq p$ preserves unit-speed
movement. -/
lemma IsGroupLocalMovementTraj.restrict {p q : Finset N} (hq : q ⊆ p) {T : ℕ}
    {s : ℕ → GroupState X Y p} (hs : IsGroupLocalMovementTraj p T s) :
    IsGroupLocalMovementTraj q T (fun t ↦ restrictGroupState hq (s t)) := by
  intro t ht i
  simpa only [restrictGroupState_apply] using hs t ht ⟨i.1, hq i.2⟩

/-- Shifting a subgroup local movement trajectory forward by $t_0$ steps preserves unit-speed
movement. -/
lemma IsGroupLocalMovementTraj.shift {p : Finset N} {T t₀ d : ℕ} {s : ℕ → GroupState X Y p}
    (hs : IsGroupLocalMovementTraj p T s) (htd : t₀ + d ≤ T) :
    IsGroupLocalMovementTraj p d (fun u ↦ s (t₀ + u)) := by
  intro u hu i
  dsimp only
  rw [show t₀ + (u + 1) = (t₀ + u) + 1 by omega]
  exact hs (t₀ + u) (by omega) i

/-- Shifting a joint local movement trajectory forward by $t_0$ steps preserves unit-speed
movement. -/
lemma IsLocalMovementTraj.shift {T t₀ d : ℕ} {s : ℕ → JointState X Y}
    (hs : IsLocalMovementTraj T s) (htd : t₀ + d ≤ T) :
    IsLocalMovementTraj d (fun u ↦ s (t₀ + u)) := by
  rw [isLocalMovementTraj_iff] at hs ⊢
  intro u hu i
  rw [show t₀ + (u + 1) = (t₀ + u) + 1 by omega]
  exact hs (t₀ + u) (by omega) i

/-- Over $\delta$ steps of a subgroup local movement trajectory, each agent $i \in p$ moves by at
most $\delta$ (`appendix.tex:461`). -/
theorem stateDist_le_of_isGroupLocalMovementTraj {p : Finset N} {T : ℕ}
    {s : ℕ → GroupState X Y p} (hs : IsGroupLocalMovementTraj p T s)
    {t δ : ℕ} (htδ : t + δ ≤ T) (i : p) : stateDist (s t i) (s (t + δ) i) ≤ δ := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    have h1 : stateDist (s t i) (s (t + δ) i) ≤ δ := ih (by omega)
    have h2 : stateDist (s (t + δ) i) (s (t + δ + 1) i) ≤ 1 := hs (t + δ) (by omega) i
    have htri := stateDist_triangle (s t i) (s (t + δ) i) (s (t + δ + 1) i)
    rw [show t + (δ + 1) = t + δ + 1 by omega]
    push_cast
    linarith

/-- Over $\delta$ steps of a joint local movement trajectory, each agent $i \in \mathcal N$ moves by
at most $\delta$ (`appendix.tex:461`). -/
theorem stateDist_le_of_isLocalMovementTraj {T : ℕ} {s : ℕ → JointState X Y}
    (hs : IsLocalMovementTraj T s) {t δ : ℕ} (htδ : t + δ ≤ T) (i : N) :
    stateDist (s t i) (s (t + δ) i) ≤ δ := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    have h1 : stateDist (s t i) (s (t + δ) i) ≤ δ := ih (by omega)
    have h2 : stateDist (s (t + δ) i) (s (t + δ + 1) i) ≤ 1 :=
      (isLocalMovementTraj_iff.1 hs) (t + δ) (by omega) i
    have htri := stateDist_triangle (s t i) (s (t + δ) i) (s (t + δ + 1) i)
    rw [show t + (δ + 1) = t + δ + 1 by omega]
    push_cast
    linarith

private lemma stateDist_le_add_two_mul_sub {p : Finset N} {calT : ℕ}
    {s : ℕ → GroupState X Y p} (hs : IsGroupLocalMovementTraj p calT s)
    {u t : ℕ} (hut : u ≤ t) (ht : t ≤ calT) (i j : p) :
    stateDist (s u i) (s u j) ≤ stateDist (s t i) (s t j) + 2 * ((t - u : ℕ) : ℝ) := by
  have hi : stateDist (s u i) (s t i) ≤ (t - u : ℕ) := by
    have hd := stateDist_le_of_isGroupLocalMovementTraj hs (t := u) (δ := t - u) (by omega) i
    rwa [Nat.add_sub_of_le hut] at hd
  have hj : stateDist (s u j) (s t j) ≤ (t - u : ℕ) := by
    have hd := stateDist_le_of_isGroupLocalMovementTraj hs (t := u) (δ := t - u) (by omega) j
    rwa [Nat.add_sub_of_le hut] at hd
  have htri₁ := stateDist_triangle (s u i) (s t i) (s u j)
  have htri₂ := stateDist_triangle (s t i) (s t j) (s u j)
  rw [stateDist_comm (s t j) (s u j)] at htri₂
  linarith

/-- Splicing two subgroup local movement trajectories `s₁` and `s₂` with `s₂ 0 = s₁ t₀` at
$t_0 \le T_1$ yields a subgroup local movement trajectory up to $t_0 + T_2$ (`appendix.tex:574`). -/
theorem IsGroupLocalMovementTraj.splice {p : Finset N} {T₁ T₂ t₀ : ℕ}
    {s₁ s₂ : ℕ → GroupState X Y p}
    (hs₁ : IsGroupLocalMovementTraj p T₁ s₁) (ht₀ : t₀ ≤ T₁)
    (hs₂ : IsGroupLocalMovementTraj p T₂ s₂) (hjoin : s₂ 0 = s₁ t₀) :
    IsGroupLocalMovementTraj p (t₀ + T₂)
      (fun u ↦ if u ≤ t₀ then s₁ u else s₂ (u - t₀)) := by
  intro u hu i
  dsimp only
  by_cases hu1 : u + 1 ≤ t₀
  · have hu0 : u ≤ t₀ := Nat.le_of_succ_le hu1
    simp only [hu0, hu1, ↓reduceIte]
    exact hs₁ u (by omega) i
  · by_cases hu0 : u ≤ t₀
    · obtain rfl : u = t₀ := by omega
      simp only [le_rfl, hu1, ↓reduceIte, Nat.add_sub_cancel_left, ← hjoin]
      exact hs₂ 0 (by omega) i
    · simp only [hu0, hu1, ↓reduceIte, show u + 1 - t₀ = (u - t₀) + 1 by omega]
      exact hs₂ (u - t₀) (by omega) i

/-- Splicing two joint local movement trajectories `s₁` and `s₂` with `s₂ 0 = s₁ t₀` at
$t_0 \le T_1$ yields a joint local movement trajectory up to $t_0 + T_2$ (`appendix.tex:574`). -/
theorem IsLocalMovementTraj.splice {T₁ T₂ t₀ : ℕ} {s₁ s₂ : ℕ → JointState X Y}
    (hs₁ : IsLocalMovementTraj T₁ s₁) (ht₀ : t₀ ≤ T₁)
    (hs₂ : IsLocalMovementTraj T₂ s₂) (hjoin : s₂ 0 = s₁ t₀) :
    IsLocalMovementTraj (t₀ + T₂) (fun u ↦ if u ≤ t₀ then s₁ u else s₂ (u - t₀)) := by
  rw [isLocalMovementTraj_iff] at hs₁ hs₂ ⊢
  intro u hu i
  by_cases hu1 : u + 1 ≤ t₀
  · have hu0 : u ≤ t₀ := Nat.le_of_succ_le hu1
    simp only [hu0, hu1, ↓reduceIte]
    exact hs₁ u (by omega) i
  · by_cases hu0 : u ≤ t₀
    · obtain rfl : u = t₀ := by omega
      simp only [le_rfl, hu1, ↓reduceIte, Nat.add_sub_cancel_left, ← hjoin]
      exact hs₂ 0 (by omega) i
    · simp only [hu0, hu1, ↓reduceIte, show u + 1 - t₀ = (u - t₀) + 1 by omega]
      exact hs₂ (u - t₀) (by omega) i

/-- Extending a unit-speed `TrajectoryPrefix` $\tau^T$ by `extendStates` yields a local movement
trajectory of length $T$. -/
theorem TrajectoryPrefix.isLocalMovementTraj_extendStates {T : ℕ}
    (τ : TrajectoryPrefix N X Y A T)
    (hstep : ∀ u (hu : u < T) (i : N),
      stateDist (τ.states ⟨u, Nat.lt_succ_of_lt hu⟩ i)
        (τ.states ⟨u + 1, Nat.succ_lt_succ hu⟩ i) ≤ 1) :
    IsLocalMovementTraj T τ.extendStates := by
  rw [isLocalMovementTraj_iff]
  intro u hu i
  rw [τ.extendStates_of_le hu.le, τ.extendStates_of_le (Nat.succ_le_of_lt hu)]
  exact hstep u hu i

end MovementTrajectories

section SupportExtendStates

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Finite X]
  {Y A : N → Type*} [∀ i, Finite (Y i)]

/-- Every prefix $\tau^t$ in the support of `M.trajPrefixPMF` extends via `extendStates` to a joint
local movement trajectory. -/
theorem GeneralizedLIMDP.isLocalMovementTraj_extendStates_of_trajPrefixPMF_ne_zero
    (M : GeneralizedLIMDP N X Y A) {π : NonMarkovPolicy N X Y A} {s₀ : JointState X Y}
    {t : ℕ} {τ : TrajectoryPrefix N X Y A t} (hτ : M.trajPrefixPMF π s₀ t τ ≠ 0) :
    IsLocalMovementTraj t τ.extendStates :=
  τ.isLocalMovementTraj_extendStates (M.isLocalMovementTraj_of_trajPrefixPMF_ne_zero hτ)

end SupportExtendStates

/-! ### Dependence Time Lemma for Rewards -/

section PartitionRefinement

variable {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X] {Y : N → Type*}

private lemma groupDistPartition_le_of_step_mem {R : ℝ} {p : Finset N}
    {s_t : GroupState X Y p} {P : Finpartition p}
    (hstep : ∀ ⦃i j : N⦄ (hi : i ∈ p) (hj : j ∈ p),
      stateDist (s_t ⟨i, hi⟩) (s_t ⟨j, hj⟩) ≤ R → ∃ q ∈ P.parts, i ∈ q ∧ j ∈ q) :
    groupDistPartition R p s_t ≤ P := by
  have hrel_mem : ∀ {q : Finset N}, q ∈ P.parts → ∀ {i j : N},
      Relation.EqvGen (DistStepRel R s_t) i j → (i ∈ q ↔ j ∈ q) := by
    intro q hq i j hrel
    induction hrel with
    | rel x y hxy =>
      obtain ⟨hx, hy, hd⟩ := distStepRel_iff.1 hxy
      obtain ⟨q₀, hq₀, hxq₀, hyq₀⟩ := hstep hx hy hd
      exact ⟨fun hxq ↦ P.eq_of_mem_parts hq hq₀ hxq hxq₀ ▸ hyq₀,
        fun hyq ↦ P.eq_of_mem_parts hq hq₀ hyq hyq₀ ▸ hxq₀⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro g hg
  obtain ⟨i, hi⟩ := (groupDistPartition R p s_t).nonempty_of_mem_parts hg
  obtain ⟨q, hq, hiq⟩ := P.exists_mem ((groupDistPartition R p s_t).subset hg hi)
  exact ⟨q, hq, fun j hj ↦ (hrel_mem hq ((same_part_groupDistPartition_iff hg hi).1 hj).2).1 hiq⟩

/-- Subgroup Dependence Time partition refinement (`appendix.tex:457-469`): for $\mathcal R \le
\mathcal V$ and $\delta \le \lfloor (\mathcal V - \mathcal R) / 2 \rfloor$, $D(s_p(T + \delta))$
refines $Z(s_p(T))$. -/
theorem groupDistPartition_le_of_isGroupLocalMovementTraj
    {V R : ℝ} (hRV : R ≤ V) {p : Finset N} {calT : ℕ} {s : ℕ → GroupState X Y p}
    (hs : IsGroupLocalMovementTraj p calT s) {T δ : ℕ} (hTδ : T + δ ≤ calT)
    (hδ : δ ≤ visBuffer V R) :
    groupDistPartition R p (s (T + δ)) ≤ groupDistPartition V p (s T) := by
  refine groupDistPartition_le_of_step_mem fun i j hi hj hd ↦ ?_
  obtain ⟨q, hq, hiq⟩ := (groupDistPartition V p (s T)).exists_mem hi
  refine ⟨q, hq, hiq, same_part_of_stateDist_le hq hiq hj ?_⟩
  have hmove := stateDist_le_add_two_mul_sub hs (Nat.le_add_right T δ) hTδ ⟨i, hi⟩ ⟨j, hj⟩
  rw [Nat.add_sub_cancel_left] at hmove
  have hbuf := add_two_mul_le_of_le_visBuffer hRV hδ
  linarith

/-- Subgroup Dependence Time refinement relative to any coarser partition `P'`. -/
theorem groupDistPartition_le_coarse_of_isGroupLocalMovementTraj
    {V R : ℝ} (hRV : R ≤ V) {p : Finset N} {calT : ℕ} {s : ℕ → GroupState X Y p}
    (hs : IsGroupLocalMovementTraj p calT s) {T δ : ℕ} (hTδ : T + δ ≤ calT)
    (hδ : δ ≤ visBuffer V R) {P' : Finpartition p}
    (hP' : groupDistPartition V p (s T) ≤ P') :
    groupDistPartition R p (s (T + δ)) ≤ P' :=
  (groupDistPartition_le_of_isGroupLocalMovementTraj hRV hs hTδ hδ).trans hP'

/-- Joint Dependence Time partition refinement (`appendix.tex:457-469`): for $\mathcal R \le
\mathcal V$ and $\delta \le \lfloor (\mathcal V - \mathcal R) / 2 \rfloor$, $D(s(T + \delta))$
refines $Z(s(T))$. -/
theorem distPartition_le_of_isLocalMovementTraj [Fintype N]
    {V R : ℝ} (hRV : R ≤ V) {calT : ℕ} {s : ℕ → JointState X Y}
    (hs : IsLocalMovementTraj calT s) {T δ : ℕ} (hTδ : T + δ ≤ calT)
    (hδ : δ ≤ visBuffer V R) :
    distPartition R (s (T + δ)) ≤ distPartition V (s T) := by
  rw [distPartition_def, distPartition_def]
  exact groupDistPartition_le_of_isGroupLocalMovementTraj hRV (hs.restrict Finset.univ) hTδ hδ

end PartitionRefinement

section RewardDTL

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}

/-- Subgroup Dependence Time reward decomposition on $p \subseteq \mathcal N$. -/
theorem GeneralizedLIMDP.subgroupReward_eq_sum_of_isGroupLocalMovementTraj
    (M : GeneralizedLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V) {p : Finset N}
    {calT : ℕ} {s : ℕ → GroupState X Y p} (hs : IsGroupLocalMovementTraj p calT s)
    {T δ : ℕ} (hTδ : T + δ ≤ calT) (hδ : δ ≤ visBuffer V M.R) (a_p : GroupAction A p) :
    M.subgroupReward p (s (T + δ)) a_p =
      ∑ z ∈ (groupDistPartition V p (s T)).parts.attach,
        M.subgroupReward z.1
          (restrictGroupState ((groupDistPartition V p (s T)).subset z.2) (s (T + δ)))
          (restrictGroupAction ((groupDistPartition V p (s T)).subset z.2) a_p) :=
  M.subgroupReward_eq_sum_coarse
    (groupDistPartition_le_of_isGroupLocalMovementTraj hRV hs hTδ hδ)

/-- Dependence Time Lemma for Rewards (`appendix.tex:455-471`):
$r(s(T + \delta), a) = \sum_{z \in Z(s(T))} r_z(s_z(T + \delta), a_z)$. -/
theorem GeneralizedLIMDP.dependence_time_reward
    (M : GeneralizedLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V)
    {calT : ℕ} {s : ℕ → JointState X Y} (hs : IsLocalMovementTraj calT s)
    {T δ : ℕ} (hTδ : T + δ ≤ calT) (hδ : δ ≤ visBuffer V M.R) (a : JointAction A) :
    M.jointReward (s (T + δ)) a =
      ∑ z ∈ (distPartition V (s T)).parts.attach,
        M.subgroupReward z.1 (restrictState z.1 (s (T + δ))) (restrictAction z.1 a) :=
  M.jointReward_eq_sum_coarse (distPartition_le_of_isLocalMovementTraj hRV hs hTδ hδ)

/-- Dependence Time Lemma for Rewards specialized to `StandardLIMDP` (`appendix.tex:455-471`). -/
theorem StandardLIMDP.dependence_time_reward
    (M : StandardLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V)
    {calT : ℕ} {s : ℕ → JointState X Y} (hs : IsLocalMovementTraj calT s)
    {T δ : ℕ} (hTδ : T + δ ≤ calT) (hδ : δ ≤ visBuffer V M.R) (a : JointAction A) :
    M.toGeneralizedLIMDP.jointReward (s (T + δ)) a =
      ∑ z ∈ (distPartition V (s T)).parts.attach,
        M.toGeneralizedLIMDP.subgroupReward z.1
          (restrictState z.1 (s (T + δ))) (restrictAction z.1 a) :=
  M.toGeneralizedLIMDP.dependence_time_reward (by simpa using hRV) hs hTδ (by simpa using hδ) a

end RewardDTL

/-! ### Dependence Time Lemma for Transitions -/

section TransitionDTL

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] [Finite X]
  {Y A : N → Type*} [∀ i, Finite (Y i)]

/-- Subgroup Dependence Time transition factorization on $p \subseteq \mathcal N$. -/
theorem GeneralizedLIMDP.subgroupTransition_eq_of_isGroupLocalMovementTraj
    (M : GeneralizedLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V) {p : Finset N}
    {calT : ℕ} {s : ℕ → GroupState X Y p} (hs : IsGroupLocalMovementTraj p calT s)
    {T δ : ℕ} (hTδ : T + δ ≤ calT) (hδ : δ ≤ visBuffer V M.R) (a_p : GroupAction A p) :
    M.subgroupTransition p (s (T + δ)) a_p =
      partProdPMF (Θ := fun i ↦ X × Y i) (groupDistPartition V p (s T)) fun z hz ↦
        M.subgroupTransition z
          (restrictGroupState ((groupDistPartition V p (s T)).subset hz) (s (T + δ)))
          (restrictGroupAction ((groupDistPartition V p (s T)).subset hz) a_p) :=
  M.subgroupTransition_eq_coarse
    (groupDistPartition_le_of_isGroupLocalMovementTraj hRV hs hTδ hδ)

/-- Pointwise product form of `subgroupTransition_eq_of_isGroupLocalMovementTraj`. -/
theorem GeneralizedLIMDP.subgroupTransition_apply_of_isGroupLocalMovementTraj
    (M : GeneralizedLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V) {p : Finset N}
    {calT : ℕ} {s : ℕ → GroupState X Y p} (hs : IsGroupLocalMovementTraj p calT s)
    {T δ : ℕ} (hTδ : T + δ ≤ calT) (hδ : δ ≤ visBuffer V M.R)
    (a_p : GroupAction A p) (s'_p : GroupState X Y p) :
    M.subgroupTransition p (s (T + δ)) a_p s'_p =
      ∏ z ∈ (groupDistPartition V p (s T)).parts.attach,
        M.subgroupTransition z.1
          (restrictGroupState ((groupDistPartition V p (s T)).subset z.2) (s (T + δ)))
          (restrictGroupAction ((groupDistPartition V p (s T)).subset z.2) a_p)
          (restrictGroupState ((groupDistPartition V p (s T)).subset z.2) s'_p) := by
  rw [M.subgroupTransition_eq_of_isGroupLocalMovementTraj hRV hs hTδ hδ a_p, partProdPMF_apply]
  exact Finset.prod_congr rfl fun z _ ↦ by rw [← restrictGroupState_def]

/-- Dependence Time Lemma for Transitions in `PMF` form (`appendix.tex:801-808`). -/
theorem GeneralizedLIMDP.dependence_time_transition
    (M : GeneralizedLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V)
    {calT : ℕ} {s : ℕ → JointState X Y} (hs : IsLocalMovementTraj calT s)
    {T δ : ℕ} (hTδ : T + δ ≤ calT) (hδ : δ ≤ visBuffer V M.R) (a : JointAction A) :
    M.jointTransition (s (T + δ)) a =
      (partProdPMF (Θ := fun i ↦ X × Y i) (distPartition V (s T)) fun z _ ↦
        M.subgroupTransition z (restrictState z (s (T + δ))) (restrictAction z a)).map
          (univPiEquiv fun i ↦ X × Y i) :=
  M.jointTransition_eq_coarse (distPartition_le_of_isLocalMovementTraj hRV hs hTδ hδ)

/-- Pointwise Dependence Time Lemma for Transitions (`appendix.tex:804`):
$P(s' \mid s(T + \delta), a) = \prod_{z \in Z(s(T))} P_z(s'_z \mid s_z(T + \delta), a_z)$. -/
theorem GeneralizedLIMDP.dependence_time_transition_apply
    (M : GeneralizedLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V)
    {calT : ℕ} {s : ℕ → JointState X Y} (hs : IsLocalMovementTraj calT s)
    {T δ : ℕ} (hTδ : T + δ ≤ calT) (hδ : δ ≤ visBuffer V M.R)
    (a : JointAction A) (s' : JointState X Y) :
    M.jointTransition (s (T + δ)) a s' =
      ∏ z ∈ (distPartition V (s T)).parts.attach,
        M.subgroupTransition z.1 (restrictState z.1 (s (T + δ)))
          (restrictAction z.1 a) (restrictState z.1 s') := by
  rw [M.jointTransition_apply,
    M.subgroupTransition_apply_of_isGroupLocalMovementTraj hRV (hs.restrict Finset.univ) hTδ hδ,
    distPartition_def]
  simp only [restrictGroupState_restrictState, restrictGroupAction_restrictAction]

end TransitionDTL

/-! ### Blockwise Refinement Dependence Time Bounds -/

section BlockwiseRefinementDTL

variable {N : Type*} [DecidableEq N] {X : Type*} [PseudoMetricSpace X] {Y : N → Type*}

private lemma finpartition_bind_congr {a : Finset N} {P₁ P₂ : Finpartition a} (hP : P₁ = P₂)
    {Q₁ : ∀ q ∈ P₁.parts, Finpartition q} {Q₂ : ∀ q ∈ P₂.parts, Finpartition q}
    (hQ : ∀ q hq₁ hq₂, Q₁ q hq₁ = Q₂ q hq₂) :
    P₁.bind Q₁ = P₂.bind Q₂ := by
  subst hP
  ext r
  simp only [Finpartition.mem_bind]
  exact ⟨fun ⟨q, hq, hr⟩ ↦ ⟨q, hq, hQ q hq hq ▸ hr⟩,
    fun ⟨q, hq, hr⟩ ↦ ⟨q, hq, hQ q hq hq ▸ hr⟩⟩

/-- One-step blockwise refinement Dependence Time bound (`appendix.tex:701, 845-848`). -/
theorem groupDistPartition_le_bind_of_isGroupLocalMovementTraj
    {R V₁ V₂ : ℝ} (hRV : R ≤ V₁) (hV : V₁ ≤ V₂) {p : Finset N}
    {P₀ : Finpartition p} {calT : ℕ} {s : ℕ → GroupState X Y p}
    (hP₀ : groupDistPartition V₁ p (s 0) ≤ P₀) (hs : IsGroupLocalMovementTraj p calT s)
    {t : ℕ} (ht₁ : 1 ≤ t) (ht_calT : t ≤ calT) (ht_buf : t ≤ visBuffer V₁ R) :
    groupDistPartition R p (s t) ≤
      P₀.bind fun q hq ↦ groupDistPartition V₂ q (restrictGroupState (P₀.subset hq) (s 1)) := by
  refine groupDistPartition_le_of_step_mem fun i j hi hj hd ↦ ?_
  have hbuf := add_two_mul_le_of_le_visBuffer hRV ht_buf
  have hd₀ : stateDist (s 0 ⟨i, hi⟩) (s 0 ⟨j, hj⟩) ≤ V₁ := by
    have hmove := stateDist_le_add_two_mul_sub hs (Nat.zero_le t) ht_calT ⟨i, hi⟩ ⟨j, hj⟩
    rw [Nat.sub_zero] at hmove
    linarith
  obtain ⟨g₀, hg₀, hig₀⟩ := (groupDistPartition V₁ p (s 0)).exists_mem hi
  obtain ⟨q, hq, hg₀q⟩ := hP₀ hg₀
  have hiq : i ∈ q := hg₀q hig₀
  have hjq : j ∈ q := hg₀q (same_part_of_stateDist_le hg₀ hig₀ hj hd₀)
  have hd₁ : stateDist (s 1 ⟨i, hi⟩) (s 1 ⟨j, hj⟩) ≤ V₂ := by
    have hmove := stateDist_le_add_two_mul_sub hs ht₁ ht_calT ⟨i, hi⟩ ⟨j, hj⟩
    have hle : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 (Nat.sub_le t 1)
    linarith
  let Z₁ := groupDistPartition V₂ q (restrictGroupState (P₀.subset hq) (s 1))
  obtain ⟨r, hr, hir⟩ := Z₁.exists_mem hiq
  exact ⟨r, Finpartition.mem_bind.2 ⟨q, hq, hr⟩, hir,
    same_part_of_stateDist_le hr hir hjq (by simpa using hd₁)⟩

/-- Iterated blockwise $V$-visibility refinement on a subgroup $p$ starting from `P₀`. -/
def iterGroupDistPartition (V : ℝ) {p : Finset N} (P₀ : Finpartition p)
    (s : ℕ → GroupState X Y p) : ℕ → Finpartition p
  | 0 => P₀
  | u + 1 =>
      (iterGroupDistPartition V P₀ s u).bind fun q hq ↦
        groupDistPartition V q
          (restrictGroupState ((iterGroupDistPartition V P₀ s u).subset hq) (s (u + 1)))

@[simp]
lemma iterGroupDistPartition_zero (V : ℝ) {p : Finset N} (P₀ : Finpartition p)
    (s : ℕ → GroupState X Y p) : iterGroupDistPartition V P₀ s 0 = P₀ := by rfl

@[simp]
lemma iterGroupDistPartition_succ (V : ℝ) {p : Finset N} (P₀ : Finpartition p)
    (s : ℕ → GroupState X Y p) (u : ℕ) :
    iterGroupDistPartition V P₀ s (u + 1) =
      (iterGroupDistPartition V P₀ s u).bind fun q hq ↦
        groupDistPartition V q
          (restrictGroupState ((iterGroupDistPartition V P₀ s u).subset hq) (s (u + 1))) := by rfl

/-- Multi-step subgroup iterated blockwise refinement Dependence Time bound. -/
theorem groupDistPartition_le_iterGroupDistPartition
    {V R : ℝ} (hRV : R ≤ V) {p : Finset N} {P₀ : Finpartition p}
    {calT : ℕ} {s : ℕ → GroupState X Y p}
    (hP₀ : groupDistPartition V p (s 0) ≤ P₀) (hs : IsGroupLocalMovementTraj p calT s)
    {t : ℕ} (ht_calT : t ≤ calT) (ht_buf : t ≤ visBuffer V R) :
    groupDistPartition R p (s t) ≤ iterGroupDistPartition V P₀ s t := by
  refine groupDistPartition_le_of_step_mem fun i j hi hj hd ↦ ?_
  have hbuf := add_two_mul_le_of_le_visBuffer hRV ht_buf
  have hind : ∀ u ≤ t, ∃ q ∈ (iterGroupDistPartition V P₀ s u).parts, i ∈ q ∧ j ∈ q := by
    intro u hut
    induction u with
    | zero =>
      have hd₀ : stateDist (s 0 ⟨i, hi⟩) (s 0 ⟨j, hj⟩) ≤ V := by
        have hmove := stateDist_le_add_two_mul_sub hs (Nat.zero_le t) ht_calT ⟨i, hi⟩ ⟨j, hj⟩
        rw [Nat.sub_zero] at hmove
        linarith
      obtain ⟨g₀, hg₀, hig₀⟩ := (groupDistPartition V p (s 0)).exists_mem hi
      obtain ⟨q, hq, hg₀q⟩ := hP₀ hg₀
      exact ⟨q, hq, hg₀q hig₀, hg₀q (same_part_of_stateDist_le hg₀ hig₀ hj hd₀)⟩
    | succ u ih =>
      obtain ⟨q, hq, hiq, hjq⟩ := ih (Nat.le_of_succ_le hut)
      have hdu : stateDist (s (u + 1) ⟨i, hi⟩) (s (u + 1) ⟨j, hj⟩) ≤ V := by
        have hmove := stateDist_le_add_two_mul_sub hs hut ht_calT ⟨i, hi⟩ ⟨j, hj⟩
        have hle : ((t - (u + 1) : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 (Nat.sub_le t (u + 1))
        linarith
      let Zu := groupDistPartition V q
        (restrictGroupState ((iterGroupDistPartition V P₀ s u).subset hq) (s (u + 1)))
      obtain ⟨r, hr, hir⟩ := Zu.exists_mem hiq
      exact ⟨r, Finpartition.mem_bind.2 ⟨q, hq, hr⟩, hir,
        same_part_of_stateDist_le hr hir hjq (by simpa using hdu)⟩
  exact hind t le_rfl

/-- Iterated blockwise $V$-visibility partition $\mathcal P(u)$ along a joint trajectory $s$
starting at $Z_V(s(0))$ (`appendix.tex:762, 1039`). -/
def iterDistPartition [Fintype N] (V : ℝ) (s : ℕ → JointState X Y) :
    ℕ → Finpartition (Finset.univ : Finset N)
  | 0 => distPartition V (s 0)
  | u + 1 =>
      (iterDistPartition V s u).bind fun q _ ↦
        groupDistPartition V q (restrictState q (s (u + 1)))

@[simp]
lemma iterDistPartition_zero [Fintype N] (V : ℝ) (s : ℕ → JointState X Y) :
    iterDistPartition V s 0 = distPartition V (s 0) := by rfl

@[simp]
lemma iterDistPartition_succ [Fintype N] (V : ℝ) (s : ℕ → JointState X Y) (u : ℕ) :
    iterDistPartition V s (u + 1) =
      (iterDistPartition V s u).bind fun q _ ↦
        groupDistPartition V q (restrictState q (s (u + 1))) := by rfl

/-- Equivalence between `iterDistPartition` and `iterGroupDistPartition` on `Finset.univ`. -/
lemma iterDistPartition_eq_iterGroupDistPartition [Fintype N] (V : ℝ)
    (s : ℕ → JointState X Y) (u : ℕ) :
    iterDistPartition V s u =
      iterGroupDistPartition V (distPartition V (s 0))
        (fun k ↦ restrictState Finset.univ (s k)) u := by
  induction u with
  | zero => rw [iterDistPartition_zero, iterGroupDistPartition_zero]
  | succ u ih =>
    rw [iterDistPartition_succ, iterGroupDistPartition_succ]
    exact finpartition_bind_congr ih fun q _ _ ↦ by rw [restrictGroupState_restrictState]

/-- Multi-step iterated blockwise refinement Dependence Time bound
(`appendix.tex:766-773, 1042-1052`). -/
theorem distPartition_le_iterated_bind_of_isLocalMovementTraj [Fintype N]
    {V R : ℝ} (hRV : R ≤ V) {calT : ℕ} {s : ℕ → JointState X Y} (hs : IsLocalMovementTraj calT s)
    {t : ℕ} (ht_calT : t ≤ calT) (ht_buf : t ≤ visBuffer V R) :
    distPartition R (s t) ≤ iterDistPartition V s t := by
  rw [iterDistPartition_eq_iterGroupDistPartition, distPartition_def]
  refine groupDistPartition_le_iterGroupDistPartition hRV ?_
    (hs.restrict Finset.univ) ht_calT ht_buf
  rw [distPartition_def]

end BlockwiseRefinementDTL

section IteratedDTLCorollaries

variable {N : Type*} [Fintype N] [DecidableEq N] {X : Type*} [MetricSpace X] {Y A : N → Type*}

/-- Joint reward decomposition over `iterDistPartition V s t` for $t \le \lfloor (\mathcal V -
\mathcal R) / 2 \rfloor$ (`appendix.tex:770-771, 1054-1056`). -/
theorem GeneralizedLIMDP.jointReward_eq_sum_iterDistPartition
    (M : GeneralizedLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V)
    {calT : ℕ} {s : ℕ → JointState X Y} (hs : IsLocalMovementTraj calT s)
    {t : ℕ} (ht_calT : t ≤ calT) (ht_buf : t ≤ visBuffer V M.R) (a : JointAction A) :
    M.jointReward (s t) a =
      ∑ z ∈ (iterDistPartition V s t).parts.attach,
        M.subgroupReward z.1 (restrictState z.1 (s t)) (restrictAction z.1 a) :=
  M.jointReward_eq_sum_coarse
    (distPartition_le_iterated_bind_of_isLocalMovementTraj hRV hs ht_calT ht_buf)

/-- Joint transition factorization over `iterDistPartition V s t` for $t \le \lfloor (\mathcal V -
\mathcal R) / 2 \rfloor$ (`appendix.tex:1045-1046`). -/
theorem GeneralizedLIMDP.jointTransition_eq_iterDistPartition [Finite X] [∀ i, Finite (Y i)]
    (M : GeneralizedLIMDP N X Y A) {V : ℝ} (hRV : M.R ≤ V)
    {calT : ℕ} {s : ℕ → JointState X Y} (hs : IsLocalMovementTraj calT s)
    {t : ℕ} (ht_calT : t ≤ calT) (ht_buf : t ≤ visBuffer V M.R) (a : JointAction A) :
    M.jointTransition (s t) a =
      (partProdPMF (Θ := fun i ↦ X × Y i) (iterDistPartition V s t) fun z _ ↦
        M.subgroupTransition z (restrictState z (s t)) (restrictAction z a)).map
          (univPiEquiv fun i ↦ X × Y i) :=
  M.jointTransition_eq_coarse
    (distPartition_le_iterated_bind_of_isLocalMovementTraj hRV hs ht_calT ht_buf)

end IteratedDTLCorollaries

end Papers.arxiv_2506_04215
