module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Bingham, "When Concealed Links
   Cannot Be Recovered: A Structural Identifiability Bound and Evaluation Pitfalls in Offshore
   Leak Networks", arXiv:2609.26171 (v1), https://arxiv.org/abs/2609.26171v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2609_26171.Basic
public import Papers.arxiv_2609_26171.Identifiability
public import Papers.arxiv_2609_26171.WeisfeilerLeman

/-!
# Five Evaluation Traps, Faithful Evaluation Protocol, and Attribute Channel Caps

Formalization of the five link-prediction evaluation traps, the faithful
same-population vary-owner evaluation rule, and the name-resolution collision and coverage caps
from Bingham (`arXiv:2609.26171v1`, Sections 7–8, lines 601–719).

## Main declarations
- `trap1_sameAddress_spurious_auc_eq_one` and `trap1_witness`: Trap 1 (same-address inverted
  separator), showing how drawing decoys adjacent to entity $e$'s registered address inflates
  anti-address ROC-AUC to $1$ on an isolated owner while faithful evaluation gives $1 / 2$.
- `trap2_connectedDecoy_spurious_auc_eq_one` and `trap2_witness`: Trap 2 (connected-decoy pool),
  showing how drawing decoys from $e$'s connected component makes disconnectedness a tautological
  separator of ROC-AUC $1$ on an isolated owner while faithful evaluation gives $1 / 2$.
- `falseMergeRate`, `falseMergeRate_ge_of_at_most_one_true`,
  `falseMergeRate_ge_nine_elevenths_of_ten_plus`, and
  `nameResolution_recall_le_one_sub_unique`: Trap 3 (false-merge entity resolution) and the
  unique-name coverage cap on cross-source attribute resolution (Section 8.1).
- `trap4_entityMarginal_reduction`, `trap4_entityMarginal_spurious_auc_eq_one`, and
  `trap4_witness`: Trap 4 (entity-marginal leak), proving that varying the entity $e$ on an
  isolated owner $o \in I_t(G)$ evaluates $d(h_\emptyset(t), h_e)$ and can yield spurious
  ROC-AUC $1$ while faithful vary-owner evaluation gives $1 / 2$.
- `trap5_ownerMarginal_spurious_auc_eq_one`, `purelyRelational_immune_to_trap5`, and
  `trap5_witness`: Trap 5 (owner-marginal leak) when drawing decoys from a distinct population,
  together with immunity of purely relational scores on disconnected pairs and a concrete 5-vertex
  witness.
- `faithful_evaluation_floor`: the unified faithful evaluation theorem on $G_{\mathrm{full}}
  \setminus R$ with fixed entity $e$ and same-population orbit-matched decoys.

## Source correspondence
- `main.tex`, Section 7 (`Five Evaluation Traps`, lines 601–668): Traps 1–5 and the faithful
  evaluation protocol.
- `main.tex`, Section 8.1 (`Attribute channels are capped`, lines 672–706): false-merge collision
  rate for shared names and unique-name ceiling on name-resolution recall.

## Formalization Notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_26171

universe u v w

/-! ### Helper lemmas for separated and tied empirical AUC -/

section Helpers

private theorem empiricalAuc_singleton_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (posScore : ℝ) (neg : ι → ℝ) (hlt : ∀ j : ι, neg j < posScore) :
    ProbabilityTheory.empiricalAuc (fun _ : Unit ↦ posScore) neg = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ProbabilityTheory.empiricalAuc_def, Fintype.card_unit, Nat.cast_one, one_mul,
    Finset.univ_unique, Finset.sum_singleton]
  have hsum : ∑ j : ι, ProbabilityTheory.rocIndicator posScore (neg j) = (Fintype.card ι : ℝ) := by
    have hterm : ∀ j : ι, ProbabilityTheory.rocIndicator posScore (neg j) = 1 := fun j ↦
      ProbabilityTheory.rocIndicator_of_lt (hlt j)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum, div_self hcard]

private theorem empiricalAuc_singleton_eq_half {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ℝ) (neg : ι → ℝ) (heq : ∀ j : ι, neg j = c) :
    ProbabilityTheory.empiricalAuc (fun _ : Unit ↦ c) neg = 1 / 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ProbabilityTheory.empiricalAuc_def, Fintype.card_unit, Nat.cast_one, one_mul,
    Finset.univ_unique, Finset.sum_singleton]
  have hsum : ∑ j : ι, ProbabilityTheory.rocIndicator c (neg j) =
      (Fintype.card ι : ℝ) * (1 / 2 : ℝ) := by
    have hterm : ∀ j : ι, ProbabilityTheory.rocIndicator c (neg j) = 1 / 2 := fun j ↦ by
      rw [heq j, ProbabilityTheory.rocIndicator_self]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, mul_div_cancel_left₀ _ hcard]

private theorem empiricalAuc_fin1_eq_unit (a b : ℝ) :
    ProbabilityTheory.empiricalAuc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) =
      ProbabilityTheory.empiricalAuc (fun _ : Unit ↦ a) (fun _ : Unit ↦ b) := by
  simp [ProbabilityTheory.empiricalAuc_def]

end Helpers

/-! ### Trap 1: Same-address inverted separator -/

section Trap1

/-- **Trap 1 (Same-address inverted separator)**: When an isolated true owner $o \in I_t(G)$
does not share entity $e$'s registered address $a$, while negative decoys $d \in D$ are drawn
from vertices adjacent to $a$, the anti-address indicator $\mathbf{1}[\neg \mathrm{Adj}(w, a)]$
achieves spurious empirical ROC-AUC $1$ even though $o$ is completely isolated. -/
theorem trap1_sameAddress_spurious_auc_eq_one {V : Type u} {T : Type v}
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] {t : T} {o a : V}
    (ho : o ∈ isolatedClass G t) (D : Finset V) (hD_ne : D.Nonempty)
    (hD_addr : ∀ d ∈ D, G.graph.Adj d a) :
    let antiAddr : V → ℝ := fun z ↦ if G.graph.Adj z a then 0 else 1
    ProbabilityTheory.empiricalAuc (fun _ : Unit ↦ antiAddr o) (fun d : D ↦ antiAddr d.1) = 1 := by
  have : Nonempty D := hD_ne.to_subtype
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ho.2 a h))]
  refine empiricalAuc_singleton_eq_one 1 _ fun d ↦ ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hD_addr d.1 d.2)))]
  norm_num

/-- Five-vertex witness graph for Trap 1 (`0`: entity, `1`: address linked to `0` and decoy
officer `2`, `3`: isolated true owner, `4`: distinct isolated decoy officer). -/
@[expose] def trap1Graph : TypedGraph (Fin 5) LeakNodeType where
  graph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun u v h ↦ by omega⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  nodeType
    | 0 => LeakNodeType.entity
    | 1 => LeakNodeType.address
    | 2 => LeakNodeType.officer
    | 3 => LeakNodeType.officer
    | 4 => LeakNodeType.officer

/-- Decidable adjacency instance for `trap1Graph`. -/
scoped instance instDecidableRelTrap1Graph : DecidableRel trap1Graph.graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma trap1Graph_three_isolated :
    (3 : Fin 5) ∈ isolatedClass trap1Graph LeakNodeType.officer := by
  refine ⟨rfl, fun z ↦ ?_⟩
  fin_cases z <;> simp [trap1Graph]

private lemma trap1Graph_four_isolated :
    (4 : Fin 5) ∈ isolatedClass trap1Graph LeakNodeType.officer := by
  refine ⟨rfl, fun z ↦ ?_⟩
  fin_cases z <;> simp [trap1Graph]

/-- Concrete witness for Trap 1: on `trap1Graph`, anti-address scoring against address-sharing
decoy `2` gives spurious ROC-AUC `1`, whereas faithful evaluation of isolated true owner `3`
against distinct isolated decoy officer `4` yields exact ROC-AUC `1 / 2` for every structural
rule. -/
theorem trap1_witness :
    let antiAddr : Fin 5 → ℝ := fun z ↦ if trap1Graph.graph.Adj z (1 : Fin 5) then 0 else 1
    ProbabilityTheory.empiricalAuc
      (fun _ : Fin 1 ↦ antiAddr (3 : Fin 5)) (fun _ : Fin 1 ↦ antiAddr (2 : Fin 5)) = 1 ∧
    ∀ {s : ∀ {W : Type}, TypedGraph W LeakNodeType → W → W → ℝ},
      IsStructuralRule s →
      ProbabilityTheory.empiricalAuc
        (fun _ : Fin 1 ↦ s trap1Graph (3 : Fin 5) (0 : Fin 5))
        (fun _ : Fin 1 ↦ s trap1Graph (4 : Fin 5) (0 : Fin 5)) = 1 / 2 := by
  refine ⟨?_, fun hs ↦ ?_⟩
  · have hadj : trap1Graph.graph.Adj (2 : Fin 5) (1 : Fin 5) := by simp [trap1Graph]
    rw [empiricalAuc_fin1_eq_unit]
    exact trap1_sameAddress_spurious_auc_eq_one trap1Graph trap1Graph_three_isolated
      {2} ⟨2, Finset.mem_singleton_self 2⟩
      (fun d hd ↦ by
        rw [Finset.mem_singleton] at hd
        subst hd
        exact hadj)
  · rw [empiricalAuc_fin1_eq_unit]
    exact isolation_floor_empiricalAuc_eq_half hs trap1Graph_three_isolated (by decide)
      (fun w hw ↦ by
        rw [Finset.mem_singleton] at hw
        subst hw
        exact ⟨trap1Graph_four_isolated, by decide⟩)
      ⟨4, Finset.mem_singleton_self 4⟩

end Trap1

/-! ### Trap 2: Connected-decoy pool -/

section Trap2

/-- **Trap 2 (Connected-decoy pool)**: When an isolated true owner $o \in I_t(G)$ ($o \neq e$)
lies in a different connected component from target entity $e$, while negative decoys $d \in D$
are drawn from $e$'s connected component, the disconnectedness indicator
$\mathbf{1}[\neg \mathrm{Reachable}_G(w, e)]$ achieves spurious empirical ROC-AUC $1$ even though
$o$ is isolated and unrecoverable under structural rules. -/
theorem trap2_connectedDecoy_spurious_auc_eq_one {V : Type u} {T : Type v}
    (G : TypedGraph V T) {t : T} {e o : V}
    (ho : o ∈ isolatedClass G t) (hoe : o ≠ e)
    (D : Finset V) (hD_ne : D.Nonempty)
    (hD_conn : ∀ d ∈ D, G.graph.Reachable d e) :
    let discScore : V → ℝ := fun z ↦
      by classical exact if G.graph.Reachable z e then 0 else 1
    ProbabilityTheory.empiricalAuc
      (fun _ : Unit ↦ discScore o) (fun d : D ↦ discScore d.1) = 1 := by
  classical
  have : Nonempty D := hD_ne.to_subtype
  dsimp only
  have ho_not_reach : ¬ G.graph.Reachable o e := not_reachable_of_isIsolated ho.2 hoe
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ho_not_reach h))]
  refine empiricalAuc_singleton_eq_one 1 _ fun d ↦ ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hD_conn d.1 d.2)))]
  norm_num

/-- Concrete witness for Trap 2 on `leakWitnessGraph` (`0`: shell entity connected to director `2`,
`4` and `5`: isolated true owner and isolated decoy): connected-decoy evaluation gives ROC-AUC `1`,
whereas faithful evaluation on `isolatedClass` gives `1 / 2`. -/
theorem trap2_witness :
    let discScore : Fin 6 → ℝ := fun z ↦
      by classical exact if leakWitnessGraph.graph.Reachable z (0 : Fin 6) then 0 else 1
    ProbabilityTheory.empiricalAuc
      (fun _ : Fin 1 ↦ discScore (4 : Fin 6)) (fun _ : Fin 1 ↦ discScore (2 : Fin 6)) = 1 ∧
    ∀ {s : ∀ {W : Type}, TypedGraph W LeakNodeType → W → W → ℝ},
      IsStructuralRule s →
      ProbabilityTheory.empiricalAuc
        (fun _ : Fin 1 ↦ s leakWitnessGraph (4 : Fin 6) (0 : Fin 6))
        (fun _ : Fin 1 ↦ s leakWitnessGraph (5 : Fin 6) (0 : Fin 6)) = 1 / 2 := by
  have ho4 : (4 : Fin 6) ∈ isolatedClass leakWitnessGraph .officer :=
    (leakWitnessGraph_mem_isolatedClass_officer 4).mpr (Or.inl rfl)
  have ho5 : (5 : Fin 6) ∈ isolatedClass leakWitnessGraph .officer :=
    (leakWitnessGraph_mem_isolatedClass_officer 5).mpr (Or.inr rfl)
  refine ⟨?_, fun hs ↦ ?_⟩
  · have h20 : leakWitnessGraph.graph.Reachable (2 : Fin 6) (0 : Fin 6) :=
      SimpleGraph.Adj.reachable (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)
    rw [empiricalAuc_fin1_eq_unit]
    exact trap2_connectedDecoy_spurious_auc_eq_one leakWitnessGraph
      ho4 (by decide) {2} ⟨2, Finset.mem_singleton_self 2⟩
      (fun d hd ↦ by
        rw [Finset.mem_singleton] at hd
        subst hd
        exact h20)
  · rw [empiricalAuc_fin1_eq_unit]
    exact isolation_floor_empiricalAuc_eq_half hs ho4 (by decide)
      (fun w hw ↦ by
        rw [Finset.mem_singleton] at hw
        subst hw
        exact ⟨ho5, by decide⟩)
      ⟨5, Finset.mem_singleton_self 5⟩

end Trap2

/-! ### Trap 3: False-merge entity resolution and name-resolution coverage caps -/

section Trap3

/-- **Trap 3 (False-merge entity resolution)**: Among $k$ distinct entities sharing a common name
(yielding $\binom{k}{2}$ unordered candidate pairs), if at most $m$ pairs represent true entity
matches ($m \le \binom{k}{2}$), the false-merge collision rate is at least
$1 - m / \binom{k}{2}$. -/
@[expose] noncomputable def falseMergeRate (k m : ℕ) : ℝ :=
  (((k.choose 2 - m : ℕ) : ℝ)) / ((k.choose 2 : ℕ) : ℝ)

theorem falseMergeRate_def (k m : ℕ) :
    falseMergeRate k m = (((k.choose 2 - m : ℕ) : ℝ)) / ((k.choose 2 : ℕ) : ℝ) :=
  rfl

/-- When $k \ge 2$ entities share a name and at most $1$ pair is a genuine match ($m \le 1$),
at least $1 - \frac{2}{k}$ of all same-name candidate pairs are false merges. -/
theorem falseMergeRate_ge_of_at_most_one_true {k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ 1) :
    1 - 2 / (k : ℝ) ≤ falseMergeRate k m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hc_ge_one : 1 ≤ k.choose 2 := Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hm_le_c : m ≤ k.choose 2 := hm.trans hc_ge_one
  have hc_cast : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self k)) (by norm_num)]
    have hk1 : (1 : ℕ) ≤ k := by omega
    rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one, Nat.cast_ofNat]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hc_pos : (0 : ℝ) < ((k.choose 2 : ℕ) : ℝ) := by
    rw [hc_cast]
    nlinarith
  rw [falseMergeRate_def, Nat.cast_sub hm_le_c, sub_div, div_self hc_pos.ne']
  have hm_cast : (m : ℝ) ≤ (1 : ℕ) := Nat.cast_le.mpr hm
  rw [Nat.cast_one] at hm_cast
  have hbound : (m : ℝ) / ((k.choose 2 : ℕ) : ℝ) ≤ 2 / (k : ℝ) := by
    rw [hc_cast, div_div_eq_mul_div, div_le_div_iff₀ (by nlinarith) hk_pos]
    nlinarith
  linarith

/-- For names shared by more than ten entities ($k \ge 11$) with at most one genuine match
(Section 7, Table 5 footnote $\dagger$), at least $9 / 11$ ($\approx 81.8\%$) of candidate merges
are false collisions (and strictly more than $4 / 5$). -/
theorem falseMergeRate_ge_nine_elevenths_of_ten_plus {k m : ℕ} (hk : 11 ≤ k) (hm : m ≤ 1) :
    (9 : ℝ) / 11 ≤ falseMergeRate k m := by
  have hk2 : 2 ≤ k := by omega
  have hk11 : (11 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have h1 : 1 - 2 / (k : ℝ) ≤ falseMergeRate k m := falseMergeRate_ge_of_at_most_one_true hk2 hm
  have h2 : (9 : ℝ) / 11 ≤ 1 - 2 / (k : ℝ) := by
    have hdiv : (2 : ℝ) / (k : ℝ) ≤ (2 : ℝ) / 11 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk11
    calc
      (9 : ℝ) / 11 = 1 - (2 : ℝ) / 11 := by norm_num
      _ ≤ 1 - (2 : ℝ) / (k : ℝ) := sub_le_sub_left hdiv 1
  exact h2.trans h1

theorem falseMergeRate_gt_four_fifths_of_ten_plus {k m : ℕ} (hk : 11 ≤ k) (hm : m ≤ 1) :
    (4 : ℝ) / 5 < falseMergeRate k m :=
  lt_of_lt_of_le (by norm_num) (falseMergeRate_ge_nine_elevenths_of_ten_plus hk hm)

/-- **Unique-name ceiling on name-resolution recall (Section 8.1)**: If a finite set $O$ of
isolated owners contains a subset $U \subseteq O$ whose names occur nowhere else in the corpus
(and therefore cannot be matched by internal name resolution), any set $M \subseteq O \setminus U$
of name-resolved owners has recall $|M| / |O| \le 1 - |U| / |O|$. -/
theorem nameResolution_recall_le_one_sub_unique {V : Type u} [DecidableEq V]
    {O U M : Finset V} (hO_ne : O.Nonempty) (hU : U ⊆ O) (hM : M ⊆ O \ U) :
    (M.card : ℝ) / (O.card : ℝ) ≤ 1 - (U.card : ℝ) / (O.card : ℝ) := by
  have hO_pos : (0 : ℝ) < (O.card : ℝ) := Nat.cast_pos.mpr hO_ne.card_pos
  have hcard : M.card + U.card ≤ O.card := by
    have h1 : M.card ≤ (O \ U).card := Finset.card_le_card hM
    rw [Finset.card_sdiff_of_subset hU] at h1
    have h2 : U.card ≤ O.card := Finset.card_le_card hU
    omega
  have hcast : (M.card : ℝ) + (U.card : ℝ) ≤ (O.card : ℝ) := by exact_mod_cast hcard
  rw [le_sub_iff_add_le, ← add_div, div_le_one hO_pos]
  exact hcast

end Trap3

/-! ### Trap 4: Entity-marginal leak -/

section Trap4

/-- **Trap 4 (Entity-marginal reduction)**: For any $L$-layer MPNN and decoder
$d : \mathcal{H} \times \mathcal{H} \to \mathbb{R}$, whenever the owner $o \in I_t(G)$ is isolated,
the pair score $d(h_o^{(L)}, h_e^{(L)})$ reduces to the single-variable entity marginal
$d(h_\emptyset(t), h_e^{(L)})$. -/
theorem trap4_entityMarginal_reduction {V : Type u} {T : Type v} {H : Type w} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) (decoder : H → H → ℝ) {t : T} {o : V}
    (ho : o ∈ isolatedClass G t) (e : V) :
    decoder (mpnnEmbed G model o) (mpnnEmbed G model e) =
      decoder (mpnnIsolatedEmbed model t) (mpnnEmbed G model e) := by
  rw [mpnnEmbed_eq_mpnnIsolatedEmbed model ho]

/-- **Trap 4 (Entity-marginal leak)**: Varying the target entity $e$ against decoy entities
$e' \in E_{\mathrm{dec}}$ while keeping an isolated owner $o \in I_t(G)$ fixed measures only
the entity marginal $e \mapsto d(h_\emptyset(t), h_e^{(L)})$, achieving spurious empirical
ROC-AUC $1$ whenever $e$ has strictly higher marginal propensity than $E_{\mathrm{dec}}$. -/
theorem trap4_entityMarginal_spurious_auc_eq_one {V : Type u} {T : Type v} {H : Type w} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) (decoder : H → H → ℝ) {t : T} {o e : V}
    (ho : o ∈ isolatedClass G t)
    (Edec : Finset V) (hE_ne : Edec.Nonempty)
    (hmarg : ∀ e' ∈ Edec,
      decoder (mpnnIsolatedEmbed model t) (mpnnEmbed G model e') <
        decoder (mpnnIsolatedEmbed model t) (mpnnEmbed G model e)) :
    ProbabilityTheory.empiricalAuc
      (fun _ : Unit ↦ decoder (mpnnEmbed G model o) (mpnnEmbed G model e))
      (fun e' : Edec ↦ decoder (mpnnEmbed G model o) (mpnnEmbed G model e'.1)) = 1 := by
  have : Nonempty Edec := hE_ne.to_subtype
  simp_rw [trap4_entityMarginal_reduction model decoder ho]
  exact empiricalAuc_singleton_eq_one _ _ fun e' ↦ hmarg e'.1 e'.2

/-- Decidable adjacency instance for `leakWitnessGraph`. -/
scoped instance instDecidableRelLeakWitnessGraph : DecidableRel leakWitnessGraph.graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- One-layer degree-summing MPNN used in the Trap 4 concrete witness. -/
@[expose] def trap4Model : MPNNModel LeakNodeType ℕ 1 where
  init := fun _ ↦ 1
  layers := fun _ ↦ { update := fun self nbrs ↦ self + nbrs.sum }

/-- Entity-marginal decoder reading only the target-entity embedding. -/
@[expose] def trap4Decoder : ℕ → ℕ → ℝ := fun _ he ↦ (he : ℝ)

/-- Concrete witness for Trap 4 on `leakWitnessGraph`: a 1-layer degree-counting MPNN paired with
an entity-marginal decoder yields spurious ROC-AUC `1` when varying the entity (`0` vs `1`), yet
exact ROC-AUC `1 / 2` under faithful vary-owner evaluation (`4` vs `5` with `0` fixed). -/
theorem trap4_witness :
    ProbabilityTheory.empiricalAuc
      (fun _ : Fin 1 ↦
        trap4Decoder (mpnnEmbed leakWitnessGraph trap4Model (4 : Fin 6))
          (mpnnEmbed leakWitnessGraph trap4Model (0 : Fin 6)))
      (fun _ : Fin 1 ↦
        trap4Decoder (mpnnEmbed leakWitnessGraph trap4Model (4 : Fin 6))
          (mpnnEmbed leakWitnessGraph trap4Model (1 : Fin 6))) = 1 ∧
    ProbabilityTheory.empiricalAuc
      (fun _ : Fin 1 ↦
        trap4Decoder (mpnnEmbed leakWitnessGraph trap4Model (4 : Fin 6))
          (mpnnEmbed leakWitnessGraph trap4Model (0 : Fin 6)))
      (fun _ : Fin 1 ↦
        trap4Decoder (mpnnEmbed leakWitnessGraph trap4Model (5 : Fin 6))
          (mpnnEmbed leakWitnessGraph trap4Model (0 : Fin 6))) = 1 / 2 := by
  have ho4 : (4 : Fin 6) ∈ isolatedClass leakWitnessGraph .officer :=
    (leakWitnessGraph_mem_isolatedClass_officer 4).mpr (Or.inl rfl)
  have ho5 : (5 : Fin 6) ∈ isolatedClass leakWitnessGraph .officer :=
    (leakWitnessGraph_mem_isolatedClass_officer 5).mpr (Or.inr rfl)
  refine ⟨?_, ?_⟩
  · have h_emb0 : mpnnEmbed leakWitnessGraph trap4Model (0 : Fin 6) = 4 := by
      decide
    have h_emb1 : mpnnEmbed leakWitnessGraph trap4Model (1 : Fin 6) = 2 := by
      decide
    have h1 : trap4Decoder (mpnnEmbed leakWitnessGraph trap4Model (4 : Fin 6))
        (mpnnEmbed leakWitnessGraph trap4Model (0 : Fin 6)) = 4 := by
      simp [trap4Decoder, h_emb0]
    have h2 : trap4Decoder (mpnnEmbed leakWitnessGraph trap4Model (4 : Fin 6))
        (mpnnEmbed leakWitnessGraph trap4Model (1 : Fin 6)) = 2 := by
      simp [trap4Decoder, h_emb1]
    rw [h1, h2, empiricalAuc_fin1_eq_unit]
    exact empiricalAuc_singleton_eq_one 4 _ (fun _ ↦ by norm_num)
  · rw [empiricalAuc_fin1_eq_unit]
    exact mpnn_isolated_auc_eq_half trap4Model trap4Decoder ho4
      {5} ⟨5, Finset.mem_singleton_self 5⟩
      (fun d hd ↦ by
        rw [Finset.mem_singleton] at hd
        subst hd
        exact ⟨ho5, by decide⟩)

end Trap4

/-! ### Trap 5: Owner-marginal leak and immunity of purely relational scores -/

section Trap5

/-- **Trap 5 (Owner-marginal leak)**: Even with target entity $e$ held fixed, drawing negative
decoys $d \in D$ from a non-target population whose owner-marginal propensity $m(d)$ sits below
$m(o)$ allows a purely owner-marginal score $s(u, v) = m(u)$ (independent of $v$) to achieve
spurious empirical ROC-AUC $1$. -/
theorem trap5_ownerMarginal_spurious_auc_eq_one {V : Type u}
    (m : V → ℝ) {o e : V} (D : Finset V) (hD_ne : D.Nonempty)
    (hmarg : ∀ d ∈ D, m d < m o) :
    let ownerMarginalScore : V → V → ℝ := fun u _ ↦ m u
    ProbabilityTheory.empiricalAuc
      (fun _ : Unit ↦ ownerMarginalScore o e) (fun d : D ↦ ownerMarginalScore d.1 e) = 1 := by
  have : Nonempty D := hD_ne.to_subtype
  exact empiricalAuc_singleton_eq_one (m o) _ fun d ↦ hmarg d.1 d.2

/-- **Immunity of purely relational scores to Trap 5**: Any score $s(u, v)$ that vanishes
whenever $u$ and $v$ lie in different connected components of $G$ gives exact empirical ROC-AUC
$1 / 2$ for an isolated true owner $o \in I_t(G)$ ($o \neq e$) against any non-empty decoy pool
$D$ of vertices disconnected from $e$, even if $D$ is drawn from a different population. -/
theorem purelyRelational_immune_to_trap5 {V : Type u} {T : Type v}
    (G : TypedGraph V T) (s : V → V → ℝ)
    (hrel : ∀ u v : V, ¬ G.graph.Reachable u v → s u v = 0)
    {t : T} {o e : V} (ho : o ∈ isolatedClass G t) (hoe : o ≠ e)
    (D : Finset V) (hD_ne : D.Nonempty)
    (hD_disc : ∀ d ∈ D, ¬ G.graph.Reachable d e) :
    ProbabilityTheory.empiricalAuc
      (fun _ : Unit ↦ s o e) (fun d : D ↦ s d.1 e) = 1 / 2 := by
  have : Nonempty D := hD_ne.to_subtype
  have hso : s o e = 0 := hrel o e (not_reachable_of_isIsolated (G := G) ho.2 hoe)
  rw [hso]
  exact empiricalAuc_singleton_eq_half 0 _ fun d ↦ hrel d.1 e (hD_disc d.1 d.2)

/-- Five-vertex witness graph for Trap 5 (`0`: entity linked to address `1`, `2`: address linked
to non-owner decoy officer `3` in a separate component, `4`: isolated true owner). -/
@[expose] def trap5Graph : TypedGraph (Fin 5) LeakNodeType where
  graph :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨fun u v h ↦ by omega⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  nodeType
    | 0 => LeakNodeType.entity
    | 1 => LeakNodeType.address
    | 2 => LeakNodeType.address
    | 3 => LeakNodeType.officer
    | 4 => LeakNodeType.officer

private lemma trap5Graph_four_isolated :
    (4 : Fin 5) ∈ isolatedClass trap5Graph LeakNodeType.officer := by
  refine ⟨rfl, fun z ↦ ?_⟩
  fin_cases z <;> simp [trap5Graph]

private lemma trap5Graph_not_reachable_three_zero :
    ¬ trap5Graph.graph.Reachable (3 : Fin 5) (0 : Fin 5) := by
  rintro ⟨p⟩
  have hcomp : ∀ {a b : Fin 5}, trap5Graph.graph.Walk a b →
      (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hadj _ ih =>
      intro hx
      have hy : y = 2 ∨ y = 3 := by
        simp only [trap5Graph] at hadj
        omega
      exact ih hy
  have h0 := hcomp p (Or.inr rfl)
  omega

/-- Concrete witness for Trap 5 on `trap5Graph`: an owner-marginal score separating isolated true
owner `4` from disconnected non-owner officer `3` achieves spurious ROC-AUC `1`, whereas every
purely relational score vanishing on unreachable pairs achieves exact ROC-AUC `1 / 2`. -/
theorem trap5_witness :
    let m : Fin 5 → ℝ := fun u ↦ if u = 4 then 1 else 0
    ProbabilityTheory.empiricalAuc
      (fun _ : Fin 1 ↦ m (4 : Fin 5)) (fun _ : Fin 1 ↦ m (3 : Fin 5)) = 1 ∧
    ∀ (s : Fin 5 → Fin 5 → ℝ),
      (∀ u v : Fin 5, ¬ trap5Graph.graph.Reachable u v → s u v = 0) →
      ProbabilityTheory.empiricalAuc
        (fun _ : Fin 1 ↦ s (4 : Fin 5) (0 : Fin 5))
        (fun _ : Fin 1 ↦ s (3 : Fin 5) (0 : Fin 5)) = 1 / 2 := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [empiricalAuc_fin1_eq_unit]
    exact trap5_ownerMarginal_spurious_auc_eq_one
      (fun u : Fin 5 ↦ if u = 4 then (1 : ℝ) else 0) (o := 4) (e := 0)
      {3} ⟨3, Finset.mem_singleton_self 3⟩
      (fun d hd ↦ by
        rw [Finset.mem_singleton] at hd
        subst hd
        norm_num)
  · rw [empiricalAuc_fin1_eq_unit]
    exact purelyRelational_immune_to_trap5 trap5Graph s hs trap5Graph_four_isolated (by decide)
      {3} ⟨3, Finset.mem_singleton_self 3⟩
      (fun d hd ↦ by
        rw [Finset.mem_singleton] at hd
        subst hd
        exact trap5Graph_not_reachable_three_zero)

end Trap5

/-! ### Faithful evaluation protocol -/

section FaithfulEvaluation

/-- **Faithful evaluation rule (Section 7, lines 660–668)**: After removing all concealed target
edges $R$ to form $G_{\mathrm{obs}} = G_{\mathrm{full}} \setminus R$, holding the target entity $e$
fixed, and pairing the true owner $o$ against a non-empty same-population pool $D$ of
orbit-matched decoys in $\mathrm{Stab}_{G_{\mathrm{obs}}}(e) \cdot o$, every structural recovery
rule $s$ achieves empirical ROC-AUC equal to $1 / 2$. -/
theorem faithful_evaluation_floor {V : Type u} {T : Type v}
    (Gfull : TypedGraph V T) (R : SimpleGraph V)
    {s : ∀ {W : Type u}, TypedGraph W T → W → W → ℝ} (hs : IsStructuralRule s)
    {e o : V} (D : Finset V) (hD_ne : D.Nonempty)
    (hD_orbit : ∀ d ∈ D, d ∈ indistClass (Gfull.withoutTarget R) e o) :
    ProbabilityTheory.empiricalAuc
      (fun _ : Unit ↦ s (Gfull.withoutTarget R) o e)
      (fun d : D ↦ s (Gfull.withoutTarget R) d.1 e) = 1 / 2 :=
  structural_empiricalAuc_eq_half (G := Gfull.withoutTarget R) hs hD_orbit hD_ne

end FaithfulEvaluation

end Papers.arxiv_2609_26171
