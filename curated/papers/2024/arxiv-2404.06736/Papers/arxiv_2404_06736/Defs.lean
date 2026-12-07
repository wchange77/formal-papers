module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liuquan Yao, Zhichao Liu, Yuan Li, Huazi
   Zhang, Jun Wang, Guiying Yan, Zhiming Ma, "New Partial Orders of Polar Codes for BMSC",
   arXiv:2404.06736 (v1), https://arxiv.org/abs/2404.06736. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PolarCode.BecStructuralOrder

/-!
# Definitions, Preliminaries, and Single-Step Polarization Relations

Formalizes Section 1 notations (`bitInv`, `becCapacityPoly`, `polarBecPoly_replicate_false_true`,
`polarBecPoly_replicate_true_false`), Section 2 channel degradation / $\beta$-expansion / BEC
partial order preliminaries, and Section 3 definitions ($W \preceq_Z Q$, $W \preceq_P Q$,
$\alpha \preceq_Z \gamma$, $\alpha \preceq_P \gamma$, $T(W) = 2P_e(W)$, $L_0^{(k)}$) and
single-step inequalities from `paper-PO-ieee-letters.tex` (`arXiv:2404.06736v1`) under
standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2404_06736

/-! ### 1. Polarization paths, bit inversion, and BEC polynomial identities -/

/-- Bitwise complement $\bar{\alpha}$ of a polarization path `α : List Bool` (Section 1). -/
def bitInv (α : List Bool) : List Bool :=
  α.map (!·)

/-- Definitional expansion of `bitInv`. -/
theorem bitInv_def (α : List Bool) : bitInv α = α.map (!·) :=
  (rfl)

/-- `bitInv` on the empty path. -/
@[simp]
theorem bitInv_nil : bitInv [] = [] :=
  (rfl)

/-- `bitInv` on a cons path. -/
@[simp]
theorem bitInv_cons (b : Bool) (α : List Bool) : bitInv (b :: α) = (!b) :: bitInv α :=
  (rfl)

/-- `bitInv` distributes over path concatenation. -/
@[simp]
theorem bitInv_append (α γ : List Bool) : bitInv (α ++ γ) = bitInv α ++ bitInv γ :=
  List.map_append

/-- `bitInv` preserves path length. -/
@[simp]
theorem bitInv_length (α : List Bool) : (bitInv α).length = α.length :=
  List.length_map _

/-- `bitInv` is an involution. -/
@[simp]
theorem bitInv_bitInv (α : List Bool) : bitInv (bitInv α) = α := by
  induction α with
  | nil => rfl
  | cons b α ih => simp [ih]

/-- `bitInv` flips all-up paths $0^n$ to all-down paths $1^n$. -/
@[simp]
theorem bitInv_replicate_false (n : ℕ) :
    bitInv (List.replicate n false) = List.replicate n true := by
  simp [bitInv_def]

/-- `bitInv` flips all-down paths $1^n$ to all-up paths $0^n$. -/
@[simp]
theorem bitInv_replicate_true (n : ℕ) :
    bitInv (List.replicate n true) = List.replicate n false := by
  simp [bitInv_def]

/-- BEC symmetric-capacity polynomial $I_\gamma(x) := 1 - Z_\gamma(1 - x)$ (Remark, Eq. (206)). -/
def becCapacityPoly (γ : List Bool) (x : ℝ) : ℝ :=
  1 - polarBecPoly γ (1 - x)

/-- Definitional expansion of `becCapacityPoly`. -/
theorem becCapacityPoly_def (γ : List Bool) (x : ℝ) :
    becCapacityPoly γ x = 1 - polarBecPoly γ (1 - x) :=
  (rfl)

/-- Closed form for $Z_{0^q 1^p}(x)$ (Section 1, Eq. (201)). -/
theorem polarBecPoly_replicate_false_true (p q : ℕ) (x : ℝ) :
    polarBecPoly (List.replicate q false ++ List.replicate p true) x =
      (1 - (1 - x) ^ (2 ^ q)) ^ (2 ^ p) := by
  rw [polarBecPoly_append, polarBecPoly_replicate_false, polarBecPoly_replicate_true]

/-- Closed form for $Z_{1^p 0^q}(x)$ (Section 1, Eq. (201)). -/
theorem polarBecPoly_replicate_true_false (p q : ℕ) (x : ℝ) :
    polarBecPoly (List.replicate p true ++ List.replicate q false) x =
      1 - (1 - x ^ (2 ^ p)) ^ (2 ^ q) := by
  rw [polarBecPoly_append, polarBecPoly_replicate_true, polarBecPoly_replicate_false]

/-- Capacity duality $Z_\alpha(x) = I_{\bar{\alpha}}(x)$ for all `x : ℝ` (Remark, Eq. (206)). -/
theorem polarBecPoly_eq_becCapacityPoly_bitInv (α : List Bool) (x : ℝ) :
    polarBecPoly α x = becCapacityPoly (bitInv α) x := by
  rw [becCapacityPoly_def, bitInv_def, polarBecPoly_bitInv, sub_sub_cancel, sub_sub_cancel]

/-! ### 2. Channel degradation, known BMSC partial orders, and $\beta$-expansion -/

/-- Proposition 2.1 (`\label{quanlities under degradation}`): stochastic degradation $W \preceq Q$
implies $I(W) \le I(Q)$, $P_e(W) \ge P_e(Q)$, and $Z(W) \ge Z(Q)$. -/
theorem prop_quantities_under_degradation {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (ZMod 2) Y₁} {Q : DiscreteChannel (ZMod 2) Y₂}
    (h : ChannelDegraded W Q) :
    binarySymmetricCapacity W ≤ binarySymmetricCapacity Q ∧
      binaryErrorProb Q ≤ binaryErrorProb W ∧
      bhattacharyyaCoeff Q 0 1 ≤ bhattacharyyaCoeff W 0 1 :=
  ⟨binarySymmetricCapacity_le_of_channelDegraded h,
   binaryErrorProb_le_of_channelDegraded h,
   bhattacharyyaCoeff_le_of_channelDegraded h 0 1⟩

/-- Proposition 2.2(1) (`\label{known PO in BMS}`): $W^0 \preceq W^1$ and $W^{01} \preceq W^{10}$
for arbitrary binary-input discrete channels. -/
theorem prop_known_po_in_bmsc_1 {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    ChannelDegraded (polarUpChannel W) (polarDownChannel W) ∧
      ChannelDegraded (polarChannel W [false, true]) (polarChannel W [true, false]) :=
  ⟨polarUpChannel_degraded_polarDownChannel W, polarUpDown_degraded_polarDownUp W⟩

/-- Proposition 2.2(2) (`\label{known PO in BMS}`): $W \preceq Q$ implies $W^1 \preceq Q^1$ and
$W^0 \preceq Q^0$. -/
theorem prop_known_po_in_bmsc_2 {Y₁ Y₂ : Type*}
    {W : DiscreteChannel (ZMod 2) Y₁} {Q : DiscreteChannel (ZMod 2) Y₂}
    (h : ChannelDegraded W Q) :
    ChannelDegraded (polarDownChannel W) (polarDownChannel Q) ∧
      ChannelDegraded (polarUpChannel W) (polarUpChannel Q) :=
  ⟨polarDownChannel_degraded h, polarUpChannel_degraded h⟩

/-- Proposition 2.2(3) (`\label{known PO in BMS}`): if $W^{\alpha \tau 1^n} \preceq
W^{\gamma \tau 0^n}$, then $W^{\alpha \tau \eta 1^n} \preceq W^{\gamma \tau \eta 0^n}$ for any
path `η : List Bool`. -/
theorem prop_known_po_in_bmsc_3 {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (α γ τ η : List Bool) (n : ℕ)
    (h : ChannelDegraded (polarChannel W (α ++ τ ++ List.replicate n true))
      (polarChannel W (γ ++ τ ++ List.replicate n false))) :
    ChannelDegraded (polarChannel W (α ++ τ ++ η ++ List.replicate n true))
      (polarChannel W (γ ++ τ ++ η ++ List.replicate n false)) := by
  rw [List.append_assoc (α ++ τ), List.append_assoc (γ ++ τ)]
  have hL1 := polarChannel_append_equiv W (α ++ τ) (List.replicate n true)
  have hR1 := polarChannel_append_equiv W (γ ++ τ) (List.replicate n false)
  have hV : ChannelDegraded
      (polarChannel (polarChannel W (α ++ τ)) (List.replicate n true))
      (polarChannel (polarChannel W (γ ++ τ)) (List.replicate n false)) :=
    channelDegraded_trans (channelEquiv_def _ _ ▸ hL1).2
      (channelDegraded_trans h (channelEquiv_def _ _ ▸ hR1).1)
  have hmid := polarChannel_degraded_insert_middle n hV η
  have hL2 := polarChannel_append_equiv W (α ++ τ) (η ++ List.replicate n true)
  have hR2 := polarChannel_append_equiv W (γ ++ τ) (η ++ List.replicate n false)
  exact channelDegraded_trans (channelEquiv_def _ _ ▸ hL2).1
    (channelDegraded_trans hmid (channelEquiv_def _ _ ▸ hR2).2)

private def polarBecStepZ (b : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if b then (p.1 ^ 2, p.2 ^ 2) else (2 * p.1 * p.2 - p.1 ^ 2, p.2 ^ 2)

private def polarBecNumDen : List Bool → ℤ × ℤ → ℤ × ℤ
  | [], p => p
  | b :: α, p => polarBecNumDen α (polarBecStepZ b p)

private lemma polarBecNumDen_snd_pos (α : List Bool) {a d : ℤ} (hd : 0 < d) :
    0 < (polarBecNumDen α (a, d)).2 := by
  induction α generalizing a d with
  | nil => exact hd
  | cons b α ih =>
    cases b <;> exact ih (sq_pos_of_pos hd)

private lemma polarBecNumDen_cast (α : List Bool) {a d : ℤ} (hd : d ≠ 0) :
    ((polarBecNumDen α (a, d)).1 : ℝ) / ((polarBecNumDen α (a, d)).2 : ℝ) =
      polarBecPoly α ((a : ℝ) / (d : ℝ)) := by
  induction α generalizing a d with
  | nil => simp [polarBecNumDen]
  | cons b α ih =>
    have hdsq : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    cases b with
    | false =>
      simp only [polarBecNumDen, polarBecStepZ, Bool.false_eq_true, ↓reduceIte,
        polarBecPoly_cons, polarBecStep_false]
      rw [ih hdsq]
      congr 1
      push_cast
      field_simp [hd]
      ring
    | true =>
      simp only [polarBecNumDen, polarBecStepZ, ↓reduceIte,
        polarBecPoly_cons, polarBecStep_true]
      rw [ih hdsq]
      congr 1
      push_cast
      ring

private lemma polarBecNumDen_lt {α γ : List Bool} {a d : ℤ} (hd : 0 < d)
    (hlt : (polarBecNumDen α (a, d)).1 * (polarBecNumDen γ (a, d)).2 <
      (polarBecNumDen γ (a, d)).1 * (polarBecNumDen α (a, d)).2) :
    polarBecPoly α ((a : ℝ) / (d : ℝ)) < polarBecPoly γ ((a : ℝ) / (d : ℝ)) := by
  rw [← polarBecNumDen_cast α hd.ne', ← polarBecNumDen_cast γ hd.ne']
  have h1 : (0 : ℝ) < ((polarBecNumDen α (a, d)).2 : ℝ) :=
    Int.cast_pos.mpr (polarBecNumDen_snd_pos α hd)
  have h2 : (0 : ℝ) < ((polarBecNumDen γ (a, d)).2 : ℝ) :=
    Int.cast_pos.mpr (polarBecNumDen_snd_pos γ hd)
  rw [div_lt_div_iff₀ h1 h2]
  exact_mod_cast hlt

private def n3CheckPoint (α γ : List Bool) (a d : ℤ) : Bool :=
  decide ((polarBecNumDen α (a, d)).1 * (polarBecNumDen γ (a, d)).2 <
    (polarBecNumDen γ (a, d)).1 * (polarBecNumDen α (a, d)).2)

private def polarStepList : List Bool → List (List Bool)
  | [] => []
  | b :: α =>
      (match b with
       | false =>
         (true :: α) :: (match α with | true :: α' => [true :: false :: α'] | _ => [])
       | true => []) ++
      (polarStepList α).map (b :: ·)

private lemma polarStepList_degraded {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    ∀ {α γ : List Bool}, γ ∈ polarStepList α →
      ChannelDegraded (polarChannel W α) (polarChannel W γ)
  | [], _ => by simp [polarStepList]
  | false :: α, γ => by
    simp only [polarStepList, List.mem_append, List.mem_cons, List.mem_map]
    rintro ((rfl | hswap) | ⟨γ', hmem, rfl⟩)
    · rw [polarChannel_cons_false, polarChannel_cons_true]
      exact polarChannel_degraded_mono α (polarUpChannel_degraded_polarDownChannel W)
    · cases α with
      | nil => simp at hswap
      | cons b α' =>
        cases b with
        | false => simp at hswap
        | true =>
          simp only [List.mem_singleton] at hswap
          subst hswap
          have h01 : false :: true :: α' = [false, true] ++ α' := rfl
          have h10 : true :: false :: α' = [true, false] ++ α' := rfl
          rw [h01, h10]
          exact channelDegraded_trans
            (channelEquiv_def _ _ ▸ polarChannel_append_equiv W [false, true] α').1
            (channelDegraded_trans
              (polarChannel_degraded_mono α' (polarUpDown_degraded_polarDownUp W))
              (channelEquiv_def _ _ ▸ polarChannel_append_equiv W [true, false] α').2)
    · rw [polarChannel_cons_false, polarChannel_cons_false]
      exact polarStepList_degraded (polarUpChannel W) hmem
  | true :: α, γ => by
    simp only [polarStepList, List.nil_append, List.mem_map]
    rintro ⟨γ', hmem, rfl⟩
    rw [polarChannel_cons_true, polarChannel_cons_true]
    exact polarStepList_degraded (polarDownChannel W) hmem

private def polarReach : ℕ → List Bool → List Bool → Bool
  | 0, α, γ => α == γ
  | fuel + 1, α, γ => α == γ || (polarStepList α).any (polarReach fuel · γ)

private lemma polarReach_degraded {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) (fuel : ℕ) :
    ∀ {α γ : List Bool}, polarReach fuel α γ = true →
      ChannelDegraded (polarChannel W α) (polarChannel W γ) := by
  induction fuel with
  | zero =>
    intro α γ h
    simp only [polarReach, beq_iff_eq] at h
    subst h
    exact channelDegraded_refl _
  | succ fuel ih =>
    intro α γ h
    simp only [polarReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨β, hstep, hreach⟩
    · exact channelDegraded_refl _
    · exact channelDegraded_trans (polarStepList_degraded W hstep) (ih hreach)

private lemma n3_bec_witness :
    ∀ a₀ a₁ a₂ c₀ c₁ c₂ : Bool,
      polarReach 4 [a₀, a₁, a₂] [c₀, c₁, c₂] = true ∨
        ([a₀, a₁, a₂] = [true, false, false] ∧ [c₀, c₁, c₂] = [false, true, true]) ∨
        n3CheckPoint [a₀, a₁, a₂] [c₀, c₁, c₂] 1 4 = true ∨
        n3CheckPoint [a₀, a₁, a₂] [c₀, c₁, c₂] 1 2 = true ∨
        n3CheckPoint [a₀, a₁, a₂] [c₀, c₁, c₂] 3 4 = true := by
  decide

private lemma not_polarChannelLE_of_gt {n : ℕ} {i j : Fin (2 ^ n)} (h : j < i) :
    ¬ PolarChannelLE n i j :=
  fun hpo ↦ absurd (le_of_polarChannelLE hpo) (not_le_of_gt h)

private lemma not_polarChannelLE_of_suffix_gt {n t : ℕ} {i j : Fin (2 ^ n)} (ht : t < n)
    (h : ((Finset.Ico t n).filter fun k ↦ j.1.testBit k = true).card <
      ((Finset.Ico t n).filter fun k ↦ i.1.testBit k = true).card) :
    ¬ PolarChannelLE n i j := by
  intro hpo
  have hle := polarChannelLE_iff_polarSuffixWeight_le.mp hpo t ht
  rw [polarSuffixWeight_def, polarSuffixWeight_def] at hle
  omega

/-- Remark (Section 2.1, $n = 3$): every BEC ordering at length $3$ holds universally by channel
degradation, except the incomparable pair `(100, 011)` (`(4, 3)` in `Fin 8`). -/
theorem remark_polarBecLE_three (α γ : List Bool) (hα : α.length = 3) (hγ : γ.length = 3) :
    (PolarBecLE α γ →
      (∀ {Y : Type*} (W : DiscreteChannel (ZMod 2) Y),
        ChannelDegraded (polarChannel W α) (polarChannel W γ)) ∨
      (α = [true, false, false] ∧ γ = [false, true, true])) ∧
      PolarBecLE [true, false, false] [false, true, true] ∧
      ¬ PolarChannelLE 3 4 3 ∧ ¬ PolarChannelLE 3 3 4 := by
  refine ⟨fun h ↦ ?_, ?_,
    not_polarChannelLE_of_gt (by decide),
    not_polarChannelLE_of_suffix_gt (t := 0) (by decide) (by decide)⟩
  · rw [polarBecLE_def] at h
    rcases α with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | α'⟩⟩⟩ <;> simp at hα
    rcases γ with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, _ | γ'⟩⟩⟩ <;> simp at hγ
    rcases n3_bec_witness a₀ a₁ a₂ c₀ c₁ c₂ with hreach | heq | h14 | h12 | h34
    · exact Or.inl fun W ↦ polarReach_degraded W 4 hreach
    · exact Or.inr heq
    · exfalso
      simp only [n3CheckPoint, decide_eq_true_eq] at h14
      have hlt := polarBecNumDen_lt (a := 1) (d := 4) (by norm_num) h14
      have hle : polarBecPoly [c₀, c₁, c₂] ((1 : ℤ) / (4 : ℤ) : ℝ) ≤
          polarBecPoly [a₀, a₁, a₂] ((1 : ℤ) / (4 : ℤ) : ℝ) :=
        h ((1 : ℤ) / (4 : ℤ)) (by norm_num) (by norm_num)
      linarith
    · exfalso
      simp only [n3CheckPoint, decide_eq_true_eq] at h12
      have hlt := polarBecNumDen_lt (a := 1) (d := 2) (by norm_num) h12
      have hle : polarBecPoly [c₀, c₁, c₂] ((1 : ℤ) / (2 : ℤ) : ℝ) ≤
          polarBecPoly [a₀, a₁, a₂] ((1 : ℤ) / (2 : ℤ) : ℝ) :=
        h ((1 : ℤ) / (2 : ℤ)) (by norm_num) (by norm_num)
      linarith
    · exfalso
      simp only [n3CheckPoint, decide_eq_true_eq] at h34
      have hlt := polarBecNumDen_lt (a := 3) (d := 4) (by norm_num) h34
      have hle : polarBecPoly [c₀, c₁, c₂] ((3 : ℤ) / (4 : ℤ) : ℝ) ≤
          polarBecPoly [a₀, a₁, a₂] ((3 : ℤ) / (4 : ℤ) : ℝ) :=
        h ((3 : ℤ) / (4 : ℤ)) (by norm_num) (by norm_num)
      linarith
  · change PolarBecLE (List.replicate 1 true ++ List.replicate 2 false)
      (List.replicate 1 false ++ List.replicate 2 true)
    rw [polarBecLE_one_rep_zero_rep_iff]
    norm_num

/-- Remark (Section 2.1, $n \ge 4$): `(1100, 1011)`, `(1010, 0111)`, `(1000, 0110)` for $n = 4$
and `(10010, 01111)` for $n = 5$ are incomparable under `PolarChannelLE`. -/
theorem remark_not_polarChannelLE_incomp_examples :
    (¬ PolarChannelLE 4 12 11 ∧ ¬ PolarChannelLE 4 11 12) ∧
      (¬ PolarChannelLE 4 10 7 ∧ ¬ PolarChannelLE 4 7 10) ∧
      (¬ PolarChannelLE 4 8 6 ∧ ¬ PolarChannelLE 4 6 8) ∧
      (¬ PolarChannelLE 5 18 15 ∧ ¬ PolarChannelLE 5 15 18) :=
  ⟨⟨not_polarChannelLE_of_gt (by decide),
    not_polarChannelLE_of_suffix_gt (t := 0) (by decide) (by decide)⟩,
   ⟨not_polarChannelLE_of_gt (by decide),
    not_polarChannelLE_of_suffix_gt (t := 0) (by decide) (by decide)⟩,
   ⟨not_polarChannelLE_of_gt (by decide),
    not_polarChannelLE_of_suffix_gt (t := 0) (by decide) (by decide)⟩,
   ⟨not_polarChannelLE_of_gt (by decide),
    not_polarChannelLE_of_suffix_gt (t := 0) (by decide) (by decide)⟩⟩

/-- The $\beta$-expansion weight $B(\alpha) := \sum_{i=1}^n \beta^{n-i} \alpha_i$
(Section 2.1, Definition). -/
def polarBetaWeight (β : ℝ) (α : List Bool) : ℝ :=
  ∑ i : Fin α.length, if α[i] then β ^ (α.length - 1 - i.1) else 0

/-- Definitional expansion of `polarBetaWeight`. -/
theorem polarBetaWeight_def (β : ℝ) (α : List Bool) :
    polarBetaWeight β α =
      ∑ i : Fin α.length, if α[i] then β ^ (α.length - 1 - i.1) else 0 :=
  (rfl)

/-- `polarBetaWeight` on the empty path equals `0`. -/
@[simp]
theorem polarBetaWeight_nil (β : ℝ) : polarBetaWeight β [] = 0 := by
  simp [polarBetaWeight_def]

/-- `polarBetaWeight` on a cons path `b :: α`. -/
@[simp]
theorem polarBetaWeight_cons (β : ℝ) (b : Bool) (α : List Bool) :
    polarBetaWeight β (b :: α) =
      (if b then β ^ α.length else 0) + polarBetaWeight β α := by
  simp only [polarBetaWeight_def, List.length_cons, Fin.getElem_fin]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_one_sub_one, Nat.sub_zero, List.getElem_cons_zero,
    Fin.val_succ, List.getElem_cons_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show α.length - (i.1 + 1) = α.length - 1 - i.1 by omega]

/-- `polarBetaWeight` on a concatenated path `α ++ γ`. -/
@[simp]
theorem polarBetaWeight_append (β : ℝ) (α γ : List Bool) :
    polarBetaWeight β (α ++ γ) =
      β ^ γ.length * polarBetaWeight β α + polarBetaWeight β γ := by
  induction α with
  | nil => simp
  | cons b α ih =>
    rw [List.cons_append, polarBetaWeight_cons, polarBetaWeight_cons, ih, List.length_append]
    cases b
    · simp
    · simp [pow_add]; ring

/-- The $\beta$-expansion partial order $\alpha \preceq_\beta \gamma$ iff $B(\alpha) \le B(\gamma)$
(Section 2.1, Definition). -/
def PolarBetaLE (β : ℝ) (α γ : List Bool) : Prop :=
  polarBetaWeight β α ≤ polarBetaWeight β γ

/-- Definitional expansion of `PolarBetaLE`. -/
theorem polarBetaLE_def (β : ℝ) (α γ : List Bool) :
    PolarBetaLE β α γ = (polarBetaWeight β α ≤ polarBetaWeight β γ) :=
  (rfl)

/-- Equivalence characterization of `PolarBetaLE`. -/
@[simp]
theorem polarBetaLE_iff (β : ℝ) (α γ : List Bool) :
    PolarBetaLE β α γ ↔ polarBetaWeight β α ≤ polarBetaWeight β γ :=
  Iff.rfl

/-! ### 3. Partial orders in BEC and BMSC partial orders $\preceq_Z, \preceq_P$ -/

/-- Proposition 2.3: equivalence of degradation, symmetric capacity, Bhattacharyya parameter, and
bit-error probability orderings on two binary erasure channels. -/
theorem prop_bec_equivalence {ε₁ ε₂ : ℝ} (h₁₀ : 0 ≤ ε₁) (h₁₁ : ε₁ ≤ 1)
    (h₂₀ : 0 ≤ ε₂) (h₂₁ : ε₂ ≤ 1) :
    List.TFAE
      [ChannelDegraded (becChannel ε₁ h₁₀ h₁₁) (becChannel ε₂ h₂₀ h₂₁),
       binarySymmetricCapacity (becChannel ε₁ h₁₀ h₁₁) ≤
         binarySymmetricCapacity (becChannel ε₂ h₂₀ h₂₁),
       bhattacharyyaCoeff (becChannel ε₂ h₂₀ h₂₁) 0 1 ≤
         bhattacharyyaCoeff (becChannel ε₁ h₁₀ h₁₁) 0 1,
       binaryErrorProb (becChannel ε₂ h₂₀ h₂₁) ≤
         binaryErrorProb (becChannel ε₁ h₁₀ h₁₁)] :=
  becChannel_tfae h₁₀ h₁₁ h₂₀ h₂₁

/-- Equations (305)–(309): consequences of $\alpha \preceq_{\mathrm{BEC}} \gamma$ for any initial
BEC $W = \mathrm{BEC}(\varepsilon)$. -/
theorem polarBecLE_consequences {α γ : List Bool} (h : PolarBecLE α γ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ChannelDegraded (polarChannel (becChannel ε hε0 hε1) α)
        (polarChannel (becChannel ε hε0 hε1) γ) ∧
      bhattacharyyaCoeff (polarChannel (becChannel ε hε0 hε1) γ) 0 1 ≤
        bhattacharyyaCoeff (polarChannel (becChannel ε hε0 hε1) α) 0 1 ∧
      binarySymmetricCapacity (polarChannel (becChannel ε hε0 hε1) α) ≤
        binarySymmetricCapacity (polarChannel (becChannel ε hε0 hε1) γ) ∧
      binaryErrorProb (polarChannel (becChannel ε hε0 hε1) γ) ≤
        binaryErrorProb (polarChannel (becChannel ε hε0 hε1) α) := by
  have hdeg := polarBecLE_iff_polarChannel_degraded.mp h hε0 hε1
  have hq := prop_quantities_under_degradation hdeg
  exact ⟨hdeg, hq.2.2, hq.1, hq.2.1⟩

/-- Proposition 2.4(1) (`\label{BEC res}`): $01\,0^k\,10 \preceq_{\mathrm{BEC}} 10\,0^k\,01$. -/
theorem prop_bec_res_asymmetric (k : ℕ) :
    PolarBecLE ([false, true] ++ List.replicate k false ++ [true, false])
      ([true, false] ++ List.replicate k false ++ [false, true]) :=
  polarBecLE_zero_one_rep_zero_one_zero k

/-- Proposition 2.4(2) (`\label{BEC res}`):
$1^m 0^n \preceq_{\mathrm{BEC}} 0^m 1^n \iff (1 - 1/2^{2^m})^{2^n} \le 1/2$. -/
theorem prop_bec_res_block_power (m n : ℕ) :
    PolarBecLE (List.replicate m true ++ List.replicate n false)
      (List.replicate m false ++ List.replicate n true) ↔
      (1 - (1 / 2 : ℝ) ^ (2 ^ m)) ^ (2 ^ n) ≤ 1 / 2 :=
  polarBecLE_one_rep_zero_rep_iff m n

/-- Channel-level Bhattacharyya order $W \preceq_Z Q$ iff $Z(W) \ge Z(Q)$ (Definition 3.1). -/
def PolarZChannelLE {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (ZMod 2) Y₁) (Q : DiscreteChannel (ZMod 2) Y₂) : Prop :=
  bhattacharyyaCoeff Q 0 1 ≤ bhattacharyyaCoeff W 0 1

/-- Definitional expansion of `PolarZChannelLE`. -/
theorem polarZChannelLE_def {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (ZMod 2) Y₁) (Q : DiscreteChannel (ZMod 2) Y₂) :
    PolarZChannelLE W Q = (bhattacharyyaCoeff Q 0 1 ≤ bhattacharyyaCoeff W 0 1) :=
  (rfl)

/-- Equivalence characterization of `PolarZChannelLE`. -/
@[simp]
theorem polarZChannelLE_iff {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (ZMod 2) Y₁) (Q : DiscreteChannel (ZMod 2) Y₂) :
    PolarZChannelLE W Q ↔ bhattacharyyaCoeff Q 0 1 ≤ bhattacharyyaCoeff W 0 1 :=
  Iff.rfl

/-- Channel-level bit-error order $W \preceq_P Q$ iff $P_e(W) \ge P_e(Q)$ (Definition 3.1). -/
def PolarPChannelLE {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (ZMod 2) Y₁) (Q : DiscreteChannel (ZMod 2) Y₂) : Prop :=
  binaryErrorProb Q ≤ binaryErrorProb W

/-- Definitional expansion of `PolarPChannelLE`. -/
theorem polarPChannelLE_def {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (ZMod 2) Y₁) (Q : DiscreteChannel (ZMod 2) Y₂) :
    PolarPChannelLE W Q = (binaryErrorProb Q ≤ binaryErrorProb W) :=
  (rfl)

/-- Equivalence characterization of `PolarPChannelLE`. -/
@[simp]
theorem polarPChannelLE_iff {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (ZMod 2) Y₁) (Q : DiscreteChannel (ZMod 2) Y₂) :
    PolarPChannelLE W Q ↔ binaryErrorProb Q ≤ binaryErrorProb W :=
  Iff.rfl

/-- Path-level Bhattacharyya partial order $\alpha \preceq_Z \gamma$: $W^\alpha \preceq_Z W^\gamma$
for every BMSC `W` with output alphabet in `Type u` (Definition 3.1). -/
def PolarZLE.{u} (α γ : List Bool) : Prop :=
  ∀ {Y : Type u} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y),
    IsBMSC W → PolarZChannelLE (polarChannel W α) (polarChannel W γ)

/-- Definitional expansion of `PolarZLE`. -/
theorem polarZLE_def.{u} (α γ : List Bool) :
    PolarZLE.{u} α γ =
      (∀ {Y : Type u} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y),
        IsBMSC W → PolarZChannelLE (polarChannel W α) (polarChannel W γ)) :=
  (rfl)

/-- Equivalence characterization of `PolarZLE`. -/
theorem polarZLE_iff.{u} (α γ : List Bool) :
    PolarZLE.{u} α γ ↔
      ∀ {Y : Type u} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y),
        IsBMSC W → bhattacharyyaCoeff (polarChannel W γ) 0 1 ≤
          bhattacharyyaCoeff (polarChannel W α) 0 1 :=
  Iff.rfl

/-- Reflexivity of `PolarZLE`. -/
@[refl, simp]
theorem polarZLE_refl.{u} (α : List Bool) : PolarZLE.{u} α α :=
  fun _ _ ↦ le_rfl

/-- Transitivity of `PolarZLE`. -/
theorem polarZLE_trans.{u} {α β γ : List Bool}
    (h₁ : PolarZLE.{u} α β) (h₂ : PolarZLE.{u} β γ) : PolarZLE.{u} α γ :=
  fun W hW ↦ (h₂ W hW).trans (h₁ W hW)

/-- Path-level bit-error partial order $\alpha \preceq_P \gamma$: $W^\alpha \preceq_P W^\gamma$
for every BMSC `W` with output alphabet in `Type u` (Definition 3.1). -/
def PolarPLE.{u} (α γ : List Bool) : Prop :=
  ∀ {Y : Type u} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y),
    IsBMSC W → PolarPChannelLE (polarChannel W α) (polarChannel W γ)

/-- Definitional expansion of `PolarPLE`. -/
theorem polarPLE_def.{u} (α γ : List Bool) :
    PolarPLE.{u} α γ =
      (∀ {Y : Type u} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y),
        IsBMSC W → PolarPChannelLE (polarChannel W α) (polarChannel W γ)) :=
  (rfl)

/-- Equivalence characterization of `PolarPLE`. -/
theorem polarPLE_iff.{u} (α γ : List Bool) :
    PolarPLE.{u} α γ ↔
      ∀ {Y : Type u} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y),
        IsBMSC W → binaryErrorProb (polarChannel W γ) ≤ binaryErrorProb (polarChannel W α) :=
  Iff.rfl

/-- Reflexivity of `PolarPLE`. -/
@[refl, simp]
theorem polarPLE_refl.{u} (α : List Bool) : PolarPLE.{u} α α :=
  fun _ _ ↦ le_rfl

/-- Transitivity of `PolarPLE`. -/
theorem polarPLE_trans.{u} {α β γ : List Bool}
    (h₁ : PolarPLE.{u} α β) (h₂ : PolarPLE.{u} β γ) : PolarPLE.{u} α γ :=
  fun W hW ↦ (h₂ W hW).trans (h₁ W hW)

/-- Universal BMSC stochastic degradation ordering $\alpha \preceq \gamma$:
$W^\alpha \preceq W^\gamma$ for every BMSC `W` with output alphabet in `Type u`. -/
def PolarDegradedLE.{u} (α γ : List Bool) : Prop :=
  ∀ {Y : Type u} (W : DiscreteChannel (ZMod 2) Y),
    IsBMSC W → ChannelDegraded (polarChannel W α) (polarChannel W γ)

/-- Definitional expansion of `PolarDegradedLE`. -/
theorem polarDegradedLE_def.{u} (α γ : List Bool) :
    PolarDegradedLE.{u} α γ =
      (∀ {Y : Type u} (W : DiscreteChannel (ZMod 2) Y),
        IsBMSC W → ChannelDegraded (polarChannel W α) (polarChannel W γ)) :=
  (rfl)

/-- Reflexivity of `PolarDegradedLE`. -/
@[refl, simp]
theorem polarDegradedLE_refl.{u} (α : List Bool) : PolarDegradedLE.{u} α α :=
  fun _ _ ↦ channelDegraded_refl _

/-- Transitivity of `PolarDegradedLE`. -/
theorem polarDegradedLE_trans.{u} {α β γ : List Bool}
    (h₁ : PolarDegradedLE.{u} α β) (h₂ : PolarDegradedLE.{u} β γ) : PolarDegradedLE.{u} α γ :=
  fun W hW ↦ channelDegraded_trans (h₁ W hW) (h₂ W hW)

/-- Universal BMSC channel degradation $\alpha \preceq \gamma$ implies $\alpha \preceq_Z \gamma$. -/
theorem polarZLE_of_polarDegradedLE.{u} {α γ : List Bool} (h : PolarDegradedLE.{u} α γ) :
    PolarZLE.{u} α γ :=
  fun W hW ↦ bhattacharyyaCoeff_le_of_channelDegraded (h W hW) 0 1

/-- Universal BMSC channel degradation $\alpha \preceq \gamma$ implies $\alpha \preceq_P \gamma$. -/
theorem polarPLE_of_polarDegradedLE.{u} {α γ : List Bool} (h : PolarDegradedLE.{u} α γ) :
    PolarPLE.{u} α γ :=
  fun W hW ↦ binaryErrorProb_le_of_channelDegraded (h W hW)

private def uliftBecChannel.{u} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DiscreteChannel (ZMod 2) (ULift.{u} (Option (ZMod 2))) :=
  fun x ↦ (becChannel ε hε0 hε1 x).map Equiv.ulift.symm

private lemma isBMSC_uliftBecChannel.{u} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsBMSC (uliftBecChannel.{u} ε hε0 hε1) :=
  isBMSC_of_map_equiv (isBMSC_becChannel ε hε0 hε1) Equiv.ulift.symm

private lemma uliftBecChannel_equiv.{u} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ChannelEquiv (uliftBecChannel.{u} ε hε0 hε1) (becChannel ε hε0 hε1) := by
  rw [channelEquiv_def]
  refine ⟨channelDegraded_of_map Equiv.ulift.symm (fun _ ↦ rfl),
    channelDegraded_of_map Equiv.ulift fun x ↦ ?_⟩
  simp only [uliftBecChannel, PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]

private lemma bhattacharyyaCoeff_polarChannel_uliftBec.{u} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (α : List Bool) :
    bhattacharyyaCoeff (polarChannel (uliftBecChannel.{u} ε hε0 hε1) α) 0 1 =
      polarBecPoly α ε := by
  have heq := uliftBecChannel_equiv.{u} ε hε0 hε1
  rw [channelEquiv_def] at heq
  have h1 := bhattacharyyaCoeff_le_of_channelDegraded (polarChannel_degraded_mono α heq.1) 0 1
  have h2 := bhattacharyyaCoeff_le_of_channelDegraded (polarChannel_degraded_mono α heq.2) 0 1
  rw [bhattacharyyaCoeff_polarChannel_becChannel] at h1 h2
  exact le_antisymm h2 h1

private lemma binaryErrorProb_polarChannel_uliftBec.{u} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (α : List Bool) :
    binaryErrorProb (polarChannel (uliftBecChannel.{u} ε hε0 hε1) α) =
      polarBecPoly α ε / 2 := by
  have heq := uliftBecChannel_equiv.{u} ε hε0 hε1
  rw [channelEquiv_def] at heq
  have h1 := binaryErrorProb_le_of_channelDegraded (polarChannel_degraded_mono α heq.1)
  have h2 := binaryErrorProb_le_of_channelDegraded (polarChannel_degraded_mono α heq.2)
  rw [binaryErrorProb_polarChannel_becChannel] at h1 h2
  exact le_antisymm h2 h1

/-- Equation (358)–(359): $\alpha \preceq_Z \gamma \implies \alpha \preceq_{\mathrm{BEC}} \gamma$.
-/
theorem polarBecLE_of_polarZLE.{u} {α γ : List Bool} (h : PolarZLE.{u} α γ) :
    PolarBecLE α γ := by
  rw [polarBecLE_def]
  intro x hx0 hx1
  have hz := h (uliftBecChannel.{u} x hx0 hx1) (isBMSC_uliftBecChannel.{u} x hx0 hx1)
  rw [polarZChannelLE_iff, bhattacharyyaCoeff_polarChannel_uliftBec,
    bhattacharyyaCoeff_polarChannel_uliftBec] at hz
  exact hz

/-- Equation (362)–(363): $\alpha \preceq_P \gamma \implies \alpha \preceq_{\mathrm{BEC}} \gamma$.
-/
theorem polarBecLE_of_polarPLE.{u} {α γ : List Bool} (h : PolarPLE.{u} α γ) :
    PolarBecLE α γ := by
  rw [polarBecLE_def]
  intro x hx0 hx1
  have hp := h (uliftBecChannel.{u} x hx0 hx1) (isBMSC_uliftBecChannel.{u} x hx0 hx1)
  rw [polarPChannelLE_iff, binaryErrorProb_polarChannel_uliftBec,
    binaryErrorProb_polarChannel_uliftBec] at hp
  linarith

/-! ### 4. Doubled bit-error probability $T(W)$ and single-step inequalities -/

/-- Doubled bit-error probability $T(W) := 2 P_e(W)$ (Section 3.1). -/
def twiceErrorProb {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) : ℝ :=
  2 * binaryErrorProb W

/-- Definitional expansion of `twiceErrorProb`. -/
theorem twiceErrorProb_def {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    twiceErrorProb W = 2 * binaryErrorProb W :=
  (rfl)

/-- Nonnegativity of `twiceErrorProb W`. -/
theorem twiceErrorProb_nonneg {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    0 ≤ twiceErrorProb W :=
  mul_nonneg (by norm_num) (binaryErrorProb_nonneg W)

/-- `twiceErrorProb W ≤ 1`. -/
theorem twiceErrorProb_le_one {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    twiceErrorProb W ≤ 1 := by
  rw [twiceErrorProb_def]
  linarith [binaryErrorProb_le_half W]

/-- `twiceErrorProb` decreases under stochastic degradation: $W \preceq Q \implies T(Q) \le T(W)$.
-/
theorem twiceErrorProb_le_of_channelDegraded {Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (ZMod 2) Y₁} {Q : DiscreteChannel (ZMod 2) Y₂}
    (h : ChannelDegraded W Q) :
    twiceErrorProb Q ≤ twiceErrorProb W := by
  rw [twiceErrorProb_def, twiceErrorProb_def]
  linarith [binaryErrorProb_le_of_channelDegraded h]

/-- Path-level characterization of `PolarPLE` in terms of `twiceErrorProb`:
$\alpha \preceq_P \gamma \iff \forall W\text{ BMSC},\ T(W^\alpha) \ge T(W^\gamma)$. -/
theorem polarPLE_iff_twiceErrorProb.{u} (α γ : List Bool) :
    PolarPLE.{u} α γ ↔
      ∀ {Y : Type u} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y),
        IsBMSC W → twiceErrorProb (polarChannel W γ) ≤ twiceErrorProb (polarChannel W α) := by
  rw [polarPLE_iff]
  constructor <;> intro h Y _ W hW
  · rw [twiceErrorProb_def, twiceErrorProb_def]
    linarith [h W hW]
  · have ht := h W hW
    rw [twiceErrorProb_def, twiceErrorProb_def] at ht
    linarith

/-- Proposition 3.1 (`\label{bound functions}`):
$L_0(Z(W)) \le Z(W^0) \le Z_0(Z(W))$ and $Z(W^1) = Z_1(Z(W))$. -/
theorem prop_bound_functions {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    polarBhattacharyyaLower (bhattacharyyaCoeff W 0 1) ≤
        bhattacharyyaCoeff (polarUpChannel W) 0 1 ∧
      bhattacharyyaCoeff (polarUpChannel W) 0 1 ≤
        polarBecStep false (bhattacharyyaCoeff W 0 1) ∧
      bhattacharyyaCoeff (polarDownChannel W) 0 1 =
        polarBecStep true (bhattacharyyaCoeff W 0 1) := by
  refine ⟨polarBhattacharyyaLower_le_polarUpChannel W, ?_, ?_⟩
  · have h := bhattacharyyaCoeff_polarUpChannel_le W
    rw [polarBecStep_false]
    linarith
  · rw [bhattacharyyaCoeff_polarDownChannel, polarBecStep_true]

/-- Equation (418): $P_e(W^0) = 2 P_e(W) - 2 P_e(W)^2$. -/
theorem eq_errorProb_polarUp {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    binaryErrorProb (polarUpChannel W) = 2 * binaryErrorProb W - 2 * binaryErrorProb W ^ 2 :=
  binaryErrorProb_polarUpChannel W

/-- Equation (421): $2 P_e(W)^2 \le P_e(W^1) \le \frac{1}{2} Z(W)^2$. -/
theorem eq_errorProb_polarDown_bounds {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    2 * binaryErrorProb W ^ 2 ≤ binaryErrorProb (polarDownChannel W) ∧
      binaryErrorProb (polarDownChannel W) ≤ (1 / 2 : ℝ) * bhattacharyyaCoeff W 0 1 ^ 2 :=
  ⟨binaryErrorProb_polarDownChannel_ge W, binaryErrorProb_polarDownChannel_le W⟩

/-- Equation (425): $1 - \sqrt{1 - Z(W)^2} \le 2 P_e(W) \le Z(W)$. -/
theorem eq_bhatt_and_errorProb {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    1 - Real.sqrt (1 - bhattacharyyaCoeff W 0 1 ^ 2) ≤ twiceErrorProb W ∧
      twiceErrorProb W ≤ bhattacharyyaCoeff W 0 1 :=
  ⟨one_sub_sqrt_le_two_mul_binaryErrorProb W, two_mul_binaryErrorProb_le_bhattacharyyaCoeff W⟩

/-- Exact formula for $T(W^0) = Z_0(T(W))$. -/
theorem twiceErrorProb_polarUpChannel {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod 2) Y) :
    twiceErrorProb (polarUpChannel W) = polarBecStep false (twiceErrorProb W) := by
  rw [twiceErrorProb_def, twiceErrorProb_def, binaryErrorProb_polarUpChannel, polarBecStep_false]
  ring

/-- Lower bound $Z_1(T(W)) \le T(W^1)$. -/
theorem twiceErrorProb_polarDownChannel_ge {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    polarBecStep true (twiceErrorProb W) ≤ twiceErrorProb (polarDownChannel W) := by
  rw [twiceErrorProb_def, twiceErrorProb_def, polarBecStep_true]
  linarith [binaryErrorProb_polarDownChannel_ge W]

/-- Upper bound $T(W^1) \le Z(W)^2$. -/
theorem twiceErrorProb_polarDownChannel_le {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    twiceErrorProb (polarDownChannel W) ≤ bhattacharyyaCoeff W 0 1 ^ 2 := by
  rw [twiceErrorProb_def]
  linarith [binaryErrorProb_polarDownChannel_le W]

/-- Upper bound $Z_\alpha(Z(W))$ for $Z(W^\alpha)$ on arbitrary channels. -/
theorem bhattacharyyaCoeff_polarChannel_le_polarBecPoly {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α : List Bool) :
    bhattacharyyaCoeff (polarChannel W α) 0 1 ≤
      polarBecPoly α (bhattacharyyaCoeff W 0 1) := by
  induction α generalizing Y W with
  | nil => rw [polarChannel_nil, polarBecPoly_nil]; exact le_rfl
  | cons b α ih =>
    cases b with
    | false =>
      rw [polarChannel_cons_false, polarBecPoly_cons]
      have h1 := ih (polarUpChannel W)
      have hstep := (prop_bound_functions W).2.1
      have hmono := polarBecPoly_mono α (bhattacharyyaCoeff_nonneg _ 0 1) hstep
        (polarBecStep_le_one false (bhattacharyyaCoeff_nonneg W 0 1)
          (bhattacharyyaCoeff_le_one W 0 1))
      exact h1.trans hmono
    | true =>
      rw [polarChannel_cons_true, polarBecPoly_cons]
      have h1 := ih (polarDownChannel W)
      rwa [(prop_bound_functions W).2.2] at h1

/-! ### 5. Iterated lower Bhattacharyya bound $L_0^{(k)}$ (Lemma 3.1) -/

/-- Iterated lower Bhattacharyya function $L_0^{(k)}(x) := \sqrt{1 - (1 - x^2)^{2^k}}$
(Lemma 3.1, Eq. (454)). -/
def polarBhattacharyyaLowerIter (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (1 - (1 - x ^ 2) ^ (2 ^ k))

/-- Definitional expansion of `polarBhattacharyyaLowerIter`. -/
theorem polarBhattacharyyaLowerIter_def (k : ℕ) (x : ℝ) :
    polarBhattacharyyaLowerIter k x = Real.sqrt (1 - (1 - x ^ 2) ^ (2 ^ k)) :=
  (rfl)

/-- For $0 \le x$, $L_0^{(0)}(x) = x$. -/
theorem polarBhattacharyyaLowerIter_zero {x : ℝ} (hx0 : 0 ≤ x) :
    polarBhattacharyyaLowerIter 0 x = x := by
  rw [polarBhattacharyyaLowerIter_def, pow_zero, pow_one, sub_sub_cancel, Real.sqrt_sq hx0]

/-- For $0 \le x \le 1$, $L_0^{(1)}(x) = L_0(x)$. -/
theorem polarBhattacharyyaLowerIter_one {x : ℝ} (hx0 : 0 ≤ x) :
    polarBhattacharyyaLowerIter 1 x = polarBhattacharyyaLower x := by
  rw [polarBhattacharyyaLowerIter_def, polarBhattacharyyaLower_def]
  have hid : 1 - (1 - x ^ 2) ^ (2 ^ 1) = x ^ 2 * (2 - x ^ 2) := by ring
  rw [hid, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0]

/-- Lemma 3.1 (iteration law): $L_0^{[k]}(x) = L_0^{(k)}(x)$ on $[0, 1]$. -/
theorem polarBhattacharyyaLowerIter_iterate (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Nat.iterate polarBhattacharyyaLower k x = polarBhattacharyyaLowerIter k x := by
  induction k with
  | zero => exact (polarBhattacharyyaLowerIter_zero hx0).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, polarBhattacharyyaLowerIter_def,
      polarBhattacharyyaLower_def]
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hpow1 : (1 - x ^ 2) ^ (2 ^ k) ≤ 1 := pow_le_one₀ h1x (by nlinarith)
    have hsub : 0 ≤ 1 - (1 - x ^ 2) ^ (2 ^ k) := sub_nonneg.mpr hpow1
    rw [Real.sq_sqrt hsub, ← Real.sqrt_mul hsub, polarBhattacharyyaLowerIter_def]
    congr 1
    have hp : (1 - x ^ 2) ^ (2 ^ (k + 1)) = ((1 - x ^ 2) ^ (2 ^ k)) ^ 2 := by
      have hk : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [hk, pow_mul]
    rw [hp]
    ring

/-- Lemma 3.1 (composition law, Eqs. (462)–(463)):
$L_0^{(k)}(L_0^{(l)}(x)) = L_0^{(k + l)}(x)$ for $x \in [0, 1]$ and $k, l \in \mathbb{N}$. -/
theorem polarBhattacharyyaLowerIter_comp (k l : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    polarBhattacharyyaLowerIter k (polarBhattacharyyaLowerIter l x) =
      polarBhattacharyyaLowerIter (k + l) x := by
  have hl0 : 0 ≤ polarBhattacharyyaLowerIter l x := by
    rw [polarBhattacharyyaLowerIter_def]; exact Real.sqrt_nonneg _
  have hl1 : polarBhattacharyyaLowerIter l x ≤ 1 := by
    rw [polarBhattacharyyaLowerIter_def]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have : 0 ≤ (1 - x ^ 2) ^ (2 ^ l) := pow_nonneg (by nlinarith) _
    linarith
  rw [← polarBhattacharyyaLowerIter_iterate k hl0 hl1,
    ← polarBhattacharyyaLowerIter_iterate l hx0 hx1,
    ← Function.iterate_add_apply,
    polarBhattacharyyaLowerIter_iterate (k + l) hx0 hx1]

/-- Equation (1041): $L_0^{(k)}(x) = \sqrt{Z_{0^k}(x^2)}$ for all $x \in \mathbb{R}$ and
$k \in \mathbb{N}$. -/
theorem polarBhattacharyyaLowerIter_eq_sqrt_polarBecPoly (k : ℕ) (x : ℝ) :
    polarBhattacharyyaLowerIter k x =
      Real.sqrt (polarBecPoly (List.replicate k false) (x ^ 2)) := by
  rw [polarBhattacharyyaLowerIter_def, polarBecPoly_replicate_false]

/-- Monotonicity of $L_0^{(k)}$ on $[0, 1]$. -/
theorem polarBhattacharyyaLowerIter_mono (k : ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    polarBhattacharyyaLowerIter k x ≤ polarBhattacharyyaLowerIter k y := by
  have hx1 : x ≤ 1 := hxy.trans hy1
  have hy0 : 0 ≤ y := hx0.trans hxy
  rw [← polarBhattacharyyaLowerIter_iterate k hx0 hx1,
    ← polarBhattacharyyaLowerIter_iterate k hy0 hy1]
  induction k with
  | zero => exact hxy
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hnkx : 0 ≤ Nat.iterate polarBhattacharyyaLower k x := by
      rw [polarBhattacharyyaLowerIter_iterate k hx0 hx1, polarBhattacharyyaLowerIter_def]
      exact Real.sqrt_nonneg _
    have hnky : Nat.iterate polarBhattacharyyaLower k y ≤ 1 := by
      rw [polarBhattacharyyaLowerIter_iterate k hy0 hy1, polarBhattacharyyaLowerIter_def]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have : 0 ≤ (1 - y ^ 2) ^ (2 ^ k) := pow_nonneg (by nlinarith) _
      linarith
    exact polarBhattacharyyaLower_mono hnkx ih hnky

/-- Lower bound $L_0^{(k)}(Z(W)) \le Z(W^{0^k})$ for every binary-input channel `W`. -/
theorem polarBhattacharyyaLowerIter_le_polarChannel_replicate_false {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (k : ℕ) :
    polarBhattacharyyaLowerIter k (bhattacharyyaCoeff W 0 1) ≤
      bhattacharyyaCoeff (polarChannel W (List.replicate k false)) 0 1 := by
  rw [← polarBhattacharyyaLowerIter_iterate k (bhattacharyyaCoeff_nonneg W 0 1)
    (bhattacharyyaCoeff_le_one W 0 1)]
  induction k generalizing Y W with
  | zero =>
    simp only [Function.iterate_zero_apply, List.replicate_zero, polarChannel_nil]
    exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ, polarChannel_cons_false]
    have hstep := polarBhattacharyyaLower_le_polarUpChannel W
    have hmono : Nat.iterate polarBhattacharyyaLower k
        (polarBhattacharyyaLower (bhattacharyyaCoeff W 0 1)) ≤
        Nat.iterate polarBhattacharyyaLower k (bhattacharyyaCoeff (polarUpChannel W) 0 1) := by
      rw [polarBhattacharyyaLowerIter_iterate k
            (polarBhattacharyyaLower_nonneg (bhattacharyyaCoeff_nonneg W 0 1))
            (polarBhattacharyyaLower_le_one (bhattacharyyaCoeff_nonneg W 0 1)
              (bhattacharyyaCoeff_le_one W 0 1)),
          polarBhattacharyyaLowerIter_iterate k (bhattacharyyaCoeff_nonneg _ 0 1)
            (bhattacharyyaCoeff_le_one _ 0 1)]
      exact polarBhattacharyyaLowerIter_mono k
        (polarBhattacharyyaLower_nonneg (bhattacharyyaCoeff_nonneg W 0 1)) hstep
        (bhattacharyyaCoeff_le_one _ 0 1)
    exact hmono.trans (ih (polarUpChannel W))

end Papers.arxiv_2404_06736

end
