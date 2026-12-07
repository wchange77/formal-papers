module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamar Hibatallah Baghdadi, Kawther Guoual
   Belhamidi, Sara Belhadj, Aissa Boulmerka, Nadir Farhi, "Hierarchical Reinforcement Learning
   for Neural Network Compression (HiReLC): Pruning and Quantization", arXiv:2606.26002 (v1),
   https://arxiv.org/abs/2606.26002v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26002.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# HiReLC Structured Pruning, Mixed-Precision Quantization, Voting, and CR Bounds

Deterministic compression primitives, ensemble voting and online softmax weight properties, and
compression-ratio bounds and target feasibility characterizations of `arXiv:2606.26002v1`
(*Hierarchical Reinforcement Learning for Neural Network Compression (HiReLC): Pruning and
Quantization*), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_26002.card_joint_assignment_space`, `KernelTensor`, `channelImportance`,
  `descendingRank`, `pruningMask`, `applyChannelMask`, `pruneKernel`: assignment scaling and
  $\ell_2$-norm channel pruning with cardinality, dominance, and idempotence.
* `Papers.arxiv_2606_26002.intQuantMax`, `maxAbsChannel`, `maxAbsTensor`, `intQuantScale`,
  `channelQuantScale`, `quantizeScalarSymmetric`, `realSign`, `quantizeScalarSignMag`,
  `compressKernel`, `compressNetwork`: mixed-precision quantizers and error bounds.
* `Papers.arxiv_2606_26002.consensusCoord_mem_Icc`, `softmaxAgentWeight_pos`,
  `sum_softmaxAgentWeight`, `softmaxAgentWeight_le_iff`, `softmaxAgentWeight_const`,
  `globalRetainedFraction_eq_double_sum`, `compressionRatio_mem_Icc`,
  `exists_decoded_compressionRatio_ge_iff`: voting, softmax weights, and CR bounds.

## Source correspondence

* Sections 3.1, 3.4, 3.5 (`main.tex:261-360, 464-516, 712-893`) and Appendix A.3
  (`main.tex:1533-1611`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_26002

/-! ### Joint Configuration Space Scaling -/

/-- Exact cardinality $|B|^{K_{\mathrm{tot}}} |R|^{K_{\mathrm{tot}}} |T|^{K_{\mathrm{tot}}}
|M|^{K_{\mathrm{tot}}}$ of the joint per-kernel decision space across `arch`. -/
theorem card_joint_assignment_space (arch : BlockArchitecture)
    {B R T M : Type*} [Fintype B] [Fintype R] [Fintype T] [Fintype M] :
    Fintype.card (∀ i : Fin arch.numBlocks, Fin (arch.numKernels i) → B × R × T × M) =
      Fintype.card B ^ arch.totalKernels * Fintype.card R ^ arch.totalKernels *
        Fintype.card T ^ arch.totalKernels * Fintype.card M ^ arch.totalKernels := by
  rw [Fintype.card_pi]; simp only [Fintype.card_pi_const, Fintype.card_prod]
  rw [Finset.prod_pow_eq_pow_sum, ← BlockArchitecture.totalKernels_apply]
  simp only [mul_pow]; ring

/-! ### Structured Output-Channel Pruning -/

/-- Weight tensor of a parametric kernel with `cOut` output channels in `EuclideanSpace ℝ`. -/
abbrev KernelTensor (cOut cIn : ℕ) : Type := Fin cOut → EuclideanSpace ℝ (Fin cIn)

/-- Output-channel $\ell_2$-norm importance score $\eta_j = \|\mathbf{W}_j\|_2$. -/
noncomputable def channelImportance {cOut cIn : ℕ} (W : KernelTensor cOut cIn)
    (j : Fin cOut) : ℝ := ‖W j‖
@[simp] theorem channelImportance_apply {cOut cIn : ℕ} (W : KernelTensor cOut cIn)
    (j : Fin cOut) : channelImportance W j = ‖W j‖ := by rfl

/-- Deterministic 1-based descending rank $\mathrm{rank}_{\downarrow}(\eta_j) \in \{1, \dots,
C_{\mathrm{out}}\}$ of channel $j$, breaking ties by smaller channel index. -/
noncomputable def descendingRank {cOut : ℕ} (η : Fin cOut → ℝ) (j : Fin cOut) : ℕ :=
  1 + Set.ncard {j' : Fin cOut | η j < η j' ∨ (η j = η j' ∧ j' < j)}
@[simp] theorem descendingRank_apply {cOut : ℕ} (η : Fin cOut → ℝ) (j : Fin cOut) :
    descendingRank η j =
      1 + Set.ncard {j' : Fin cOut | η j < η j' ∨ (η j = η j' ∧ j' < j)} := by rfl

private def rankPrec {cOut : ℕ} (η : Fin cOut → ℝ) (j' j : Fin cOut) : Prop :=
  η j < η j' ∨ (η j = η j' ∧ j' < j)
private theorem rankPrec_irrefl {cOut : ℕ} (η : Fin cOut → ℝ) (j : Fin cOut) :
    ¬ rankPrec η j j := by rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
private theorem rankPrec_trans {cOut : ℕ} {η : Fin cOut → ℝ} {j₁ j₂ j₃ : Fin cOut}
    (h₁₂ : rankPrec η j₁ j₂) (h₂₃ : rankPrec η j₂ j₃) : rankPrec η j₁ j₃ := by
  rcases h₁₂ with h₁₂ | ⟨heq₁₂, hlt₁₂⟩ <;> rcases h₂₃ with h₂₃ | ⟨heq₂₃, hlt₂₃⟩
  · exact Or.inl (lt_trans h₂₃ h₁₂)
  · exact Or.inl (heq₂₃ ▸ h₁₂)
  · exact Or.inl (heq₁₂.symm ▸ h₂₃)
  · exact Or.inr ⟨heq₂₃.trans heq₁₂, lt_trans hlt₁₂ hlt₂₃⟩
private theorem descendingRank_lt_of_rankPrec {cOut : ℕ} {η : Fin cOut → ℝ} {j₁ j₂ : Fin cOut}
    (h : rankPrec η j₁ j₂) : descendingRank η j₁ < descendingRank η j₂ := by
  simp only [descendingRank_apply]
  have hsub : {j' : Fin cOut | rankPrec η j' j₁} ⊂ {j' : Fin cOut | rankPrec η j' j₂} := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun j' hj' ↦ rankPrec_trans hj' h, fun heq ↦ ?_⟩
    have hj₁ : j₁ ∈ {j' : Fin cOut | rankPrec η j' j₂} := h
    rw [← heq] at hj₁; exact rankPrec_irrefl η j₁ hj₁
  exact Nat.add_lt_add_left (Set.ncard_lt_ncard hsub (Set.toFinite _)) 1

/-- Every channel's descending rank lies in $\{1, \dots, C_{\mathrm{out}}\}$. -/
theorem descendingRank_mem_Icc {cOut : ℕ} (η : Fin cOut → ℝ) (j : Fin cOut) :
    1 ≤ descendingRank η j ∧ descendingRank η j ≤ cOut := by
  rw [descendingRank_apply]; refine ⟨Nat.le_add_right 1 _, ?_⟩
  let S : Set (Fin cOut) := {j' : Fin cOut | rankPrec η j' j}
  have hle := Set.ncard_le_ncard (Set.subset_univ (insert j S)) (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (rankPrec_irrefl η j) (Set.toFinite _),
    Set.ncard_univ, Nat.card_fin] at hle
  change 1 + S.ncard ≤ cOut; omega

/-- Deterministic tie-broken descending rank is injective on `Fin cOut`. -/
theorem descendingRank_injective {cOut : ℕ} (η : Fin cOut → ℝ) :
    Function.Injective (descendingRank η) := by
  intro j₁ j₂ heq; by_contra hne
  rcases lt_trichotomy (η j₁) (η j₂) with hlt | hval | hgt
  · exact absurd heq (ne_of_gt (descendingRank_lt_of_rankPrec (Or.inl hlt)))
  · rcases lt_trichotomy j₁ j₂ with hjlt | hjeq | hjgt
    · exact absurd heq (ne_of_lt (descendingRank_lt_of_rankPrec (Or.inr ⟨hval.symm, hjlt⟩)))
    · exact hne hjeq
    · exact absurd heq (ne_of_gt (descendingRank_lt_of_rankPrec (Or.inr ⟨hval, hjgt⟩)))
  · exact absurd heq (ne_of_lt (descendingRank_lt_of_rankPrec (Or.inl hgt)))

/-- The image of `descendingRank η` equals $\{1, \dots, C_{\mathrm{out}}\}$. -/
theorem range_descendingRank {cOut : ℕ} (η : Fin cOut → ℝ) :
    Set.range (descendingRank η) = Set.Icc 1 cOut := by
  refine Set.eq_of_subset_of_ncard_le (by rintro _ ⟨j, rfl⟩; exact descendingRank_mem_Icc η j)
    ?_ (Set.toFinite _)
  rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ (descendingRank_injective η),
    Set.ncard_univ, Nat.card_fin]
  rcases Nat.eq_zero_or_pos cOut with rfl | hc
  · simp
  · rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- A channel of descending rank $1$ has maximal importance score across all output channels. -/
theorem le_of_descendingRank_eq_one {cOut : ℕ} {η : Fin cOut → ℝ} {j : Fin cOut}
    (h : descendingRank η j = 1) (j' : Fin cOut) : η j' ≤ η j := by
  rw [descendingRank_apply] at h
  have hemp : {u : Fin cOut | η j < η u ∨ (η j = η u ∧ u < j)} = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
  by_contra hlt
  have hmem : j' ∈ {u : Fin cOut | η j < η u ∨ (η j = η u ∧ u < j)} := Or.inl (lt_of_not_ge hlt)
  rw [hemp] at hmem; exact hmem

/-- Every nonempty channel collection has a unique top-ranked channel of descending rank $1$. -/
theorem exists_unique_descendingRank_one {cOut : ℕ} (hc : 0 < cOut) (η : Fin cOut → ℝ) :
    ∃! j : Fin cOut, descendingRank η j = 1 := by
  have hmem : 1 ∈ Set.range (descendingRank η) := by
    rw [range_descendingRank]; exact ⟨le_rfl, hc⟩
  rcases hmem with ⟨j, hj⟩
  exact ⟨j, hj, fun j' hj' ↦ descendingRank_injective η (hj'.trans hj.symm)⟩

/-- For injective scores, `descendingRank` is one plus the count of strictly larger scores. -/
theorem descendingRank_eq_strict_of_injective {cOut : ℕ} {η : Fin cOut → ℝ}
    (hη : Function.Injective η) (j : Fin cOut) :
    descendingRank η j = 1 + Set.ncard {j' : Fin cOut | η j < η j'} := by
  rw [descendingRank_apply]; congr 2; ext j'
  exact ⟨fun h ↦ h.elim id fun ⟨heq, hidx⟩ ↦ absurd (hη heq) (ne_of_gt hidx), Or.inl⟩

/-- Binary output-channel pruning mask retaining ranks at most $\lfloor \rho C_{\mathrm{out}}
\rfloor$. -/
noncomputable def pruningMask {cOut : ℕ} (ρ : ℝ) (η : Fin cOut → ℝ) (j : Fin cOut) : ℝ :=
  if descendingRank η j ≤ ⌊ρ * (cOut : ℝ)⌋.toNat then 1 else 0
@[simp] theorem pruningMask_apply {cOut : ℕ} (ρ : ℝ) (η : Fin cOut → ℝ) (j : Fin cOut) :
    pruningMask ρ η j = if descendingRank η j ≤ ⌊ρ * (cOut : ℝ)⌋.toNat then 1 else 0 := by rfl

/-- Broadcast multiplication $\mathbf{m} \odot \mathbf{W}$ scaling each output channel $j$. -/
def applyChannelMask {cOut cIn : ℕ} (m : Fin cOut → ℝ)
    (W : KernelTensor cOut cIn) : KernelTensor cOut cIn := fun j ↦ m j • W j
@[simp] theorem applyChannelMask_apply {cOut cIn : ℕ} (m : Fin cOut → ℝ)
    (W : KernelTensor cOut cIn) (j : Fin cOut) : applyChannelMask m W j = m j • W j := by rfl

/-- Structured $\ell_2$-norm channel pruning operator on a `KernelTensor`. -/
noncomputable def pruneKernel {cOut cIn : ℕ} (ρ : ℝ)
    (W : KernelTensor cOut cIn) : KernelTensor cOut cIn :=
  applyChannelMask (pruningMask ρ (channelImportance W)) W
@[simp] theorem pruneKernel_apply {cOut cIn : ℕ} (ρ : ℝ) (W : KernelTensor cOut cIn) :
    pruneKernel ρ W = applyChannelMask (pruningMask ρ (channelImportance W)) W := by rfl

/-- For $\rho \in [0, 1]$, pruning retains $\lfloor \rho C_{\mathrm{out}} \rfloor$ channels. -/
theorem ncard_retained_channels {cOut : ℕ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (η : Fin cOut → ℝ) :
    Set.ncard {j : Fin cOut | descendingRank η j ≤ ⌊ρ * (cOut : ℝ)⌋.toNat} =
      ⌊ρ * (cOut : ℝ)⌋.toNat := by
  let K := ⌊ρ * (cOut : ℝ)⌋.toNat
  have hK_cast : (K : ℤ) = ⌊ρ * (cOut : ℝ)⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hρ₀ (Nat.cast_nonneg cOut)))
  have hK_le : K ≤ cOut := Int.ofNat_le.mp <| hK_cast.trans_le <|
    (Int.floor_mono
      (by simpa using mul_le_mul_of_nonneg_right hρ₁ (Nat.cast_nonneg cOut))).trans_eq
      (Int.floor_natCast cOut)
  let S : Set (Fin cOut) := {j : Fin cOut | descendingRank η j ≤ K}
  have himg : descendingRank η '' S = Set.Icc 1 K := by
    ext r; simp only [Set.mem_image, S, Set.mem_ofPred, Set.mem_Icc]
    refine ⟨fun ⟨j, hjK, hr⟩ ↦ hr ▸ ⟨(descendingRank_mem_Icc η j).1, hjK⟩, fun ⟨hr₁, hrK⟩ ↦ ?_⟩
    have hrmem : r ∈ Set.range (descendingRank η) := by
      rw [range_descendingRank]; exact ⟨hr₁, le_trans hrK hK_le⟩
    rcases hrmem with ⟨j, rfl⟩; exact ⟨j, hrK, rfl⟩
  have hcard : (Set.Icc 1 K).ncard = S.ncard := by
    rw [← himg]; exact Set.ncard_image_of_injective S (descendingRank_injective η)
  change S.ncard = K; rw [← hcard]
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · simp [hK0]
  · rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- Every retained channel ($m_j = 1$) dominates every pruned channel ($m_{j'} = 0$). -/
theorem pruningMask_dominates {cOut : ℕ} {ρ : ℝ} {η : Fin cOut → ℝ} {j j' : Fin cOut}
    (hj : pruningMask ρ η j = 1) (hj' : pruningMask ρ η j' = 0) : η j' ≤ η j := by
  rw [pruningMask_apply] at hj hj'
  have hle : descendingRank η j ≤ ⌊ρ * (cOut : ℝ)⌋.toNat := by
    by_contra hnot; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hj; norm_num at hj
  have hgt : ¬ descendingRank η j' ≤ ⌊ρ * (cOut : ℝ)⌋.toNat := by
    intro hle'; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hle' hnot] at hj'; norm_num at hj'
  have hlt_rank := lt_of_le_of_lt hle (Nat.lt_of_not_le hgt)
  by_contra hlt_score
  exact Nat.lt_asymm hlt_rank (descendingRank_lt_of_rankPrec (Or.inl (lt_of_not_ge hlt_score)))

/-- Re-applying a fixed binary pruning mask leaves already masked channels invariant. -/
theorem applyChannelMask_pruningMask_idem {cOut cIn : ℕ} (ρ : ℝ) (η : Fin cOut → ℝ)
    (W : KernelTensor cOut cIn) :
    applyChannelMask (pruningMask ρ η) (applyChannelMask (pruningMask ρ η) W) =
      applyChannelMask (pruningMask ρ η) W := by
  funext j; rw [applyChannelMask_apply, applyChannelMask_apply, pruningMask_apply]
  split_ifs <;> simp

/-! ### Mixed-Precision Quantization and Deterministic Compression Operator -/

/-- Maximum representable signed integer grid point $q_{\max} = 2^{b - 1} - 1$ at bitwidth $b$. -/
def intQuantMax (b : ℕ) : ℕ := 2 ^ (b - 1) - 1
@[simp] theorem intQuantMax_apply (b : ℕ) : intQuantMax b = 2 ^ (b - 1) - 1 := by rfl

/-- Any bitwidth $b \ge 2$ yields $q_{\max} \ge 1$. -/
theorem one_le_intQuantMax {b : ℕ} (hb : 2 ≤ b) : 1 ≤ intQuantMax b := by
  rw [intQuantMax_apply]
  have hpow : 2 ^ 1 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Maximum absolute coordinate $\max_u |v_u|$ of an output-channel weight vector. -/
noncomputable def maxAbsChannel {cIn : ℕ} (v : EuclideanSpace ℝ (Fin cIn)) : ℝ :=
  (Finset.univ.sup fun u : Fin cIn ↦ (⟨|v u|, abs_nonneg (v u)⟩ : NNReal)).val
private theorem maxAbsChannel_nonneg {cIn : ℕ} (v : EuclideanSpace ℝ (Fin cIn)) :
    0 ≤ maxAbsChannel v :=
  (Finset.univ.sup fun u : Fin cIn ↦ (⟨|v u|, abs_nonneg (v u)⟩ : NNReal)).prop
private theorem abs_le_maxAbsChannel {cIn : ℕ} (v : EuclideanSpace ℝ (Fin cIn)) (u : Fin cIn) :
    |v u| ≤ maxAbsChannel v :=
  Finset.le_sup (f := fun u : Fin cIn ↦ (⟨|v u|, abs_nonneg (v u)⟩ : NNReal)) (Finset.mem_univ u)

/-- Maximum absolute weight $\max_{j, u} |W_{j, u}|$ across a `KernelTensor`. -/
noncomputable def maxAbsTensor {cOut cIn : ℕ} (W : KernelTensor cOut cIn) : ℝ :=
  (Finset.univ.sup fun j : Fin cOut ↦
    (⟨maxAbsChannel (W j), maxAbsChannel_nonneg (W j)⟩ : NNReal)).val

/-- Tensor-wide maximum absolute weight is nonnegative. -/
theorem maxAbsTensor_nonneg {cOut cIn : ℕ} (W : KernelTensor cOut cIn) : 0 ≤ maxAbsTensor W :=
  (Finset.univ.sup fun j : Fin cOut ↦
    (⟨maxAbsChannel (W j), maxAbsChannel_nonneg (W j)⟩ : NNReal)).prop
private theorem maxAbsChannel_le_maxAbsTensor {cOut cIn : ℕ} (W : KernelTensor cOut cIn)
    (j : Fin cOut) : maxAbsChannel (W j) ≤ maxAbsTensor W :=
  Finset.le_sup (f := fun j : Fin cOut ↦
    (⟨maxAbsChannel (W j), maxAbsChannel_nonneg (W j)⟩ : NNReal)) (Finset.mem_univ j)

/-- Every scalar weight of `W` is bounded in magnitude by `maxAbsTensor W`. -/
theorem abs_entry_le_maxAbsTensor {cOut cIn : ℕ} (W : KernelTensor cOut cIn)
    (j : Fin cOut) (u : Fin cIn) : |W j u| ≤ maxAbsTensor W :=
  le_trans (abs_le_maxAbsChannel (W j) u) (maxAbsChannel_le_maxAbsTensor W j)

/-- Per-tensor symmetric signed-integer quantization scale $s = \max(|\mathbf{W}|) / q_{\max}$. -/
noncomputable def intQuantScale {cOut cIn : ℕ} (b : ℕ) (W : KernelTensor cOut cIn) : ℝ :=
  maxAbsTensor W / (intQuantMax b : ℝ)
@[simp] theorem intQuantScale_apply {cOut cIn : ℕ} (b : ℕ) (W : KernelTensor cOut cIn) :
    intQuantScale b W = maxAbsTensor W / (intQuantMax b : ℝ) := by rfl

/-- Per-channel quantization scale $s_j^+ = (\max_u |w_{j, u}|) / (2^{b - 1} - 1)$. -/
noncomputable def channelQuantScale {cIn : ℕ} (b : ℕ) (v : EuclideanSpace ℝ (Fin cIn)) : ℝ :=
  maxAbsChannel v / (intQuantMax b : ℝ)
@[simp] theorem channelQuantScale_apply {cIn : ℕ} (b : ℕ) (v : EuclideanSpace ℝ (Fin cIn)) :
    channelQuantScale b v = maxAbsChannel v / (intQuantMax b : ℝ) := by rfl

private theorem clipReal_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    lo ≤ clipReal lo hi x ∧ clipReal lo hi x ≤ hi := by
  rw [clipReal_apply]; exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
private theorem clipReal_eq_self {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    clipReal lo hi x = x := by rw [clipReal_apply, min_eq_right hhi, max_eq_right hlo]
private theorem round_mono_real {x y : ℝ} (h : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]; exact Int.floor_mono (by linarith)
private theorem round_le_int {x : ℝ} {z : ℤ} (h : x ≤ (z : ℝ)) : round x ≤ z := by
  simpa only [round_intCast] using round_mono_real h
private theorem int_le_round {x : ℝ} {z : ℤ} (h : (z : ℝ) ≤ x) : z ≤ round x := by
  simpa only [round_intCast] using round_mono_real h

/-- Symmetric signed-integer scalar quantizer-dequantizer with zero-scale guard. -/
noncomputable def quantizeScalarSymmetric (b : ℕ) (scale w : ℝ) : ℝ :=
  if scale ≤ 0 then 0
  else clipReal (-(intQuantMax b : ℝ)) (intQuantMax b : ℝ) (round (w / scale) : ℝ) * scale
@[simp] theorem quantizeScalarSymmetric_apply (b : ℕ) (scale w : ℝ) :
    quantizeScalarSymmetric b scale w = if scale ≤ 0 then 0 else
      clipReal (-(intQuantMax b : ℝ)) (intQuantMax b : ℝ)
        (round (w / scale) : ℝ) * scale := by rfl

/-- Symmetric scalar quantization maps zero to zero at every bitwidth and scale. -/
theorem quantizeScalarSymmetric_zero (b : ℕ) (scale : ℝ) :
    quantizeScalarSymmetric b scale 0 = 0 := by
  rw [quantizeScalarSymmetric_apply]; split_ifs with h
  · rfl
  · have hQ : (0 : ℝ) ≤ (intQuantMax b : ℝ) := Nat.cast_nonneg _
    rw [zero_div, round_zero, Int.cast_zero, clipReal_eq_self (by linarith) hQ, zero_mul]

/-- Symmetric scalar quantization never exceeds the representable range $q_{\max} \cdot s$. -/
theorem quantizeScalarSymmetric_bound (b : ℕ) {scale : ℝ} (hscale : 0 ≤ scale) (w : ℝ) :
    |quantizeScalarSymmetric b scale w| ≤ (intQuantMax b : ℝ) * scale := by
  rw [quantizeScalarSymmetric_apply]; split_ifs with hle
  · simp only [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) hscale
  · have hpos : 0 < scale := lt_of_not_ge hle
    have hQ : (0 : ℝ) ≤ (intQuantMax b : ℝ) := Nat.cast_nonneg _
    rw [abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr (clipReal_mem_Icc (by linarith) (round (w / scale) : ℝ))) (le_of_lt hpos)

/-- Half-step rounding-error bound $|\tilde{w} - w| \le s / 2$ for symmetric quantization. -/
theorem abs_quantizeScalarSymmetric_sub_le (b : ℕ) {scale w : ℝ} (hscale : 0 < scale)
    (hw : |w| ≤ (intQuantMax b : ℝ) * scale) :
    |quantizeScalarSymmetric b scale w - w| ≤ scale / 2 := by
  rw [quantizeScalarSymmetric_apply,
    ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hscale)]
  rcases abs_le.mp (by rwa [abs_div, abs_of_pos hscale, div_le_iff₀ hscale] :
      |w / scale| ≤ (intQuantMax b : ℝ)) with ⟨hlo, hhi⟩
  have hr_lo : -(intQuantMax b : ℤ) ≤ round (w / scale) :=
    int_le_round (by simpa only [Int.cast_neg, Int.cast_natCast] using hlo)
  have hr_hi : round (w / scale) ≤ (intQuantMax b : ℤ) :=
    round_le_int (by simpa only [Int.cast_natCast] using hhi)
  rw [clipReal_eq_self (by exact_mod_cast hr_lo) (by exact_mod_cast hr_hi),
    show (round (w / scale) : ℝ) * scale - w = -((w / scale - (round (w / scale) : ℝ)) * scale) by
      field_simp [ne_of_gt hscale]; ring,
    abs_neg, abs_mul, abs_of_pos hscale]
  linarith [mul_le_mul_of_nonneg_right (abs_sub_round (w / scale)) (le_of_lt hscale)]

/-- Per-tensor symmetric quantization error is at most $s / 2$ on every entry for $b \ge 2$. -/
theorem abs_quantizeTensorSymmetric_sub_le {cOut cIn b : ℕ} (hb : 2 ≤ b)
    (W : KernelTensor cOut cIn) (j : Fin cOut) (u : Fin cIn) :
    |quantizeScalarSymmetric b (intQuantScale b W) (W j u) - W j u| ≤ intQuantScale b W / 2 := by
  have hQ : (0 : ℝ) < (intQuantMax b : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_intQuantMax hb)
  rcases eq_or_lt_of_le (maxAbsTensor_nonneg W) with hzero | hpos
  · have hw0 :=
      abs_eq_zero.mp (le_antisymm (hzero ▸ abs_entry_le_maxAbsTensor W j u) (abs_nonneg _))
    have hs0 : intQuantScale b W = 0 := by rw [intQuantScale_apply, ← hzero, zero_div]
    rw [hw0, hs0, quantizeScalarSymmetric_zero]; norm_num
  · exact abs_quantizeScalarSymmetric_sub_le b (div_pos hpos hQ)
      (by rw [intQuantScale_apply, mul_div_cancel₀ _ (ne_of_gt hQ)]
          exact abs_entry_le_maxAbsTensor W j u)

/-- Real sign function $\mathrm{sgn}(w) \in \{-1, 0, 1\}$. -/
noncomputable def realSign (w : ℝ) : ℝ := if 0 < w then 1 else if w < 0 then -1 else 0
@[simp] theorem realSign_apply (w : ℝ) :
    realSign w = if 0 < w then 1 else if w < 0 then -1 else 0 := by rfl
private theorem realSign_mul_abs (w : ℝ) : realSign w * |w| = w := by
  rw [realSign_apply]; rcases lt_trichotomy 0 w with hpos | rfl | hneg
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, abs_of_pos hpos, one_mul]
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hneg)),
      ite_eq_left_iff.mpr fun h ↦ absurd hneg h, abs_of_neg hneg]; ring
private theorem abs_realSign_le_one (w : ℝ) : |realSign w| ≤ 1 := by
  rw [realSign_apply]; split_ifs <;> norm_num

/-- Per-channel sign-magnitude scalar quantizer-dequantizer with zero-scale guard. -/
noncomputable def quantizeScalarSignMag (b : ℕ) (scalePlus w : ℝ) : ℝ :=
  if scalePlus ≤ 0 then 0
  else realSign w * clipReal 0 (intQuantMax b : ℝ) (round (|w| / scalePlus) : ℝ) * scalePlus
@[simp] theorem quantizeScalarSignMag_apply (b : ℕ) (scalePlus w : ℝ) :
    quantizeScalarSignMag b scalePlus w = if scalePlus ≤ 0 then 0 else
      realSign w * clipReal 0 (intQuantMax b : ℝ)
        (round (|w| / scalePlus) : ℝ) * scalePlus := by rfl

/-- Sign-magnitude quantization preserves exact zeros. -/
theorem quantizeScalarSignMag_zero (b : ℕ) (scalePlus : ℝ) :
    quantizeScalarSignMag b scalePlus 0 = 0 := by
  rw [quantizeScalarSignMag_apply]; split_ifs <;> simp

/-- Half-step rounding-error bound $|\tilde{w} - w| \le s^+ / 2$ for sign-magnitude quantizers. -/
theorem abs_quantizeScalarSignMag_sub_le (b : ℕ) {scalePlus w : ℝ} (hscale : 0 < scalePlus)
    (hw : |w| ≤ (intQuantMax b : ℝ) * scalePlus) :
    |quantizeScalarSignMag b scalePlus w - w| ≤ scalePlus / 2 := by
  rw [quantizeScalarSignMag_apply,
    ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hscale)]
  have hr_lo : (0 : ℤ) ≤ round (|w| / scalePlus) :=
    int_le_round (by simpa using div_nonneg (abs_nonneg w) (le_of_lt hscale))
  have hr_hi : round (|w| / scalePlus) ≤ (intQuantMax b : ℤ) :=
    round_le_int (by simpa only [Int.cast_natCast] using (div_le_iff₀ hscale).mpr hw)
  rw [clipReal_eq_self (by exact_mod_cast hr_lo) (by exact_mod_cast hr_hi),
    show realSign w * (round (|w| / scalePlus) : ℝ) * scalePlus - w =
        realSign w * (((round (|w| / scalePlus) : ℝ) - |w| / scalePlus) * scalePlus) by
      calc realSign w * (round (|w| / scalePlus) : ℝ) * scalePlus - w
          = realSign w * (round (|w| / scalePlus) : ℝ) * scalePlus -
              realSign w * (|w| / scalePlus * scalePlus) := by
            rw [div_mul_cancel₀ _ (ne_of_gt hscale), realSign_mul_abs]
        _ = realSign w * (((round (|w| / scalePlus) : ℝ) - |w| / scalePlus) * scalePlus) := by
            ring,
    abs_mul, abs_mul, abs_of_pos hscale, abs_sub_comm]
  linarith [mul_le_mul (abs_realSign_le_one w)
    (mul_le_mul_of_nonneg_right (abs_sub_round (|w| / scalePlus)) (le_of_lt hscale))
    (mul_nonneg (abs_nonneg _) (le_of_lt hscale)) (by norm_num : (0 : ℝ) ≤ 1)]

/-- Per-channel sign-magnitude quantization error is bounded by $s_j^+ / 2$ for $b \ge 2$. -/
theorem abs_quantizeChannelSignMag_sub_le {cIn b : ℕ} (hb : 2 ≤ b)
    (v : EuclideanSpace ℝ (Fin cIn)) (u : Fin cIn) :
    |quantizeScalarSignMag b (channelQuantScale b v) (v u) - v u| ≤
      channelQuantScale b v / 2 := by
  have hQ : (0 : ℝ) < (intQuantMax b : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_intQuantMax hb)
  rcases eq_or_lt_of_le (maxAbsChannel_nonneg v) with hzero | hpos
  · have hu0 := abs_eq_zero.mp (le_antisymm (hzero ▸ abs_le_maxAbsChannel v u) (abs_nonneg _))
    have hs0 : channelQuantScale b v = 0 := by rw [channelQuantScale_apply, ← hzero, zero_div]
    rw [hu0, hs0, quantizeScalarSignMag_zero]; norm_num
  · exact abs_quantizeScalarSignMag_sub_le b (div_pos hpos hQ)
      (by rw [channelQuantScale_apply, mul_div_cancel₀ _ (ne_of_gt hQ)]
          exact abs_le_maxAbsChannel v u)

/-- Asymmetric floating-point range quantizer-dequantizer over $[w_{\min}, w_{\max}]$. -/
noncomputable def quantizeScalarAsymmetric (b : ℕ) (lo hi w : ℝ) : ℝ :=
  let steps : ℝ := ((2 ^ b - 1 : ℕ) : ℝ)
  let scale : ℝ := (hi - lo) / steps
  if scale ≤ 0 then lo else lo + clipReal 0 steps (round ((w - lo) / scale) : ℝ) * scale

private noncomputable def quantizeChannelAsymmetric {cIn : ℕ} (b : ℕ)
    (v : EuclideanSpace ℝ (Fin cIn)) : EuclideanSpace ℝ (Fin cIn) :=
  if h : (Finset.univ : Finset (Fin cIn)).Nonempty then
    WithLp.toLp 2 fun u ↦ quantizeScalarAsymmetric b
      (Finset.univ.inf' h fun u' ↦ v u') (Finset.univ.sup' h fun u' ↦ v u') (v u)
  else v
private noncomputable def quantizeTensorAsymmetric {cOut cIn : ℕ} (b : ℕ)
    (W : KernelTensor cOut cIn) : KernelTensor cOut cIn :=
  if h : (Finset.univ : Finset (Fin cOut × Fin cIn)).Nonempty then
    fun j ↦ WithLp.toLp 2 fun u ↦ quantizeScalarAsymmetric b
      (Finset.univ.inf' h fun p ↦ W p.1 p.2) (Finset.univ.sup' h fun p ↦ W p.1 p.2) (W j u)
  else W
private noncomputable def quantizeTensorLog {cOut cIn : ℕ} (b : ℕ) (τ : QuantType)
    (W : KernelTensor cOut cIn) : KernelTensor cOut cIn :=
  let nz := (Finset.univ : Finset (Fin cOut × Fin cIn)).filter fun p ↦ W p.1 p.2 ≠ 0
  if hnz : nz.Nonempty then
    let logAbs := fun p : Fin cOut × Fin cIn ↦ Real.log |W p.1 p.2|
    match τ with
    | .int =>
      let scale := nz.sup' hnz (fun p ↦ |logAbs p|) / (intQuantMax b : ℝ)
      fun j ↦ WithLp.toLp 2 fun u ↦ if W j u = 0 then 0 else
        realSign (W j u) * Real.exp (quantizeScalarSymmetric b scale (Real.log |W j u|))
    | .float =>
      fun j ↦ WithLp.toLp 2 fun u ↦ if W j u = 0 then 0 else realSign (W j u) *
        Real.exp (quantizeScalarAsymmetric b (nz.inf' hnz logAbs) (nz.sup' hnz logAbs)
          (Real.log |W j u|))
  else W

/-- Deterministic kernel-level compression operator applying pruning then quantization. -/
noncomputable def compressKernel {cOut cIn : ℕ} (c : KernelAssignment)
    (W : KernelTensor cOut cIn) : KernelTensor cOut cIn :=
  let Wp := pruneKernel c.keepRatio W
  match c.granularity, c.quantType with
  | .uniform, .int => fun j ↦ WithLp.toLp 2 fun u ↦
      quantizeScalarSymmetric c.bitwidth (intQuantScale c.bitwidth Wp) (Wp j u)
  | .uniform, .float => quantizeTensorAsymmetric c.bitwidth Wp
  | .log, τ => quantizeTensorLog c.bitwidth τ Wp
  | .perChannel, .int => fun j ↦ WithLp.toLp 2 fun u ↦
      quantizeScalarSymmetric c.bitwidth (channelQuantScale c.bitwidth (Wp j)) (Wp j u)
  | .perChannel, .float => fun j ↦ quantizeChannelAsymmetric c.bitwidth (Wp j)
  | .learned, _ => fun j ↦ WithLp.toLp 2 fun u ↦
      quantizeScalarSignMag c.bitwidth (channelQuantScale c.bitwidth (Wp j)) (Wp j u)

/-- Network-wide collection of parametric weight tensors indexed by block and kernel. -/
abbrev NetworkWeights (arch : BlockArchitecture)
    (cOut cIn : ∀ i : Fin arch.numBlocks, Fin (arch.numKernels i) → ℕ) : Type :=
  ∀ (i : Fin arch.numBlocks) (k : Fin (arch.numKernels i)), KernelTensor (cOut i k) (cIn i k)

/-- Deterministic network-level compression operator across all blocks and kernels. -/
noncomputable def compressNetwork {arch : BlockArchitecture}
    {cOut cIn : ∀ i : Fin arch.numBlocks, Fin (arch.numKernels i) → ℕ}
    (W : NetworkWeights arch cOut cIn) (c : NetworkAssignment arch) :
    NetworkWeights arch cOut cIn := fun i k ↦ compressKernel (c i k) (W i k)
@[simp] theorem compressNetwork_apply {arch : BlockArchitecture}
    {cOut cIn : ∀ i : Fin arch.numBlocks, Fin (arch.numKernels i) → ℕ}
    (W : NetworkWeights arch cOut cIn) (c : NetworkAssignment arch)
    (i : Fin arch.numBlocks) (k : Fin (arch.numKernels i)) :
    compressNetwork W c i k = compressKernel (c i k) (W i k) := by rfl

/-! ### Ensemble Consensus Voting and Online Softmax Agent Weights -/

/-- Weighted ensemble consensus voting preserves $\{0, \dots, D\}$ for normalized weights. -/
theorem consensusCoord_mem_Icc {nAgents D : ℕ} {w : Fin nAgents → ℝ} {a : Fin nAgents → ℕ}
    (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j : Fin nAgents, w j = 1) (ha : ∀ j, a j ≤ D) :
    0 ≤ consensusCoord w a ∧ consensusCoord w a ≤ (D : ℤ) := by
  rw [consensusCoord_apply]
  refine ⟨int_le_round ?_, round_le_int ?_⟩
  · simpa using Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nonneg j) (Nat.cast_nonneg _)
  · calc ∑ j : Fin nAgents, w j * (a j : ℝ)
        ≤ ∑ j : Fin nAgents, w j * (D : ℝ) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ha j)) (hw_nonneg j)
      _ = ((D : ℤ) : ℝ) := by rw [← Finset.sum_mul, hw_sum]; simp

/-- Every agent's online softmax weight is strictly positive when the ensemble is nonempty. -/
theorem softmaxAgentWeight_pos {nAgents : ℕ} [NeZero nAgents] (temp : ℝ)
    (r : Fin nAgents → ℝ) (j : Fin nAgents) : 0 < softmaxAgentWeight temp r j := by
  rw [softmaxAgentWeight_apply]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Online softmax ensemble weights sum to $1$ across any nonempty ensemble. -/
theorem sum_softmaxAgentWeight {nAgents : ℕ} [NeZero nAgents] (temp : ℝ)
    (r : Fin nAgents → ℝ) : ∑ j : Fin nAgents, softmaxAgentWeight temp r j = 1 := by
  simp only [softmaxAgentWeight_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty))

/-- At positive temperature $\lambda > 0$, online softmax weights preserve reward ordering. -/
theorem softmaxAgentWeight_le_iff {nAgents : ℕ} [NeZero nAgents] {temp : ℝ} (htemp : 0 < temp)
    (r : Fin nAgents → ℝ) (j₁ j₂ : Fin nAgents) :
    softmaxAgentWeight temp r j₁ ≤ softmaxAgentWeight temp r j₂ ↔ r j₁ ≤ r j₂ := by
  rw [softmaxAgentWeight_apply, softmaxAgentWeight_apply]
  have hZ := Finset.sum_pos (fun j' (_ : j' ∈ Finset.univ) ↦ Real.exp_pos (temp * r j'))
    Finset.univ_nonempty
  rw [div_le_div_iff_of_pos_right hZ, Real.exp_le_exp, mul_le_mul_iff_right₀ htemp]

/-- Equal sliding-window rewards yield uniform ensemble weights $1 / n_a$. -/
theorem softmaxAgentWeight_const {nAgents : ℕ} (temp c : ℝ) (j : Fin nAgents) :
    softmaxAgentWeight temp (Function.const (Fin nAgents) c) j = 1 / (nAgents : ℝ) := by
  rw [softmaxAgentWeight_apply]
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [ne_of_gt (Real.exp_pos (temp * c))]

/-! ### Theoretical Compression-Ratio Derivation, Bounds, and Target Feasibility -/

/-- A nonempty block with positive kernel parameter counts has $P_i > 0$. -/
theorem blockParamCount_pos {arch : BlockArchitecture} (i : Fin arch.numBlocks)
    (hk : 0 < arch.numKernels i) (hp : ∀ k : Fin (arch.numKernels i), 0 < arch.paramCount i k) :
    0 < arch.blockParamCount i := by
  rw [BlockArchitecture.blockParamCount_apply]
  exact Finset.sum_pos (fun k _ ↦ hp k) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- A nonempty network with nonempty blocks and positive kernel counts has $P > 0$. -/
theorem totalParamCount_pos {arch : BlockArchitecture} (hb : 0 < arch.numBlocks)
    (hk : ∀ i : Fin arch.numBlocks, 0 < arch.numKernels i)
    (hp : ∀ (i : Fin arch.numBlocks) (k : Fin (arch.numKernels i)), 0 < arch.paramCount i k) :
    0 < arch.totalParamCount := by
  rw [BlockArchitecture.totalParamCount_apply]
  exact Finset.sum_pos (fun i _ ↦ blockParamCount_pos i (hk i) (hp i))
    ⟨⟨0, hb⟩, Finset.mem_univ _⟩

/-- Global retained-storage fraction expands as the network-wide double sum divided by $P$. -/
theorem globalRetainedFraction_eq_double_sum {arch : BlockArchitecture}
    (hbp : ∀ i : Fin arch.numBlocks, 0 < arch.blockParamCount i) (c : NetworkAssignment arch) :
    globalRetainedFraction arch c =
      (∑ i : Fin arch.numBlocks, ∑ k : Fin (arch.numKernels i),
        (arch.paramCount i k : ℝ) * ((c i k).bitwidth / 32 * (c i k).keepRatio)) /
        (arch.totalParamCount : ℝ) := by
  rw [globalRetainedFraction_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockRetainedFraction_apply, mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (hbp i)))]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [kernelRetainedFraction_apply]

/-- Model-size reduction equals $1 - 1 / \mathrm{CR}$ whenever $\bar{\nu} \ne 0$. -/
theorem modelSizeReduction_eq_one_sub_inv_compressionRatio {arch : BlockArchitecture}
    {c : NetworkAssignment arch} (hν : globalRetainedFraction arch c ≠ 0) :
    modelSizeReduction arch c = 1 - 1 / compressionRatio arch c := by
  rw [modelSizeReduction_apply,
    show 1 / compressionRatio arch c = globalRetainedFraction arch c by
      rw [compressionRatio_apply, div_eq_iff (one_div_ne_zero hν), mul_one_div_cancel hν]]

/-- Decoded bitwidths lie in $[b_{\min}, b_{\max}]$ under ordered block bitwidth bounds. -/
theorem decodeBitwidth_mem_Icc {D bMin bMinBlock bMax δb : ℕ}
    (hlo : bMin ≤ bMinBlock) (hhi : bMinBlock ≤ bMax) :
    bMin ≤ decodeBitwidth D bMinBlock bMax δb ∧ decodeBitwidth D bMinBlock bMax δb ≤ bMax := by
  rw [decodeBitwidth_apply]; omega

/-- Action coordinate $\delta_b = 0$ decodes to the minimum bitwidth $b_{\min}$. -/
theorem decodeBitwidth_zero {D bMin bMax : ℕ} (hb : bMin ≤ bMax) :
    decodeBitwidth D bMin bMax 0 = bMin := by
  rw [decodeBitwidth_apply]
  simp only [Nat.cast_zero, zero_mul, zero_div, Int.floor_zero, add_zero]
  rw [min_eq_right (Int.ofNat_le.mpr hb), max_self, Int.toNat_natCast]

/-- Maximal action coordinate $\delta_b = D$ ($D > 0$) decodes to $b_{\max}$. -/
theorem decodeBitwidth_self {D bMin bMax : ℕ} (hD : 0 < D) (hb : bMin ≤ bMax) :
    decodeBitwidth D bMin bMax D = bMax := by
  rw [decodeBitwidth_apply, show (D : ℝ) * ((bMax : ℝ) - (bMin : ℝ)) / (D : ℝ) =
      (((bMax : ℤ) - (bMin : ℤ) : ℤ) : ℝ) by
        rw [mul_div_cancel_left₀ _ (ne_of_gt (Nat.cast_pos.mpr hD))]; push_cast; ring,
    Int.floor_intCast, add_sub_cancel, min_self,
    max_eq_right (Int.ofNat_le.mpr hb), Int.toNat_natCast]

/-- Decoded keep-ratios lie in $[1 - \rho_{\max}^{\mathrm{prune}}, 1 -
\rho_{\min}^{\mathrm{prune}}]$ under ordered block pruning bounds. -/
theorem decodeKeepRatio_mem_Icc (D : ℕ) {ρMinPrune ρMaxBlock ρMaxPrune : ℝ}
    (hlo : ρMinPrune ≤ ρMaxBlock) (hhi : ρMaxBlock ≤ ρMaxPrune) (δρ : ℕ) :
    1 - ρMaxPrune ≤ decodeKeepRatio D ρMinPrune ρMaxBlock δρ ∧
      decodeKeepRatio D ρMinPrune ρMaxBlock δρ ≤ 1 - ρMinPrune := by
  rw [decodeKeepRatio_apply]
  have hbounds := clipReal_mem_Icc (by linarith : 1 - ρMaxBlock ≤ 1 - ρMinPrune)
    (1 - (ρMinPrune + (δρ : ℝ) / (D : ℝ) * (ρMaxBlock - ρMinPrune)))
  exact ⟨by linarith [hbounds.1], hbounds.2⟩

/-- Action coordinate $\delta_\rho = 0$ decodes to $1 - \rho_{\min}^{\mathrm{prune}}$. -/
theorem decodeKeepRatio_zero (D : ℕ) {ρMinPrune ρMaxPrune : ℝ} (hρ : ρMinPrune ≤ ρMaxPrune) :
    decodeKeepRatio D ρMinPrune ρMaxPrune 0 = 1 - ρMinPrune := by
  rw [decodeKeepRatio_apply]; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
  exact clipReal_eq_self (by linarith) le_rfl

/-- Maximal coordinate $\delta_\rho = D$ decodes to $1 - \rho_{\max}^{\mathrm{prune}}$. -/
theorem decodeKeepRatio_self {D : ℕ} (hD : 0 < D) {ρMinPrune ρMaxPrune : ℝ}
    (hρ : ρMinPrune ≤ ρMaxPrune) :
    decodeKeepRatio D ρMinPrune ρMaxPrune D = 1 - ρMaxPrune := by
  rw [decodeKeepRatio_apply, div_self (ne_of_gt (Nat.cast_pos.mpr hD)), one_mul,
    show 1 - (ρMinPrune + (ρMaxPrune - ρMinPrune)) = 1 - ρMaxPrune by ring]
  exact clipReal_eq_self le_rfl (by linarith)

/-- Per-kernel retained-storage fraction lies in $[\nu^{\min}, \nu^{\max}]$ under bounds. -/
theorem kernelRetainedFraction_mem_Icc {bMin bMax : ℕ} {ρMinPrune ρMaxPrune : ℝ}
    {c : KernelAssignment} (hbMin : bMin ≤ c.bitwidth) (hbMax : c.bitwidth ≤ bMax)
    (hρLo : 1 - ρMaxPrune ≤ c.keepRatio) (hρHi : c.keepRatio ≤ 1 - ρMinPrune)
    (hρMax : ρMaxPrune ≤ 1) :
    configuredNuMin bMin ρMaxPrune ≤ kernelRetainedFraction c ∧
      kernelRetainedFraction c ≤ configuredNuMax bMax ρMinPrune := by
  rw [configuredNuMin_apply, configuredNuMax_apply, kernelRetainedFraction_apply]
  have hkeep_lo : 0 ≤ 1 - ρMaxPrune := by linarith
  exact ⟨mul_le_mul (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbMin) (by norm_num))
      hρLo hkeep_lo (div_nonneg (Nat.cast_nonneg _) (by norm_num)),
    mul_le_mul (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbMax) (by norm_num))
      hρHi (le_trans hkeep_lo hρLo) (div_nonneg (Nat.cast_nonneg _) (by norm_num))⟩

private theorem weighted_avg_mem_Icc {ι : Type*} [Fintype ι] {w x : ι → ℝ} {lo hi W : ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hW_pos : 0 < W) (hW_eq : ∑ i, w i = W)
    (hx : ∀ i, lo ≤ x i ∧ x i ≤ hi) :
    lo ≤ (∑ i, w i * x i) / W ∧ (∑ i, w i * x i) / W ≤ hi := by
  refine ⟨(le_div_iff₀ hW_pos).mpr ?_, (div_le_iff₀ hW_pos).mpr ?_⟩
  · rw [← hW_eq, mul_comm lo, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).1 (hw_nonneg i)
  · rw [← hW_eq, mul_comm hi, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).2 (hw_nonneg i)

/-- Block retained-storage fraction lies in $[\nu^{\min}, \nu^{\max}]$ under configured bounds. -/
theorem blockRetainedFraction_mem_Icc {arch : BlockArchitecture} {i : Fin arch.numBlocks}
    {bMin bMax : ℕ} {ρMinPrune ρMaxPrune : ℝ} {c : Fin (arch.numKernels i) → KernelAssignment}
    (hk : 0 < arch.numKernels i) (hp : ∀ k : Fin (arch.numKernels i), 0 < arch.paramCount i k)
    (hρMax : ρMaxPrune ≤ 1) (hb : ∀ k, bMin ≤ (c k).bitwidth ∧ (c k).bitwidth ≤ bMax)
    (hρ : ∀ k, 1 - ρMaxPrune ≤ (c k).keepRatio ∧ (c k).keepRatio ≤ 1 - ρMinPrune) :
    configuredNuMin bMin ρMaxPrune ≤ blockRetainedFraction arch i c ∧
      blockRetainedFraction arch i c ≤ configuredNuMax bMax ρMinPrune := by
  rw [blockRetainedFraction_apply]
  refine weighted_avg_mem_Icc (fun _ ↦ Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (blockParamCount_pos i hk hp)) ?_
    fun k ↦ kernelRetainedFraction_mem_Icc (hb k).1 (hb k).2 (hρ k).1 (hρ k).2 hρMax
  rw [BlockArchitecture.blockParamCount_apply, Nat.cast_sum]

/-- Global retained-storage fraction lies in $[\nu^{\min}, \nu^{\max}]$ under bounds. -/
theorem globalRetainedFraction_mem_Icc {arch : BlockArchitecture} {bMin bMax : ℕ}
    {ρMinPrune ρMaxPrune : ℝ} {c : NetworkAssignment arch} (hb_arch : 0 < arch.numBlocks)
    (hk : ∀ i : Fin arch.numBlocks, 0 < arch.numKernels i)
    (hp : ∀ (i : Fin arch.numBlocks) (k : Fin (arch.numKernels i)), 0 < arch.paramCount i k)
    (hρMax : ρMaxPrune ≤ 1) (hb : ∀ i k, bMin ≤ (c i k).bitwidth ∧ (c i k).bitwidth ≤ bMax)
    (hρ : ∀ i k, 1 - ρMaxPrune ≤ (c i k).keepRatio ∧ (c i k).keepRatio ≤ 1 - ρMinPrune) :
    configuredNuMin bMin ρMaxPrune ≤ globalRetainedFraction arch c ∧
      globalRetainedFraction arch c ≤ configuredNuMax bMax ρMinPrune := by
  rw [globalRetainedFraction_apply]
  refine weighted_avg_mem_Icc (fun _ ↦ Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (totalParamCount_pos hb_arch hk hp)) ?_
    fun i ↦ blockRetainedFraction_mem_Icc (hk i) (hp i) hρMax (hb i) (hρ i)
  rw [BlockArchitecture.totalParamCount_apply, Nat.cast_sum]

private theorem one_div_nu_eq (b x : ℝ) : 1 / (b / 32 * x) = 32 / (b * x) := by
  rw [show b / 32 * x = b * x / 32 by ring, one_div_div]

/-- Achievable global compression-ratio interval for any valid network assignment. -/
theorem compressionRatio_mem_Icc {arch : BlockArchitecture} {bMin bMax : ℕ}
    {ρMinPrune ρMaxPrune : ℝ} {c : NetworkAssignment arch} (hb_arch : 0 < arch.numBlocks)
    (hk : ∀ i : Fin arch.numBlocks, 0 < arch.numKernels i)
    (hp : ∀ (i : Fin arch.numBlocks) (k : Fin (arch.numKernels i)), 0 < arch.paramCount i k)
    (hbMin : 1 ≤ bMin) (hρMax : ρMaxPrune < 1)
    (hb : ∀ i k, bMin ≤ (c i k).bitwidth ∧ (c i k).bitwidth ≤ bMax)
    (hρ : ∀ i k, 1 - ρMaxPrune ≤ (c i k).keepRatio ∧ (c i k).keepRatio ≤ 1 - ρMinPrune) :
    32 / ((bMax : ℝ) * (1 - ρMinPrune)) ≤ compressionRatio arch c ∧
      compressionRatio arch c ≤ 32 / ((bMin : ℝ) * (1 - ρMaxPrune)) := by
  have hν := globalRetainedFraction_mem_Icc hb_arch hk hp (le_of_lt hρMax) hb hρ
  have hbPos : (0 : ℝ) < (bMin : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hbMin)
  have hνMin : 0 < configuredNuMin bMin ρMaxPrune := by
    rw [configuredNuMin_apply]
    exact mul_pos (div_pos hbPos (by norm_num)) (sub_pos.mpr hρMax)
  rw [compressionRatio_apply]
  have hlo := one_div_le_one_div_of_le (lt_of_lt_of_le hνMin hν.1) hν.2
  have hhi := one_div_le_one_div_of_le hνMin hν.1
  rw [configuredNuMax_apply, one_div_nu_eq] at hlo
  rw [configuredNuMin_apply, one_div_nu_eq] at hhi
  exact ⟨hlo, hhi⟩

/-- Experimental minimum retained-storage fraction $\nu^{\min} = 1 / 20$. -/
theorem configuredNuMin_experiment : configuredNuMin 4 (3 / 5) = 1 / 20 := by
  rw [configuredNuMin_apply]; norm_num

/-- Experimental maximum retained-storage fraction $\nu^{\max} = 1 / 4$. -/
theorem configuredNuMax_experiment : configuredNuMax 8 0 = 1 / 4 := by
  rw [configuredNuMax_apply]; norm_num

/-- Under $b_{i,k} \in [4, 8]$ and $\rho_{i,k} \in [2 / 5, 1]$, global CR lies in $[4, 20]$. -/
theorem compressionRatio_mem_experiment_range {arch : BlockArchitecture}
    {c : NetworkAssignment arch} (hb_arch : 0 < arch.numBlocks)
    (hk : ∀ i : Fin arch.numBlocks, 0 < arch.numKernels i)
    (hp : ∀ (i : Fin arch.numBlocks) (k : Fin (arch.numKernels i)), 0 < arch.paramCount i k)
    (hb : ∀ i k, 4 ≤ (c i k).bitwidth ∧ (c i k).bitwidth ≤ 8)
    (hρ : ∀ i k, 2 / 5 ≤ (c i k).keepRatio ∧ (c i k).keepRatio ≤ 1) :
    4 ≤ compressionRatio arch c ∧ compressionRatio arch c ≤ 20 := by
  have hcr := compressionRatio_mem_Icc (ρMinPrune := 0) (ρMaxPrune := 3 / 5)
    hb_arch hk hp (by norm_num) (by norm_num) hb
    fun i k ↦ ⟨by linarith [(hρ i k).1], by linarith [(hρ i k).2]⟩
  exact ⟨by linarith [hcr.1], by linarith [hcr.2]⟩

/-- Equivalence between $\mathrm{CR} \ge R_{\mathrm{target}}$ and $\bar{\nu} \le \bar{\nu}^*$. -/
theorem compressionRatio_ge_iff_globalRetainedFraction_le {arch : BlockArchitecture}
    {c : NetworkAssignment arch} {targetCR : ℝ}
    (hν : 0 < globalRetainedFraction arch c) (htarget : 0 < targetCR) :
    targetCR ≤ compressionRatio arch c ↔
      globalRetainedFraction arch c ≤ targetRetainedFraction targetCR := by
  rw [compressionRatio_apply, targetRetainedFraction_apply, le_div_iff₀ hν, le_div_iff₀ htarget,
    mul_comm]

/-- Necessary and sufficient feasibility condition for a discrete low-level action profile to
achieve $\mathrm{CR} \ge R_{\mathrm{target}}$ under configured global bounds. -/
theorem exists_decoded_compressionRatio_ge_iff {arch : BlockArchitecture} {D bMin bMax : ℕ}
    {ρMinPrune ρMaxPrune targetCR : ℝ} (typeOv : Option QuantType) (granOv : Option Granularity)
    (hD : 0 < D) (hbMin : 1 ≤ bMin) (hb : bMin ≤ bMax)
    (hρ : ρMinPrune ≤ ρMaxPrune) (hρMax : ρMaxPrune < 1) (hb_arch : 0 < arch.numBlocks)
    (hk : ∀ i : Fin arch.numBlocks, 0 < arch.numKernels i)
    (hp : ∀ (i : Fin arch.numBlocks) (k : Fin (arch.numKernels i)), 0 < arch.paramCount i k) :
    (∃ a : ∀ i : Fin arch.numBlocks, Fin (arch.numKernels i) → LLAKernelAction D,
      targetCR ≤ compressionRatio arch
        (fun i k ↦ decodeKernelAction D bMin bMax ρMinPrune ρMaxPrune typeOv granOv (a i k))) ↔
      targetCR ≤ 32 / ((bMin : ℝ) * (1 - ρMaxPrune)) := by
  constructor
  · rintro ⟨a, ha⟩
    refine le_trans ha (compressionRatio_mem_Icc (bMin := bMin) (bMax := bMax)
      (ρMinPrune := ρMinPrune) (ρMaxPrune := ρMaxPrune)
      (c := fun i k ↦ decodeKernelAction D bMin bMax ρMinPrune ρMaxPrune typeOv granOv (a i k))
      hb_arch hk hp hbMin hρMax
      (fun i k ↦ by
        rw [decodeKernelAction_bitwidth]
        exact decodeBitwidth_mem_Icc (D := D) (δb := (a i k).bitIdx.val) le_rfl hb)
      (fun i k ↦ by
        rw [decodeKernelAction_keepRatio]
        exact decodeKeepRatio_mem_Icc D hρ le_rfl (a i k).pruneIdx.val)).2
  · intro htarget
    let aMax : LLAKernelAction D :=
      ⟨⟨0, Nat.zero_lt_succ D⟩, ⟨D, Nat.lt_succ_self D⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
    refine ⟨fun _ _ ↦ aMax, ?_⟩
    let c : NetworkAssignment arch :=
      fun _ _ ↦ decodeKernelAction D bMin bMax ρMinPrune ρMaxPrune typeOv granOv aMax
    have hker : ∀ i k, kernelRetainedFraction (c i k) = configuredNuMin bMin ρMaxPrune := by
      intro i k
      rw [kernelRetainedFraction_apply, configuredNuMin_apply, decodeKernelAction_bitwidth,
        decodeKernelAction_keepRatio, decodeBitwidth_zero (D := D) hb, decodeKeepRatio_self hD hρ]
    have hblk : ∀ i, blockRetainedFraction arch i (c i) = configuredNuMin bMin ρMaxPrune := by
      intro i; rw [blockRetainedFraction_apply]
      simp only [hker i, ← Finset.sum_mul, ← Nat.cast_sum,
        ← BlockArchitecture.blockParamCount_apply]
      exact mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (ne_of_gt (blockParamCount_pos i (hk i) (hp i))))
    have hglob : globalRetainedFraction arch c = configuredNuMin bMin ρMaxPrune := by
      rw [globalRetainedFraction_apply]
      simp only [hblk, ← Finset.sum_mul, ← Nat.cast_sum,
        ← BlockArchitecture.totalParamCount_apply]
      exact mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (ne_of_gt (totalParamCount_pos hb_arch hk hp)))
    rw [show compressionRatio arch c = 32 / ((bMin : ℝ) * (1 - ρMaxPrune)) by
      rw [compressionRatio_apply, hglob, configuredNuMin_apply, one_div_nu_eq]]
    exact htarget

/-- Feasibility of the experimental compression target $R_{\mathrm{target}} = 4 \le 20$. -/
theorem experimental_target_cr_feasible : (4 : ℝ) ≤ 32 / (4 * (1 - 3 / 5)) := by norm_num

end Papers.arxiv_2606_26002
