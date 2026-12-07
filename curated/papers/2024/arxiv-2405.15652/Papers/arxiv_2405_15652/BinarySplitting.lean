module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simen Gaure, Stefanos Koffas, Stjepan
   Picek, Sondre Rønjom, "$$\mathbf{L^2\cdot M = C^2}$$ Large Language Models are Covert
   Channels", arXiv:2405.15652, https://arxiv.org/abs/2405.15652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15652.SplitEntropy

import Cslib.Probability.PMF
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance

/-!
# Binary-Splitting Covert Channel: Algorithms 1 & 2 and Security (`arXiv:2405.15652`, Section 3.1)

Formalizes Algorithms 1 and 2 (`alg:encodebits`, `alg:decodebits`, `main.tex:138-185`) and the
multi-step information-theoretic analysis of recursive binary splitting from
`main.tex`:

- Valid deterministic partitioners (`IsValidPartitioner`).
- Algorithm 1 (`encodeLeaf`, `encodeBitsPMF`, `encodeBitsTokenPMF`) and Algorithm 2 (`decodeBits`).
- Exact round-trip decoding correctness (`decodeBits_encodeBits`): every `(n, idx)` in the support
  of `encodeBitsPMF` decodes back to the exact `n`-bit prefix of `bits`.
- Uniform-random-bits marginal distribution (`stegoPMF`), expected bit rate (`expectedEncodedBits`),
  exact consistency with averaging Algorithm 1 over uniform random bitstrings
  (`stegoPMF_eq_uniform_bind_encodeBitsTokenPMF`), Shannon entropy upper bounds on bit rate
  (`expectedEncodedBits_le_entropy_stego`, `mul_expectedDecodedBits_le_entropy_cover`), and
  multi-step recursive KL-divergence and statistical-distance bounds (`klDiv_stegoPMF_le`,
  `dist_stegoPMF_le_linear`, `dist_stegoPMF_le_sqrt`).
-/

public section

open scoped ENNReal NNReal Cslib.Probability.PMF

namespace Papers.arxiv_2405_15652

/-! ### Active Support and Valid Partitioners (`main.tex:131-136`) -/

section Partitioner

variable {α : Type*}

/-- Finite set of positive-probability tokens `supp(Q)` of a distribution `Q` on a finite
alphabet. -/
noncomputable def activeSupport [Finite α] (Q : PMF α) : Finset α := by
  classical
  let _ := Fintype.ofFinite α
  exact Finset.univ.filter (fun a ↦ a ∈ Q.support)

/-- Membership in `activeSupport Q` is equivalent to membership in `Q.support`. -/
theorem mem_activeSupport [Finite α] (Q : PMF α) (a : α) :
    a ∈ activeSupport Q ↔ a ∈ Q.support := by
  classical
  simp [activeSupport]

/-- `activeSupport Q` is always nonempty. -/
theorem activeSupport_nonempty [Finite α] (Q : PMF α) : (activeSupport Q).Nonempty := by
  obtain ⟨a, ha⟩ := Q.support_nonempty
  exact ⟨a, (mem_activeSupport Q a).mpr ha⟩

/-- Any nonempty subset of `activeSupport Q` intersects `Q.support`. -/
theorem exists_mem_support_of_subset [Finite α] (Q : PMF α) {S : Finset α}
    (hS : S ⊆ activeSupport Q) (hne : S.Nonempty) :
    ∃ a ∈ (S : Set α), a ∈ Q.support := by
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, ha, (mem_activeSupport Q a).mp (hS ha)⟩

/-- Filtering `Q` onto `activeSupport Q` returns `Q`. -/
theorem filter_activeSupport_eq_self [Finite α] (Q : PMF α)
    (h : ∃ a ∈ (activeSupport Q : Set α), a ∈ Q.support) :
    Q.filter (activeSupport Q : Set α) h = Q := by
  have hmass : subsetMass Q (activeSupport Q) = 1 :=
    subsetMass_eq_one_of_support_subset Q fun a ha ↦ (mem_activeSupport Q a).mpr ha
  ext a
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [Cslib.Probability.PMF.filter_apply_toReal, ← subsetMass_eq_toOuterMeasure, hmass, div_one]
  by_cases ha : a ∈ activeSupport Q
  · simp [ha]
  · have hnot : a ∉ Q.support := fun hsup ↦ ha ((mem_activeSupport Q a).mpr hsup)
    have hQa : Q a = 0 := by simpa [PMF.mem_support_iff] using hnot
    simp [ha, hQa]

private theorem split_subset_masses [DecidableEq α] (Q : PMF α) {S S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) (hunion : S₀ ∪ S₁ = S)
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    0 < subsetMass Q S₀ ∧ 0 < subsetMass Q S₁ ∧
      subsetMass Q S = subsetMass Q S₀ + subsetMass Q S₁ ∧ 0 < subsetMass Q S := by
  have hm0 : 0 < subsetMass Q S₀ := (subsetMass_pos_iff Q S₀).mpr h₀
  have hm1 : 0 < subsetMass Q S₁ := (subsetMass_pos_iff Q S₁).mpr h₁
  have hmS : subsetMass Q S = subsetMass Q S₀ + subsetMass Q S₁ := by
    rw [← hunion, subsetMass_union_of_disjoint Q hdisj]
  exact ⟨hm0, hm1, hmS, by linarith⟩

/-- A deterministic partitioning routine `part` is valid for distribution `Q` and minimum split
entropy `H_s` if every accepted split of a subset `S ⊆ supp(Q)` produces two disjoint nonempty
parts `S₀, S₁` covering `S` with `splitEntropy Q S₀ S₁ ≥ H_s` (`main.tex:131-136`). -/
def IsValidPartitioner [Finite α] [DecidableEq α] (Q : PMF α) (H_s : ℝ)
    (part : Finset α → Option (Finset α × Finset α)) : Prop :=
  ∀ S S₀ S₁ : Finset α, S ⊆ activeSupport Q → part S = some (S₀, S₁) →
    Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = S ∧ S₀.Nonempty ∧ S₁.Nonempty ∧ H_s ≤ splitEntropy Q S₀ S₁

/-- Introduction rule for `IsValidPartitioner`. -/
theorem IsValidPartitioner.of_forall [Finite α] [DecidableEq α] {Q : PMF α} {H_s : ℝ}
    {part : Finset α → Option (Finset α × Finset α)}
    (h : ∀ S S₀ S₁ : Finset α, S ⊆ activeSupport Q → part S = some (S₀, S₁) →
      Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = S ∧ S₀.Nonempty ∧ S₁.Nonempty ∧ H_s ≤ splitEntropy Q S₀ S₁) :
    IsValidPartitioner Q H_s part :=
  h

/-- Valid splits strictly decrease cardinality on both sides. -/
theorem IsValidPartitioner.card_lt [Finite α] [DecidableEq α] {Q : PMF α} {H_s : ℝ}
    {part : Finset α → Option (Finset α × Finset α)} (hpart : IsValidPartitioner Q H_s part)
    {S S₀ S₁ : Finset α} (hS : S ⊆ activeSupport Q) (hsplit : part S = some (S₀, S₁)) :
    S₀.card < S.card ∧ S₁.card < S.card := by
  obtain ⟨hdisj, hunion, hne0, hne1, _⟩ := hpart S S₀ S₁ hS hsplit
  have hsum : S₀.card + S₁.card = S.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hpos0 : 0 < S₀.card := Finset.card_pos.mpr hne0
  have hpos1 : 0 < S₁.card := Finset.card_pos.mpr hne1
  omega

private theorem IsValidPartitioner.split_sub_support [Finite α] [DecidableEq α] {Q : PMF α}
    {H_s : ℝ} {part : Finset α → Option (Finset α × Finset α)}
    (hpart : IsValidPartitioner Q H_s part) {S S₀ S₁ : Finset α}
    (hS : S ⊆ activeSupport Q) (hsplit : part S = some (S₀, S₁)) :
    S₀ ⊆ activeSupport Q ∧ S₁ ⊆ activeSupport Q ∧
      (∃ a ∈ (S₀ : Set α), a ∈ Q.support) ∧ (∃ a ∈ (S₁ : Set α), a ∈ Q.support) := by
  obtain ⟨_, hunion, hne0, hne1, _⟩ := hpart S S₀ S₁ hS hsplit
  have hsub0 : S₀ ⊆ activeSupport Q :=
    Finset.Subset.trans (hunion ▸ Finset.subset_union_left) hS
  have hsub1 : S₁ ⊆ activeSupport Q :=
    Finset.Subset.trans (hunion ▸ Finset.subset_union_right) hS
  exact ⟨hsub0, hsub1, exists_mem_support_of_subset Q hsub0 hne0,
    exists_mem_support_of_subset Q hsub1 hne1⟩

end Partitioner

/-! ### Algorithms 1 & 2: Encoding and Decoding (`main.tex:138-185`) -/

section Algorithms

variable {α : Type*}

/-- Deterministic tree descent of Algorithm 1 (`alg:encodebits`, `main.tex:147-154`): starting from
active subset `S` and bit counter `i`, repeatedly splits `S` via `part` and follows `bits i`
(`false` for `S₀`, `true` for `S₁`) until `part` returns `none`, returning `(numBits, leafSet)`. -/
def encodeLeaf (part : Finset α → Option (Finset α × Finset α))
    (bits : ℕ → Bool) (S : Finset α) (i : ℕ) : ℕ × Finset α :=
  match part S with
  | none => (i, S)
  | some (S₀, S₁) =>
    if _h : S₀.card < S.card ∧ S₁.card < S.card then
      if bits i then encodeLeaf part bits S₁ (i + 1)
      else encodeLeaf part bits S₀ (i + 1)
    else (i, S)
termination_by S.card

/-- One-step termination equation for `encodeLeaf` when `part S = none`. -/
theorem encodeLeaf_none (part : Finset α → Option (Finset α × Finset α))
    (bits : ℕ → Bool) {S : Finset α} (hsplit : part S = none) (i : ℕ) :
    encodeLeaf part bits S i = (i, S) := by
  rw [encodeLeaf, hsplit]

/-- One-step recursion equation for `encodeLeaf` when `part S = some (S₀, S₁)`. -/
theorem encodeLeaf_some (part : Finset α → Option (Finset α × Finset α))
    (bits : ℕ → Bool) {S S₀ S₁ : Finset α} (hsplit : part S = some (S₀, S₁))
    (hlt : S₀.card < S.card ∧ S₁.card < S.card) (i : ℕ) :
    encodeLeaf part bits S i =
      if bits i then encodeLeaf part bits S₁ (i + 1)
      else encodeLeaf part bits S₀ (i + 1) := by
  rw [encodeLeaf, hsplit]
  simp only [hlt, and_self, ↓reduceDIte]

/-- Algorithm 2 (`alg:decodebits`, `main.tex:164-185`) starting from subset `S`: repeatedly splits
`S` via `part`, emitting `false` (`0`) if `idx ∈ S₀` and `true` (`1`) otherwise, until `part`
returns `none`. -/
def decodeBitsAux [DecidableEq α] (part : Finset α → Option (Finset α × Finset α))
    (S : Finset α) (idx : α) : List Bool :=
  match part S with
  | none => []
  | some (S₀, S₁) =>
    if _h : S₀.card < S.card ∧ S₁.card < S.card then
      if idx ∈ S₀ then false :: decodeBitsAux part S₀ idx
      else true :: decodeBitsAux part S₁ idx
    else []
termination_by S.card

private theorem decodeBitsAux_none [DecidableEq α]
    (part : Finset α → Option (Finset α × Finset α))
    {S : Finset α} (hsplit : part S = none) (idx : α) :
    decodeBitsAux part S idx = [] := by
  rw [decodeBitsAux, hsplit]

private theorem decodeBitsAux_some [DecidableEq α]
    (part : Finset α → Option (Finset α × Finset α))
    {S S₀ S₁ : Finset α} (hsplit : part S = some (S₀, S₁))
    (hlt : S₀.card < S.card ∧ S₁.card < S.card) (idx : α) :
    decodeBitsAux part S idx =
      if idx ∈ S₀ then false :: decodeBitsAux part S₀ idx
      else true :: decodeBitsAux part S₁ idx := by
  rw [decodeBitsAux, hsplit]
  simp only [hlt, and_self, ↓reduceDIte]

/-- Algorithm 2 (`alg:decodebits`, `main.tex:164-185`) starting from `activeSupport Q`. -/
noncomputable def decodeBits [Finite α] [DecidableEq α] (Q : PMF α)
    (part : Finset α → Option (Finset α × Finset α)) (idx : α) : List Bool :=
  decodeBitsAux part (activeSupport Q) idx

/-- Invariant of `encodeLeaf` under a valid partitioner: the terminal leaf is a nonempty subset of
`S` that cannot be split further, and the bit counter does not decrease. -/
theorem encodeLeaf_spec [Finite α] [DecidableEq α] {Q : PMF α} {H_s : ℝ}
    {part : Finset α → Option (Finset α × Finset α)} (hpart : IsValidPartitioner Q H_s part)
    (bits : ℕ → Bool) (S : Finset α) (hS : S ⊆ activeSupport Q) (hne : S.Nonempty) (i : ℕ) :
    (encodeLeaf part bits S i).2 ⊆ S ∧ (encodeLeaf part bits S i).2.Nonempty ∧
      part (encodeLeaf part bits S i).2 = none ∧ i ≤ (encodeLeaf part bits S i).1 := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S i with
  | ind k ih =>
    cases hsplit : part S with
    | none =>
      rw [encodeLeaf_none part bits hsplit i]
      exact ⟨Finset.Subset.rfl, hne, hsplit, le_rfl⟩
    | some p =>
      rcases p with ⟨S₀, S₁⟩
      have hcard_lt := hpart.card_lt hS hsplit
      obtain ⟨_, hunion, hne0, hne1, _⟩ := hpart S S₀ S₁ hS hsplit
      have hsub0 : S₀ ⊆ S := hunion ▸ Finset.subset_union_left
      have hsub1 : S₁ ⊆ S := hunion ▸ Finset.subset_union_right
      rw [encodeLeaf_some part bits hsplit hcard_lt i]
      cases hbit : bits i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih S₀.card (by omega) S₀ (hsub0.trans hS) hne0 (i + 1) rfl
        exact ⟨hrec.1.trans hsub0, hrec.2.1, hrec.2.2.1, by omega⟩
      · simp only [↓reduceIte]
        have hrec := ih S₁.card (by omega) S₁ (hsub1.trans hS) hne1 (i + 1) rfl
        exact ⟨hrec.1.trans hsub1, hrec.2.1, hrec.2.2.1, by omega⟩

/-- Algorithm 1 (`alg:encodebits`, `main.tex:138-160`): descends the binary-splitting tree using
message bits `bits`, samples a token `idx` proportionally from the resulting un-splittable leaf
subset `T_⊥`, and returns `(numBits, idx)`. -/
noncomputable def encodeBitsPMF [Finite α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part)
    (bits : ℕ → Bool) : PMF (ℕ × α) :=
  let res := encodeLeaf part bits (activeSupport Q) 0
  have hspec := encodeLeaf_spec hpart bits (activeSupport Q) Finset.Subset.rfl
    (activeSupport_nonempty Q) 0
  have hsupp : ∃ a ∈ (res.2 : Set α), a ∈ Q.support :=
    exists_mem_support_of_subset Q hspec.1 hspec.2.1
  (Q.filter (res.2 : Set α) hsupp).map fun idx ↦ (res.1, idx)

/-- Support characterization of `encodeBitsPMF`: `(n, idx)` is in the support iff `n` is the
encoded bit count, `idx` lies in the terminal leaf returned by `encodeLeaf`, and
`idx ∈ Q.support`. -/
theorem mem_support_encodeBitsPMF_iff [Finite α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part)
    (bits : ℕ → Bool) (n : ℕ) (idx : α) :
    (n, idx) ∈ (encodeBitsPMF Q part hpart bits).support ↔
      n = (encodeLeaf part bits (activeSupport Q) 0).1 ∧
      idx ∈ (encodeLeaf part bits (activeSupport Q) 0).2 ∧
      idx ∈ Q.support := by
  simp only [encodeBitsPMF, PMF.support_map, Set.mem_image, PMF.mem_support_filter_iff,
    Finset.mem_coe, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨ha_leaf, ha_supp⟩, hn, rfl⟩
    exact ⟨hn.symm, ha_leaf, ha_supp⟩
  · rintro ⟨rfl, hleaf, hsupp⟩
    exact ⟨idx, ⟨hleaf, hsupp⟩, rfl, rfl⟩

/-- Token marginal distribution of Algorithm 1 for a fixed message bitstream `bits`. -/
noncomputable def encodeBitsTokenPMF [Finite α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part)
    (bits : ℕ → Bool) : PMF α :=
  (encodeBitsPMF Q part hpart bits).map Prod.snd

/-- Inductive round-trip lemma: for any token `idx` in the leaf returned by `encodeLeaf`,
`decodeBitsAux` recovers the exact sequence of bits consumed from index `i` to `res.1`. -/
theorem decodeBitsAux_encodeLeaf [Finite α] [DecidableEq α] {Q : PMF α} {H_s : ℝ}
    {part : Finset α → Option (Finset α × Finset α)} (hpart : IsValidPartitioner Q H_s part)
    (bits : ℕ → Bool) (S : Finset α) (hS : S ⊆ activeSupport Q) (hne : S.Nonempty) (i : ℕ)
    {idx : α} (hidx : idx ∈ (encodeLeaf part bits S i).2) :
    decodeBitsAux part S idx =
      List.ofFn (fun j : Fin ((encodeLeaf part bits S i).1 - i) ↦ bits (i + j.val)) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S i with
  | ind k ih =>
    cases hsplit : part S with
    | none =>
      have hleaf := encodeLeaf_none part bits hsplit i
      rw [decodeBitsAux_none part hsplit idx, hleaf]
      simp
    | some p =>
      rcases p with ⟨S₀, S₁⟩
      have hcard_lt := hpart.card_lt hS hsplit
      obtain ⟨hdisj, hunion, hne0, hne1, _⟩ := hpart S S₀ S₁ hS hsplit
      have hsub0 : S₀ ⊆ S := hunion ▸ Finset.subset_union_left
      have hsub1 : S₁ ⊆ S := hunion ▸ Finset.subset_union_right
      rw [decodeBitsAux_some part hsplit hcard_lt idx]
      cases hbit : bits i
      · have hleaf : encodeLeaf part bits S i = encodeLeaf part bits S₀ (i + 1) := by
          rw [encodeLeaf_some part bits hsplit hcard_lt i, hbit]
          simp
        rw [hleaf] at hidx ⊢
        have hspec0 := encodeLeaf_spec hpart bits S₀ (hsub0.trans hS) hne0 (i + 1)
        have hmem0 : idx ∈ S₀ := hspec0.1 hidx
        simp only [hmem0, ↓reduceIte]
        rw [ih S₀.card (by omega) S₀ (hsub0.trans hS) hne0 (i + 1) hidx rfl]
        set n := (encodeLeaf part bits S₀ (i + 1)).1
        have hni : i + 1 ≤ n := hspec0.2.2.2
        have hdiff : n - i = (n - (i + 1)) + 1 := by
          have h1 := Nat.sub_add_cancel hni
          have h2 := Nat.sub_add_cancel (Nat.le_of_succ_le hni)
          omega
        refine List.ext_getElem (by simp [hdiff]) fun t ht1 ht2 ↦ ?_
        cases t with
        | zero => simp [hbit]
        | succ t' =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn]
          congr 1
          omega
      · have hleaf : encodeLeaf part bits S i = encodeLeaf part bits S₁ (i + 1) := by
          rw [encodeLeaf_some part bits hsplit hcard_lt i, hbit]
          simp
        rw [hleaf] at hidx ⊢
        have hspec1 := encodeLeaf_spec hpart bits S₁ (hsub1.trans hS) hne1 (i + 1)
        have hmem1 : idx ∈ S₁ := hspec1.1 hidx
        have hnot0 : idx ∉ S₀ := Finset.disjoint_right.mp hdisj hmem1
        simp only [hnot0, ↓reduceIte]
        rw [ih S₁.card (by omega) S₁ (hsub1.trans hS) hne1 (i + 1) hidx rfl]
        set n := (encodeLeaf part bits S₁ (i + 1)).1
        have hni : i + 1 ≤ n := hspec1.2.2.2
        have hdiff : n - i = (n - (i + 1)) + 1 := by
          have h1 := Nat.sub_add_cancel hni
          have h2 := Nat.sub_add_cancel (Nat.le_of_succ_le hni)
          omega
        refine List.ext_getElem (by simp [hdiff]) fun t ht1 ht2 ↦ ?_
        cases t with
        | zero => simp [hbit]
        | succ t' =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn]
          congr 1
          omega

/-- Round-trip correctness of Algorithms 1 and 2 (`alg:encodebits`, `alg:decodebits`,
`main.tex:129, 138-185`): every `(n, idx)` produced by `encodeBitsPMF` decodes under `decodeBits`
to the exact `n`-bit prefix of the message bitstream `bits`. -/
theorem decodeBits_encodeBits [Finite α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part)
    (bits : ℕ → Bool) {n : ℕ} {idx : α}
    (hmem : (n, idx) ∈ (encodeBitsPMF Q part hpart bits).support) :
    decodeBits Q part idx = List.ofFn (fun j : Fin n ↦ bits j.val) := by
  simp only [encodeBitsPMF, PMF.support_map, Set.mem_image, PMF.mem_support_filter_iff,
    Finset.mem_coe, Prod.mk.injEq] at hmem
  obtain ⟨a, ⟨ha_leaf, _⟩, hn, rfl⟩ := hmem
  subst hn
  have hdec := decodeBitsAux_encodeLeaf hpart bits (activeSupport Q) Finset.Subset.rfl
    (activeSupport_nonempty Q) 0 ha_leaf
  simpa [decodeBits] using hdec

/-- Corollary: `decodeBits` recovers exactly `n` bits when `encodeBitsPMF` reports `n` bits
encoded. -/
theorem decodeBits_length_encodeBits [Finite α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part)
    (bits : ℕ → Bool) {n : ℕ} {idx : α}
    (hmem : (n, idx) ∈ (encodeBitsPMF Q part hpart bits).support) :
    (decodeBits Q part idx).length = n := by
  rw [decodeBits_encodeBits Q part hpart bits hmem, List.length_ofFn]

end Algorithms

/-! ### Uniform-Random-Bits Marginal Law, Bit-Rate Bounds, and Multi-Step Security
(`main.tex:106, 126, 187-189, 237`) -/

section RecursiveStego

variable {α : Type*}

/-- Recursive token distribution induced by binary splitting starting from subset `S` under
i.i.d. uniform random message bits (`main.tex:126, 134`). -/
noncomputable def stegoPMFAux (Q : PMF α) (part : Finset α → Option (Finset α × Finset α))
    (S : Finset α) (hS : ∃ a ∈ (S : Set α), a ∈ Q.support) : PMF α :=
  match part S with
  | none => Q.filter (S : Set α) hS
  | some (S₀, S₁) =>
    let _ := Classical.propDecidable
      (S₀.card < S.card ∧ S₁.card < S.card ∧
        (∃ a ∈ (S₀ : Set α), a ∈ Q.support) ∧ (∃ a ∈ (S₁ : Set α), a ∈ Q.support))
    if h : S₀.card < S.card ∧ S₁.card < S.card ∧
        (∃ a ∈ (S₀ : Set α), a ∈ Q.support) ∧ (∃ a ∈ (S₁ : Set α), a ∈ Q.support) then
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
        if b then stegoPMFAux Q part S₁ h.2.2.2 else stegoPMFAux Q part S₀ h.2.2.1
    else Q.filter (S : Set α) hS
termination_by S.card

private theorem stegoPMFAux_none (Q : PMF α) (part : Finset α → Option (Finset α × Finset α))
    {S : Finset α} (hS : ∃ a ∈ (S : Set α), a ∈ Q.support) (hsplit : part S = none) :
    stegoPMFAux Q part S hS = Q.filter (S : Set α) hS := by
  rw [stegoPMFAux, hsplit]

private theorem stegoPMFAux_some (Q : PMF α) (part : Finset α → Option (Finset α × Finset α))
    {S S₀ S₁ : Finset α} (hS : ∃ a ∈ (S : Set α), a ∈ Q.support)
    (hsplit : part S = some (S₀, S₁))
    (hlt : S₀.card < S.card ∧ S₁.card < S.card)
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support) (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    stegoPMFAux Q part S hS =
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
        if b then stegoPMFAux Q part S₁ h₁ else stegoPMFAux Q part S₀ h₀ := by
  rw [stegoPMFAux, hsplit]
  have hcond : S₀.card < S.card ∧ S₁.card < S.card ∧
      (∃ a ∈ (S₀ : Set α), a ∈ Q.support) ∧ (∃ a ∈ (S₁ : Set α), a ∈ Q.support) :=
    ⟨hlt.1, hlt.2, h₀, h₁⟩
  dsimp only
  simp only [hcond, and_self, ↓reduceDIte]

/-- Marginal token distribution induced by Algorithm 1 under uniform random message bits
(`main.tex:126, 134`). -/
noncomputable def stegoPMF [Finite α] (Q : PMF α)
    (part : Finset α → Option (Finset α × Finset α)) : PMF α :=
  stegoPMFAux Q part (activeSupport Q)
    (exists_mem_support_of_subset Q Finset.Subset.rfl (activeSupport_nonempty Q))

/-- Expected number of message bits encoded starting from subset `S` under uniform random bits. -/
noncomputable def expectedEncodedBitsAux (part : Finset α → Option (Finset α × Finset α))
    (S : Finset α) : ℝ :=
  match part S with
  | none => 0
  | some (S₀, S₁) =>
    if _h : S₀.card < S.card ∧ S₁.card < S.card then
      1 + (expectedEncodedBitsAux part S₀ + expectedEncodedBitsAux part S₁) / 2
    else 0
termination_by S.card

/-- Base case for `expectedEncodedBitsAux` when `part S = none`. -/
theorem expectedEncodedBitsAux_none (part : Finset α → Option (Finset α × Finset α))
    {S : Finset α} (hsplit : part S = none) :
    expectedEncodedBitsAux part S = 0 := by
  rw [expectedEncodedBitsAux, hsplit]

/-- Recursive equation for `expectedEncodedBitsAux` when `part S = some (S₀, S₁)`. -/
theorem expectedEncodedBitsAux_some (part : Finset α → Option (Finset α × Finset α))
    {S S₀ S₁ : Finset α} (hsplit : part S = some (S₀, S₁))
    (hlt : S₀.card < S.card ∧ S₁.card < S.card) :
    expectedEncodedBitsAux part S =
      1 + (expectedEncodedBitsAux part S₀ + expectedEncodedBitsAux part S₁) / 2 := by
  rw [expectedEncodedBitsAux, hsplit]
  simp only [hlt, and_self, ↓reduceDIte]

/-- Expected number of message bits encoded per token by Algorithm 1 under uniform random bits
(`main.tex:134, 232`). -/
noncomputable def expectedEncodedBits [Finite α] (Q : PMF α)
    (part : Finset α → Option (Finset α × Finset α)) : ℝ :=
  expectedEncodedBitsAux part (activeSupport Q)

/-- Characterization of `expectedEncodedBits` in terms of `expectedEncodedBitsAux` on
`activeSupport Q`. -/
theorem expectedEncodedBits_eq_aux [Finite α] (Q : PMF α)
    (part : Finset α → Option (Finset α × Finset α)) :
    expectedEncodedBits Q part = expectedEncodedBitsAux part (activeSupport Q) := by
  rfl

/-- `expectedEncodedBitsAux` is always nonnegative. -/
theorem expectedEncodedBitsAux_nonneg (part : Finset α → Option (Finset α × Finset α))
    (S : Finset α) : 0 ≤ expectedEncodedBitsAux part S := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    cases hsplit : part S with
    | none =>
      rw [expectedEncodedBitsAux_none part hsplit]
    | some p =>
      rcases p with ⟨S₀, S₁⟩
      by_cases hlt : S₀.card < S.card ∧ S₁.card < S.card
      · rw [expectedEncodedBitsAux_some part hsplit hlt]
        have h0 := ih S₀.card (by omega) S₀ rfl
        have h1 := ih S₁.card (by omega) S₁ rfl
        linarith
      · rw [expectedEncodedBitsAux, hsplit]
        simp only [hlt, ↓reduceDIte, le_rfl]

/-- `expectedEncodedBits` is always nonnegative. -/
theorem expectedEncodedBits_nonneg [Finite α] (Q : PMF α)
    (part : Finset α → Option (Finset α × Finset α)) : 0 ≤ expectedEncodedBits Q part :=
  expectedEncodedBitsAux_nonneg part (activeSupport Q)

/-- Support preservation of `stegoPMFAux` on any nonempty `S ⊆ activeSupport Q`. -/
theorem support_stegoPMFAux [Finite α] [DecidableEq α] {Q : PMF α} {H_s : ℝ}
    {part : Finset α → Option (Finset α × Finset α)} (hpart : IsValidPartitioner Q H_s part)
    (S : Finset α) (hS : S ⊆ activeSupport Q) (hne : S.Nonempty)
    (hsupp : ∃ a ∈ (S : Set α), a ∈ Q.support) :
    (stegoPMFAux Q part S hsupp).support = (S : Set α) := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    cases hsplit : part S with
    | none =>
      rw [stegoPMFAux_none Q part hsupp hsplit]
      ext a
      simp only [PMF.mem_support_filter_iff, Finset.mem_coe, and_iff_left_iff_imp]
      intro ha
      exact (mem_activeSupport Q a).mp (hS ha)
    | some p =>
      rcases p with ⟨S₀, S₁⟩
      have hcard_lt := hpart.card_lt hS hsplit
      obtain ⟨_, hunion, hne0, hne1, _⟩ := hpart S S₀ S₁ hS hsplit
      obtain ⟨hsub0, hsub1, hsupp0, hsupp1⟩ := hpart.split_sub_support hS hsplit
      rw [stegoPMFAux_some Q part hsupp hsplit hcard_lt hsupp0 hsupp1, PMF.support_bind]
      ext a
      simp only [Set.mem_iUnion, exists_prop, Bool.exists_bool,
        Cslib.Probability.PMF.uniformOfFintype_apply, PMF.mem_support_iff, ne_eq,
        ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true, true_and,
        Bool.false_eq_true, ↓reduceIte]
      have hmem0 : (¬stegoPMFAux Q part S₀ hsupp0 a = 0) ↔ a ∈ (S₀ : Set α) := by
        change a ∈ (stegoPMFAux Q part S₀ hsupp0).support ↔ a ∈ (S₀ : Set α)
        rw [ih S₀.card (by omega) S₀ hsub0 hne0 hsupp0 rfl]
      have hmem1 : (¬stegoPMFAux Q part S₁ hsupp1 a = 0) ↔ a ∈ (S₁ : Set α) := by
        change a ∈ (stegoPMFAux Q part S₁ hsupp1).support ↔ a ∈ (S₁ : Set α)
        rw [ih S₁.card (by omega) S₁ hsub1 hne1 hsupp1 rfl]
      rw [hmem0, hmem1, ← hunion]
      simp

/-- `stegoPMF` has the exact same support as `Q`. -/
theorem support_stegoPMF [Finite α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part) :
    (stegoPMF Q part).support = Q.support := by
  rw [stegoPMF, support_stegoPMFAux hpart (activeSupport Q) Finset.Subset.rfl
    (activeSupport_nonempty Q)]
  ext a
  exact mem_activeSupport Q a

/-- Pad a finite bit vector `w : Fin d → Bool` with `false` beyond length `d` to form an infinite
bitstream `ℕ → Bool`. -/
def padBits {d : ℕ} (w : Fin d → Bool) (i : ℕ) : Bool :=
  if h : i < d then w ⟨i, h⟩ else false

private theorem encodeLeaf_congr_bits (part : Finset α → Option (Finset α × Finset α))
    (f g : ℕ → Bool) (S : Finset α) (i₁ i₂ : ℕ)
    (hfg : ∀ t < S.card, f (i₁ + t) = g (i₂ + t)) :
    (encodeLeaf part f S i₁).2 = (encodeLeaf part g S i₂).2 := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S i₁ i₂ with
  | ind k ih =>
    cases hsplit : part S with
    | none =>
      rw [encodeLeaf_none part f hsplit i₁, encodeLeaf_none part g hsplit i₂]
    | some p =>
      rcases p with ⟨S₀, S₁⟩
      by_cases hlt : S₀.card < S.card ∧ S₁.card < S.card
      · rw [encodeLeaf_some part f hsplit hlt i₁, encodeLeaf_some part g hsplit hlt i₂]
        have hbit : f i₁ = g i₂ := by simpa using hfg 0 (by omega)
        rw [hbit]
        cases g i₂
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih S₀.card (by omega) S₀ (i₁ + 1) (i₂ + 1)
            (fun t ht ↦ by
              have := hfg (t + 1) (by omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 t] using this) rfl
        · simp only [↓reduceIte]
          exact ih S₁.card (by omega) S₁ (i₁ + 1) (i₂ + 1)
            (fun t ht ↦ by
              have := hfg (t + 1) (by omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 t] using this) rfl
      · rw [encodeLeaf, encodeLeaf, hsplit]
        simp only [hlt, ↓reduceDIte]

/-- Averaging the token output of Algorithm 1 (`encodeBitsTokenPMF`) over uniform random message
bits of length `d ≥ (activeSupport Q).card` equals the recursive distribution `stegoPMF`
(`main.tex:126, 134`). -/
theorem stegoPMF_eq_uniform_bind_encodeBitsTokenPMF [Finite α] [DecidableEq α]
    (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part)
    {d : ℕ} (hd : (activeSupport Q).card ≤ d) :
    stegoPMF Q part =
      (Cslib.Probability.PMF.uniformOfFintype (Fin d → Bool)).bind
        (fun w ↦ encodeBitsTokenPMF Q part hpart (padBits w)) := by
  have haux : ∀ (S : Finset α) (hS : S ⊆ activeSupport Q) (hne : S.Nonempty)
      (hsupp : ∃ a ∈ (S : Set α), a ∈ Q.support) (d : ℕ), S.card ≤ d →
      stegoPMFAux Q part S hsupp =
        (Cslib.Probability.PMF.uniformOfFintype (Fin d → Bool)).bind fun w ↦
          Q.filter ((encodeLeaf part (padBits w) S 0).2 : Set α)
            (exists_mem_support_of_subset Q
              ((encodeLeaf_spec hpart (padBits w) S hS hne 0).1.trans hS)
              (encodeLeaf_spec hpart (padBits w) S hS hne 0).2.1) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      intro hS hne hsupp d hd
      cases hsplit : part S with
      | none =>
        rw [stegoPMFAux_none Q part hsupp hsplit]
        have hconst : ∀ w : Fin d → Bool,
            Q.filter ((encodeLeaf part (padBits w) S 0).2 : Set α)
              (exists_mem_support_of_subset Q
                ((encodeLeaf_spec hpart (padBits w) S hS hne 0).1.trans hS)
                (encodeLeaf_spec hpart (padBits w) S hS hne 0).2.1) =
            Q.filter (S : Set α) hsupp := by
          intro w
          congr 1
          rw [encodeLeaf_none part (padBits w) hsplit 0]
        simp_rw [hconst]
        exact (PMF.bind_const _ _).symm
      | some p =>
        rcases p with ⟨S₀, S₁⟩
        have hcard_lt := hpart.card_lt hS hsplit
        obtain ⟨_, _, hne0, hne1, _⟩ := hpart S S₀ S₁ hS hsplit
        obtain ⟨hsub0, hsub1, hsupp0, hsupp1⟩ := hpart.split_sub_support hS hsplit
        rw [stegoPMFAux_some Q part hsupp hsplit hcard_lt hsupp0 hsupp1]
        have hd_pos : 1 ≤ d := by
          have : 0 < S.card := Finset.card_pos.mpr hne
          omega
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        have hm0 : S₀.card ≤ m := by omega
        have hm1 : S₁.card ≤ m := by omega
        rw [ih S₀.card (by omega) S₀ rfl hsub0 hne0 hsupp0 m hm0,
            ih S₁.card (by omega) S₁ rfl hsub1 hne1 hsupp1 m hm1]
        let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
          (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Bool))
        rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_equiv e]
        congr 1
        funext b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1
          funext w
          have hleaf : (encodeLeaf part (padBits (e (false, w))) S 0).2 =
              (encodeLeaf part (padBits w) S₀ 0).2 := by
            rw [encodeLeaf_some part (padBits (e (false, w))) hsplit hcard_lt 0]
            have hbit0 : padBits (e (false, w)) 0 = false := by simp [padBits, e]
            simp only [hbit0, Bool.false_eq_true, ↓reduceIte]
            exact encodeLeaf_congr_bits part _ _ S₀ 1 0 fun t ht ↦ by
              have ht1 : 1 + t < m + 1 := by omega
              have htm : t < m := by omega
              simp only [padBits, ht1, ↓reduceDIte, zero_add, htm, e, Fin.consEquiv_apply]
              have hsucc : (⟨1 + t, ht1⟩ : Fin (m + 1)) = (⟨t, htm⟩ : Fin m).succ := by
                ext; simp [Nat.add_comm]
              rw [hsucc, Fin.cons_succ]
          congr 1
          exact congrArg (fun T : Finset α ↦ (T : Set α)) hleaf.symm
        · simp only [↓reduceIte]
          congr 1
          funext w
          have hleaf : (encodeLeaf part (padBits (e (true, w))) S 0).2 =
              (encodeLeaf part (padBits w) S₁ 0).2 := by
            rw [encodeLeaf_some part (padBits (e (true, w))) hsplit hcard_lt 0]
            have hbit0 : padBits (e (true, w)) 0 = true := by simp [padBits, e]
            simp only [hbit0, ↓reduceIte]
            exact encodeLeaf_congr_bits part _ _ S₁ 1 0 fun t ht ↦ by
              have ht1 : 1 + t < m + 1 := by omega
              have htm : t < m := by omega
              simp only [padBits, ht1, ↓reduceDIte, zero_add, htm, e, Fin.consEquiv_apply]
              have hsucc : (⟨1 + t, ht1⟩ : Fin (m + 1)) = (⟨t, htm⟩ : Fin m).succ := by
                ext; simp [Nat.add_comm]
              rw [hsucc, Fin.cons_succ]
          congr 1
          exact congrArg (fun T : Finset α ↦ (T : Set α)) hleaf.symm
  rw [stegoPMF, haux (activeSupport Q) Finset.Subset.rfl (activeSupport_nonempty Q) _ d hd]
  congr 1
  funext w
  simp only [encodeBitsTokenPMF, encodeBitsPMF, PMF.map_comp, Function.comp_def]
  exact (PMF.map_id _).symm

/-- Exact Shannon entropy identity for an equiprobable mixture of two disjoint-support
distributions: `H((P₀ + P₁) / 2) = 1 + (H(P₀) + H(P₁)) / 2`. -/
theorem entropy_half_mix_of_disjoint [Finite α] (P₀ P₁ : PMF α)
    (hdisj : Disjoint P₀.support P₁.support) :
    tokenEntropy ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
        if b then P₁ else P₀) =
      1 + (tokenEntropy P₀ + tokenEntropy P₁) / 2 := by
  let _ := Fintype.ofFinite α
  set M : PMF α := (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
    if b then P₁ else P₀
  have hM : ∀ a : α, (M a).toReal = ((P₀ a).toReal + (P₁ a).toReal) / 2 := by
    intro a
    rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [tokenEntropy_eq_sum_surprisal, tokenEntropy_eq_sum_surprisal, tokenEntropy_eq_sum_surprisal]
  have hterm : ∀ a : α,
      (M a).toReal * tokenSurprisal M a =
        ((P₀ a).toReal + (P₁ a).toReal) / 2 +
          ((P₀ a).toReal * tokenSurprisal P₀ a +
           (P₁ a).toReal * tokenSurprisal P₁ a) / 2 := by
    intro a
    rw [tokenSurprisal_eq_neg_logb, tokenSurprisal_eq_neg_logb, tokenSurprisal_eq_neg_logb, hM a]
    by_cases h0 : a ∈ P₀.support
    · have h1not : a ∉ P₁.support := Set.disjoint_left.mp hdisj h0
      have h1 : (P₁ a).toReal = 0 := by
        have : P₁ a = 0 := by simpa [PMF.mem_support_iff] using h1not
        simp [this]
      have h0pos : 0 < (P₀ a).toReal := ENNReal.toReal_pos h0 (PMF.apply_ne_top P₀ a)
      rw [h1, add_zero, zero_mul, add_zero, Real.logb_div h0pos.ne' two_ne_zero,
        Real.logb_self_eq_one one_lt_two]
      ring
    · have h0z : (P₀ a).toReal = 0 := by
        have : P₀ a = 0 := by simpa [PMF.mem_support_iff] using h0
        simp [this]
      by_cases h1 : a ∈ P₁.support
      · have h1pos : 0 < (P₁ a).toReal := ENNReal.toReal_pos h1 (PMF.apply_ne_top P₁ a)
        rw [h0z, zero_add, zero_mul, zero_add, Real.logb_div h1pos.ne' two_ne_zero,
          Real.logb_self_eq_one one_lt_two]
        ring
      · have h1z : (P₁ a).toReal = 0 := by
          have : P₁ a = 0 := by simpa [PMF.mem_support_iff] using h1
          simp [this]
        simp [h0z, h1z]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    Cslib.Probability.PMF.sum_toReal]
  ring

/-- Shannon entropy upper bound on bit rate (`main.tex:106`): the expected number of uniform random
message bits encoded per token never exceeds the Shannon entropy of the induced stego token
distribution `stegoPMF`. -/
theorem expectedEncodedBits_le_entropy_stego [Finite α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part) :
    expectedEncodedBits Q part ≤ tokenEntropy (stegoPMF Q part) := by
  have haux : ∀ (S : Finset α), S ⊆ activeSupport Q → S.Nonempty →
      ∀ (hsupp : ∃ a ∈ (S : Set α), a ∈ Q.support),
      expectedEncodedBitsAux part S ≤ tokenEntropy (stegoPMFAux Q part S hsupp) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      intro hS _ hsupp
      cases hsplit : part S with
      | none =>
        rw [expectedEncodedBitsAux_none part hsplit, stegoPMFAux_none Q part hsupp hsplit]
        exact Cslib.Probability.PMF.entropy_nonneg _
      | some p =>
        rcases p with ⟨S₀, S₁⟩
        have hcard_lt := hpart.card_lt hS hsplit
        obtain ⟨hdisj, _, hne0, hne1, _⟩ := hpart S S₀ S₁ hS hsplit
        obtain ⟨hsub0, hsub1, hsupp0, hsupp1⟩ := hpart.split_sub_support hS hsplit
        rw [expectedEncodedBitsAux_some part hsplit hcard_lt,
          stegoPMFAux_some Q part hsupp hsplit hcard_lt hsupp0 hsupp1]
        have hdisj_supp : Disjoint (stegoPMFAux Q part S₀ hsupp0).support
            (stegoPMFAux Q part S₁ hsupp1).support := by
          rw [support_stegoPMFAux hpart S₀ hsub0 hne0 hsupp0,
            support_stegoPMFAux hpart S₁ hsub1 hne1 hsupp1]
          exact Finset.disjoint_coe.mpr hdisj
        rw [entropy_half_mix_of_disjoint _ _ hdisj_supp]
        have h0 := ih S₀.card (by omega) S₀ rfl hsub0 hne0 hsupp0
        have h1 := ih S₁.card (by omega) S₁ rfl hsub1 hne1 hsupp1
        linarith
  exact haux (activeSupport Q) Finset.Subset.rfl (activeSupport_nonempty Q) _

/-- Exact Shannon entropy decomposition of a filtered distribution `Q|_S` across a disjoint
partition `(S₀, S₁)` of `S`:
`H(Q|_S) = splitEntropy Q S₀ S₁ + p H(Q|_{S₀}) + (1 - p) H(Q|_{S₁})`. -/
theorem entropy_filter_split [Finite α] [DecidableEq α] (Q : PMF α) {S S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) (hunion : S₀ ∪ S₁ = S)
    (hS : ∃ a ∈ (S : Set α), a ∈ Q.support)
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support) :
    tokenEntropy (Q.filter (S : Set α) hS) =
      splitEntropy Q S₀ S₁ +
        (subsetMass Q S₀ / subsetMass Q S) * tokenEntropy (Q.filter (S₀ : Set α) h₀) +
        (subsetMass Q S₁ / subsetMass Q S) * tokenEntropy (Q.filter (S₁ : Set α) h₁) := by
  let _ := Fintype.ofFinite α
  have hm0 : 0 < subsetMass Q S₀ := (subsetMass_pos_iff Q S₀).mpr h₀
  have hm1 : 0 < subsetMass Q S₁ := (subsetMass_pos_iff Q S₁).mpr h₁
  have hmS : subsetMass Q S = subsetMass Q S₀ + subsetMass Q S₁ := by
    rw [← hunion, subsetMass_union_of_disjoint Q hdisj]
  have hmS_pos : 0 < subsetMass Q S := by linarith
  have hpart : ∀ (T : Finset α) (hT : ∃ a ∈ (T : Set α), a ∈ Q.support),
      T ⊆ S →
      ∑ a ∈ T, ((Q.filter (S : Set α) hS) a).toReal *
          Cslib.Probability.PMF.surprisal (Q.filter (S : Set α) hS) a =
        (subsetMass Q T / subsetMass Q S) *
          (-Real.logb 2 (subsetMass Q T / subsetMass Q S) +
            tokenEntropy (Q.filter (T : Set α) hT)) := by
    intro T hT hTS
    have hmT : 0 < subsetMass Q T := (subsetMass_pos_iff Q T).mpr hT
    rw [tokenEntropy_eq_sum_surprisal]
    have hsumT :
        ∑ a : α, ((Q.filter (T : Set α) hT) a).toReal *
            tokenSurprisal (Q.filter (T : Set α) hT) a =
          ∑ a ∈ T, ((Q.filter (T : Set α) hT) a).toReal *
            tokenSurprisal (Q.filter (T : Set α) hT) a := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
      rw [Cslib.Probability.PMF.filter_apply_toReal]
      simp [ha]
    rw [hsumT]
    have hpt : ∀ a ∈ T,
        ((Q.filter (S : Set α) hS) a).toReal *
            tokenSurprisal (Q.filter (S : Set α) hS) a =
          (Q a).toReal / subsetMass Q S * (-Real.logb 2 (subsetMass Q T / subsetMass Q S)) +
            (subsetMass Q T / subsetMass Q S) *
              (((Q.filter (T : Set α) hT) a).toReal *
                tokenSurprisal (Q.filter (T : Set α) hT) a) := by
      intro a ha
      have haS : a ∈ S := hTS ha
      rw [tokenSurprisal_eq_neg_logb, tokenSurprisal_eq_neg_logb,
        Cslib.Probability.PMF.filter_apply_toReal, Cslib.Probability.PMF.filter_apply_toReal,
        ← subsetMass_eq_toOuterMeasure, ← subsetMass_eq_toOuterMeasure]
      simp only [Finset.mem_coe, ha, haS, ↓reduceIte]
      by_cases hQa : (Q a).toReal = 0
      · simp [hQa]
      · have hpos : 0 < (Q a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQa)
        have hfac : (Q a).toReal / subsetMass Q S =
            (subsetMass Q T / subsetMass Q S) * ((Q a).toReal / subsetMass Q T) := by
          field_simp [hmT.ne', hmS_pos.ne']
        have hlog_eq : Real.logb 2 ((Q a).toReal / subsetMass Q S) =
            Real.logb 2 (subsetMass Q T / subsetMass Q S) +
              Real.logb 2 ((Q a).toReal / subsetMass Q T) := by
          rw [hfac, Real.logb_mul (div_ne_zero hmT.ne' hmS_pos.ne') (div_ne_zero hpos.ne' hmT.ne')]
        rw [hlog_eq]
        field_simp [hmT.ne', hmS_pos.ne']
        ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.mul_sum, ← subsetMass_eq_sum]
    ring
  rw [tokenEntropy_eq_sum_surprisal]
  have hsumS :
      ∑ a : α, ((Q.filter (S : Set α) hS) a).toReal *
          tokenSurprisal (Q.filter (S : Set α) hS) a =
        ∑ a ∈ S, ((Q.filter (S : Set α) hS) a).toReal *
          tokenSurprisal (Q.filter (S : Set α) hS) a := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    rw [Cslib.Probability.PMF.filter_apply_toReal]
    simp [ha]
  have hsplit_sum : ∀ f : α → ℝ, ∑ a ∈ S, f a = ∑ a ∈ S₀, f a + ∑ a ∈ S₁, f a := fun f ↦ by
    rw [← hunion, Finset.sum_union hdisj]
  rw [hsumS, hsplit_sum,
    hpart S₀ h₀ (hunion ▸ Finset.subset_union_left),
    hpart S₁ h₁ (hunion ▸ Finset.subset_union_right),
    splitEntropy_eq_binaryEntropyBits, ← hmS, binaryEntropyBits_eq]
  have h1sub : 1 - subsetMass Q S₀ / subsetMass Q S = subsetMass Q S₁ / subsetMass Q S := by
    rw [one_sub_div hmS_pos.ne', hmS]
    ring
  rw [h1sub]
  ring

/-- Expected number of decoded bits under the cover distribution `Q` (`main.tex:106, 232`). -/
noncomputable def expectedDecodedBits [Fintype α] [DecidableEq α] (Q : PMF α)
    (part : Finset α → Option (Finset α × Finset α)) : ℝ :=
  ∑ a : α, (Q a).toReal * ((decodeBits Q part a).length : ℝ)

/-- Entropy upper bound on cover-distribution bit rate (`main.tex:106`):
`H_s * expectedDecodedBits Q part ≤ tokenEntropy Q` (so for exact splits `H_s = 1`, the expected
bitrate is bounded above by the Shannon entropy `H(Q)`). -/
theorem mul_expectedDecodedBits_le_entropy_cover [Fintype α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part) :
    H_s * expectedDecodedBits Q part ≤ tokenEntropy Q := by
  have haux : ∀ (S : Finset α), S ⊆ activeSupport Q → S.Nonempty →
      ∀ (hsupp : ∃ a ∈ (S : Set α), a ∈ Q.support),
      H_s * (∑ a ∈ S, ((Q.filter (S : Set α) hsupp) a).toReal *
          ((decodeBitsAux part S a).length : ℝ)) ≤
        tokenEntropy (Q.filter (S : Set α) hsupp) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      intro hS _ hsupp
      cases hsplit : part S with
      | none =>
        have hlen0 : ∀ a ∈ S, ((decodeBitsAux part S a).length : ℝ) = 0 := by
          intro a _
          rw [decodeBitsAux_none part hsplit a]
          simp
        have hzero :
            ∑ a ∈ S, ((Q.filter (S : Set α) hsupp) a).toReal *
              ((decodeBitsAux part S a).length : ℝ) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by rw [hlen0 a ha, mul_zero]
        rw [hzero, mul_zero]
        exact Cslib.Probability.PMF.entropy_nonneg _
      | some p =>
        rcases p with ⟨S₀, S₁⟩
        have hcard_lt := hpart.card_lt hS hsplit
        obtain ⟨hdisj, hunion, hne0, hne1, hH⟩ := hpart S S₀ S₁ hS hsplit
        obtain ⟨hsub0, hsub1, hsupp0, hsupp1⟩ := hpart.split_sub_support hS hsplit
        obtain ⟨hm0, hm1, hmS, hmS_pos⟩ := split_subset_masses Q hdisj hunion hsupp0 hsupp1
        have hsum_split :
            ∑ a ∈ S, ((Q.filter (S : Set α) hsupp) a).toReal *
                ((decodeBitsAux part S a).length : ℝ) =
              1 + (subsetMass Q S₀ / subsetMass Q S) *
                  (∑ a ∈ S₀, ((Q.filter (S₀ : Set α) hsupp0) a).toReal *
                    ((decodeBitsAux part S₀ a).length : ℝ)) +
                (subsetMass Q S₁ / subsetMass Q S) *
                  (∑ a ∈ S₁, ((Q.filter (S₁ : Set α) hsupp1) a).toReal *
                    ((decodeBitsAux part S₁ a).length : ℝ)) := by
          have hsum_u : ∀ f : α → ℝ, ∑ a ∈ S, f a = ∑ a ∈ S₀, f a + ∑ a ∈ S₁, f a := fun f ↦ by
            rw [← hunion, Finset.sum_union hdisj]
          rw [hsum_u]
          have h0_eq :
              ∑ a ∈ S₀, ((Q.filter (S : Set α) hsupp) a).toReal *
                  ((decodeBitsAux part S a).length : ℝ) =
                subsetMass Q S₀ / subsetMass Q S +
                  (subsetMass Q S₀ / subsetMass Q S) *
                    ∑ a ∈ S₀, ((Q.filter (S₀ : Set α) hsupp0) a).toReal *
                      ((decodeBitsAux part S₀ a).length : ℝ) := by
            have hpt : ∀ a ∈ S₀,
                ((Q.filter (S : Set α) hsupp) a).toReal *
                    ((decodeBitsAux part S a).length : ℝ) =
                  (Q a).toReal / subsetMass Q S +
                    (subsetMass Q S₀ / subsetMass Q S) *
                      (((Q.filter (S₀ : Set α) hsupp0) a).toReal *
                        ((decodeBitsAux part S₀ a).length : ℝ)) := by
              intro a ha
              have haS : a ∈ S := by rw [← hunion]; exact Finset.mem_union_left S₁ ha
              rw [decodeBitsAux_some part hsplit hcard_lt a]
              simp only [ha, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one,
                Cslib.Probability.PMF.filter_apply_toReal, Finset.mem_coe, haS,
                ← subsetMass_eq_toOuterMeasure]
              field_simp [hm0.ne', hmS_pos.ne']
              ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div,
              ← subsetMass_eq_sum, ← Finset.mul_sum]
          have h1_eq :
              ∑ a ∈ S₁, ((Q.filter (S : Set α) hsupp) a).toReal *
                  ((decodeBitsAux part S a).length : ℝ) =
                subsetMass Q S₁ / subsetMass Q S +
                  (subsetMass Q S₁ / subsetMass Q S) *
                    ∑ a ∈ S₁, ((Q.filter (S₁ : Set α) hsupp1) a).toReal *
                      ((decodeBitsAux part S₁ a).length : ℝ) := by
            have hpt : ∀ a ∈ S₁,
                ((Q.filter (S : Set α) hsupp) a).toReal *
                    ((decodeBitsAux part S a).length : ℝ) =
                  (Q a).toReal / subsetMass Q S +
                    (subsetMass Q S₁ / subsetMass Q S) *
                      (((Q.filter (S₁ : Set α) hsupp1) a).toReal *
                        ((decodeBitsAux part S₁ a).length : ℝ)) := by
              intro a ha
              have haS : a ∈ S := by rw [← hunion]; exact Finset.mem_union_right S₀ ha
              have ha0 : a ∉ S₀ := Finset.disjoint_right.mp hdisj ha
              rw [decodeBitsAux_some part hsplit hcard_lt a]
              simp only [ha0, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one,
                Cslib.Probability.PMF.filter_apply_toReal, Finset.mem_coe, haS, ha,
                ← subsetMass_eq_toOuterMeasure]
              field_simp [hm1.ne', hmS_pos.ne']
              ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_div,
              ← subsetMass_eq_sum, ← Finset.mul_sum]
          rw [h0_eq, h1_eq]
          have hadd1 : subsetMass Q S₀ / subsetMass Q S + subsetMass Q S₁ / subsetMass Q S = 1 := by
            rw [← add_div, ← hmS, div_self hmS_pos.ne']
          linarith
        rw [hsum_split, entropy_filter_split Q hdisj hunion hsupp hsupp0 hsupp1]
        have ih0 := ih S₀.card (by omega) S₀ rfl hsub0 hne0 hsupp0
        have ih1 := ih S₁.card (by omega) S₁ rfl hsub1 hne1 hsupp1
        have hp0 : 0 ≤ subsetMass Q S₀ / subsetMass Q S := by positivity
        have hp1 : 0 ≤ subsetMass Q S₁ / subsetMass Q S := by positivity
        have hmul0 := mul_le_mul_of_nonneg_left ih0 hp0
        have hmul1 := mul_le_mul_of_nonneg_left ih1 hp1
        linarith
  have hmain := haux (activeSupport Q) Finset.Subset.rfl (activeSupport_nonempty Q)
    (exists_mem_support_of_subset Q Finset.Subset.rfl (activeSupport_nonempty Q))
  rw [filter_activeSupport_eq_self] at hmain
  have hsum_eq :
      ∑ a ∈ activeSupport Q, (Q a).toReal * ((decodeBitsAux part (activeSupport Q) a).length : ℝ) =
        expectedDecodedBits Q part := by
    rw [expectedDecodedBits]
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have hQa : Q a = 0 := by
      have : a ∉ Q.support := fun hsup ↦ ha ((mem_activeSupport Q a).mpr hsup)
      simpa [PMF.mem_support_iff] using this
    simp [hQa]
  rw [hsum_eq] at hmain
  exact hmain

/-- Recursive KL-divergence decomposition for an equiprobable mixture of disjoint-support
distributions relative to a filtered base distribution `Q|_S`. -/
private theorem klDiv_half_mix_filter [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : PMF α) {S S₀ S₁ : Finset α}
    (hdisj : Disjoint S₀ S₁) (hunion : S₀ ∪ S₁ = S)
    (hS : ∃ a ∈ (S : Set α), a ∈ Q.support)
    (h₀ : ∃ a ∈ (S₀ : Set α), a ∈ Q.support)
    (h₁ : ∃ a ∈ (S₁ : Set α), a ∈ Q.support)
    (P₀ P₁ : PMF α) (hP₀ : P₀.support = (S₀ : Set α)) (hP₁ : P₁.support = (S₁ : Set α))
    (hS_sub : S ⊆ activeSupport Q) :
    (InformationTheory.klDiv
        ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
          if b then P₁ else P₀).toMeasure
        (Q.filter (S : Set α) hS).toMeasure).toReal / Real.log 2 =
      cachinKLBits ((subsetMass Q S₁ - subsetMass Q S₀) / subsetMass Q S) +
        ((InformationTheory.klDiv P₀.toMeasure (Q.filter (S₀ : Set α) h₀).toMeasure).toReal /
            Real.log 2 +
          (InformationTheory.klDiv P₁.toMeasure (Q.filter (S₁ : Set α) h₁).toMeasure).toReal /
            Real.log 2) / 2 := by
  let _ := Fintype.ofFinite α
  set M : PMF α := (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
    if b then P₁ else P₀
  have hm0 : 0 < subsetMass Q S₀ := (subsetMass_pos_iff Q S₀).mpr h₀
  have hm1 : 0 < subsetMass Q S₁ := (subsetMass_pos_iff Q S₁).mpr h₁
  have hmS : subsetMass Q S = subsetMass Q S₀ + subsetMass Q S₁ := by
    rw [← hunion, subsetMass_union_of_disjoint Q hdisj]
  have hmS_pos : 0 < subsetMass Q S := by linarith
  have hsub_filter : ∀ (T : Finset α) (hT : ∃ a ∈ (T : Set α), a ∈ Q.support),
      T ⊆ S → (Q.filter (T : Set α) hT).support = (T : Set α) := by
    intro T _ hTS
    ext a
    simp only [PMF.mem_support_filter_iff, Finset.mem_coe, and_iff_left_iff_imp]
    intro ha
    exact (mem_activeSupport Q a).mp (hS_sub (hTS ha))
  have hsupp_M : M.support ⊆ (Q.filter (S : Set α) hS).support := by
    rw [hsub_filter S hS Finset.Subset.rfl]
    intro a ha
    simp only [M, PMF.support_bind, Set.mem_iUnion, exists_prop, Bool.exists_bool,
      Cslib.Probability.PMF.uniformOfFintype_apply, PMF.mem_support_iff, ne_eq,
      ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true, true_and,
      Bool.false_eq_true, ↓reduceIte] at ha
    have ha' : a ∈ P₀.support ∨ a ∈ P₁.support := ha.imp (fun h ↦ h) (fun h ↦ h)
    rw [hP₀, hP₁] at ha'
    rw [← hunion, Finset.coe_union]
    exact ha'
  have hsupp0 : P₀.support ⊆ (Q.filter (S₀ : Set α) h₀).support := by
    rw [hP₀, hsub_filter S₀ h₀ (hunion ▸ Finset.subset_union_left)]
  have hsupp1 : P₁.support ⊆ (Q.filter (S₁ : Set α) h₁).support := by
    rw [hP₁, hsub_filter S₁ h₁ (hunion ▸ Finset.subset_union_right)]
  rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp_M,
    Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp0,
    Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp1]
  have hM : ∀ a : α, (M a).toReal = ((P₀ a).toReal + (P₁ a).toReal) / 2 := by
    intro a
    rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true]
    ring
  have hsum_on : ∀ (P : PMF α) (T : Finset α), P.support = (T : Set α) →
      ∀ (f : α → ℝ), (∑ a : α, (P a).toReal * f a) = ∑ a ∈ T, (P a).toReal * f a := by
    intro P T hPT f
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have hnot : a ∉ P.support := by rwa [hPT]
    have hPa : P a = 0 := by simpa [PMF.mem_support_iff] using hnot
    simp [hPa]
  have hsum_M :
      ∑ a : α, (M a).toReal * Real.log ((M a).toReal / ((Q.filter (S : Set α) hS) a).toReal) =
        ∑ a ∈ S, (M a).toReal * Real.log ((M a).toReal / ((Q.filter (S : Set α) hS) a).toReal) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have hnot : a ∉ M.support := fun hMa ↦ by
      have := hsupp_M hMa
      rw [hsub_filter S hS Finset.Subset.rfl] at this
      exact ha this
    have hMa : M a = 0 := by simpa [PMF.mem_support_iff] using hnot
    simp [hMa]
  have hsplit_M : ∀ f : α → ℝ, ∑ a ∈ S, f a = ∑ a ∈ S₀, f a + ∑ a ∈ S₁, f a := fun f ↦ by
    rw [← hunion, Finset.sum_union hdisj]
  rw [hsum_M, hsplit_M]
  have hpart0 :
      ∑ a ∈ S₀, (M a).toReal * Real.log ((M a).toReal / ((Q.filter (S : Set α) hS) a).toReal) =
        -(1 / 2) * Real.log (2 * (subsetMass Q S₀ / subsetMass Q S)) +
          (1 / 2) * ∑ a : α, (P₀ a).toReal *
            Real.log ((P₀ a).toReal / ((Q.filter (S₀ : Set α) h₀) a).toReal) := by
    rw [hsum_on P₀ S₀ hP₀]
    have hpt : ∀ a ∈ S₀,
        (M a).toReal * Real.log ((M a).toReal / ((Q.filter (S : Set α) hS) a).toReal) =
          (P₀ a).toReal * (-(1 / 2) * Real.log (2 * (subsetMass Q S₀ / subsetMass Q S))) +
            (1 / 2) * ((P₀ a).toReal *
              Real.log ((P₀ a).toReal / ((Q.filter (S₀ : Set α) h₀) a).toReal)) := by
      intro a ha
      have haS : a ∈ S := by rw [← hunion]; exact Finset.mem_union_left S₁ ha
      have ha1 : a ∉ S₁ := Finset.disjoint_left.mp hdisj ha
      have hP1a : (P₁ a).toReal = 0 := by
        have : a ∉ P₁.support := by rwa [hP₁]
        have h0' : P₁ a = 0 := by simpa [PMF.mem_support_iff] using this
        simp [h0']
      have hP0pos : 0 < (P₀ a).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff P₀ a).mp (by rw [hP₀]; exact ha))
          (PMF.apply_ne_top P₀ a)
      have hQpos : 0 < (Q a).toReal :=
        ENNReal.toReal_pos ((mem_activeSupport Q a).mp (hS_sub haS)) (PMF.apply_ne_top Q a)
      rw [hM a, hP1a, add_zero, Cslib.Probability.PMF.filter_apply_toReal,
        Cslib.Probability.PMF.filter_apply_toReal, ← subsetMass_eq_toOuterMeasure,
        ← subsetMass_eq_toOuterMeasure]
      simp only [Finset.mem_coe, ha, haS, ↓reduceIte]
      have hratio : ((P₀ a).toReal / 2) / ((Q a).toReal / subsetMass Q S) =
          (2 * (subsetMass Q S₀ / subsetMass Q S))⁻¹ *
            ((P₀ a).toReal / ((Q a).toReal / subsetMass Q S₀)) := by
        field_simp [hm0.ne', hmS_pos.ne', hQpos.ne']
      rw [hratio, Real.log_mul (by positivity) (by positivity), Real.log_inv]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsumP0 : ∑ a ∈ S₀, (P₀ a).toReal = 1 := by
      rw [← Cslib.Probability.PMF.sum_toReal P₀]
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
      have hnot : a ∉ P₀.support := by rwa [hP₀]
      have hPa : P₀ a = 0 := by simpa [PMF.mem_support_iff] using hnot
      simp [hPa]
    rw [hsumP0, one_mul]
  have hpart1 :
      ∑ a ∈ S₁, (M a).toReal * Real.log ((M a).toReal / ((Q.filter (S : Set α) hS) a).toReal) =
        -(1 / 2) * Real.log (2 * (subsetMass Q S₁ / subsetMass Q S)) +
          (1 / 2) * ∑ a : α, (P₁ a).toReal *
            Real.log ((P₁ a).toReal / ((Q.filter (S₁ : Set α) h₁) a).toReal) := by
    rw [hsum_on P₁ S₁ hP₁]
    have hpt : ∀ a ∈ S₁,
        (M a).toReal * Real.log ((M a).toReal / ((Q.filter (S : Set α) hS) a).toReal) =
          (P₁ a).toReal * (-(1 / 2) * Real.log (2 * (subsetMass Q S₁ / subsetMass Q S))) +
            (1 / 2) * ((P₁ a).toReal *
              Real.log ((P₁ a).toReal / ((Q.filter (S₁ : Set α) h₁) a).toReal)) := by
      intro a ha
      have haS : a ∈ S := by rw [← hunion]; exact Finset.mem_union_right S₀ ha
      have ha0 : a ∉ S₀ := Finset.disjoint_right.mp hdisj ha
      have hP0a : (P₀ a).toReal = 0 := by
        have : a ∉ P₀.support := by rwa [hP₀]
        have h0' : P₀ a = 0 := by simpa [PMF.mem_support_iff] using this
        simp [h0']
      have hP1pos : 0 < (P₁ a).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff P₁ a).mp (by rw [hP₁]; exact ha))
          (PMF.apply_ne_top P₁ a)
      have hQpos : 0 < (Q a).toReal :=
        ENNReal.toReal_pos ((mem_activeSupport Q a).mp (hS_sub haS)) (PMF.apply_ne_top Q a)
      rw [hM a, hP0a, zero_add, Cslib.Probability.PMF.filter_apply_toReal,
        Cslib.Probability.PMF.filter_apply_toReal, ← subsetMass_eq_toOuterMeasure,
        ← subsetMass_eq_toOuterMeasure]
      simp only [Finset.mem_coe, ha, haS, ↓reduceIte]
      have hratio : ((P₁ a).toReal / 2) / ((Q a).toReal / subsetMass Q S) =
          (2 * (subsetMass Q S₁ / subsetMass Q S))⁻¹ *
            ((P₁ a).toReal / ((Q a).toReal / subsetMass Q S₁)) := by
        field_simp [hm1.ne', hmS_pos.ne', hQpos.ne']
      rw [hratio, Real.log_mul (by positivity) (by positivity), Real.log_inv]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsumP1 : ∑ a ∈ S₁, (P₁ a).toReal = 1 := by
      rw [← Cslib.Probability.PMF.sum_toReal P₁]
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
      have hnot : a ∉ P₁.support := by rwa [hP₁]
      have hPa : P₁ a = 0 := by simpa [PMF.mem_support_iff] using hnot
      simp [hPa]
    rw [hsumP1, one_mul]
  rw [hpart0, hpart1, cachinKLBits_eq, Real.logb]
  have hprod :
      (2 * (subsetMass Q S₀ / subsetMass Q S)) * (2 * (subsetMass Q S₁ / subsetMass Q S)) =
        1 - ((subsetMass Q S₁ - subsetMass Q S₀) / subsetMass Q S) ^ 2 := by
    field_simp [hmS_pos.ne']
    nlinarith [hmS]
  have hlog_prod :
      Real.log (1 - ((subsetMass Q S₁ - subsetMass Q S₀) / subsetMass Q S) ^ 2) =
        Real.log (2 * (subsetMass Q S₀ / subsetMass Q S)) +
          Real.log (2 * (subsetMass Q S₁ / subsetMass Q S)) := by
    rw [← hprod, Real.log_mul (by positivity) (by positivity)]
  rw [hlog_prod]
  ring

/-- Multi-step recursive Cachin KL-divergence bound for Algorithm 1 (`main.tex:134, 187-189`):
whenever `1 - H_s ≤ 1 / (4 log 2)`,
`D_KL(stegoPMF Q part ‖ Q) / log 2 ≤ expectedEncodedBits Q part * 2 (1 - H_s)`. -/
theorem klDiv_stegoPMF_le [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part)
    (hHs_close : 1 - H_s ≤ 1 / (4 * Real.log 2)) :
    (InformationTheory.klDiv (stegoPMF Q part).toMeasure Q.toMeasure).toReal / Real.log 2 ≤
      expectedEncodedBits Q part * (2 * (1 - H_s)) := by
  have haux : ∀ (S : Finset α), S ⊆ activeSupport Q → S.Nonempty →
      ∀ (hsupp : ∃ a ∈ (S : Set α), a ∈ Q.support),
      (InformationTheory.klDiv (stegoPMFAux Q part S hsupp).toMeasure
          (Q.filter (S : Set α) hsupp).toMeasure).toReal / Real.log 2 ≤
        expectedEncodedBitsAux part S * (2 * (1 - H_s)) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      intro hS _ hsupp
      cases hsplit : part S with
      | none =>
        rw [stegoPMFAux_none Q part hsupp hsplit, expectedEncodedBitsAux_none part hsplit]
        simp [InformationTheory.klDiv_self]
      | some p =>
        rcases p with ⟨S₀, S₁⟩
        have hcard_lt := hpart.card_lt hS hsplit
        obtain ⟨hdisj, hunion, hne0, hne1, hH⟩ := hpart S S₀ S₁ hS hsplit
        obtain ⟨hsub0, hsub1, hsupp0, hsupp1⟩ := hpart.split_sub_support hS hsplit
        rw [stegoPMFAux_some Q part hsupp hsplit hcard_lt hsupp0 hsupp1,
          expectedEncodedBitsAux_some part hsplit hcard_lt]
        rw [klDiv_half_mix_filter Q hdisj hunion hsupp hsupp0 hsupp1 _ _
          (support_stegoPMFAux hpart S₀ hsub0 hne0 hsupp0)
          (support_stegoPMFAux hpart S₁ hsub1 hne1 hsupp1) hS]
        obtain ⟨hm0, hm1, hmS, hmS_pos⟩ := split_subset_masses Q hdisj hunion hsupp0 hsupp1
        set δ : ℝ := (subsetMass Q S₁ - subsetMass Q S₀) / subsetMass Q S
        have hδ_lo : -1 ≤ δ := by
          rw [le_div_iff₀ hmS_pos]; linarith
        have hδ_hi : δ ≤ 1 := by
          rw [div_le_one hmS_pos]; linarith
        have hHδ : H_s ≤ splitEntropyDelta δ := by
          rw [splitEntropy_eq_splitEntropyDelta Q (by linarith), ← hmS] at hH
          exact hH
        have hstep := cachinKLBits_le_two_mul_one_sub hδ_lo hδ_hi hHδ hHs_close
        have ih0 := ih S₀.card (by omega) S₀ rfl hsub0 hne0 hsupp0
        have ih1 := ih S₁.card (by omega) S₁ rfl hsub1 hne1 hsupp1
        linarith
  have hmain := haux (activeSupport Q) Finset.Subset.rfl (activeSupport_nonempty Q)
    (exists_mem_support_of_subset Q Finset.Subset.rfl (activeSupport_nonempty Q))
  rwa [filter_activeSupport_eq_self] at hmain

/-- Pinsker-derived multi-step statistical distance bound for Algorithm 1
(`main.tex:188, 236-237`):
`dist (stegoPMF Q part) Q ≤ √(expectedEncodedBits Q part * log 2 * (1 - H_s))`. -/
theorem dist_stegoPMF_le_sqrt [Fintype α] [DecidableEq α]
    (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part)
    (hHs_close : 1 - H_s ≤ 1 / (4 * Real.log 2)) :
    dist (stegoPMF Q part) Q ≤
      Real.sqrt (expectedEncodedBits Q part * Real.log 2 * (1 - H_s)) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hsupp : (stegoPMF Q part).support ⊆ Q.support := (support_stegoPMF Q part hpart).subset
  have hpinsker := Cslib.Probability.PMF.dist_le_sqrt_toReal_klDiv_div_two hsupp
  have hkl := klDiv_stegoPMF_le Q part hpart hHs_close
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hkl_nats : (InformationTheory.klDiv (stegoPMF Q part).toMeasure Q.toMeasure).toReal / 2 ≤
      expectedEncodedBits Q part * Real.log 2 * (1 - H_s) := by
    have hmul := (div_le_iff₀ hlog).mp hkl
    linarith
  exact hpinsker.trans (Real.sqrt_le_sqrt hkl_nats)

/-- Linear multi-step statistical distance bound (valid for any `H_s` without requiring closeness
to `1`): `dist Q (stegoPMF Q part) ≤ expectedEncodedBits Q part * √(log 2 / 2 * (1 - H_s))`. -/
theorem dist_stegoPMF_le_linear [Fintype α] [DecidableEq α] (Q : PMF α) {H_s : ℝ}
    (part : Finset α → Option (Finset α × Finset α)) (hpart : IsValidPartitioner Q H_s part) :
    dist Q (stegoPMF Q part) ≤
      expectedEncodedBits Q part * Real.sqrt (Real.log 2 / 2 * (1 - H_s)) := by
  have haux : ∀ (S : Finset α), S ⊆ activeSupport Q → S.Nonempty →
      ∀ (hsupp : ∃ a ∈ (S : Set α), a ∈ Q.support),
      dist (Q.filter (S : Set α) hsupp) (stegoPMFAux Q part S hsupp) ≤
        expectedEncodedBitsAux part S * Real.sqrt (Real.log 2 / 2 * (1 - H_s)) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      intro hS _ hsupp
      cases hsplit : part S with
      | none =>
        rw [stegoPMFAux_none Q part hsupp hsplit, expectedEncodedBitsAux_none part hsplit]
        simp
      | some p =>
        rcases p with ⟨S₀, S₁⟩
        have hcard_lt := hpart.card_lt hS hsplit
        obtain ⟨hdisj, hunion, hne0, hne1, hH⟩ := hpart S S₀ S₁ hS hsplit
        obtain ⟨hsub0, hsub1, hsupp0, hsupp1⟩ := hpart.split_sub_support hS hsplit
        rw [stegoPMFAux_some Q part hsupp hsplit hcard_lt hsupp0 hsupp1,
          expectedEncodedBitsAux_some part hsplit hcard_lt]
        set Q_S := Q.filter (S : Set α) hsupp
        set Q₀ := Q.filter (S₀ : Set α) hsupp0
        set Q₁ := Q.filter (S₁ : Set α) hsupp1
        set M_mid : PMF α := (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
          if b then Q₁ else Q₀
        set M_stego : PMF α := (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
          if b then stegoPMFAux Q part S₁ hsupp1 else stegoPMFAux Q part S₀ hsupp0
        have htri : dist Q_S M_stego ≤ dist Q_S M_mid + dist M_mid M_stego :=
          dist_triangle Q_S M_mid M_stego
        obtain ⟨_, _, _, hmS_pos⟩ := split_subset_masses Q hdisj hunion hsupp0 hsupp1
        have hdist1 : dist Q_S M_mid ≤ Real.sqrt (Real.log 2 / 2 * (1 - H_s)) := by
          have hsupp_S0 : ∃ a ∈ (S₀ : Set α), a ∈ Q_S.support := by
            obtain ⟨a, ha0, haQ⟩ := hsupp0
            refine ⟨a, ha0, ?_⟩
            rw [PMF.mem_support_filter_iff]
            exact ⟨by rw [← hunion]; exact Finset.mem_union_left S₁ ha0, haQ⟩
          have hsupp_S1 : ∃ a ∈ (S₁ : Set α), a ∈ Q_S.support := by
            obtain ⟨a, ha1, haQ⟩ := hsupp1
            refine ⟨a, ha1, ?_⟩
            rw [PMF.mem_support_filter_iff]
            exact ⟨by rw [← hunion]; exact Finset.mem_union_right S₀ ha1, haQ⟩
          have hfilter_sub : ∀ (T : Finset α), T ⊆ S →
              ∀ (hT : ∃ a ∈ (T : Set α), a ∈ Q.support)
              (hT' : ∃ a ∈ (T : Set α), a ∈ Q_S.support),
              Q_S.filter (T : Set α) hT' = Q.filter (T : Set α) hT := by
            intro T hTS hT hT'
            have hmT : 0 < subsetMass Q T := (subsetMass_pos_iff Q T).mpr hT
            have hmass_QS : subsetMass Q_S T = subsetMass Q T / subsetMass Q S := by
              rw [subsetMass_eq_sum, subsetMass_eq_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [Cslib.Probability.PMF.filter_apply_toReal, ← subsetMass_eq_toOuterMeasure]
              have haS : a ∈ S := hTS ha
              simp [haS]
            ext a
            refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _)).mp ?_
            rw [Cslib.Probability.PMF.filter_apply_toReal,
              Cslib.Probability.PMF.filter_apply_toReal,
              ← subsetMass_eq_toOuterMeasure, ← subsetMass_eq_toOuterMeasure, hmass_QS]
            by_cases ha : a ∈ T
            · have haS : a ∈ S := hTS ha
              simp only [Finset.mem_coe, ha, ↓reduceIte,
                Cslib.Probability.PMF.filter_apply_toReal, haS, ← subsetMass_eq_toOuterMeasure]
              field_simp [hmT.ne', hmS_pos.ne']
            · simp [ha]
          have hM_eq : M_mid = oneStepSplitPMF Q_S S₀ S₁ hsupp_S0 hsupp_S1 := by
            dsimp only [M_mid]
            rw [oneStepSplitPMF_eq]
            congr 1
            funext b
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact (hfilter_sub S₀ (hunion ▸ Finset.subset_union_left)
                hsupp0 hsupp_S0).symm
            · simp only [↓reduceIte]
              exact (hfilter_sub S₁ (hunion ▸ Finset.subset_union_right)
                hsupp1 hsupp_S1).symm
          have hcov_QS : Q_S.support ⊆ (S₀ ∪ S₁ : Finset α) := by
            intro a ha
            rw [PMF.mem_support_filter_iff] at ha
            rw [hunion]
            exact ha.1
          have hsplit_QS : splitEntropy Q_S S₀ S₁ = splitEntropy Q S₀ S₁ := by
            have hmass_QS0 : subsetMass Q_S S₀ = subsetMass Q S₀ / subsetMass Q S := by
              rw [subsetMass_eq_sum, subsetMass_eq_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              have haS : a ∈ S := by rw [← hunion]; exact Finset.mem_union_left S₁ ha
              rw [Cslib.Probability.PMF.filter_apply_toReal, ← subsetMass_eq_toOuterMeasure]
              simp [haS]
            have hmass_QS1 : subsetMass Q_S S₁ = subsetMass Q S₁ / subsetMass Q S := by
              rw [subsetMass_eq_sum, subsetMass_eq_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              have haS : a ∈ S := by rw [← hunion]; exact Finset.mem_union_right S₀ ha
              rw [Cslib.Probability.PMF.filter_apply_toReal, ← subsetMass_eq_toOuterMeasure]
              simp [haS]
            rw [splitEntropy_eq_binaryEntropyBits, splitEntropy_eq_binaryEntropyBits,
              hmass_QS0, hmass_QS1]
            congr 1
            field_simp [hmS_pos.ne']
          rw [hM_eq]
          exact dist_oneStepSplitPMF_le_of_splitEntropy Q_S hdisj hcov_QS hsupp_S0 hsupp_S1
            (by rwa [hsplit_QS])
        have hdist2 : dist M_mid M_stego ≤
            (dist Q₀ (stegoPMFAux Q part S₀ hsupp0) +
              dist Q₁ (stegoPMFAux Q part S₁ hsupp1)) / 2 := by
          rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq,
            Cslib.Probability.PMF.dist_eq]
          have hpt : ∀ a : α,
              |(M_mid a).toReal - (M_stego a).toReal| ≤
                |(Q₀ a).toReal - (stegoPMFAux Q part S₀ hsupp0 a).toReal| / 2 +
                |(Q₁ a).toReal - (stegoPMFAux Q part S₁ hsupp1 a).toReal| / 2 := by
            intro a
            have h1 : (M_mid a).toReal = ((Q₀ a).toReal + (Q₁ a).toReal) / 2 := by
              rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
              simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
                Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte,
                Bool.false_eq_true]
              ring
            have h2 : (M_stego a).toReal =
                ((stegoPMFAux Q part S₀ hsupp0 a).toReal +
                  (stegoPMFAux Q part S₁ hsupp1 a).toReal) / 2 := by
              rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
              simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
                Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte,
                Bool.false_eq_true]
              ring
            rw [h1, h2]
            have hrew : ((Q₀ a).toReal + (Q₁ a).toReal) / 2 -
                ((stegoPMFAux Q part S₀ hsupp0 a).toReal +
                  (stegoPMFAux Q part S₁ hsupp1 a).toReal) / 2 =
                ((Q₀ a).toReal - (stegoPMFAux Q part S₀ hsupp0 a).toReal) / 2 +
                ((Q₁ a).toReal - (stegoPMFAux Q part S₁ hsupp1 a).toReal) / 2 := by ring
            rw [hrew]
            calc |((Q₀ a).toReal - (stegoPMFAux Q part S₀ hsupp0 a).toReal) / 2 +
                    ((Q₁ a).toReal - (stegoPMFAux Q part S₁ hsupp1 a).toReal) / 2|
                ≤ |((Q₀ a).toReal - (stegoPMFAux Q part S₀ hsupp0 a).toReal) / 2| +
                    |((Q₁ a).toReal - (stegoPMFAux Q part S₁ hsupp1 a).toReal) / 2| :=
                  abs_add_le _ _
              _ = |(Q₀ a).toReal - (stegoPMFAux Q part S₀ hsupp0 a).toReal| / 2 +
                    |(Q₁ a).toReal - (stegoPMFAux Q part S₁ hsupp1 a).toReal| / 2 := by
                  rw [abs_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hpt a
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at hsum
          linarith
        have ih0 := ih S₀.card (by omega) S₀ rfl hsub0 hne0 hsupp0
        have ih1 := ih S₁.card (by omega) S₁ rfl hsub1 hne1 hsupp1
        linarith
  have hmain := haux (activeSupport Q) Finset.Subset.rfl (activeSupport_nonempty Q)
    (exists_mem_support_of_subset Q Finset.Subset.rfl (activeSupport_nonempty Q))
  rwa [filter_activeSupport_eq_self] at hmain

end RecursiveStego

end Papers.arxiv_2405_15652
