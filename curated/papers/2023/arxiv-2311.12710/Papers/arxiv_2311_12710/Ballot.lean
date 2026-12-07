module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Moser, "Short Voting Codes For
   Practical Code Voting", arXiv:2311.12710, https://arxiv.org/abs/2311.12710. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn

/-!
# Ballots, Partial Ballots, and Secret-Sharing Secrecy (`arXiv:2311.12710`, §3.1)

Formalizes the ballot structures, Algorithm 1 (`GenPartialBallot`, `alg:GenPartialBallot`),
Algorithm 2 (`MergePartialBallots`, `alg:MergePartialBallots`), and the information-theoretic
perfect secrecy and secret-sharing properties of ballot merging from Florian Moser,
*Short Voting Codes For Practical Code Voting* (`arXiv:2311.12710`, `main.tex:370-464, 576`).

## Main definitions

* `Papers.arxiv_2311_12710.PartialBallot`: per-control-component partial ballot
  `b = (Ctvv, ca, cv, p)` over `Code`, `ZMod na`, `ZMod nv`, and `Equiv.Perm Code`.
* `Papers.arxiv_2311_12710.Ballot`: merged voter ballot `B = (CtVV, CA, CV, PtC)`.
* `Papers.arxiv_2311_12710.orderedPermProd`: ordered composition `∏_{i=1}^m p^(i)` of control
  component permutations in `Equiv.Perm Code`.
* `Papers.arxiv_2311_12710.genPartialBallotPMF`,
  `Papers.arxiv_2311_12710.genPartialBallotProg`: Algorithm 1 (`GenPartialBallot`).
* `Papers.arxiv_2311_12710.mergePartialBallots`: Algorithm 2 (`MergePartialBallots`).
* `Papers.arxiv_2311_12710.ballotSecretSharingScheme`: full `m`-out-of-`m` secret-sharing
  scheme for `Ballot` instantiating `Cslib.Crypto.Protocols.SecretSharing.Scheme`.

## Main results

* `Papers.arxiv_2311_12710.shortCodes_card_eq`: short voting codes require exactly as many
  distinct codes as plain voting choices (`|C| = |P|`).
* `Papers.arxiv_2311_12710.mergePartialBallots_uniform_of_honest_cc`: if at least one control
  component `h` generates `b^(h)` honestly, the merged ballot `B` is uniformly distributed
  independently of all other `m - 1` partial ballots (`main.tex:576`).
* `Papers.arxiv_2311_12710.mergePartialBallots_components_uniform_of_honest_cc`: marginal
  uniformity of `CtVV`, `CA`, `CV`, and `PtC` under a single honest control component.
* `Papers.arxiv_2311_12710.ballotSecretSharingScheme_perfectlyPrivate`: perfect privacy of
  partial-ballot shares against any proper coalition of control components.
* `Papers.arxiv_2311_12710.completePartialBallots_ca_eq_additiveShare`: alignment of the additive
  components with `Cslib.Crypto.Protocols.SecretSharing.additiveShare`.
-/

public section

namespace Papers.arxiv_2311_12710

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

/-! ### Ordered permutation products in `Equiv.Perm Code` -/

/-- Ordered product `p 0 * p 1 * ... * p (m - 1)` of control-component permutations in the
(generally non-abelian) group `Equiv.Perm Code`, modeling `∏_{i=1}^m p^(i)` in
Algorithm 2 (`main.tex:437`). -/
@[expose]
def orderedPermProd {m : ℕ} {Code : Type*} (p : Fin m → Equiv.Perm Code) : Equiv.Perm Code :=
  (List.ofFn p).prod

/-- Empty ordered permutation product equals the identity permutation. -/
@[simp]
theorem orderedPermProd_zero {Code : Type*} (p : Fin 0 → Equiv.Perm Code) :
    orderedPermProd p = 1 := by
  simp [orderedPermProd]

/-- Recursive unfolding of `orderedPermProd` on `m + 1` control components. -/
@[simp]
theorem orderedPermProd_succ {m : ℕ} {Code : Type*} (p : Fin (m + 1) → Equiv.Perm Code) :
    orderedPermProd p = p 0 * orderedPermProd (fun i => p i.succ) := by
  simp [orderedPermProd, List.ofFn_succ]

/-- Product of permutations strictly preceding index `h`. -/
def permPrefix {m : ℕ} {Code : Type*} (p : Fin m → Equiv.Perm Code) (h : Fin m) :
    Equiv.Perm Code :=
  ((List.ofFn p).take h.val).prod

/-- Product of permutations strictly following index `h`. -/
def permSuffix {m : ℕ} {Code : Type*} (p : Fin m → Equiv.Perm Code) (h : Fin m) :
    Equiv.Perm Code :=
  ((List.ofFn p).drop (h.val + 1)).prod

private theorem list_ofFn_update_eq_set {m : ℕ} {α : Type*} [DecidableEq (Fin m)]
    (f : Fin m → α) (h : Fin m) (a : α) :
    List.ofFn (Function.update f h a) = (List.ofFn f).set h.val a := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases heq : h.val = i
    · have hfin : (⟨i, by simpa using hi₁⟩ : Fin m) = h := Fin.ext heq.symm
      simp [heq, hfin]
    · have hfin : (⟨i, by simpa using hi₁⟩ : Fin m) ≠ h := fun hc => heq (congrArg Fin.val hc).symm
      simp [heq, hfin]

private theorem list_set_eq_take_append_cons_drop {α : Type*} (l : List α) {i : ℕ}
    (hi : i < l.length) (a : α) :
    l.set i a = l.take i ++ a :: l.drop (i + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk₁ hk₂
    simp only [List.getElem_set]
    by_cases hlt : k < i
    · have hne : i ≠ k := Nat.ne_of_gt hlt
      have hlen : k < (l.take i).length := by simp; omega
      simp [hne, List.getElem_append_left hlen]
    · by_cases heq : k = i
      · subst heq
        have hlen : (l.take k).length = k := by simp; omega
        simp only [↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
      · have hgt : i < k := by omega
        have hne : i ≠ k := Nat.ne_of_lt hgt
        have hlen : (l.take i).length = i := by simp; omega
        have hklt : k < l.length := by simpa using hk₁
        simp only [hne, ↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        have hidx : (a :: l.drop (i + 1))[k - (l.take i).length]'(by simp; omega) =
            (a :: l.drop (i + 1))[(k - i - 1) + 1]'(by simp; omega) := by
          congr 1; omega
        rw [hidx, List.getElem_cons_succ, List.getElem_drop]
        congr 1
        omega

/-- Updating index `h` in `orderedPermProd` isolates `q` between the prefix and suffix
products, which depend only on indices `j ≠ h`. -/
theorem orderedPermProd_update {m : ℕ} {Code : Type*} [DecidableEq (Fin m)]
    (p : Fin m → Equiv.Perm Code) (h : Fin m) (q : Equiv.Perm Code) :
    orderedPermProd (Function.update p h q) = permPrefix p h * q * permSuffix p h := by
  unfold orderedPermProd permPrefix permSuffix
  rw [list_ofFn_update_eq_set, list_set_eq_take_append_cons_drop (List.ofFn p) (by simp)]
  simp [List.prod_append, List.prod_cons, mul_assoc]

/-- Decomposition of `orderedPermProd p` around any index `h`. -/
theorem orderedPermProd_eq_prefix_mul_suffix {m : ℕ} {Code : Type*}
    (p : Fin m → Equiv.Perm Code) (h : Fin m) :
    orderedPermProd p = permPrefix p h * p h * permSuffix p h := by
  classical
  simpa [Function.update_eq_self] using orderedPermProd_update p h (p h)

/-- `permPrefix` depends only on coordinates strictly less than `h`, hence is invariant under
updating coordinate `h`. -/
theorem permPrefix_update {m : ℕ} {Code : Type*} [DecidableEq (Fin m)]
    (p : Fin m → Equiv.Perm Code) (h : Fin m) (q : Equiv.Perm Code) :
    permPrefix (Function.update p h q) h = permPrefix p h := by
  unfold permPrefix
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hilt : i < h.val := by
      have : i < min h.val m := by simpa using hi₁
      exact lt_of_lt_of_le this (Nat.min_le_left _ _)
    have hne : (⟨i, lt_trans hilt h.isLt⟩ : Fin m) ≠ h :=
      fun hc => Nat.ne_of_lt hilt (congrArg Fin.val hc)
    simp [List.getElem_take, List.getElem_ofFn, hne]

/-- `permSuffix` depends only on coordinates strictly greater than `h`, hence is invariant under
updating coordinate `h`. -/
theorem permSuffix_update {m : ℕ} {Code : Type*} [DecidableEq (Fin m)]
    (p : Fin m → Equiv.Perm Code) (h : Fin m) (q : Equiv.Perm Code) :
    permSuffix (Function.update p h q) h = permSuffix p h := by
  unfold permSuffix
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hgt : h.val < h.val + 1 + i := by omega
    have hlt : h.val + 1 + i < m := by
      have : i < m - (h.val + 1) := by simpa using hi₁
      omega
    have hne : (⟨h.val + 1 + i, hlt⟩ : Fin m) ≠ h :=
      fun hc => Nat.ne_of_gt hgt (congrArg Fin.val hc)
    simp [List.getElem_drop, List.getElem_ofFn, hne]

/-- `permPrefix` depends only on coordinates outside `h`. -/
theorem permPrefix_congr_ne {m : ℕ} {Code : Type*} {p₁ p₂ : Fin m → Equiv.Perm Code} {h : Fin m}
    (heq : ∀ j, j ≠ h → p₁ j = p₂ j) :
    permPrefix p₁ h = permPrefix p₂ h := by
  unfold permPrefix
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hilt : i < h.val := by
      have : i < min h.val m := by simpa using hi₁
      exact lt_of_lt_of_le this (Nat.min_le_left _ _)
    have hne : (⟨i, lt_trans hilt h.isLt⟩ : Fin m) ≠ h :=
      fun hc => Nat.ne_of_lt hilt (congrArg Fin.val hc)
    simp [List.getElem_take, List.getElem_ofFn, heq _ hne]

/-- `permSuffix` depends only on coordinates outside `h`. -/
theorem permSuffix_congr_ne {m : ℕ} {Code : Type*} {p₁ p₂ : Fin m → Equiv.Perm Code} {h : Fin m}
    (heq : ∀ j, j ≠ h → p₁ j = p₂ j) :
    permSuffix p₁ h = permSuffix p₂ h := by
  unfold permSuffix
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hgt : h.val < h.val + 1 + i := by omega
    have hlt : h.val + 1 + i < m := by
      have : i < m - (h.val + 1) := by simpa using hi₁
      omega
    have hne : (⟨h.val + 1 + i, hlt⟩ : Fin m) ≠ h :=
      fun hc => Nat.ne_of_gt hgt (congrArg Fin.val hc)
    simp [List.getElem_drop, List.getElem_ofFn, heq _ hne]

/-! ### Ballot and partial ballot structures (§3.1) -/

/-- A partial ballot `b = (Ctvv, ca, cv, p)` generated for one control component in Algorithm 1
(`alg:GenPartialBallot`, `main.tex:401-419`). -/
@[ext]
structure PartialBallot (Code : Type*) (na nv : ℕ) where
  /-- Code-to-vote-verification map `Ctvv : C → ℤ_{n_v}`. -/
  ctvv : Code → ZMod nv
  /-- Confirm-authentication share `ca ∈ ℤ_{n_a}`. -/
  ca : ZMod na
  /-- Confirm-verification share `cv ∈ ℤ_{n_v}`. -/
  cv : ZMod nv
  /-- Voting-code permutation share `p ∈ P_{|C|}`. -/
  perm : Equiv.Perm Code

/-- A merged voter ballot `B = (CtVV, CA, CV, PtC)` returned by Algorithm 2
(`alg:MergePartialBallots`, `main.tex:422-442`). -/
@[ext]
structure Ballot (Plain Code : Type*) (na nv : ℕ) where
  /-- Code-to-vote-verification map `CtVV : C → ℤ_{n_v}`. -/
  ctvv : Code → ZMod nv
  /-- Confirm authentication secret `CA ∈ ℤ_{n_a}`. -/
  ca : ZMod na
  /-- Confirm verification code `CV ∈ ℤ_{n_v}`. -/
  cv : ZMod nv
  /-- Voter-specific bijection `PtC : P ≃ C` mapping plain votes to short voting codes. -/
  ptc : Plain ≃ Code

/-- Short voting codes (`main.tex:318, 337`): every ballot's `PtC` bijection guarantees that only
as many distinct voting codes are needed as plain voting choices are available. -/
theorem shortCodes_card_eq {Plain Code : Type*} [Fintype Plain] [Fintype Code] {na nv : ℕ}
    (B : Ballot Plain Code na nv) :
    Fintype.card Code = Fintype.card Plain :=
  (Fintype.card_congr B.ptc).symm

/-- Equivalence between `PartialBallot Code na nv` and its 4-tuple of fields. -/
@[expose, simps]
def PartialBallot.equivTuple (Code : Type*) (na nv : ℕ) :
    PartialBallot Code na nv ≃ (Code → ZMod nv) × ZMod na × ZMod nv × Equiv.Perm Code where
  toFun b := (b.ctvv, b.ca, b.cv, b.perm)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `Ballot Plain Code na nv` and its 4-tuple of fields. -/
@[expose, simps]
def Ballot.equivTuple (Plain Code : Type*) (na nv : ℕ) :
    Ballot Plain Code na nv ≃ (Code → ZMod nv) × ZMod na × ZMod nv × (Plain ≃ Code) where
  toFun B := (B.ctvv, B.ca, B.cv, B.ptc)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance PartialBallot.instFintype {Code : Type*} [Fintype Code] [DecidableEq Code]
    {na nv : ℕ} [NeZero na] [NeZero nv] :
    Fintype (PartialBallot Code na nv) :=
  Fintype.ofEquiv _ (PartialBallot.equivTuple Code na nv).symm

instance PartialBallot.instNonempty {Code : Type*} {na nv : ℕ} :
    Nonempty (PartialBallot Code na nv) :=
  ⟨⟨fun _ => 0, 0, 0, 1⟩⟩

noncomputable instance Ballot.instFintype {Plain Code : Type*} [Fintype Plain] [DecidableEq Plain]
    [Fintype Code] [DecidableEq Code] {na nv : ℕ} [NeZero na] [NeZero nv] :
    Fintype (Ballot Plain Code na nv) :=
  Fintype.ofEquiv _ (Ballot.equivTuple Plain Code na nv).symm

/-- A base bijection `ptc0 : Plain ≃ Code` makes the ballot space nonempty. -/
theorem Ballot.nonempty_of_equiv {Plain Code : Type*} {na nv : ℕ}
    (ptc0 : Plain ≃ Code) :
    Nonempty (Ballot Plain Code na nv) :=
  ⟨⟨fun _ => 0, 0, 0, ptc0⟩⟩

/-! ### Algorithm 1 (`GenPartialBallot`) and Algorithm 2 (`MergePartialBallots`) -/

/-- Algorithm 1 (`alg:GenPartialBallot`, `main.tex:401-419`) as a probability mass function:
draws `Ctvv`, `ca`, `cv`, and `p` uniformly and independently from their finite domains. -/
noncomputable def genPartialBallotPMF (Code : Type*) [Fintype Code] [DecidableEq Code]
    (na nv : ℕ) [NeZero na] [NeZero nv] :
    PMF (PartialBallot Code na nv) :=
  uniformOfFintype (PartialBallot Code na nv)

/-- Algorithm 1 (`alg:GenPartialBallot`) as a `ProbComp` program sampling `PartialBallot`. -/
noncomputable def genPartialBallotProg (Code : Type) [Fintype Code] [DecidableEq Code]
    (na nv : ℕ) [NeZero na] [NeZero nv] :
    ProbComp (PartialBallot Code na nv) :=
  ProbComp.uniform (PartialBallot Code na nv)

/-- Evaluating `genPartialBallotProg` recovers `genPartialBallotPMF`. -/
@[simp]
theorem eval_genPartialBallotProg (Code : Type) [Fintype Code] [DecidableEq Code]
    (na nv : ℕ) [NeZero na] [NeZero nv] :
    ProbComp.eval (genPartialBallotProg Code na nv) = genPartialBallotPMF Code na nv :=
  ProbComp.eval_uniform _

/-- Every partial ballot lies in the support of `genPartialBallotPMF`. -/
theorem mem_support_genPartialBallotPMF {Code : Type*} [Fintype Code] [DecidableEq Code]
    {na nv : ℕ} [NeZero na] [NeZero nv] (b : PartialBallot Code na nv) :
    b ∈ (genPartialBallotPMF Code na nv).support :=
  mem_support_uniformOfFintype b

/-- Point mass of `genPartialBallotPMF` is uniform over all partial ballots. -/
theorem genPartialBallotPMF_apply {Code : Type*} [Fintype Code] [DecidableEq Code]
    {na nv : ℕ} [NeZero na] [NeZero nv] (b : PartialBallot Code na nv) :
    genPartialBallotPMF Code na nv b = (Fintype.card (PartialBallot Code na nv) : ℝ≥0∞)⁻¹ :=
  uniformOfFintype_apply b

/-- Algorithm 1 equivalence: `genPartialBallotPMF` equals sequentially sampling independent uniform
`Ctvv : Code → ZMod nv`, `ca : ZMod na`, `cv : ZMod nv`, and `p : Equiv.Perm Code`. -/
theorem genPartialBallotPMF_eq_independent (Code : Type*) [Fintype Code] [DecidableEq Code]
    (na nv : ℕ) [NeZero na] [NeZero nv] :
    genPartialBallotPMF Code na nv =
      (uniformOfFintype (Code → ZMod nv)).bind fun ctvv =>
        (uniformOfFintype (ZMod na)).bind fun ca =>
          (uniformOfFintype (ZMod nv)).bind fun cv =>
            (uniformOfFintype (Equiv.Perm Code)).map fun perm =>
              PartialBallot.mk ctvv ca cv perm := by
  have h1 :
      (uniformOfFintype (Code → ZMod nv)).bind (fun ctvv =>
        (uniformOfFintype (ZMod na)).bind (fun ca =>
          (uniformOfFintype (ZMod nv)).bind (fun cv =>
            (uniformOfFintype (Equiv.Perm Code)).map (fun perm =>
              PartialBallot.mk ctvv ca cv perm)))) =
        (uniformOfFintype ((Code → ZMod nv) × ZMod na × ZMod nv × Equiv.Perm Code)).map
          (PartialBallot.equivTuple Code na nv).symm := by
    rw [← uniformOfFintype_prod, PMF.map_bind]
    congr 1; funext ctvv
    rw [PMF.map_comp, ← uniformOfFintype_prod, PMF.map_bind]
    congr 1; funext ca
    rw [PMF.map_comp, ← uniformOfFintype_prod, PMF.map_bind]
    congr 1; funext cv
    rw [PMF.map_comp]
    rfl
  rw [h1, genPartialBallotPMF, uniformOfFintype_map_equiv]

/-- Algorithm 2 (`alg:MergePartialBallots`, `main.tex:422-442`): combines `m` partial ballots
componentwise via modular addition on `Ctvv`, `ca`, `cv`, and ordered permutation composition
applied to the base plain-to-code bijection `ptc0`. -/
@[expose, simps]
def mergePartialBallots {m : ℕ} {Plain Code : Type*} {na nv : ℕ}
    (ptc0 : Plain ≃ Code) (partials : Fin m → PartialBallot Code na nv) :
    Ballot Plain Code na nv where
  ctvv c := ∑ i : Fin m, (partials i).ctvv c
  ca := ∑ i : Fin m, (partials i).ca
  cv := ∑ i : Fin m, (partials i).cv
  ptc := ptc0.trans (orderedPermProd fun i => (partials i).perm)

/-! ### Bijection & Perfect Secrecy Under One Honest Control Component (`main.tex:576`) -/

/-- Fixing all partial ballots `partials j` for `j ≠ h`, varying the honest control component's
partial ballot `b^(h)` sweeps out the entire ballot space bijectively. -/
def mergePartialBallotsUpdateEquiv {m : ℕ} {Plain Code : Type*} {na nv : ℕ}
    [DecidableEq (Fin m)] (ptc0 : Plain ≃ Code)
    (partials : Fin m → PartialBallot Code na nv) (h : Fin m) :
    PartialBallot Code na nv ≃ Ballot Plain Code na nv where
  toFun b := mergePartialBallots ptc0 (Function.update partials h b)
  invFun B :=
    { ctvv := fun c => B.ctvv c - ∑ j ∈ Finset.univ.erase h, (partials j).ctvv c
      ca := B.ca - ∑ j ∈ Finset.univ.erase h, (partials j).ca
      cv := B.cv - ∑ j ∈ Finset.univ.erase h, (partials j).cv
      perm := (permPrefix (fun i => (partials i).perm) h)⁻¹ *
                (ptc0.symm.trans B.ptc) *
                (permSuffix (fun i => (partials i).perm) h)⁻¹ }
  left_inv b := by
    ext c
    · simp only [mergePartialBallots_ctvv]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self]
      have hrest :
          ∑ j ∈ Finset.univ.erase h, (Function.update partials h b j).ctvv c =
            ∑ j ∈ Finset.univ.erase h, (partials j).ctvv c :=
        Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest, add_sub_cancel_right]
    · simp only [mergePartialBallots_ca]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self]
      have hrest :
          ∑ j ∈ Finset.univ.erase h, (Function.update partials h b j).ca =
            ∑ j ∈ Finset.univ.erase h, (partials j).ca :=
        Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest, add_sub_cancel_right]
    · simp only [mergePartialBallots_cv]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self]
      have hrest :
          ∑ j ∈ Finset.univ.erase h, (Function.update partials h b j).cv =
            ∑ j ∈ Finset.univ.erase h, (partials j).cv :=
        Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest, add_sub_cancel_right]
    · simp only [mergePartialBallots_ptc]
      have hfn :
          (fun i => (Function.update partials h b i).perm) =
            Function.update (fun i => (partials i).perm) h b.perm := by
        funext i
        by_cases hi : i = h <;> simp [hi]
      have htrans :
          ptc0.symm.trans (ptc0.trans (orderedPermProd (fun i =>
            (Function.update partials h b i).perm))) =
            orderedPermProd (Function.update (fun i => (partials i).perm) h b.perm) := by
        ext x
        simp [hfn]
      rw [htrans, orderedPermProd_update]
      simp [mul_assoc]
  right_inv B := by
    ext x
    · simp only [mergePartialBallots_ctvv]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self]
      have hrest :
          ∑ j ∈ Finset.univ.erase h,
              (Function.update partials h
                { ctvv := fun c => B.ctvv c - ∑ k ∈ Finset.univ.erase h, (partials k).ctvv c
                  ca := B.ca - ∑ k ∈ Finset.univ.erase h, (partials k).ca
                  cv := B.cv - ∑ k ∈ Finset.univ.erase h, (partials k).cv
                  perm := (permPrefix (fun i => (partials i).perm) h)⁻¹ *
                    (ptc0.symm.trans B.ptc) *
                    (permSuffix (fun i => (partials i).perm) h)⁻¹ } j).ctvv x =
            ∑ j ∈ Finset.univ.erase h, (partials j).ctvv x :=
        Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest, sub_add_cancel]
    · simp only [mergePartialBallots_ca]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self]
      have hrest :
          ∑ j ∈ Finset.univ.erase h,
              (Function.update partials h
                { ctvv := fun c => B.ctvv c - ∑ k ∈ Finset.univ.erase h, (partials k).ctvv c
                  ca := B.ca - ∑ k ∈ Finset.univ.erase h, (partials k).ca
                  cv := B.cv - ∑ k ∈ Finset.univ.erase h, (partials k).cv
                  perm := (permPrefix (fun i => (partials i).perm) h)⁻¹ *
                    (ptc0.symm.trans B.ptc) *
                    (permSuffix (fun i => (partials i).perm) h)⁻¹ } j).ca =
            ∑ j ∈ Finset.univ.erase h, (partials j).ca :=
        Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest, sub_add_cancel]
    · simp only [mergePartialBallots_cv]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self]
      have hrest :
          ∑ j ∈ Finset.univ.erase h,
              (Function.update partials h
                { ctvv := fun c => B.ctvv c - ∑ k ∈ Finset.univ.erase h, (partials k).ctvv c
                  ca := B.ca - ∑ k ∈ Finset.univ.erase h, (partials k).ca
                  cv := B.cv - ∑ k ∈ Finset.univ.erase h, (partials k).cv
                  perm := (permPrefix (fun i => (partials i).perm) h)⁻¹ *
                    (ptc0.symm.trans B.ptc) *
                    (permSuffix (fun i => (partials i).perm) h)⁻¹ } j).cv =
            ∑ j ∈ Finset.univ.erase h, (partials j).cv :=
        Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest, sub_add_cancel]
    · simp only [mergePartialBallots_ptc]
      set q : Equiv.Perm Code :=
        (permPrefix (fun i => (partials i).perm) h)⁻¹ *
          (ptc0.symm.trans B.ptc) *
          (permSuffix (fun i => (partials i).perm) h)⁻¹
      have hfn :
          (fun i => (Function.update partials h
            { ctvv := fun c => B.ctvv c - ∑ k ∈ Finset.univ.erase h, (partials k).ctvv c
              ca := B.ca - ∑ k ∈ Finset.univ.erase h, (partials k).ca
              cv := B.cv - ∑ k ∈ Finset.univ.erase h, (partials k).cv
              perm := q } i).perm) =
            Function.update (fun i => (partials i).perm) h q := by
        funext i
        by_cases hi : i = h <;> simp [hi]
      rw [hfn, orderedPermProd_update]
      have hcancel :
          permPrefix (fun i => (partials i).perm) h * q *
            permSuffix (fun i => (partials i).perm) h = ptc0.symm.trans B.ptc := by
        simp [q, mul_assoc]
      rw [hcancel]
      simp

/-- Forward-map characterization of `mergePartialBallotsUpdateEquiv`. -/
theorem mergePartialBallotsUpdateEquiv_apply {m : ℕ} {Plain Code : Type*} {na nv : ℕ}
    (ptc0 : Plain ≃ Code) (partials : Fin m → PartialBallot Code na nv) (h : Fin m)
    (b : PartialBallot Code na nv) :
    mergePartialBallotsUpdateEquiv ptc0 partials h b =
      mergePartialBallots ptc0 (Function.update partials h b) := by rfl

/-- **Core secrecy of `MergePartialBallots` (`main.tex:576`)**: if at least one control
component `h` generates its partial ballot `b^(h)` via `GenPartialBallot()`, then for any
(adversarially chosen) partial ballots `partials` of the remaining `m - 1` control components,
the merged ballot `B` is uniformly distributed on `Ballot Plain Code na nv`. -/
theorem mergePartialBallots_uniform_of_honest_cc {m : ℕ} {Plain Code : Type*}
    [Fintype Plain] [DecidableEq Plain] [Fintype Code] [DecidableEq Code]
    {na nv : ℕ} [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (partials : Fin m → PartialBallot Code na nv) (h : Fin m) :
    let _ : Nonempty (Ballot Plain Code na nv) := Ballot.nonempty_of_equiv ptc0
    (genPartialBallotPMF Code na nv).map
        (fun b => mergePartialBallots ptc0 (Function.update partials h b)) =
      uniformOfFintype (Ballot Plain Code na nv) := by
  let _ : Nonempty (Ballot Plain Code na nv) := Ballot.nonempty_of_equiv ptc0
  exact uniformOfFintype_map_equiv (mergePartialBallotsUpdateEquiv ptc0 partials h)

/-- Marginal uniformity of the ballot components (`CtVV`, `CA`, `CV`, `PtC`) under a single
honest control component `h`. -/
theorem mergePartialBallots_components_uniform_of_honest_cc {m : ℕ} {Plain Code : Type*}
    [Fintype Plain] [DecidableEq Plain] [Fintype Code] [DecidableEq Code]
    {na nv : ℕ} [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (partials : Fin m → PartialBallot Code na nv) (h : Fin m) :
    let _ : Nonempty (Plain ≃ Code) := ⟨ptc0⟩
    ((genPartialBallotPMF Code na nv).map
        (fun b => (mergePartialBallots ptc0 (Function.update partials h b)).ctvv) =
      uniformOfFintype (Code → ZMod nv)) ∧
    ((genPartialBallotPMF Code na nv).map
        (fun b => (mergePartialBallots ptc0 (Function.update partials h b)).ca) =
      uniformOfFintype (ZMod na)) ∧
    ((genPartialBallotPMF Code na nv).map
        (fun b => (mergePartialBallots ptc0 (Function.update partials h b)).cv) =
      uniformOfFintype (ZMod nv)) ∧
    ((genPartialBallotPMF Code na nv).map
        (fun b => (mergePartialBallots ptc0 (Function.update partials h b)).ptc) =
      uniformOfFintype (Plain ≃ Code)) := by
  let _ : Nonempty (Plain ≃ Code) := ⟨ptc0⟩
  let _ : Nonempty (Ballot Plain Code na nv) := Ballot.nonempty_of_equiv ptc0
  have hB := mergePartialBallots_uniform_of_honest_cc ptc0 partials h
  have hTup :
      (uniformOfFintype (Ballot Plain Code na nv)).map (Ballot.equivTuple Plain Code na nv) =
        uniformOfFintype ((Code → ZMod nv) × ZMod na × ZMod nv × (Plain ≃ Code)) :=
    uniformOfFintype_map_equiv _
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (genPartialBallotPMF Code na nv).map
          (fun b => (mergePartialBallots ptc0 (Function.update partials h b)).ctvv)
        = ((genPartialBallotPMF Code na nv).map
            (fun b => mergePartialBallots ptc0 (Function.update partials h b))).map
              Ballot.ctvv := by
          rw [PMF.map_comp]; rfl
      _ = ((uniformOfFintype (Ballot Plain Code na nv)).map
            (Ballot.equivTuple Plain Code na nv)).map Prod.fst := by
          rw [hB, PMF.map_comp]; rfl
      _ = uniformOfFintype (Code → ZMod nv) := by
          rw [hTup, uniformOfFintype_prod_map_fst]
  · calc
      (genPartialBallotPMF Code na nv).map
          (fun b => (mergePartialBallots ptc0 (Function.update partials h b)).ca)
        = ((uniformOfFintype (Ballot Plain Code na nv)).map
            (Ballot.equivTuple Plain Code na nv)).map (fun t => t.2.1) := by
          rw [← hB, PMF.map_comp, PMF.map_comp]; rfl
      _ = ((uniformOfFintype ((Code → ZMod nv) × ZMod na × ZMod nv × (Plain ≃ Code))).map
            Prod.snd).map Prod.fst := by
          rw [hTup, PMF.map_comp]; rfl
      _ = uniformOfFintype (ZMod na) := by
          rw [uniformOfFintype_prod_map_snd, uniformOfFintype_prod_map_fst]
  · calc
      (genPartialBallotPMF Code na nv).map
          (fun b => (mergePartialBallots ptc0 (Function.update partials h b)).cv)
        = ((uniformOfFintype (Ballot Plain Code na nv)).map
            (Ballot.equivTuple Plain Code na nv)).map (fun t => t.2.2.1) := by
          rw [← hB, PMF.map_comp, PMF.map_comp]; rfl
      _ = (((uniformOfFintype ((Code → ZMod nv) × ZMod na × ZMod nv × (Plain ≃ Code))).map
            Prod.snd).map Prod.snd).map Prod.fst := by
          rw [hTup, PMF.map_comp, PMF.map_comp]; rfl
      _ = uniformOfFintype (ZMod nv) := by
          rw [uniformOfFintype_prod_map_snd, uniformOfFintype_prod_map_snd,
            uniformOfFintype_prod_map_fst]
  · calc
      (genPartialBallotPMF Code na nv).map
          (fun b => (mergePartialBallots ptc0 (Function.update partials h b)).ptc)
        = ((uniformOfFintype (Ballot Plain Code na nv)).map
            (Ballot.equivTuple Plain Code na nv)).map (fun t => t.2.2.2) := by
          rw [← hB, PMF.map_comp, PMF.map_comp]; rfl
      _ = (((uniformOfFintype ((Code → ZMod nv) × ZMod na × ZMod nv × (Plain ≃ Code))).map
            Prod.snd).map Prod.snd).map Prod.snd := by
          rw [hTup, PMF.map_comp, PMF.map_comp]; rfl
      _ = uniformOfFintype (Plain ≃ Code) := by
          rw [uniformOfFintype_prod_map_snd, uniformOfFintype_prod_map_snd,
            uniformOfFintype_prod_map_snd]

/-- Under honest setup (all `m` partial ballots drawn independently from `GenPartialBallot()`),
for any honest control component `h`, the merged ballot `B` and the `m - 1` partial ballots of
the remaining control components are jointly uniform and independent. -/
theorem honest_setup_ballot_indep_corrupt {m : ℕ} {Plain Code : Type*}
    [Fintype Plain] [DecidableEq Plain] [Fintype Code] [DecidableEq Code]
    {na nv : ℕ} [NeZero na] [NeZero nv]
    (ptc0 : Plain ≃ Code) (h : Fin m) :
    let _ : Nonempty (Ballot Plain Code na nv) := Ballot.nonempty_of_equiv ptc0
    (uniformOfFintype (Fin m → PartialBallot Code na nv)).map
        (fun partials =>
          (mergePartialBallots ptc0 partials,
            (Finset.univ.erase h).restrict partials)) =
      uniformOfFintype
        (Ballot Plain Code na nv ×
          ((j : Finset.univ.erase h) → PartialBallot Code na nv)) := by
  let _ : Nonempty (Ballot Plain Code na nv) := Ballot.nonempty_of_equiv ptc0
  let split : (Fin m → PartialBallot Code na nv) ≃
      PartialBallot Code na nv × ((j : Finset.univ.erase h) → PartialBallot Code na nv) :=
    { toFun := fun f => (f h, (Finset.univ.erase h).restrict f)
      invFun := fun p i =>
        if hi : i = h then p.1
        else p.2 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      left_inv := fun f => by
        funext i
        by_cases hi : i = h <;> simp [hi, Finset.restrict]
      right_inv := fun ⟨b, rest⟩ => by
        apply Prod.ext
        · simp
        · funext j
          simp [Finset.restrict, Finset.ne_of_mem_erase j.2] }
  let pad (rest : (j : Finset.univ.erase h) → PartialBallot Code na nv) :
      Fin m → PartialBallot Code na nv :=
    fun i =>
      if hi : i = h then ⟨fun _ => 0, 0, 0, 1⟩
      else rest ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  let e : (Fin m → PartialBallot Code na nv) ≃
      Ballot Plain Code na nv × ((j : Finset.univ.erase h) → PartialBallot Code na nv) :=
    split.trans
      { toFun := fun p => (mergePartialBallotsUpdateEquiv ptc0 (pad p.2) h p.1, p.2)
        invFun := fun q => ((mergePartialBallotsUpdateEquiv ptc0 (pad q.2) h).symm q.1, q.2)
        left_inv := fun ⟨b, rest⟩ => by simp
        right_inv := fun ⟨B, rest⟩ => by simp }
  have hfun :
      (fun partials =>
        (mergePartialBallots ptc0 partials, (Finset.univ.erase h).restrict partials)) = e := by
    funext partials
    apply Prod.ext
    · simp only [e, Equiv.trans_apply, split, Equiv.coe_fn_mk, mergePartialBallotsUpdateEquiv]
      congr 1
      funext i
      by_cases hi : i = h <;> simp [pad, hi, Finset.restrict]
    · simp [e, split]
  rw [hfun]
  exact uniformOfFintype_map_equiv e

/-! ### Instantiation of `Cslib.Crypto.Protocols.SecretSharing.Scheme` -/

/-- Complete `m - 1` partial ballots `r : Fin (m - 1) → PartialBallot` into an `m`-tuple of
partial ballots that merges to `B`, setting the last coordinate `⊤ : Fin m` via the inverse of
`mergePartialBallotsUpdateEquiv`. -/
def completePartialBallots (m : ℕ) [NeZero m] {Plain Code : Type*} {na nv : ℕ}
    (ptc0 : Plain ≃ Code) (r : Fin (m - 1) → PartialBallot Code na nv)
    (B : Ballot Plain Code na nv) :
    Fin m → PartialBallot Code na nv :=
  let init : Fin m → PartialBallot Code na nv := fun i =>
    if hi : i.1 < m - 1 then r ⟨i.1, hi⟩ else ⟨fun _ => 0, 0, 0, 1⟩
  Function.update init (⊤ : Fin m)
    ((mergePartialBallotsUpdateEquiv ptc0 init (⊤ : Fin m)).symm B)

/-- Merging the completed partial ballots deterministically reconstructs `B`. -/
@[simp]
theorem mergePartialBallots_completePartialBallots (m : ℕ) [NeZero m] {Plain Code : Type*}
    {na nv : ℕ} (ptc0 : Plain ≃ Code) (r : Fin (m - 1) → PartialBallot Code na nv)
    (B : Ballot Plain Code na nv) :
    mergePartialBallots ptc0 (completePartialBallots m ptc0 r B) = B := by
  unfold completePartialBallots
  exact (mergePartialBallotsUpdateEquiv ptc0 _ (⊤ : Fin m)).apply_symm_apply B

/-- For `i.1 < m - 1`, `completePartialBallots` simply returns the `i`-th random partial ballot. -/
theorem completePartialBallots_castLE (m : ℕ) [NeZero m] {Plain Code : Type*} {na nv : ℕ}
    (ptc0 : Plain ≃ Code) (r : Fin (m - 1) → PartialBallot Code na nv)
    (B : Ballot Plain Code na nv) (k : Fin (m - 1)) :
    completePartialBallots m ptc0 r B (Fin.castLE (Nat.sub_le m 1) k) = r k := by
  have hne : Fin.castLE (Nat.sub_le m 1) k ≠ (⊤ : Fin m) := by
    intro hc
    have hval := congrArg Fin.val hc
    simp only [Fin.val_castLE, Fin.val_top] at hval
    omega
  simp [completePartialBallots, hne, k.isLt]

/-- The `ca` share of `completePartialBallots` for `m + 1` control components coincides with
`Cslib.Crypto.Protocols.SecretSharing.additiveShare`. -/
theorem completePartialBallots_ca_eq_additiveShare {m : ℕ} {Plain Code : Type*} {na nv : ℕ}
    (ptc0 : Plain ≃ Code) (r : Fin m → PartialBallot Code na nv)
    (B : Ballot Plain Code na nv) (j : Fin (m + 1)) :
    (completePartialBallots (m + 1) ptc0 r B j).ca =
      Cslib.Crypto.Protocols.SecretSharing.additiveShare (fun k => (r k).ca) B.ca j := by
  unfold Cslib.Crypto.Protocols.SecretSharing.additiveShare Cslib.ProbComp.completeShares
  by_cases hj : j.1 < m
  · have hcast : j = Fin.castLE (Nat.sub_le (m + 1) 1) ⟨j.1, hj⟩ := Fin.ext rfl
    rw [hcast, completePartialBallots_castLE]
    simp [hj]
  · have htop : j = (⊤ : Fin (m + 1)) := Fin.ext (by simp only [Fin.val_top]; omega)
    subst htop
    simp only [completePartialBallots, Function.update_self, mergePartialBallotsUpdateEquiv,
      Equiv.coe_fn_symm_mk, Fin.val_top, Nat.add_sub_cancel, lt_self_iff_false, ↓reduceDIte]
    congr 1
    refine Finset.sum_bij (fun (i : Fin (m + 1)) hi =>
        (⟨i.1, by
          have hne : i ≠ (⊤ : Fin (m + 1)) := Finset.ne_of_mem_erase hi
          have hlt := i.isLt
          have hval : i.1 ≠ m := fun h => hne (Fin.ext (by simpa [Fin.val_top] using h))
          omega⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨Fin.castLE (Nat.sub_le (m + 1) 1) k,
        Finset.mem_erase.mpr ⟨fun h => by
          have hv := congrArg Fin.val h
          simp only [Fin.val_castLE, Fin.val_top, Nat.add_sub_cancel] at hv
          exact Nat.ne_of_lt k.isLt hv, Finset.mem_univ _⟩,
        Fin.ext rfl⟩)
      (fun i hi => by
        have hlt : i.1 < m := by
          have hne : i ≠ (⊤ : Fin (m + 1)) := Finset.ne_of_mem_erase hi
          have hval : i.1 ≠ m := fun h => hne (Fin.ext (by simpa [Fin.val_top] using h))
          omega
        simp [hlt])

/-- For any proper coalition `s ≠ Finset.univ` of control components, restricting
`completePartialBallots` under uniform randomness yields the uniform distribution on
`s → PartialBallot Code na nv`, independent of the secret ballot `B`. -/
theorem completePartialBallots_viewDist_uniform (m : ℕ) [NeZero m] {Plain Code : Type*}
    [Fintype Code] [DecidableEq Code]
    {na nv : ℕ} [NeZero na] [NeZero nv] (ptc0 : Plain ≃ Code)
    {s : Finset (Fin m)} (hs : s ≠ Finset.univ) (B : Ballot Plain Code na nv) :
    Cslib.Crypto.Protocols.SecretSharing.viewDistOf
        (uniformOfFintype (Fin (m - 1) → PartialBallot Code na nv))
        (completePartialBallots m ptc0) s B =
      uniformOfFintype (s → PartialBallot Code na nv) := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : Fin m, h ∉ s := by
    by_contra hforall
    push Not at hforall
    exact hs (Finset.eq_univ_iff_forall.mpr hforall)
  have hsub : s ⊆ Finset.univ.erase h := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun heq => hh (heq ▸ hj), Finset.mem_univ j⟩
  let fwd : (Fin (m - 1) → PartialBallot Code na nv) →
      ((j : Finset.univ.erase h) → PartialBallot Code na nv) :=
    fun r j => completePartialBallots m ptc0 r B j.1
  have hbij : Function.Bijective fwd := by
    refine (Fintype.bijective_iff_injective_and_card fwd).mpr ⟨?_, ?_⟩
    · intro r₁ r₂ heq
      have hfull : completePartialBallots m ptc0 r₁ B = completePartialBallots m ptc0 r₂ B := by
        have hne : ∀ j ≠ h,
            completePartialBallots m ptc0 r₁ B j = completePartialBallots m ptc0 r₂ B j :=
          fun j hj => congrFun heq ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
        have hupd₁ :
            Function.update (completePartialBallots m ptc0 r₂ B) h
              (completePartialBallots m ptc0 r₁ B h) = completePartialBallots m ptc0 r₁ B := by
          funext j
          by_cases hj : j = h
          · subst hj; simp
          · simp [hj, hne j hj]
        have heqh :
            completePartialBallots m ptc0 r₁ B h = completePartialBallots m ptc0 r₂ B h :=
          (mergePartialBallotsUpdateEquiv ptc0 (completePartialBallots m ptc0 r₂ B) h).injective
            (by simp [mergePartialBallotsUpdateEquiv, hupd₁])
        funext j
        by_cases hj : j = h
        · subst hj; exact heqh
        · exact hne j hj
      funext k
      have hk := congrFun hfull (Fin.castLE (Nat.sub_le m 1) k)
      simpa [completePartialBallots_castLE] using hk
    · simp [Fintype.card_pi]
  have hmap :
      (uniformOfFintype (Fin (m - 1) → PartialBallot Code na nv)).map fwd =
        uniformOfFintype ((j : Finset.univ.erase h) → PartialBallot Code na nv) :=
    uniformOfFintype_map_equiv (Equiv.ofBijective fwd hbij)
  let emb : s ↪ Finset.univ.erase h :=
    ⟨fun j => ⟨j.1, hsub j.2⟩, fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hcomp :
      (fun r (j : s) => completePartialBallots m ptc0 r B j.1) =
        (fun f (j : s) => f (emb j)) ∘ fwd := rfl
  unfold Cslib.Crypto.Protocols.SecretSharing.viewDistOf
  rw [hcomp, ← PMF.map_comp, hmap]
  exact uniformOfFintype_pi_map_comp_embedding emb

/-- The full `m`-out-of-`m` secret-sharing scheme for `Ballot Plain Code na nv`, instantiating
`Cslib.Crypto.Protocols.SecretSharing.Scheme`. -/
noncomputable def ballotSecretSharingScheme (m : ℕ) [NeZero m] {Plain Code : Type*}
    [Fintype Code] [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (na nv : ℕ) [NeZero na] [NeZero nv] :
    Cslib.Crypto.Protocols.SecretSharing.Scheme
      (Ballot Plain Code na nv)
      (Fin (m - 1) → PartialBallot Code na nv)
      (Fin m)
      (PartialBallot Code na nv) where
  gen := uniformOfFintype (Fin (m - 1) → PartialBallot Code na nv)
  share := completePartialBallots m ptc0
  reconstruct s v :=
    if hs : s = Finset.univ then
      mergePartialBallots ptc0 (fun i => v ⟨i, hs ▸ Finset.mem_univ i⟩)
    else
      ⟨fun _ => 0, 0, 0, ptc0⟩
  authorized s := s = Finset.univ
  authorized_mono := fun _ _ hsub hs =>
    Finset.eq_univ_iff_forall.mpr fun i => hsub (hs ▸ Finset.mem_univ i)
  correct r B s hs := by
    simp only [hs, ↓reduceDIte]
    exact mergePartialBallots_completePartialBallots m ptc0 r B
  view_indist s hs B₀ B₁ := by
    rw [completePartialBallots_viewDist_uniform m ptc0 hs B₀,
      completePartialBallots_viewDist_uniform m ptc0 hs B₁]

/-- **Perfect privacy of ballot shares**: any proper coalition of `≤ m - 1` control components
leaves the posterior distribution on `Ballot` equal to the prior. -/
theorem ballotSecretSharingScheme_perfectlyPrivate (m : ℕ) [NeZero m] {Plain Code : Type*}
    [Fintype Code] [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (na nv : ℕ) [NeZero na] [NeZero nv] :
    (ballotSecretSharingScheme m ptc0 na nv).PerfectlyPrivate :=
  (ballotSecretSharingScheme m ptc0 na nv).perfectlyPrivate

/-- Statistical distance between the coalition views of any two ballots under a proper coalition
is identically `0`. -/
theorem ballotSecretSharingScheme_dist_eq_zero (m : ℕ) [NeZero m] {Plain Code : Type*}
    [Fintype Code] [DecidableEq Code]
    (ptc0 : Plain ≃ Code) (na nv : ℕ) [NeZero na] [NeZero nv]
    {s : Finset (Fin m)} (hs : s ≠ Finset.univ) (B₀ B₁ : Ballot Plain Code na nv) :
    dist ((ballotSecretSharingScheme m ptc0 na nv).viewDist s B₀)
      ((ballotSecretSharingScheme m ptc0 na nv).viewDist s B₁) = 0 := by
  have heq : (ballotSecretSharingScheme m ptc0 na nv).viewDist s B₀ =
      (ballotSecretSharingScheme m ptc0 na nv).viewDist s B₁ :=
    (ballotSecretSharingScheme m ptc0 na nv).viewDist_eq_of_not_authorized hs B₀ B₁
  rw [heq, dist_self]

end Papers.arxiv_2311_12710
