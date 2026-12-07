module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Vatedka, Venkat Chandar, Aslan
   Tchamkerten, "Local Decoding in Distributed Compression", arXiv:2204.07518 (v1),
   https://arxiv.org/abs/2204.07518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2204_07518.Converse
public import Papers.arxiv_2204_07518.Achievability
public import Papers.arxiv_2204_07518.Concatenation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite
/-! # Extension to $k > 2$ Sources: Converse, Non-Confusable Achievability, and Counterexample
Section VI (, lines 780–793) and Section VII (line 804) of
`arXiv:2204.07518v1`: $k$-source Slepian–Wolf region, Theorem 5,
Theorem 6, the 3-source parity counterexample `parityThreeSourcePMF`, and
`multi_strong_locality_of_gt_marginals`. -/
@[expose] public section
noncomputable section
open Filter Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2204_07518
/-! ### Multi-source carriers, subset entropies, and the $k$-source Slepian–Wolf region -/
section MultiSourceCarriers
variable {k : ℕ} {𝒳 : Fin k → Type*}
theorem pmfEntropyBase_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (D : ℕ) (q : PMF α) (e : α ≃ β) : pmfEntropyBase D (q.map e) = pmfEntropyBase D q := by
  have happ : ∀ y : β, (q.map e) y = q (e.symm y) := fun y ↦ by
    rw [PMF.map_apply, tsum_eq_single (e.symm y)]
    · simp
    · intro x hx; have : y ≠ e x := fun h ↦ hx (by rw [h, Equiv.symm_apply_apply]); simp [this]
  rw [pmfEntropyBase_def, pmfEntropyBase_def]; congr 1; simp_rw [happ]
  exact e.symm.sum_comp (fun x ↦ Real.negMulLog (q x).toReal)
theorem le_map_apply {α β : Type*} (q : PMF α) (f : α → β) (x : α) : q x ≤ (q.map f) (f x) := by
  classical
  rw [PMF.map_apply]; exact (show q x = if f x = f x then q x else 0 by simp).trans_le
    (le_tsum (fun z ↦ if f x = f z then q z else 0) x)
/-- Source-$j$ marginal distribution $p_{X_j}$ of a $k$-source joint distribution `p`. -/
def marginalSource (p : PMF (∀ j : Fin k, 𝒳 j)) (j : Fin k) : PMF (𝒳 j) := p.map (fun x ↦ x j)
/-- Base-$2$ marginal Shannon entropy $H(X_j) = H_2(p_{X_j})$ of source $j$. -/
def sourceEntropy [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) (j : Fin k) : ℝ :=
  pmfEntropyBase 2 (marginalSource p j)
theorem sourceEntropy_nonneg [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) (j : Fin k) :
    0 ≤ sourceEntropy p j := pmfEntropyBase_nonneg 2 (marginalSource p j)
/-- Marginal distribution $p_{X_S}$ of a $k$-source distribution `p` on `S : Finset (Fin k)`. -/
def marginalSubset (p : PMF (∀ j : Fin k, 𝒳 j)) (S : Finset (Fin k)) : PMF (∀ j : S, 𝒳 j.1) :=
  p.map (fun x (j : S) ↦ x j.1)
/-- Base-$2$ joint Shannon entropy $H(X_S) = H_2(p_{X_S})$ of the sources in `S`. -/
def subsetEntropy [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) (S : Finset (Fin k)) : ℝ :=
  pmfEntropyBase 2 (marginalSubset p S)
theorem subsetEntropy_nonneg [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j))
    (S : Finset (Fin k)) : 0 ≤ subsetEntropy p S := pmfEntropyBase_nonneg 2 (marginalSubset p S)
/-- Equivalence splitting a $k$-tuple into restrictions to $S$ and $S^c$. -/
def splitSubsetEquiv (𝒳 : Fin k → Type*) (S : Finset (Fin k)) :
    (∀ j : Fin k, 𝒳 j) ≃ (∀ j : S, 𝒳 j.1) × (∀ j : (Sᶜ : Finset (Fin k)), 𝒳 j.1) where
  toFun x := (fun j ↦ x j.1, fun j ↦ x j.1)
  invFun uv j := if hj : j ∈ S then uv.1 ⟨j, hj⟩ else uv.2 ⟨j, Finset.mem_compl.mpr hj⟩
  left_inv x := by ext j; by_cases hj : j ∈ S <;> simp [hj]
  right_inv := fun ⟨u, v⟩ ↦ by
    ext ⟨j, hj⟩
    · simp [hj]
    · simp [Finset.mem_compl.mp hj]
@[simp] theorem splitSubsetEquiv_apply (𝒳 : Fin k → Type*) (S : Finset (Fin k))
    (x : ∀ j : Fin k, 𝒳 j) :
    splitSubsetEquiv 𝒳 S x = (fun j : S ↦ x j.1, fun j : (Sᶜ : Finset (Fin k)) ↦ x j.1) := rfl
@[simp] theorem splitSubsetEquiv_symm_apply (𝒳 : Fin k → Type*) (S : Finset (Fin k))
    (uv : (∀ j : S, 𝒳 j.1) × (∀ j : (Sᶜ : Finset (Fin k)), 𝒳 j.1)) (j : Fin k) :
    (splitSubsetEquiv 𝒳 S).symm uv j =
      if hj : j ∈ S then uv.1 ⟨j, hj⟩ else uv.2 ⟨j, Finset.mem_compl.mpr hj⟩ := rfl
/-- Equivalence between a $k$-tuple on `Fin k` and a dependent function on `Finset.univ`. -/
def univSubsetEquiv (𝒳 : Fin k → Type*) :
    (∀ j : Fin k, 𝒳 j) ≃ (∀ j : (Finset.univ : Finset (Fin k)), 𝒳 j.1) :=
  ⟨fun x j ↦ x j.1, fun u j ↦ u ⟨j, Finset.mem_univ j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Equivalence splitting a tuple on `insert a S` into the `a`-coordinate and the tuple on `S`. -/
def insertSubsetEquiv (𝒳 : Fin k → Type*) {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S) :
    (∀ j : (insert a S : Finset (Fin k)), 𝒳 j.1) ≃ 𝒳 a × (∀ j : S, 𝒳 j.1) where
  toFun u := (u ⟨a, Finset.mem_insert_self a S⟩, fun j ↦ u ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
  invFun pair j := if h : j.1 = a then cast (congrArg 𝒳 h.symm) pair.1
    else pair.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
  left_inv u := by
    ext ⟨j, hj⟩; dsimp only; by_cases h : j = a
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨x_a, v⟩ ↦ by
    refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ ?_)
    have hne : j ≠ a := fun h ↦ ha (h ▸ hj); simp [hne]
@[simp] theorem subsetEntropy_univ [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) :
    subsetEntropy p Finset.univ = pmfEntropyBase 2 p :=
  pmfEntropyBase_map_equiv 2 p (univSubsetEquiv 𝒳)
@[simp] theorem subsetEntropy_empty [∀ j, Fintype (𝒳 j)] (p : PMF (∀ j : Fin k, 𝒳 j)) :
    subsetEntropy p ∅ = 0 := by
  rw [subsetEntropy, pmfEntropyBase_def, Finset.sum_eq_zero (fun u _ ↦ ?_), zero_div]
  have hsub : Subsingleton (∀ j : (∅ : Finset (Fin k)), 𝒳 j.1) :=
    ⟨fun f g ↦ funext fun j ↦ False.elim (Finset.notMem_empty j.1 j.2)⟩
  have htot := (marginalSubset p ∅).sum_toReal_eq_one
  rw [Finset.sum_eq_single u (fun v _ hvu ↦ absurd (Subsingleton.elim v u) hvu)
    (fun h ↦ absurd (Finset.mem_univ u) h)] at htot
  simp [htot]
theorem subsetEntropy_le_sum_sourceEntropy [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (S : Finset (Fin k)) :
    subsetEntropy p S ≤ ∑ j ∈ S, sourceEntropy p j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]; let q := (marginalSubset p (insert a S)).map (insertSubsetEquiv 𝒳 ha)
    have hjoint : jointEntropy q = subsetEntropy p (insert a S) :=
      pmfEntropyBase_map_equiv 2 (marginalSubset p (insert a S)) (insertSubsetEquiv 𝒳 ha)
    have hX : entropyX q = sourceEntropy p a := by
      rw [entropyX_def, marginalX_def]
      dsimp only [q, marginalSubset, sourceEntropy, marginalSource]
      rw [PMF.map_comp, PMF.map_comp]; rfl
    have hY : entropyY q = subsetEntropy p S := by
      rw [entropyY_def, marginalY_def]
      dsimp only [q, marginalSubset, subsetEntropy]
      rw [PMF.map_comp, PMF.map_comp]; rfl
    have hsub := jointEntropy_le_entropyX_add_entropyY q; rw [hjoint, hX, hY] at hsub; linarith
theorem subsetEntropy_compl_bounds [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (S : Finset (Fin k)) :
    0 ≤ subsetEntropy p Finset.univ - subsetEntropy p Sᶜ ∧
      subsetEntropy p Finset.univ - subsetEntropy p Sᶜ ≤ subsetEntropy p S := by
  let q := p.map (splitSubsetEquiv 𝒳 S)
  have hjoint : jointEntropy q = subsetEntropy p Finset.univ := by
    rw [subsetEntropy_univ]; exact pmfEntropyBase_map_equiv 2 p (splitSubsetEquiv 𝒳 S)
  have hX : entropyX q = subsetEntropy p S := by
    rw [entropyX_def, marginalX_def]
    dsimp only [q, subsetEntropy, marginalSubset]; rw [PMF.map_comp]; rfl
  have hY : entropyY q = subsetEntropy p Sᶜ := by
    rw [entropyY_def, marginalY_def]
    dsimp only [q, subsetEntropy, marginalSubset]; rw [PMF.map_comp]; rfl
  have hcond : condEntropyXGivenY q = subsetEntropy p Finset.univ - subsetEntropy p Sᶜ := by
    rw [condEntropyXGivenY_def, hjoint, hY]
  refine ⟨hcond ▸ condEntropyXGivenY_nonneg q, ?_⟩
  rw [← hcond, ← hX]; exact condEntropyXGivenY_le_entropyX q
/-- **Multi-source Slepian–Wolf rate region** (Section VI, line 800). -/
def InMultiSlepianWolfRegion [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (R : Fin k → ℝ) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → subsetEntropy p Finset.univ - subsetEntropy p Sᶜ ≤ ∑ j ∈ S, R j
/-- **Interior of the multi-source Slepian–Wolf rate region** (Section VI, line 800). -/
def InMultiSlepianWolfInterior [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (R : Fin k → ℝ) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → subsetEntropy p Finset.univ - subsetEntropy p Sᶜ < ∑ j ∈ S, R j
theorem InMultiSlepianWolfInterior.inMultiSlepianWolfRegion [∀ j, Fintype (𝒳 j)]
    {p : PMF (∀ j : Fin k, 𝒳 j)} {R : Fin k → ℝ} (h : InMultiSlepianWolfInterior p R) :
    InMultiSlepianWolfRegion p R := fun S hS ↦ (h S hS).le
theorem InMultiSlepianWolfRegion.rate_nonneg [∀ j, Fintype (𝒳 j)]
    {p : PMF (∀ j : Fin k, 𝒳 j)} {R : Fin k → ℝ}
    (h : InMultiSlepianWolfRegion p R) (j : Fin k) : 0 ≤ R j := by
  have h1 := h {j} (Finset.singleton_nonempty j); rw [Finset.sum_singleton] at h1
  exact (subsetEntropy_compl_bounds p {j}).1.trans h1
theorem InMultiSlepianWolfInterior.rate_nonneg [∀ j, Fintype (𝒳 j)]
    {p : PMF (∀ j : Fin k, 𝒳 j)} {R : Fin k → ℝ}
    (h : InMultiSlepianWolfInterior p R) (j : Fin k) : 0 ≤ R j :=
  h.inMultiSlepianWolfRegion.rate_nonneg j
theorem inMultiSlepianWolfInterior_of_gt_marginals [∀ j, Fintype (𝒳 j)]
    {p : PMF (∀ j : Fin k, 𝒳 j)} {R : Fin k → ℝ} (hR : ∀ j : Fin k, sourceEntropy p j < R j) :
    InMultiSlepianWolfInterior p R := fun S hS ↦
  ((subsetEntropy_compl_bounds p S).2.trans (subsetEntropy_le_sum_sourceEntropy p S)).trans_lt
    (Finset.sum_lt_sum_of_nonempty hS fun j _ ↦ hR j)
/-- A distributed fixed-length block compression scheme for $k$ sources with a local decoder. -/
structure LocalMultiSourceCode {k : ℕ} (𝒳 : Fin k → Type*) (n : ℕ) (kBits : Fin k → ℕ) where
  /-- Component encoders mapping each source block `Fin n → 𝒳 j` to `kBits j` bits. -/
  enc : ∀ j : Fin k, (Fin n → 𝒳 j) → (Fin (kBits j) → Bool)
  /-- Probed bit indices `I i j` in encoder `j`'s codeword used to decode coordinate `i`. -/
  I : Fin n → ∀ j : Fin k, Finset (Fin (kBits j))
  /-- Local decoder at coordinate `i` acting on the probed bits across all $k$ encoders. -/
  locDec : ∀ i : Fin n, (∀ j : Fin k, I i j → Bool) → (∀ j : Fin k, 𝒳 j)
/-- Total number of bits probed across all $k$ encoders to decode coordinate `i`. -/
def LocalMultiSourceCode.probeDegree {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (i : Fin n) : ℕ := ∑ j : Fin k, (C.I i j).card
theorem LocalMultiSourceCode.probeDegree_def {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (i : Fin n) :
    C.probeDegree i = ∑ j : Fin k, (C.I i j).card := rfl
/-- Worst-case locality $d_{\mathrm{wc}} = \max_i \sum_j \lvert I_j(i)\rvert$. -/
def LocalMultiSourceCode.wcLocality {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) : ℕ := Finset.univ.sup C.probeDegree
theorem LocalMultiSourceCode.probeDegree_le_wcLocality {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (i : Fin n) : C.probeDegree i ≤ C.wcLocality :=
  Finset.le_sup (f := C.probeDegree) (Finset.mem_univ i)
theorem LocalMultiSourceCode.card_I_le_wcLocality {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (i : Fin n) (j : Fin k) : (C.I i j).card ≤ C.wcLocality :=
  (Finset.single_le_sum (f := fun j' : Fin k ↦ (C.I i j').card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (C.probeDegree_le_wcLocality i)
/-- Local estimate $(\hat{X}_{1,i},\dots,\hat{X}_{k,i})$ reconstructed at coordinate `i`. -/
def LocalMultiSourceCode.estimate {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (x : Fin n → ∀ j : Fin k, 𝒳 j) (i : Fin n) :
    ∀ j : Fin k, 𝒳 j := C.locDec i (fun j idx ↦ C.enc j (fun t ↦ x t j) idx.1)
theorem LocalMultiSourceCode.estimate_def {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (x : Fin n → ∀ j : Fin k, 𝒳 j) (i : Fin n) :
    C.estimate x i = C.locDec i (fun j idx ↦ C.enc j (fun t ↦ x t j) idx.1) := rfl
/-- Coordinate decoding error probability $\Pr[\hat{X}_i \ne X_i]$ at coordinate `i`. -/
def LocalMultiSourceCode.coordErrorProb [∀ j, Fintype (𝒳 j)] {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (p : PMF (∀ j : Fin k, 𝒳 j)) (i : Fin n) : ℝ := by
  classical
  exact ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
    if C.estimate x i ≠ x i then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0
theorem LocalMultiSourceCode.coordErrorProb_def [∀ j, Fintype (𝒳 j)]
    [DecidableEq (∀ j : Fin k, 𝒳 j)] {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (p : PMF (∀ j : Fin k, 𝒳 j)) (i : Fin n) :
    C.coordErrorProb p i = ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
      if C.estimate x i ≠ x i then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 := by
  unfold coordErrorProb
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
/-- Worst-case local error probability $P_e^{\mathrm{loc}} = \max_i \Pr[\hat{X}_i \ne X_i]$. -/
def LocalMultiSourceCode.locErrorProb [∀ j, Fintype (𝒳 j)] {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (p : PMF (∀ j : Fin k, 𝒳 j)) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h (C.coordErrorProb p) else 0
theorem LocalMultiSourceCode.locErrorProb_def [∀ j, Fintype (𝒳 j)] {n : ℕ} {kBits : Fin k → ℕ}
    (C : LocalMultiSourceCode 𝒳 n kBits) (p : PMF (∀ j : Fin k, 𝒳 j)) :
    C.locErrorProb p =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (C.coordErrorProb p)
      else 0 := rfl
theorem LocalMultiSourceCode.coordErrorProb_le_locErrorProb [∀ j, Fintype (𝒳 j)]
    {n : ℕ} {kBits : Fin k → ℕ} (C : LocalMultiSourceCode 𝒳 n kBits)
    (p : PMF (∀ j : Fin k, 𝒳 j)) (i : Fin n) : C.coordErrorProb p i ≤ C.locErrorProb p := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [locErrorProb, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (f := C.coordErrorProb p) (Finset.mem_univ i)
/-- **Strong locality for $k$ sources** (Section VI, line 791). -/
def IsMultiAchievableWithStrongLocality [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (R : Fin k → ℝ) : Prop :=
  ∀ ε > 0, ∃ r : ℕ, ∃ (kBits : ℕ → Fin k → ℕ) (C : ∀ n, LocalMultiSourceCode 𝒳 n (kBits n)),
    (∀ᶠ n in atTop,
      (∀ j : Fin k, (kBits n j : ℝ) ≤ (n : ℝ) * (R j + ε)) ∧ (C n).wcLocality ≤ r) ∧
    Tendsto (fun n ↦ (C n).locErrorProb p) atTop (𝓝 0)
end MultiSourceCarriers
/-! ### First-source reduction and joint vs. pairwise $\mathcal{X}_1$-confusability (Section VI) -/
section FirstSourceConfusability
variable {k : ℕ} {𝒳 : Fin k → Type*}
/-- Equivalence splitting a $k$-source tuple into source $0$ and the remaining $k-1$ sources. -/
def splitFirstSourceEquiv (𝒳 : Fin k → Type*) [NeZero k] :
    (∀ j : Fin k, 𝒳 j) ≃ 𝒳 0 × (∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1) where
  toFun x := (x 0, fun j ↦ x j.1)
  invFun pair j := if h : j = 0 then h ▸ pair.1 else pair.2 ⟨j, h⟩
  left_inv x := by
    ext j; by_cases h : j = 0
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨x₁, x_rest⟩ ↦ by refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ ?_); simp [hj]
/-- Joint distribution of $(X_1, (X_2,\dots,X_k))$ obtained by grouping sources $2,\dots,k$. -/
def splitFirstSourcePMF [NeZero k] (p : PMF (∀ j : Fin k, 𝒳 j)) :
    PMF (𝒳 0 × (∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1)) := p.map (splitFirstSourceEquiv 𝒳)
@[simp] theorem splitFirstSourcePMF_apply [NeZero k] (p : PMF (∀ j : Fin k, 𝒳 j))
    (x₁ : 𝒳 0) (x_rest : ∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1) :
    splitFirstSourcePMF p (x₁, x_rest) = p ((splitFirstSourceEquiv 𝒳).symm (x₁, x_rest)) := by
  rw [splitFirstSourcePMF, PMF.map_apply,
    tsum_eq_single ((splitFirstSourceEquiv 𝒳).symm (x₁, x_rest))]
  · simp
  · intro x hx; have : (x₁, x_rest) ≠ splitFirstSourceEquiv 𝒳 x := fun h ↦
      hx (by rw [h, Equiv.symm_apply_apply])
    simp [this]
theorem marginalX_splitFirstSourcePMF [NeZero k] (p : PMF (∀ j : Fin k, 𝒳 j)) :
    marginalX (splitFirstSourcePMF p) = marginalSource p 0 := by
  rw [marginalX_def, splitFirstSourcePMF, PMF.map_comp]; rfl
@[simp] theorem entropyX_splitFirstSourcePMF [∀ j, Fintype (𝒳 j)] [NeZero k]
    (p : PMF (∀ j : Fin k, 𝒳 j)) : entropyX (splitFirstSourcePMF p) = sourceEntropy p 0 := by
  rw [entropyX_def, marginalX_splitFirstSourcePMF, sourceEntropy]
/-- **Joint $\mathcal{X}_1$-confusability** for a $k$-source distribution (Section VI, line 781). -/
def IsFirstSourceConfusable (p : PMF (∀ j : Fin k, 𝒳 j)) [NeZero k] : Prop :=
  ∀ x₁ x₁' : 𝒳 0, ∃ x_rest : (∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1),
    p ((splitFirstSourceEquiv 𝒳).symm (x₁, x_rest)) ≠ 0 ∧
    p ((splitFirstSourceEquiv 𝒳).symm (x₁', x_rest)) ≠ 0
theorem isFirstSourceConfusable_iff_isXConfusable_split [NeZero k] (p : PMF (∀ j : Fin k, 𝒳 j)) :
    IsFirstSourceConfusable p ↔ IsXConfusable (splitFirstSourcePMF p) := by
  simp only [IsFirstSourceConfusable, isXConfusable_iff, splitFirstSourcePMF_apply, pos_iff_ne_zero]
/-- **Pairwise $\mathcal{X}_1$-confusability** (Section VI, line 781). -/
def IsPairwiseFirstSourceConfusable (p : PMF (∀ j : Fin k, 𝒳 j)) [NeZero k] : Prop :=
  ∀ x₁ x₁' : 𝒳 0, ∃ (j : {j : Fin k // j ≠ 0}) (x_j : 𝒳 j.1),
    (p.map (fun x ↦ (x 0, x j.1))) (x₁, x_j) ≠ 0 ∧ (p.map (fun x ↦ (x 0, x j.1))) (x₁', x_j) ≠ 0
theorem isFirstSourceConfusable_imp_pairwise [NeZero k] (hk : 2 ≤ k)
    {p : PMF (∀ j : Fin k, 𝒳 j)} (hconf : IsFirstSourceConfusable p) :
    IsPairwiseFirstSourceConfusable p := by
  intro x₁ x₁'; obtain ⟨x_rest, hx₁, hx₁'⟩ := hconf x₁ x₁'
  let j₁ : {j : Fin k // j ≠ 0} :=
    ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this⟩
  refine ⟨j₁, x_rest j₁, ?_, ?_⟩
  · let z := (splitFirstSourceEquiv 𝒳).symm (x₁, x_rest)
    have hz : (z 0, z j₁.1) = (x₁, x_rest j₁) := by dsimp [z, splitFirstSourceEquiv]; simp [j₁.2]
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hx₁)
      (hz ▸ le_map_apply p (fun x ↦ (x 0, x j₁.1)) z))
  · let z' := (splitFirstSourceEquiv 𝒳).symm (x₁', x_rest)
    have hz' : (z' 0, z' j₁.1) = (x₁', x_rest j₁) := by
      dsimp [z', splitFirstSourceEquiv]; simp [j₁.2]
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hx₁')
      (hz' ▸ le_map_apply p (fun x ↦ (x 0, x j₁.1)) z'))
/-- Explicit $3$-source binary parity distribution uniform over $b_0 \oplus b_1 \oplus b_2 = 0$. -/
def parityThreeSourcePMF : PMF (Fin 3 → Bool) :=
  PMF.ofFintype
    (fun x : Fin 3 → Bool ↦ if xor (x 0) (xor (x 1) (x 2)) = false then (4 : ℝ≥0∞)⁻¹ else 0)
    (by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun x : Fin 3 → Bool ↦
          xor (x 0) (xor (x 1) (x 2)) = false).card = 4 := by decide
      rw [hcard, Nat.cast_ofNat]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
@[simp] theorem parityThreeSourcePMF_apply (x : Fin 3 → Bool) :
    parityThreeSourcePMF x = if xor (x 0) (xor (x 1) (x 2)) = false then (4 : ℝ≥0∞)⁻¹ else 0 := rfl
theorem marginalSource_parityThreeSourcePMF_zero_pos (b : Bool) :
    0 < marginalSource parityThreeSourcePMF 0 b := by
  let x : Fin 3 → Bool := fun i ↦ if i = 0 then b else if i = 1 then false else b
  have hx0 : x 0 = b := rfl
  have hpx : 0 < parityThreeSourcePMF x := by
    rw [parityThreeSourcePMF_apply]
    have hxor : xor (x 0) (xor (x 1) (x 2)) = false := by dsimp [x]; cases b <;> rfl
    simp [hxor]
  exact lt_of_lt_of_le hpx (hx0 ▸ le_map_apply parityThreeSourcePMF (fun z ↦ z 0) x)
theorem marginalSource_parityThreeSourcePMF_pos (j : Fin 3) (b : Bool) :
    0 < marginalSource parityThreeSourcePMF j b := by
  fin_cases j
  · exact marginalSource_parityThreeSourcePMF_zero_pos b
  · let x : Fin 3 → Bool := fun i ↦ if i = 0 then b else if i = 1 then b else false
    have hx1 : x 1 = b := rfl
    have hpx : 0 < parityThreeSourcePMF x := by
      rw [parityThreeSourcePMF_apply]
      have hxor : xor (x 0) (xor (x 1) (x 2)) = false := by dsimp [x]; cases b <;> rfl
      simp [hxor]
    exact lt_of_lt_of_le hpx (hx1 ▸ le_map_apply parityThreeSourcePMF (fun z ↦ z 1) x)
  · let x : Fin 3 → Bool := fun i ↦ if i = 0 then b else if i = 1 then false else b
    have hx2 : x 2 = b := rfl
    have hpx : 0 < parityThreeSourcePMF x := by
      rw [parityThreeSourcePMF_apply]
      have hxor : xor (x 0) (xor (x 1) (x 2)) = false := by dsimp [x]; cases b <;> rfl
      simp [hxor]
    exact lt_of_lt_of_le hpx (hx2 ▸ le_map_apply parityThreeSourcePMF (fun z ↦ z 2) x)
/-- `parityThreeSourcePMF` is pairwise confusable but not jointly confusable (Section VI). -/
theorem parityThreeSourcePMF_pairwise_and_not_joint_confusable :
    IsPairwiseFirstSourceConfusable parityThreeSourcePMF ∧
      ¬ IsFirstSourceConfusable parityThreeSourcePMF := by
  have hpair_pos : ∀ b : Bool,
      (parityThreeSourcePMF.map (fun x ↦ (x 0, x 1))) (b, false) ≠ 0 := fun b ↦ by
    let x : Fin 3 → Bool := fun i ↦ if i = 0 then b else if i = 1 then false else b
    have hx01 : (x 0, x 1) = (b, false) := rfl
    have hpx : 0 < parityThreeSourcePMF x := by
      rw [parityThreeSourcePMF_apply]
      have hxor : xor (x 0) (xor (x 1) (x 2)) = false := by dsimp [x]; cases b <;> rfl
      simp [hxor]
    exact ne_of_gt (lt_of_lt_of_le hpx
      (hx01 ▸ le_map_apply parityThreeSourcePMF (fun z ↦ (z 0, z 1)) x))
  refine ⟨fun x₁ x₁' ↦ ⟨⟨1, by decide⟩, false, hpair_pos x₁, hpair_pos x₁'⟩, fun hjoint ↦ ?_⟩
  obtain ⟨x_rest, hfalse, htrue⟩ := hjoint false true
  let j₁ : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩; let j₂ : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
  rw [parityThreeSourcePMF_apply] at hfalse htrue
  have hf : ∀ b : Bool,
      (splitFirstSourceEquiv (fun _ : Fin 3 ↦ Bool)).symm (b, x_rest) 0 = b ∧
      (splitFirstSourceEquiv (fun _ : Fin 3 ↦ Bool)).symm (b, x_rest) 1 = x_rest j₁ ∧
      (splitFirstSourceEquiv (fun _ : Fin 3 ↦ Bool)).symm (b, x_rest) 2 = x_rest j₂ :=
    fun _ ↦ ⟨rfl, rfl, rfl⟩
  rw [(hf false).1, (hf false).2.1, (hf false).2.2] at hfalse
  rw [(hf true).1, (hf true).2.1, (hf true).2.2] at htrue
  cases h : xor (x_rest j₁) (x_rest j₂) <;> simp [h] at hfalse htrue
end FirstSourceConfusability
/-! ### Theorem 5: Multi-source converse for $\mathcal{X}_1$-confusable sources -/
section MultiSourceConverse
variable {k : ℕ} {𝒳 : Fin k → Type*}
/-- **Theorem 5** (, Section VI, lines 782–786): converse lower bound for any
$\mathcal{X}_1$-confusable $k$-source distribution compressed below $H(X_1)$ with full side
information from sources $2, \ldots, k$. -/
theorem thm_ext1_converse_multisource [∀ j, Fintype (𝒳 j)] [NeZero k] [DecidableEq (𝒳 0)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (hconf : IsFirstSourceConfusable p)
    {R₁ : ℝ} (hR₁ : R₁ < sourceEntropy p 0) :
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (n k₁ r_wc : ℕ), 1 ≤ n → (k₁ : ℝ) ≤ (n : ℝ) * R₁ →
      ∀ (enc₁ : (Fin n → 𝒳 0) → (Fin k₁ → Bool)) (I₁ : Fin n → Finset (Fin k₁)),
        (∀ i : Fin n, (I₁ i).card ≤ r_wc) → ∀ (xHat₁ : ∀ i : Fin n,
            (I₁ i → Bool) → (Fin n → ∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1) → 𝒳 0),
          ∃ i : Fin n, δ₀ * (2 : ℝ) ^ (-c * (r_wc : ℝ)) ≤ ∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
              if xHat₁ i (fun idx ↦ enc₁ (fun t ↦ x t 0) idx.1) (fun t j ↦ x t j.1) ≠ x i 0 then
                (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 := by
  have hconf' : IsXConfusable (splitFirstSourcePMF p) :=
    (isFirstSourceConfusable_iff_isXConfusable_split p).mp hconf
  have hR₁' : R₁ < entropyX (splitFirstSourcePMF p) := by rwa [entropyX_splitFirstSourcePMF]
  obtain ⟨δ₀, hδ₀_pos, c, hc_pos, hthm⟩ := thm_converse_general (splitFirstSourcePMF p) hconf' hR₁'
  refine ⟨δ₀, hδ₀_pos, c, hc_pos, fun n k₁ r_wc hn hk₁ enc₁ I₁ hI₁ xHat₁ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hthm n k₁ r_wc hn hk₁ enc₁ I₁ hI₁ xHat₁; refine ⟨i, hi.trans_eq ?_⟩
  let eTuple : (Fin n → ∀ j : Fin k, 𝒳 j) ≃
      (Fin n → 𝒳 0 × (∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1)) :=
    Equiv.piCongrRight (fun _ : Fin n ↦ splitFirstSourceEquiv 𝒳)
  rw [← eTuple.sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpi : PMF.pi (fun _ : Fin n ↦ splitFirstSourcePMF p) (eTuple x) =
      PMF.pi (fun _ : Fin n ↦ p) x := by
    simp only [PMF.pi_apply, eTuple, Equiv.piCongrRight_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    change splitFirstSourcePMF p (x t 0, fun j ↦ x t j.1) = p (x t)
    rw [splitFirstSourcePMF_apply]; exact congrArg p ((splitFirstSourceEquiv 𝒳).left_inv (x t))
  rw [hpi]; rfl
/-- **Theorem 5 for $k$-source local distributed codes** (, Section VI,
lines 782–786): specialization of `thm_ext1_converse_multisource` to `LocalMultiSourceCode`. -/
theorem thm_ext1_converse_localMultiSourceCode [∀ j, Fintype (𝒳 j)] [NeZero k]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (hconf : IsFirstSourceConfusable p)
    {R₁ : ℝ} (hR₁ : R₁ < sourceEntropy p 0) :
    ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (n : ℕ) (kBits : Fin k → ℕ), 1 ≤ n → (kBits 0 : ℝ) ≤ (n : ℝ) * R₁ →
        ∀ C : LocalMultiSourceCode 𝒳 n kBits,
          δ₀ * (2 : ℝ) ^ (-c * (C.wcLocality : ℝ)) ≤ C.locErrorProb p := by
  classical
  obtain ⟨δ₀, hδ₀_pos, c, hc_pos, hthm⟩ := thm_ext1_converse_multisource p hconf hR₁
  refine ⟨δ₀, hδ₀_pos, c, hc_pos, fun n kBits hn hk₀ C ↦ ?_⟩
  have hI₀ : ∀ i : Fin n, (C.I i 0).card ≤ C.wcLocality := fun i ↦ C.card_I_le_wcLocality i 0
  let xHat₁ : ∀ i : Fin n,
      (C.I i 0 → Bool) → (Fin n → ∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1) → 𝒳 0 :=
    fun i w₀ x_rest ↦ C.locDec i
      (fun j ↦ if h : j = 0 then h ▸ w₀ else fun idx ↦ C.enc j (fun t ↦ x_rest t ⟨j, h⟩) idx.1) 0
  obtain ⟨i, hi⟩ := hthm n (kBits 0) C.wcLocality hn hk₀ (C.enc 0) (fun i ↦ C.I i 0) hI₀ xHat₁
  have hcoord :
      (∑ x : Fin n → ∀ j : Fin k, 𝒳 j,
        if xHat₁ i (fun idx ↦ C.enc 0 (fun t ↦ x t 0) idx.1) (fun t j ↦ x t j.1) ≠ x i 0 then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤ C.coordErrorProb p i := by
    dsimp only [LocalMultiSourceCode.coordErrorProb]; refine Finset.sum_le_sum fun x _ ↦ ?_
    have hest : xHat₁ i (fun idx ↦ C.enc 0 (fun t ↦ x t 0) idx.1) (fun t j ↦ x t j.1) =
        C.estimate x i 0 := by
      dsimp only [xHat₁, LocalMultiSourceCode.estimate]; congr 2; ext j idx
      by_cases h : j = 0
      · subst h; rfl
      · simp [h]
    rw [hest]
    by_cases h0 : C.estimate x i 0 ≠ x i 0
    · have hne : C.estimate x i ≠ x i := fun heq ↦ h0 (congrFun heq 0); simp [h0, hne]
    · simp only [h0, ↓reduceIte]; split_ifs <;> positivity
  exact hi.trans (hcoord.trans (C.coordErrorProb_le_locErrorProb p i))

/-- **Impossibility of strong locality for $\mathcal{X}_1$-confusable $k$-source distributions**
(Section VI, lines 782–786): whenever $p_{X_1,\dots,X_k}$ is $\mathcal{X}_1$-confusable and
$R_1 < H(X_1)$, strong locality is unachievable. -/
theorem not_isMultiAchievableWithStrongLocality_of_isFirstSourceConfusable [∀ j, Fintype (𝒳 j)]
    [NeZero k] (p : PMF (∀ j : Fin k, 𝒳 j)) (hconf : IsFirstSourceConfusable p)
    {R : Fin k → ℝ} (hR₀ : R 0 < sourceEntropy p 0) :
    ¬ IsMultiAchievableWithStrongLocality p R := by
  intro hach
  let ε : ℝ := (sourceEntropy p 0 - R 0) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hR₀' : R 0 + ε < sourceEntropy p 0 := by dsimp [ε]; linarith
  obtain ⟨r, kBits, C, hfreq, htend⟩ := hach ε hε
  obtain ⟨δ₀, hδ₀, c, hc, hconv⟩ := thm_ext1_converse_localMultiSourceCode p hconf hR₀'
  let η : ℝ := δ₀ * (2 : ℝ) ^ (-c * (r : ℝ))
  have hη : 0 < η := mul_pos hδ₀ (Real.rpow_pos_of_pos (by norm_num) _)
  have hev_lt := htend.eventually (gt_mem_nhds hη)
  rw [Filter.eventually_atTop] at hfreq hev_lt
  obtain ⟨N₁, hN₁⟩ := hfreq
  obtain ⟨N₂, hN₂⟩ := hev_lt
  let n : ℕ := max 1 (max N₁ N₂)
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hk, hwc⟩ := hN₁ n hn₁
  have hlt := hN₂ n hn₂
  have hlb := hconv n (kBits n) hn1 (hk 0) (C n)
  have hmono : η ≤ δ₀ * (2 : ℝ) ^ (-c * ((C n).wcLocality : ℝ)) := by
    have hwc_r : ((C n).wcLocality : ℝ) ≤ (r : ℝ) := by exact_mod_cast hwc
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith))
      hδ₀.le
  linarith
end MultiSourceConverse
/-! ### Theorem 6: Strong locality for non-confusable $k$-source distributions -/
section MultiSourceNonConfusable
variable {k : ℕ} {𝒳 : Fin k → Type*}
private lemma tendsto_rpow_neg_mul_natCast_multi {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hrew : (fun n : ℕ ↦ (2 : ℝ) ^ (-c * (n : ℝ))) = fun n : ℕ ↦ ((2 : ℝ) ^ (-c)) ^ n := by
    ext n; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hrew]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
    ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hc)).trans_eq (Real.rpow_zero 2))
private lemma exists_local_source_code_seq_multi {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (q : PMF α) (R : ℝ) (hR : pmfEntropyBase 2 q < R) :
    ∃ (r : ℕ) (c : ℝ) (N₀ : ℕ) (k : ℕ → ℕ) (enc : ∀ n, (Fin n → α) → (Fin (k n) → Bool))
      (I : ∀ n, Fin n → Finset (Fin (k n))) (dec : ∀ n (i : Fin n), (I n i → Bool) → α),
      0 < c ∧ ∀ n ≥ N₀, (k n : ℝ) ≤ (n : ℝ) * R ∧ (∀ i : Fin n, (I n i).card ≤ r) ∧
        (∀ i : Fin n, (∑ x : Fin n → α, if dec n i (fun j ↦ enc n x j.1) ≠ x i then
          (PMF.pi (fun _ : Fin n ↦ q) x).toReal else 0) ≤ (2 : ℝ) ^ (-c * (n : ℝ))) := by
  obtain ⟨r, c, hc_pos, N₀, hcode⟩ :=
    PaperLib.InformationTheory.exists_strongly_local_source_code q hR
  have hcode_all : ∀ n : ℕ, ∃ (k : ℕ) (enc : (Fin n → α) → (Fin k → Bool))
      (I : Fin n → Finset (Fin k)) (dec : ∀ i : Fin n, (I i → Bool) → α),
      N₀ ≤ n → (k : ℝ) ≤ (n : ℝ) * R ∧ (∀ i : Fin n, (I i).card ≤ r) ∧
        (∀ i : Fin n, (∑ x : Fin n → α, if dec i (fun j ↦ enc x j.1) ≠ x i then
          (PMF.pi (fun _ : Fin n ↦ q) x).toReal else 0) ≤ (2 : ℝ) ^ (-c * (n : ℝ))) := fun n ↦ by
    by_cases hn : N₀ ≤ n
    · obtain ⟨k, enc, I, dec, _, hk, hI, herr, _⟩ := hcode n hn
      exact ⟨k, enc, I, dec, fun _ ↦ ⟨hk, hI, herr⟩⟩
    · exact ⟨0, fun _ ↦ Fin.elim0, fun _ ↦ ∅, fun _ _ ↦ Classical.arbitrary α, fun h ↦ absurd h hn⟩
  choose k enc I dec hspec using hcode_all; exact ⟨r, c, N₀, k, enc, I, dec, hc_pos, hspec⟩
private lemma sum_toReal_map_multi {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (Q : PMF γ₁) (π : γ₁ → γ₂) (φ : γ₂ → ℝ) :
    ∑ y : γ₂, ((Q.map π) y).toReal * φ y = ∑ z : γ₁, (Q z).toReal * φ (π z) := by
  classical
  have hval : ∀ y : γ₂, ((Q.map π) y).toReal =
      ∑ z : γ₁, if y = π z then (Q z).toReal else 0 := fun y ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun z _ ↦ by split_ifs <;> simp [Q.apply_ne_top z])]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases hy : y = π z <;> simp [hy]
  simp_rw [hval, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ ↦ by simp
private lemma sum_pi_toReal_ite_comp_multi {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF α) (π : α → β) {n : ℕ} (P : (Fin n → β) → Prop) [DecidablePred P] :
    (∑ z : Fin n → α, if P (fun i ↦ π (z i)) then (PMF.pi (fun _ : Fin n ↦ q) z).toReal else 0) =
      ∑ w : Fin n → β, if P w then (PMF.pi (fun _ : Fin n ↦ q.map π) w).toReal else 0 := by
  have h := sum_toReal_map_multi (PMF.pi (fun _ : Fin n ↦ q)) (fun z i ↦ π (z i))
    (fun w ↦ if P w then 1 else 0)
  rw [map_coordTuple_pi q π] at h; simp only [mul_boole] at h; exact h.symm
/-- **Theorem 6 (explicit non-confusable pair form)** (, Section VI, lines
789–792): given a pair of distinct symbols `x₁, x₁'` with disjoint conditional side-information
supports, strong locality is achievable at some rate `R₁ < sourceEntropy p 0` and
`R j = sourceEntropy p j` for `j ≠ 0`. -/
theorem thm_ext2_nonconfusable_multisource_of_pair [∀ j, Fintype (𝒳 j)] [NeZero k]
    (p : PMF (∀ j : Fin k, 𝒳 j)) {x₁ x₁' : 𝒳 0}
    (hne : x₁ ≠ x₁') (hx₁ : 0 < marginalSource p 0 x₁) (hx₁' : 0 < marginalSource p 0 x₁')
    (hdisj : ∀ x_rest : (∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1),
      p ((splitFirstSourceEquiv 𝒳).symm (x₁, x_rest)) = 0 ∨
      p ((splitFirstSourceEquiv 𝒳).symm (x₁', x_rest)) = 0) :
    ∃ R₁ : ℝ, R₁ < sourceEntropy p 0 ∧
      ∀ R : Fin k → ℝ, R 0 = R₁ → (∀ j : Fin k, j ≠ 0 → R j = sourceEntropy p j) →
        IsMultiAchievableWithStrongLocality p R := by
  classical
  obtain ⟨x₀, _⟩ := p.support_nonempty; have _ : ∀ j : Fin k, Nonempty (𝒳 j) := fun j ↦ ⟨x₀ j⟩
  let φ₀ : 𝒳 0 → 𝒳 0 := fun a ↦ if a = x₁ then x₁' else a
  let φ : ∀ j : Fin k, 𝒳 j → 𝒳 j := fun j ↦ if h : j = 0 then h ▸ φ₀ else id
  let q : ∀ j : Fin k, PMF (𝒳 j) := fun j ↦ p.map (fun x ↦ φ j (x j))
  have hq0 : q 0 = (marginalSource p 0).map φ₀ := by
    dsimp only [q, marginalSource, φ]; simp only [↓reduceDIte, PMF.map_comp]; rfl
  have hqj : ∀ j : Fin k, j ≠ 0 → q j = marginalSource p j := fun j hj ↦ by
    dsimp only [q, marginalSource, φ]; simp [hj]
  let R₁ : ℝ := pmfEntropyBase 2 ((marginalSource p 0).map φ₀)
  have hR₁_lt : R₁ < sourceEntropy p 0 :=
    pmfEntropyBase_two_map_merge_lt (marginalSource p 0) hne hx₁ hx₁'
  let ψ : 𝒳 0 → (∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1) → 𝒳 0 := fun u₀ u_rest ↦
    if u₀ = x₁' then if p ((splitFirstSourceEquiv 𝒳).symm (x₁, u_rest)) ≠ 0 then x₁ else x₁' else u₀
  have hψ_recover : ∀ x : (∀ j : Fin k, 𝒳 j), p x ≠ 0 →
      ψ (φ₀ (x 0)) (fun j ↦ x j.1) = x 0 := fun x hpx ↦ by
    have hsymm : (splitFirstSourceEquiv 𝒳).symm (x 0, fun j ↦ x j.1) = x :=
      (splitFirstSourceEquiv 𝒳).left_inv x
    dsimp only [ψ, φ₀]; by_cases hx1 : x 0 = x₁
    · rw [hx1] at hsymm; simp [hx1, hsymm, hpx]
    · simp only [hx1, ↓reduceIte]; by_cases hx2 : x 0 = x₁'
      · rw [hx2] at hsymm; rcases hdisj (fun j ↦ x j.1) with h10 | h20
        · simp [hx2, h10]
        · rw [hsymm] at h20; exact absurd h20 hpx
      · simp [hx2]
  refine ⟨R₁, hR₁_lt, fun R hR0 hRj ε hε ↦ ?_⟩
  have hH_lt : ∀ j : Fin k, pmfEntropyBase 2 (q j) < R j + ε := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; rw [hq0, hR0]; dsimp only [R₁]; linarith
    · rw [hqj j hj, hRj j hj, ← sourceEntropy]; linarith
  choose r c N₀ kBits_j enc I dec hc_pos hspec using fun j : Fin k ↦
    exists_local_source_code_seq_multi (q j) (R j + ε) (hH_lt j)
  let C : ∀ n : ℕ, LocalMultiSourceCode 𝒳 n (fun j ↦ kBits_j j n) := fun n ↦
    { enc := fun j x_j ↦ enc j n (fun t ↦ φ j (x_j t)), I := fun i j ↦ I j n i
      locDec := fun i w ↦ let uHat : ∀ j : Fin k, 𝒳 j := fun j ↦ dec j n i (w j)
        fun j ↦ if h : j = 0 then h ▸ ψ (uHat 0) (fun j' ↦ uHat j'.1) else uHat j }
  let N_max : ℕ := Finset.univ.sup N₀
  have hbounds : ∀ n ≥ N_max,
      ((∀ j : Fin k, (kBits_j j n : ℝ) ≤ (n : ℝ) * (R j + ε)) ∧
        (C n).wcLocality ≤ ∑ j : Fin k, r j) ∧
      (C n).locErrorProb p ≤ ∑ j : Fin k, (2 : ℝ) ^ (-c j * (n : ℝ)) := fun n hn ↦ by
    have hNj : ∀ j : Fin k, N₀ j ≤ n := fun j ↦
      (Finset.le_sup (f := N₀) (Finset.mem_univ j)).trans hn
    have hk : ∀ j : Fin k, (kBits_j j n : ℝ) ≤ (n : ℝ) * (R j + ε) := fun j ↦ (hspec j n (hNj j)).1
    have hwc : (C n).wcLocality ≤ ∑ j : Fin k, r j :=
      Finset.sup_le fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hspec j n (hNj j)).2.1 i
    have hcoord : ∀ i : Fin n,
        (C n).coordErrorProb p i ≤ ∑ j : Fin k, (2 : ℝ) ^ (-c j * (n : ℝ)) := fun i ↦ by
      have hpt : ∀ x : Fin n → ∀ j : Fin k, 𝒳 j,
          (if (C n).estimate x i ≠ x i then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤
          ∑ j : Fin k,
            if dec j n i (fun idx ↦ enc j n (fun t ↦ φ j (x t j)) idx.1) ≠ φ j (x i j) then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 := fun x ↦ by
        rcases eq_or_ne (PMF.pi (fun _ : Fin n ↦ p) x) 0 with h0 | hne0
        · simp [h0]
        · have hpi_i : p (x i) ≠ 0 := fun hpi0 ↦
            hne0 (by rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) hpi0)
          by_cases hall : ∀ j : Fin k,
              dec j n i (fun idx ↦ enc j n (fun t ↦ φ j (x t j)) idx.1) = φ j (x i j)
          · have hest : (C n).estimate x i = x i := by
              ext j; dsimp only [LocalMultiSourceCode.estimate, C]; by_cases hj : j = 0
              · subst hj; simp only [↓reduceDIte]
                have h0 : dec 0 n i (fun idx ↦ enc 0 n (fun t ↦ φ 0 (x t 0)) idx.1) =
                    φ₀ (x i 0) := hall 0
                have hrest : (fun j' : {j : Fin k // j ≠ 0} ↦
                    dec j'.1 n i (fun idx ↦ enc j'.1 n (fun t ↦ φ j'.1 (x t j'.1)) idx.1)) =
                    (fun j' : {j : Fin k // j ≠ 0} ↦ x i j'.1) := by
                  ext j'; rw [hall j'.1]; dsimp only [φ]; simp [j'.2]
                rw [h0, hrest, hψ_recover (x i) hpi_i]
              · simp only [hj, ↓reduceDIte, hall j]; dsimp only [φ]; simp [hj]
            simp only [ne_eq, hest, not_true_eq_false, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
          · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
            refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin k ↦
              if dec j n i (fun idx ↦ enc j n (fun t ↦ φ j (x t j)) idx.1) ≠ φ j (x i j) then
                (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀))
            simp only [ne_eq, hj₀, not_false_eq_true, ↓reduceIte]
            by_cases he : (C n).estimate x i = x i <;>
              simp only [he, not_true_eq_false, not_false_eq_true, ↓reduceIte,
                ENNReal.toReal_nonneg, le_rfl]
      refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j _ ↦ sum_pi_toReal_ite_comp_multi p (fun z ↦ φ j (z j))
        (fun u : Fin n → 𝒳 j ↦ dec j n i (fun idx ↦ enc j n u idx.1) ≠ u i)).trans_le ?_
      exact Finset.sum_le_sum fun j _ ↦ (hspec j n (hNj j)).2.2 i
    refine ⟨⟨hk, hwc⟩, ?_⟩
    dsimp only [LocalMultiSourceCode.locErrorProb]; split_ifs with hne_fin
    · exact Finset.sup'_le hne_fin _ fun i _ ↦ hcoord i
    · exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hloc_nonneg : ∀ n : ℕ, 0 ≤ (C n).locErrorProb p := fun n ↦ by
    dsimp only [LocalMultiSourceCode.locErrorProb]; split_ifs with hne_fin
    · obtain ⟨i₀, hi₀⟩ := hne_fin
      exact (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity).trans
        (Finset.le_sup' (f := (C n).coordErrorProb p) hi₀)
    · exact le_rfl
  have hsum_zero : ∀ S : Finset (Fin k),
      Tendsto (fun n : ℕ ↦ ∑ j ∈ S, (2 : ℝ) ^ (-c j * (n : ℝ))) atTop (𝓝 0) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (tendsto_rpow_neg_mul_natCast_multi (hc_pos a)).add ih
  exact ⟨∑ j : Fin k, r j, fun n j ↦ kBits_j j n, C,
    eventually_atTop.mpr ⟨N_max, fun n hn ↦ (hbounds n hn).1⟩,
    squeeze_zero' (Eventually.of_forall hloc_nonneg)
      (eventually_atTop.mpr ⟨N_max, fun n hn ↦ (hbounds n hn).2⟩) (hsum_zero Finset.univ)⟩
/-- **Theorem 6** (, Section VI, lines 789–792): if `p` has positive marginal
support on source `0` and is not jointly $\mathcal{X}_1$-confusable, strong locality is
achievable at some rate `R₁ < sourceEntropy p 0` and `R j = sourceEntropy p j` for `j ≠ 0`. -/
theorem thm_ext2_nonconfusable_multisource [∀ j, Fintype (𝒳 j)] [NeZero k]
    (p : PMF (∀ j : Fin k, 𝒳 j)) (hp₀ : ∀ x₁ : 𝒳 0, 0 < marginalSource p 0 x₁)
    (hnot : ¬ IsFirstSourceConfusable p) :
    ∃ R₁ : ℝ, R₁ < sourceEntropy p 0 ∧
      (∀ R : Fin k → ℝ, R 0 = R₁ → (∀ j : Fin k, j ≠ 0 → R j = sourceEntropy p j) →
        IsMultiAchievableWithStrongLocality p R) ∧
      IsMultiAchievableWithStrongLocality p
        (fun j : Fin k ↦ if j = 0 then R₁ else sourceEntropy p j) := by
  unfold IsFirstSourceConfusable at hnot; push Not at hnot; obtain ⟨x₁, x₁', hdisj⟩ := hnot
  have hdisj' : ∀ x_rest : (∀ j : {j : Fin k // j ≠ 0}, 𝒳 j.1),
      p ((splitFirstSourceEquiv 𝒳).symm (x₁, x_rest)) = 0 ∨
      p ((splitFirstSourceEquiv 𝒳).symm (x₁', x_rest)) = 0 := fun x_rest ↦ by
    by_cases h1 : p ((splitFirstSourceEquiv 𝒳).symm (x₁, x_rest)) = 0
    · exact Or.inl h1
    · exact Or.inr (hdisj x_rest h1)
  have hne : x₁ ≠ x₁' := by
    rintro rfl
    have h0 : marginalSource p 0 x₁ = 0 := by
      rw [← marginalX_splitFirstSourcePMF, marginalX_apply]
      refine Finset.sum_eq_zero fun x_rest _ ↦ ?_
      rw [splitFirstSourcePMF_apply]; rcases hdisj' x_rest with h | h <;> exact h
    exact (hp₀ x₁).ne' h0
  obtain ⟨R₁, hR₁_lt, hach⟩ :=
    thm_ext2_nonconfusable_multisource_of_pair p hne (hp₀ x₁) (hp₀ x₁') hdisj'
  exact ⟨R₁, hR₁_lt, hach, hach _ (by simp) (fun j hj ↦ by simp [hj])⟩

/-- **Multi-source strong locality above marginal entropies** (Section VII, line 804):
whenever every source is compressed at rate `R j > sourceEntropy p j`, strong locality is
achievable by encoding each source separately with single-source strongly local source codes. -/
theorem multi_strong_locality_of_gt_marginals [∀ j, Fintype (𝒳 j)]
    (p : PMF (∀ j : Fin k, 𝒳 j)) {R : Fin k → ℝ} (hR : ∀ j : Fin k, sourceEntropy p j < R j) :
    IsMultiAchievableWithStrongLocality p R := by
  classical
  obtain ⟨x₀, _⟩ := p.support_nonempty
  have _ : ∀ j : Fin k, Nonempty (𝒳 j) := fun j ↦ ⟨x₀ j⟩
  intro ε hε
  choose r c N₀ kBits_j enc I dec hc_pos hspec using fun j : Fin k ↦
    exists_local_source_code_seq_multi (marginalSource p j) (R j + ε)
      (by rw [← sourceEntropy]; linarith [hR j])
  let C : ∀ n : ℕ, LocalMultiSourceCode 𝒳 n (fun j ↦ kBits_j j n) := fun n ↦
    { enc := fun j x_j ↦ enc j n x_j
      I := fun i j ↦ I j n i
      locDec := fun i w j ↦ dec j n i (w j) }
  let N_max : ℕ := Finset.univ.sup N₀
  have hbounds : ∀ n ≥ N_max,
      ((∀ j : Fin k, (kBits_j j n : ℝ) ≤ (n : ℝ) * (R j + ε)) ∧
        (C n).wcLocality ≤ ∑ j : Fin k, r j) ∧
      (C n).locErrorProb p ≤ ∑ j : Fin k, (2 : ℝ) ^ (-c j * (n : ℝ)) := fun n hn ↦ by
    have hNj : ∀ j : Fin k, N₀ j ≤ n := fun j ↦
      (Finset.le_sup (f := N₀) (Finset.mem_univ j)).trans hn
    have hk : ∀ j : Fin k, (kBits_j j n : ℝ) ≤ (n : ℝ) * (R j + ε) := fun j ↦ (hspec j n (hNj j)).1
    have hwc : (C n).wcLocality ≤ ∑ j : Fin k, r j :=
      Finset.sup_le fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hspec j n (hNj j)).2.1 i
    have hcoord : ∀ i : Fin n,
        (C n).coordErrorProb p i ≤ ∑ j : Fin k, (2 : ℝ) ^ (-c j * (n : ℝ)) := fun i ↦ by
      have hpt : ∀ x : Fin n → ∀ j : Fin k, 𝒳 j,
          (if (C n).estimate x i ≠ x i then (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0) ≤
          ∑ j : Fin k,
            if dec j n i (fun idx ↦ enc j n (fun t ↦ x t j) idx.1) ≠ x i j then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0 := fun x ↦ by
        by_cases hall : ∀ j : Fin k,
            dec j n i (fun idx ↦ enc j n (fun t ↦ x t j) idx.1) = x i j
        · have hest : (C n).estimate x i = x i := by
            ext j; exact hall j
          simp only [ne_eq, hest, not_true_eq_false, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
          refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin k ↦
            if dec j n i (fun idx ↦ enc j n (fun t ↦ x t j) idx.1) ≠ x i j then
              (PMF.pi (fun _ : Fin n ↦ p) x).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀))
          simp only [ne_eq, hj₀, not_false_eq_true, ↓reduceIte]
          by_cases he : (C n).estimate x i = x i <;>
            simp only [he, not_true_eq_false, not_false_eq_true, ↓reduceIte,
              ENNReal.toReal_nonneg, le_rfl]
      refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j _ ↦ sum_pi_toReal_ite_comp_multi p (fun z ↦ z j)
        (fun u : Fin n → 𝒳 j ↦ dec j n i (fun idx ↦ enc j n u idx.1) ≠ u i)).trans_le ?_
      exact Finset.sum_le_sum fun j _ ↦ (hspec j n (hNj j)).2.2 i
    refine ⟨⟨hk, hwc⟩, ?_⟩
    dsimp only [LocalMultiSourceCode.locErrorProb]; split_ifs with hne_fin
    · exact Finset.sup'_le hne_fin _ fun i _ ↦ hcoord i
    · exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hloc_nonneg : ∀ n : ℕ, 0 ≤ (C n).locErrorProb p := fun n ↦ by
    dsimp only [LocalMultiSourceCode.locErrorProb]; split_ifs with hne_fin
    · obtain ⟨i₀, hi₀⟩ := hne_fin
      exact (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity).trans
        (Finset.le_sup' (f := (C n).coordErrorProb p) hi₀)
    · exact le_rfl
  have hsum_zero : ∀ S : Finset (Fin k),
      Tendsto (fun n : ℕ ↦ ∑ j ∈ S, (2 : ℝ) ^ (-c j * (n : ℝ))) atTop (𝓝 0) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (tendsto_rpow_neg_mul_natCast_multi (hc_pos a)).add ih
  exact ⟨∑ j : Fin k, r j, fun n j ↦ kBits_j j n, C,
    eventually_atTop.mpr ⟨N_max, fun n hn ↦ (hbounds n hn).1⟩,
    squeeze_zero' (Eventually.of_forall hloc_nonneg)
      (eventually_atTop.mpr ⟨N_max, fun n hn ↦ (hbounds n hn).2⟩) (hsum_zero Finset.univ)⟩
end MultiSourceNonConfusable

end Papers.arxiv_2204_07518

end
