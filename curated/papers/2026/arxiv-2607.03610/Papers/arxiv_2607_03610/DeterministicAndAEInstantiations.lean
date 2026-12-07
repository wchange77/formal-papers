module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Observer-Quotient Security: Composable Leakage Bounds for Hidden State Continuations",
   arXiv:2607.03610 (v1), https://arxiv.org/abs/2607.03610. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2607_03610.CryptoInstantiations
public import Papers.arxiv_2607_03610.ErrataEntropyAndISS
public import Papers.arxiv_2607_03610.SideChannelRefinement

/-!
# Observer-Quotient Security: Deterministic Encryption and AE State Machines

Formalizes Sections 7.2 and 7.3 of `main.tex` (`arXiv:2607.03610v1`):

1. **Deterministic encryption with entropy leakage** (Section 7.2):
   - Conditional guessing probability `condGuessingProb`, conditional min-entropy in bits
     `condMinEntropyBits`, and Renner–Wolf smooth conditional min-entropy
     `IsSmoothCondMinEntropyGe` (with bridge `isSmoothCondMinEntropyGe_of_probTvDist` from
     `probTvDist` balls).
   - Alphabet-size leakage chain rule (`isSmoothCondMinEntropyGe_alphabet_ledger`) keeping smoothing
     `ε` fixed, and smooth max-information leakage chain rule
     (`isSmoothCondMinEntropyGe_maxInfo_ledger`, plus worst-case Markov pruning
     `exists_worstCase_minEntropy_of_avg` yielding the `- Real.logb 2 (1 / ε')` slack) via
     `InformationTheory.maxDiv` and `condIndepMeasure`.
   - Entropy boundary `entropyBoundary`, repaired entropy-spending boundary functional
     (`entropy_spending_one_step`, `entropy_spending_ledger_step`), asymptotic convergence
     (`entropyDeficit_tendsto_zero_of_net_refresh`, `entropyDeficit_tendsto_zero_of_le_refresh`),
     residual floor, and deterministic-encryption advantage conversion
     (`detEnc_advantage_of_entropyDeficit`).
2. **Nonce-refreshing authenticated-encryption state machines** (Section 7.3):
   - Internal state `AEState`, public transcript `AETranscript`, transcript observer
     `aeTranscriptObserver`, and side-channel-refined observers.
   - Nonce-refresh transitions as genuine hidden continuations
     (`aeRefresh_hasDetHiddenContinuation`, `aeRefreshKernel_hasKernelHiddenContinuation`) and
     quotient compatibility up to kernel defect `δ_K` (`ae_quotient_compatibility_defect`).
   - Scalar AE boundary functional (`aeBoundarySurrogate`) and composable real/ideal advantage
     bound (`ae_real_ideal_advantage_bound`) decomposing into nonce misuse, observer/kernel
     incompatibility, side-channel residual, and simulator error.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_03610

universe u v w r

/-! ### 1. Deterministic Encryption with Entropy Leakage (Section 7.2) -/

section DeterministicEncryptionEntropy

/-- Average conditional guessing probability `∑ a, sup_m σ({(m, a)})` for a finite-alphabet
measure `σ : Measure (M × A)`. -/
noncomputable def condGuessingProb {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] (σ : Measure (M × A)) : ℝ :=
  ∑ a : A, Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, a)})

/-- Definitional unfolding of `condGuessingProb`. -/
theorem condGuessingProb_def {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] (σ : Measure (M × A)) :
    condGuessingProb σ =
      ∑ a : A, Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, a)}) := by rfl

/-- Nonnegativity of `condGuessingProb`. -/
theorem condGuessingProb_nonneg {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] (σ : Measure (M × A)) :
    0 ≤ condGuessingProb σ := by
  refine Finset.sum_nonneg fun a _ ↦ ?_
  obtain ⟨m₀⟩ := ‹Nonempty M›
  exact le_trans measureReal_nonneg (Finset.le_sup' (fun m : M ↦ σ.real {(m, a)})
    (Finset.mem_univ m₀))

/-- Conditional guessing probability is bounded above by total mass `σ.real univ`. -/
theorem condGuessingProb_le_measureReal_univ {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSingletonClass M]
    [MeasurableSingletonClass A] (σ : Measure (M × A)) [IsFiniteMeasure σ] :
    condGuessingProb σ ≤ σ.real Set.univ := by
  have h1 : ∀ a : A, Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, a)}) ≤
      ∑ m : M, σ.real {(m, a)} := fun a ↦
    Finset.sup'_le _ _ fun m _ ↦
      Finset.single_le_sum (fun m' _ ↦ (measureReal_nonneg : 0 ≤ σ.real {(m', a)}))
        (Finset.mem_univ m)
  calc
    condGuessingProb σ ≤ ∑ a : A, ∑ m : M, σ.real {(m, a)} := Finset.sum_le_sum fun a _ ↦ h1 a
    _ = ∑ p : M × A, σ.real {p} := by rw [Fintype.sum_prod_type_right]
    _ = σ.real Set.univ := by
      rw [← Finset.coe_univ, ← sum_measureReal_singleton (Finset.univ : Finset (M × A))]

/-- Positivity of `condGuessingProb` whenever `0 < σ.real univ`. -/
theorem condGuessingProb_pos {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSingletonClass M]
    [MeasurableSingletonClass A] (σ : Measure (M × A)) [IsFiniteMeasure σ]
    (hpos : 0 < σ.real Set.univ) : 0 < condGuessingProb σ := by
  have hcard : 0 < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : σ.real Set.univ ≤ (Fintype.card M : ℝ) * condGuessingProb σ := by
    calc
      σ.real Set.univ = ∑ a : A, ∑ m : M, σ.real {(m, a)} := by
        rw [← Finset.coe_univ, ← sum_measureReal_singleton (Finset.univ : Finset (M × A)),
          Fintype.sum_prod_type_right]
      _ ≤ ∑ a : A, (Fintype.card M : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, a)}) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        calc
          ∑ m : M, σ.real {(m, a)} ≤ ∑ _m : M,
              Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, a)}) :=
            Finset.sum_le_sum fun m _ ↦
              Finset.le_sup' (fun m' : M ↦ σ.real {(m', a)}) (Finset.mem_univ m)
          _ = (Fintype.card M : ℝ) *
              Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, a)}) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card M : ℝ) * condGuessingProb σ := by rw [← Finset.mul_sum]; rfl
  nlinarith

/-- Conditional min-entropy `H_∞(M | A) = -log₂(condGuessingProb σ)` in bits. -/
noncomputable def condMinEntropyBits {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] (σ : Measure (M × A)) : ℝ :=
  -Real.logb 2 (condGuessingProb σ)

/-- Definitional unfolding of `condMinEntropyBits`. -/
theorem condMinEntropyBits_def {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] (σ : Measure (M × A)) :
    condMinEntropyBits σ = -Real.logb 2 (condGuessingProb σ) := by rfl

/-- Characterization of `h ≤ condMinEntropyBits σ` in terms of `condGuessingProb σ ≤ 2 ^ (-h)`. -/
theorem le_condMinEntropyBits_iff {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSingletonClass M]
    [MeasurableSingletonClass A] {σ : Measure (M × A)} [IsFiniteMeasure σ]
    (hpos : 0 < σ.real Set.univ) (h : ℝ) :
    h ≤ condMinEntropyBits σ ↔ condGuessingProb σ ≤ (2 : ℝ) ^ (-h) := by
  have hgpos := condGuessingProb_pos σ hpos
  rw [condMinEntropyBits_def, le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hgpos]

/-- Monotonicity of `condGuessingProb` under `σ₁ ≤ σ₂`. -/
theorem condGuessingProb_mono {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A]
    {σ₁ σ₂ : Measure (M × A)} [IsFiniteMeasure σ₂]
    (hle : σ₁ ≤ σ₂) : condGuessingProb σ₁ ≤ condGuessingProb σ₂ := by
  refine Finset.sum_le_sum fun a _ ↦ Finset.sup'_le _ _ fun m _ ↦ ?_
  have h1 : σ₁.real {(m, a)} ≤ σ₂.real {(m, a)} := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top σ₂ _) (hle {(m, a)})
  exact h1.trans (Finset.le_sup' (fun m' : M ↦ σ₂.real {(m', a)}) (Finset.mem_univ m))

/-- Smooth conditional min-entropy predicate `H_∞^ε(M | A) ≥ h` via Renner–Wolf sub-probability
smoothing (`σ ≤ ρ` with `1 - ε ≤ σ.real univ` and `h ≤ condMinEntropyBits σ`). -/
def IsSmoothCondMinEntropyGe {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] (ε h : ℝ) (ρ : Measure (M × A)) : Prop :=
  ∃ σ : Measure (M × A), σ ≤ ρ ∧ 1 - ε ≤ σ.real Set.univ ∧ 0 < σ.real Set.univ ∧
    h ≤ condMinEntropyBits σ

/-- Definitional unfolding of `IsSmoothCondMinEntropyGe`. -/
theorem isSmoothCondMinEntropyGe_def {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] (ε h : ℝ) (ρ : Measure (M × A)) :
    IsSmoothCondMinEntropyGe ε h ρ =
      (∃ σ : Measure (M × A), σ ≤ ρ ∧ 1 - ε ≤ σ.real Set.univ ∧ 0 < σ.real Set.univ ∧
        h ≤ condMinEntropyBits σ) := by rfl

/-- Monotonicity of `IsSmoothCondMinEntropyGe` in `(ε, h)`: larger smoothing `ε` or smaller
entropy threshold `h` weakens the predicate. -/
theorem IsSmoothCondMinEntropyGe.mono {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] {ε₁ ε₂ h₁ h₂ : ℝ} {ρ : Measure (M × A)}
    (h : IsSmoothCondMinEntropyGe ε₁ h₁ ρ) (hε : ε₁ ≤ ε₂) (hh : h₂ ≤ h₁) :
    IsSmoothCondMinEntropyGe ε₂ h₂ ρ := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h
  exact ⟨σ, h1, by linarith, h3, hh.trans h4⟩

private lemma measure_le_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) (h : ∀ x : α, μ {x} ≤ ν {x}) : μ ≤ ν := by
  have : Fintype α := Fintype.ofFinite α
  intro s
  have h1 : μ s ≤ ∑ x : α, μ (s ∩ {x}) := by
    have hs : s = ⋃ x : α, s ∩ {x} := by ext y; simp
    conv_lhs => rw [hs]
    exact (measure_iUnion_le (fun x : α ↦ s ∩ {x})).trans_eq (tsum_fintype _)
  have h2 : ∑ x : α, μ (s ∩ {x}) ≤ ∑ x : α, ν (s ∩ {x}) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ s
    · rw [Set.inter_singleton_of_mem hx]
      exact h x
    · simp [Set.inter_singleton_eq_empty.mpr hx]
  have h3 : ∑ x : α, ν (s ∩ {x}) = ν s := by
    have hdisj : Pairwise (fun x y : α ↦ Disjoint (s ∩ {x}) (s ∩ {y})) :=
      fun x y hne ↦ Disjoint.mono Set.inter_subset_right Set.inter_subset_right (by simp [hne])
    have hs : s = ⋃ x : α, s ∩ {x} := by ext y; simp
    conv_rhs => rw [hs]
    rw [measure_iUnion hdisj fun x ↦ MeasurableSet.of_discrete, tsum_fintype]
  exact h1.trans (h2.trans_eq h3)

/-- Any probability measure `σ'` within `probTvDist σ' ρ ≤ ε` (`ε < 1`) witnessing
`h ≤ condMinEntropyBits σ'` induces `IsSmoothCondMinEntropyGe ε h ρ` via atomic infimum. -/
theorem isSmoothCondMinEntropyGe_of_probTvDist {M A : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSingletonClass M]
    [MeasurableSingletonClass A] {ρ σ' : Measure (M × A)} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure σ'] {ε h : ℝ} (hε : ε < 1) (htv : probTvDist σ' ρ ≤ ε)
    (hh : h ≤ condMinEntropyBits σ') : IsSmoothCondMinEntropyGe ε h ρ := by
  let w : M × A → ℝ≥0∞ := fun z ↦ min (σ' {z}) (ρ {z})
  let σ : Measure (M × A) := Measure.sum fun z : M × A ↦ w z • Measure.dirac z
  have hσ_atom (z : M × A) : σ {z} = w z := by
    rw [Measure.sum_apply _ (measurableSet_singleton z), tsum_eq_single z]
    · simp
    · intro z' hz'
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton z),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hz'), smul_zero]
  have hσ_le_σ' : σ ≤ σ' :=
    measure_le_of_singleton σ σ' fun z ↦ (hσ_atom z).symm ▸ min_le_left _ _
  have hσ_le_ρ : σ ≤ ρ :=
    measure_le_of_singleton σ ρ fun z ↦ (hσ_atom z).symm ▸ min_le_right _ _
  have _ : IsFiniteMeasure σ := isFiniteMeasure_of_le ρ hσ_le_ρ
  have hσ_univ : σ.real Set.univ = ∑ z : M × A, min (σ'.real {z}) (ρ.real {z}) := by
    rw [← Finset.coe_univ, ← sum_measureReal_singleton (Finset.univ : Finset (M × A))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Measure.real_def, hσ_atom z]
    simp [w, ENNReal.toReal_min (measure_ne_top σ' _) (measure_ne_top ρ _), Measure.real_def]
  have htv_eq : probTvDist σ' ρ = 1 - ∑ z : M × A, min (σ'.real {z}) (ρ.real {z}) :=
    InformationTheory.probTvDist_eq_one_sub_sum_min σ' ρ
  have hmass : 1 - ε ≤ σ.real Set.univ := by rw [hσ_univ]; linarith
  have hpos : 0 < σ.real Set.univ := by linarith
  refine ⟨σ, hσ_le_ρ, hmass, hpos, ?_⟩
  rw [le_condMinEntropyBits_iff hpos]
  exact (condGuessingProb_mono hσ_le_σ').trans
    ((le_condMinEntropyBits_iff (by simp : 0 < σ'.real Set.univ) h).mp hh)

private lemma atom_measureReal_eq_div {α : Type*} [MeasurableSpace α]
    (σ ρ : Measure α) [IsFiniteMeasure ρ] (hσ : σ ≤ ρ) (x : α) :
    (σ {x} / ρ {x}).toReal * ρ.real {x} = σ.real {x} := by
  by_cases hx : ρ {x} = 0
  · have hσx : σ {x} = 0 := le_antisymm ((hσ {x}).trans hx.le) bot_le
    simp [Measure.real_def, hx, hσx]
  · have hne : ρ {x} ≠ ⊤ := measure_ne_top ρ _
    rw [Measure.real_def, Measure.real_def, ENNReal.toReal_div,
      div_mul_cancel₀ _ (ENNReal.toReal_ne_zero.mpr ⟨hx, hne⟩)]

/-- Alphabet-size leakage ledger (Row 1 of the Table): if `H_∞^ε(M | A) ≥ h` and `L` is supported
on a finite set `S` of size `|S| ≤ 2 ^ ℓ`, then `H_∞^ε(M | A, L) ≥ h - ℓ` with `ε` fixed. -/
theorem isSmoothCondMinEntropyGe_alphabet_ledger {M A L : Type*}
    [Fintype M] [Nonempty M] [Fintype A] [Fintype L]
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace L]
    [MeasurableSingletonClass M] [MeasurableSingletonClass A] [MeasurableSingletonClass L]
    {ρ : Measure (M × A × L)} [IsProbabilityMeasure ρ] {ε h ℓ : ℝ}
    (hmin : IsSmoothCondMinEntropyGe ε h (ρ.map (fun p : M × A × L ↦ (p.1, p.2.1))))
    (S : Finset L) (hS_supp : ∀ m a l, l ∉ S → ρ {(m, a, l)} = 0)
    (hS_card : (S.card : ℝ) ≤ (2 : ℝ) ^ ℓ) :
    IsSmoothCondMinEntropyGe ε (h - ℓ) (ρ.map (fun p : M × A × L ↦ (p.1, (p.2.1, p.2.2)))) := by
  let πMA : M × A × L → M × A := fun p ↦ (p.1, p.2.1)
  let πMAL : M × A × L → M × (A × L) := fun p ↦ (p.1, (p.2.1, p.2.2))
  have hmMA : Measurable πMA := by fun_prop
  have hmMAL : Measurable πMAL := by fun_prop
  let ρMA := ρ.map πMA
  have _ : IsProbabilityMeasure ρMA :=
    (Measure.isProbabilityMeasure_map_iff hmMA.aemeasurable).2 inferInstance
  obtain ⟨σMA, hσ_le, hσ_mass, hσ_pos, hσ_ent⟩ := hmin
  have _ : IsFiniteMeasure σMA := isFiniteMeasure_of_le ρMA hσ_le
  let w : M × A × L → ℝ≥0∞ := fun p ↦ (σMA {(p.1, p.2.1)} / ρMA {(p.1, p.2.1)}) * ρ {p}
  let σ : Measure (M × A × L) := Measure.sum fun p ↦ w p • Measure.dirac p
  have hσ_atom (p : M × A × L) : σ {p} = w p := by
    rw [Measure.sum_apply _ (measurableSet_singleton p), tsum_eq_single p]
    · simp
    · intro p' hp'
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton p),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hp'), smul_zero]
  have hw_le (p : M × A × L) : w p ≤ ρ {p} := by
    dsimp only [w]
    have hdiv : σMA {(p.1, p.2.1)} / ρMA {(p.1, p.2.1)} ≤ 1 := by
      by_cases h0 : ρMA {(p.1, p.2.1)} = 0
      · have hs0 : σMA {(p.1, p.2.1)} = 0 := le_antisymm ((hσ_le _).trans h0.le) bot_le
        simp [hs0, h0]
      · exact ENNReal.div_le_of_le_mul (by simpa using hσ_le {(p.1, p.2.1)})
    calc
      (σMA {(p.1, p.2.1)} / ρMA {(p.1, p.2.1)}) * ρ {p} ≤ 1 * ρ {p} :=
        mul_le_mul_of_nonneg_right hdiv bot_le
      _ = ρ {p} := one_mul _
  have hσ_le_ρ : σ ≤ ρ :=
    measure_le_of_singleton σ ρ fun p ↦ (hσ_atom p).symm ▸ hw_le p
  have _ : IsFiniteMeasure σ := isFiniteMeasure_of_le ρ hσ_le_ρ
  have hσ_map_MA : σ.map πMA = σMA := by
    refine Measure.ext_of_singleton fun ma ↦ ?_
    rw [Measure.map_apply hmMA (measurableSet_singleton ma)]
    have hpre : πMA ⁻¹' {ma} = ⋃ l : L, {(ma.1, ma.2, l)} := by
      ext ⟨m, a, l⟩; simp [πMA, Prod.ext_iff]; tauto
    have hdisj : Pairwise (fun l₁ l₂ : L ↦ Disjoint ({(ma.1, ma.2, l₁)} : Set (M × A × L))
        {(ma.1, ma.2, l₂)}) := fun l₁ l₂ hne ↦ by simp [hne]
    rw [hpre, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
    simp_rw [hσ_atom, w, tsum_fintype, ← Finset.mul_sum]
    have hρ_sum : ∑ l : L, ρ {(ma.1, ma.2, l)} = ρMA {ma} := by
      rw [Measure.map_apply hmMA (measurableSet_singleton ma), hpre,
        measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, tsum_fintype]
    rw [hρ_sum]
    by_cases h0 : ρMA {ma} = 0
    · have hs0 : σMA {ma} = 0 := le_antisymm ((hσ_le _).trans h0.le) bot_le
      simp [h0, hs0]
    · exact ENNReal.div_mul_cancel h0 (measure_ne_top ρMA _)
  let σMAL := σ.map πMAL
  have hσMAL_le : σMAL ≤ ρ.map πMAL := Measure.map_mono hσ_le_ρ hmMAL
  have _ : IsFiniteMeasure σMAL := isFiniteMeasure_of_le _ hσMAL_le
  have hσMAL_univ : σMAL.real Set.univ = σMA.real Set.univ := by
    rw [← hσ_map_MA, Measure.real_def, Measure.real_def,
      Measure.map_apply hmMAL MeasurableSet.univ, Measure.map_apply hmMA MeasurableSet.univ]
    simp
  have hσMAL_pos : 0 < σMAL.real Set.univ := hσMAL_univ ▸ hσ_pos
  have hσMAL_atom (m : M) (a : A) (l : L) : σMAL {(m, (a, l))} = σ {(m, a, l)} := by
    have hpre : πMAL ⁻¹' {(m, (a, l))} = {(m, a, l)} := by
      ext ⟨m', a', l'⟩; simp [πMAL, Prod.ext_iff]
    rw [Measure.map_apply hmMAL (measurableSet_singleton _), hpre]
  have hσMAL_le_MA (m : M) (a : A) (l : L) : σMAL.real {(m, (a, l))} ≤ σMA.real {(m, a)} := by
    rw [Measure.real_def, hσMAL_atom, hσ_atom, ← hσ_map_MA, Measure.real_def,
      Measure.map_apply hmMA (measurableSet_singleton (m, a))]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    calc
      w (m, a, l) = σ {(m, a, l)} := (hσ_atom _).symm
      _ ≤ σ (πMA ⁻¹' {(m, a)}) := measure_mono (by intro z hz; simp_all [πMA])
  have hσMAL_zero (m : M) (a : A) (l : L) (hl : l ∉ S) : σMAL.real {(m, (a, l))} = 0 := by
    rw [Measure.real_def, hσMAL_atom, hσ_atom]
    simp [w, hS_supp m a l hl]
  have hguess : condGuessingProb σMAL ≤ (2 : ℝ) ^ (-(h - ℓ)) := by
    rw [condGuessingProb_def, Fintype.sum_prod_type]
    have hsplit : ∀ a : A, ∑ l : L,
        Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMAL.real {(m, (a, l))}) ≤
        (S.card : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) := by
      intro a
      calc
        ∑ l : L, Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMAL.real {(m, (a, l))})
            = ∑ l ∈ S, Finset.univ.sup' Finset.univ_nonempty
                (fun m : M ↦ σMAL.real {(m, (a, l))}) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          intro l _ hl
          have h0 : ∀ m : M, σMAL.real {(m, (a, l))} = 0 := fun m ↦ hσMAL_zero m a l hl
          simp [h0]
        _ ≤ ∑ _l ∈ S, Finset.univ.sup' Finset.univ_nonempty
            (fun m : M ↦ σMA.real {(m, a)}) := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sup'_le _ _ fun m _ ↦ ?_
          exact (hσMAL_le_MA m a l).trans
            (Finset.le_sup' (fun m' : M ↦ σMA.real {(m', a)}) (Finset.mem_univ m))
        _ = (S.card : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_le : ∑ a : A, ∑ l : L,
        Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMAL.real {(m, (a, l))}) ≤
        (S.card : ℝ) * condGuessingProb σMA := by
      calc
        _ ≤ ∑ a : A, (S.card : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) :=
          Finset.sum_le_sum fun a _ ↦ hsplit a
        _ = (S.card : ℝ) * condGuessingProb σMA := by rw [← Finset.mul_sum]; rfl
    have hMA_le := (le_condMinEntropyBits_iff hσ_pos h).mp hσ_ent
    calc
      _ ≤ (S.card : ℝ) * condGuessingProb σMA := hsum_le
      _ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-h) :=
        mul_le_mul hS_card hMA_le (condGuessingProb_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-(h - ℓ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
  refine ⟨σMAL, hσMAL_le, hσMAL_univ ▸ hσ_mass, hσMAL_pos, ?_⟩
  exact (le_condMinEntropyBits_iff hσMAL_pos (h - ℓ)).mpr hguess

/-- Conditionally independent reference measure `ρ_{M,A} ⊗_A ρ_{L|A}` on `M × A × L` for defining
conditional max-information `I_∞^ε(M; L | A)` via `InformationTheory.maxDiv`. -/
noncomputable def condIndepMeasure {M A L : Type*}
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace L]
    (ρ : Measure (M × A × L)) : Measure (M × A × L) :=
  let ρMA := ρ.map (fun p : M × A × L ↦ (p.1, p.2.1))
  let ρAL := ρ.map (fun p : M × A × L ↦ (p.2.1, p.2.2))
  let ρA := ρ.map (fun p : M × A × L ↦ p.2.1)
  Measure.sum fun p : M × A × L ↦
    ENNReal.ofReal (ρMA.real {(p.1, p.2.1)} * (ρAL.real {(p.2.1, p.2.2)} / ρA.real {p.2.1})) •
      Measure.dirac p

/-- `condIndepMeasure ρ` is a finite measure whenever `ρ` is finite. -/
theorem isFiniteMeasure_condIndepMeasure {M A L : Type*} [Finite M] [Finite A] [Finite L]
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace L] (ρ : Measure (M × A × L)) :
    IsFiniteMeasure (condIndepMeasure ρ) := by
  have : Fintype M := Fintype.ofFinite M
  have : Fintype A := Fintype.ofFinite A
  have : Fintype L := Fintype.ofFinite L
  refine ⟨?_⟩
  rw [condIndepMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by
    simpa using ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Atom evaluation of `condIndepMeasure ρ`. -/
theorem condIndepMeasure_singleton {M A L : Type*}
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace L]
    [MeasurableSingletonClass M] [MeasurableSingletonClass A] [MeasurableSingletonClass L]
    (ρ : Measure (M × A × L)) (m : M) (a : A) (l : L) :
    (condIndepMeasure ρ).real {(m, a, l)} =
      (ρ.map (fun p : M × A × L ↦ (p.1, p.2.1))).real {(m, a)} *
        ((ρ.map (fun p : M × A × L ↦ (p.2.1, p.2.2))).real {(a, l)} /
          (ρ.map (fun p : M × A × L ↦ p.2.1)).real {a}) := by
  dsimp only [condIndepMeasure]
  rw [Measure.real_def, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single (m, a, l)]
  · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
      mul_one]
    exact ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg
      (div_nonneg measureReal_nonneg measureReal_nonneg))
  · intro p hp
    rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hp), smul_zero]

/-- Smooth conditional max-information bound `I_∞^{ε'}(M; L | A) ≤ ℓ`: there exists a
sub-probability measure `τ ≤ ρ` of mass `≥ 1 - ε'` whose `maxDiv` relative to
`condIndepMeasure ρ` is at most `ℓ * log 2` (so `ℓ` bits). -/
def IsSmoothCondMaxInfoLe {M A L : Type*}
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace L]
    (ε' ℓ : ℝ) (ρ : Measure (M × A × L)) : Prop :=
  ∃ τ : Measure (M × A × L), τ ≤ ρ ∧ 1 - ε' ≤ τ.real Set.univ ∧
    InformationTheory.maxDiv τ (condIndepMeasure ρ) ≤ ENNReal.ofReal (ℓ * Real.log 2)

/-- Smooth max-information leakage ledger (Row 2 and eq. (1) of Section 7.2): if
`H_∞^ε(M | A) ≥ h` and `I_∞^{ε'}(M; L | A) ≤ ℓ` (`0 ≤ ℓ`, `ε + ε' < 1`), then
`H_∞^{ε + ε'}(M | A, L) ≥ h - ℓ`, and in particular `≥ h - ℓ - Real.logb 2 (1 / ε_s)` for any
`0 < ε_s ≤ 1`. -/
theorem isSmoothCondMinEntropyGe_maxInfo_ledger {M A L : Type*}
    [Fintype M] [Nonempty M] [Fintype A] [Fintype L]
    [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace L]
    [MeasurableSingletonClass M] [MeasurableSingletonClass A] [MeasurableSingletonClass L]
    {ρ : Measure (M × A × L)} [IsProbabilityMeasure ρ] {ε ε' h ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hsum_eps : ε + ε' < 1)
    (hmin : IsSmoothCondMinEntropyGe ε h (ρ.map (fun p : M × A × L ↦ (p.1, p.2.1))))
    (hmax : IsSmoothCondMaxInfoLe ε' ℓ ρ) :
    IsSmoothCondMinEntropyGe (ε + ε') (h - ℓ)
      (ρ.map (fun p : M × A × L ↦ (p.1, (p.2.1, p.2.2)))) ∧
    ∀ ε_s : ℝ, 0 < ε_s → ε_s ≤ 1 →
      IsSmoothCondMinEntropyGe (ε + ε') (h - ℓ - Real.logb 2 (1 / ε_s))
        (ρ.map (fun p : M × A × L ↦ (p.1, (p.2.1, p.2.2)))) := by
  let πMA : M × A × L → M × A := fun p ↦ (p.1, p.2.1)
  let πAL : M × A × L → A × L := fun p ↦ (p.2.1, p.2.2)
  let πA : M × A × L → A := fun p ↦ p.2.1
  let πMAL : M × A × L → M × (A × L) := fun p ↦ (p.1, (p.2.1, p.2.2))
  have hmMA : Measurable πMA := by fun_prop
  have hmAL : Measurable πAL := by fun_prop
  have hmA : Measurable πA := by fun_prop
  have hmMAL : Measurable πMAL := by fun_prop
  let ρMA := ρ.map πMA
  let ρAL := ρ.map πAL
  let ρA := ρ.map πA
  have _ : IsProbabilityMeasure ρMA :=
    (Measure.isProbabilityMeasure_map_iff hmMA.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure ρAL :=
    (Measure.isProbabilityMeasure_map_iff hmAL.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure ρA :=
    (Measure.isProbabilityMeasure_map_iff hmA.aemeasurable).2 inferInstance
  have _ : IsFiniteMeasure (condIndepMeasure ρ) := isFiniteMeasure_condIndepMeasure ρ
  obtain ⟨σMA, hσ_le, hσ_mass, hσ_pos, hσ_ent⟩ := hmin
  have _ : IsFiniteMeasure σMA := isFiniteMeasure_of_le ρMA hσ_le
  obtain ⟨τ, hτ_le, hτ_mass, hτ_div⟩ := hmax
  have _ : IsFiniteMeasure τ := isFiniteMeasure_of_le ρ hτ_le
  have hℓ_log : 0 ≤ ℓ * Real.log 2 := mul_nonneg hℓ (Real.log_pos (by norm_num)).le
  have hτ_le_indep : τ ≤ ENNReal.ofReal (Real.exp (ℓ * Real.log 2)) • condIndepMeasure ρ :=
    (InformationTheory.maxDiv_le_ofReal_iff hℓ_log).mp hτ_div
  have hexp_eq : Real.exp (ℓ * Real.log 2) = (2 : ℝ) ^ ℓ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  let w : M × A × L → ℝ≥0∞ := fun p ↦ (σMA {(p.1, p.2.1)} / ρMA {(p.1, p.2.1)}) * τ {p}
  let σ : Measure (M × A × L) := Measure.sum fun p ↦ w p • Measure.dirac p
  have hσ_atom (p : M × A × L) : σ {p} = w p := by
    rw [Measure.sum_apply _ (measurableSet_singleton p), tsum_eq_single p]
    · simp
    · intro p' hp'
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton p),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hp'), smul_zero]
  have hw_le_τ (p : M × A × L) : w p ≤ τ {p} := by
    dsimp only [w]
    have hdiv : σMA {(p.1, p.2.1)} / ρMA {(p.1, p.2.1)} ≤ 1 := by
      by_cases h0 : ρMA {(p.1, p.2.1)} = 0
      · have hs0 : σMA {(p.1, p.2.1)} = 0 := le_antisymm ((hσ_le _).trans h0.le) bot_le
        simp [hs0, h0]
      · exact ENNReal.div_le_of_le_mul (by simpa using hσ_le {(p.1, p.2.1)})
    calc
      (σMA {(p.1, p.2.1)} / ρMA {(p.1, p.2.1)}) * τ {p} ≤ 1 * τ {p} :=
        mul_le_mul_of_nonneg_right hdiv bot_le
      _ = τ {p} := one_mul _
  have hσ_le_τ : σ ≤ τ :=
    measure_le_of_singleton σ τ fun p ↦ (hσ_atom p).symm ▸ hw_le_τ p
  have hσ_le_ρ : σ ≤ ρ := hσ_le_τ.trans hτ_le
  have _ : IsFiniteMeasure σ := isFiniteMeasure_of_le ρ hσ_le_ρ
  have hmass_drop : τ.real Set.univ - σ.real Set.univ ≤ ρMA.real Set.univ - σMA.real Set.univ := by
    have hτ_sum : τ.real Set.univ = ∑ ma : M × A, ∑ l : L, τ.real {(ma.1, ma.2, l)} := by
      rw [← Finset.coe_univ, ← sum_measureReal_singleton (Finset.univ : Finset (M × A × L))]
      rw [Fintype.sum_prod_type]
      have hR : (∑ ma : M × A, ∑ l : L, τ.real {(ma.1, ma.2, l)}) =
          ∑ m : M, ∑ a : A, ∑ l : L, τ.real {(m, a, l)} :=
        Fintype.sum_prod_type _
      rw [hR]
      refine Finset.sum_congr rfl fun m _ ↦ Fintype.sum_prod_type _
    have hσ_sum : σ.real Set.univ = ∑ ma : M × A, ∑ l : L, σ.real {(ma.1, ma.2, l)} := by
      rw [← Finset.coe_univ, ← sum_measureReal_singleton (Finset.univ : Finset (M × A × L))]
      rw [Fintype.sum_prod_type]
      have hR : (∑ ma : M × A, ∑ l : L, σ.real {(ma.1, ma.2, l)}) =
          ∑ m : M, ∑ a : A, ∑ l : L, σ.real {(m, a, l)} :=
        Fintype.sum_prod_type _
      rw [hR]
      refine Finset.sum_congr rfl fun m _ ↦ Fintype.sum_prod_type _
    have hσMA_sum : σMA.real Set.univ = ∑ ma : M × A, σMA.real {ma} := by
      rw [← Finset.coe_univ, ← sum_measureReal_singleton (Finset.univ : Finset (M × A))]
    have hρMA_sum : ρMA.real Set.univ = ∑ ma : M × A, ρMA.real {ma} := by
      rw [← Finset.coe_univ, ← sum_measureReal_singleton (Finset.univ : Finset (M × A))]
    have hterm (ma : M × A) : ∑ l : L, (τ.real {(ma.1, ma.2, l)} - σ.real {(ma.1, ma.2, l)}) ≤
        ρMA.real {ma} - σMA.real {ma} := by
      have hτ_le_ρMA : ∑ l : L, τ.real {(ma.1, ma.2, l)} ≤ ρMA.real {ma} := by
        have hdisj : Pairwise (fun l₁ l₂ : L ↦ Disjoint ({(ma.1, ma.2, l₁)} : Set (M × A × L))
            {(ma.1, ma.2, l₂)}) := fun l₁ l₂ hne ↦ by simp [hne]
        have hpre : πMA ⁻¹' {ma} = ⋃ l : L, {(ma.1, ma.2, l)} := by
          ext ⟨m, a, l⟩; simp [πMA, Prod.ext_iff]; tauto
        calc
          ∑ l : L, τ.real {(ma.1, ma.2, l)}
              ≤ ∑ l : L, ρ.real {(ma.1, ma.2, l)} := Finset.sum_le_sum fun l _ ↦ by
                rw [Measure.real_def, Measure.real_def]
                exact ENNReal.toReal_mono (measure_ne_top ρ _) (hτ_le _)
          _ = ρMA.real {ma} := by
            rw [Measure.real_def, Measure.map_apply hmMA (measurableSet_singleton ma), hpre,
              measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, tsum_fintype,
              ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ρ _)]
            rfl
      have hσ_eq (l : L) : σ.real {(ma.1, ma.2, l)} =
          (σMA {ma} / ρMA {ma}).toReal * τ.real {(ma.1, ma.2, l)} := by
        rw [Measure.real_def, hσ_atom, Measure.real_def]
        exact ENNReal.toReal_mul
      simp_rw [hσ_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hfac : ∑ l : L, τ.real {(ma.1, ma.2, l)} -
          (σMA {ma} / ρMA {ma}).toReal * ∑ l : L, τ.real {(ma.1, ma.2, l)} =
          (1 - (σMA {ma} / ρMA {ma}).toReal) * ∑ l : L, τ.real {(ma.1, ma.2, l)} := by ring
      rw [hfac]
      by_cases h0 : ρMA {ma} = 0
      · have hs0 : σMA {ma} = 0 := le_antisymm ((hσ_le _).trans h0.le) bot_le
        have hτ0 : ∑ l : L, τ.real {(ma.1, ma.2, l)} = 0 :=
          le_antisymm (hτ_le_ρMA.trans_eq (by simp [Measure.real_def, h0]))
            (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        rw [hτ0]
        simp [Measure.real_def, h0, hs0]
      · have hdiv_le : (σMA {ma} / ρMA {ma}).toReal ≤ 1 := by
          rw [ENNReal.toReal_div]
          exact div_le_one_of_le₀ (ENNReal.toReal_mono (measure_ne_top ρMA _) (hσ_le _))
            ENNReal.toReal_nonneg
        calc
          (1 - (σMA {ma} / ρMA {ma}).toReal) * ∑ l : L, τ.real {(ma.1, ma.2, l)}
              ≤ (1 - (σMA {ma} / ρMA {ma}).toReal) * ρMA.real {ma} :=
            mul_le_mul_of_nonneg_left hτ_le_ρMA (sub_nonneg.mpr hdiv_le)
          _ = ρMA.real {ma} - (σMA {ma} / ρMA {ma}).toReal * ρMA.real {ma} := by ring
          _ = ρMA.real {ma} - σMA.real {ma} := by rw [atom_measureReal_eq_div σMA ρMA hσ_le]
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (M × A))) fun ma _ ↦ hterm ma
    simp only [Finset.sum_sub_distrib] at htot
    rw [← hτ_sum, ← hσ_sum, ← hρMA_sum, ← hσMA_sum] at htot
    exact htot
  have hσ_univ : 1 - (ε + ε') ≤ σ.real Set.univ := by
    have h1 : ρMA.real Set.univ = 1 := by simp
    linarith
  have hσ_pos_univ : 0 < σ.real Set.univ := by linarith
  let σMAL := σ.map πMAL
  have hσMAL_le : σMAL ≤ ρ.map πMAL := Measure.map_mono hσ_le_ρ hmMAL
  have _ : IsFiniteMeasure σMAL := isFiniteMeasure_of_le _ hσMAL_le
  have hσMAL_univ : σMAL.real Set.univ = σ.real Set.univ := by
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hmMAL MeasurableSet.univ]
    simp
  have hσMAL_pos : 0 < σMAL.real Set.univ := hσMAL_univ ▸ hσ_pos_univ
  have hσMAL_atom (m : M) (a : A) (l : L) : σMAL.real {(m, (a, l))} = σ.real {(m, a, l)} := by
    have hpre : πMAL ⁻¹' {(m, (a, l))} = {(m, a, l)} := by
      ext ⟨m', a', l'⟩; simp [πMAL, Prod.ext_iff]
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply hmMAL (measurableSet_singleton _), hpre]
  have hσ_atom_bound (m : M) (a : A) (l : L) : σMAL.real {(m, (a, l))} ≤
      (2 : ℝ) ^ ℓ * σMA.real {(m, a)} * (ρAL.real {(a, l)} / ρA.real {a}) := by
    rw [hσMAL_atom, Measure.real_def, hσ_atom]
    dsimp only [w]
    rw [ENNReal.toReal_mul, Measure.real_def]
    have hτ_at : τ.real {(m, a, l)} ≤
        (2 : ℝ) ^ ℓ * (ρMA.real {(m, a)} * (ρAL.real {(a, l)} / ρA.real {a})) := by
      have h1 : τ {(m, a, l)} ≤ ENNReal.ofReal (Real.exp (ℓ * Real.log 2)) *
          (condIndepMeasure ρ) {(m, a, l)} := hτ_le_indep {(m, a, l)}
      have hne_top : ENNReal.ofReal (Real.exp (ℓ * Real.log 2)) *
          (condIndepMeasure ρ) {(m, a, l)} ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have h2 := ENNReal.toReal_mono hne_top h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hexp_eq,
        ← Measure.real_def, ← Measure.real_def, condIndepMeasure_singleton] at h2
      exact h2
    calc
      (σMA {(m, a)} / ρMA {(m, a)}).toReal * τ.real {(m, a, l)}
          ≤ (σMA {(m, a)} / ρMA {(m, a)}).toReal *
              ((2 : ℝ) ^ ℓ * (ρMA.real {(m, a)} * (ρAL.real {(a, l)} / ρA.real {a}))) :=
        mul_le_mul_of_nonneg_left hτ_at ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ ℓ * ((σMA {(m, a)} / ρMA {(m, a)}).toReal * ρMA.real {(m, a)}) *
            (ρAL.real {(a, l)} / ρA.real {a}) := by ring
      _ = (2 : ℝ) ^ ℓ * σMA.real {(m, a)} * (ρAL.real {(a, l)} / ρA.real {a}) := by
        rw [atom_measureReal_eq_div σMA ρMA hσ_le]
  have hAL_sum (a : A) : ∑ l : L, (ρAL.real {(a, l)} / ρA.real {a}) ≤ 1 := by
    rw [← Finset.sum_div]
    have hsum_al : ∑ l : L, ρAL.real {(a, l)} = ρA.real {a} := by
      have hpre : πA ⁻¹' {a} = ⋃ l : L, πAL ⁻¹' {(a, l)} := by
        ext ⟨m, a', l'⟩; simp [πA, πAL]
      have hdisj : Pairwise (fun l₁ l₂ : L ↦ Disjoint (πAL ⁻¹' {(a, l₁)}) (πAL ⁻¹' {(a, l₂)})) :=
        fun l₁ l₂ hne ↦ Set.disjoint_left.2 fun ⟨_, _, _⟩ h1 h2 ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, πAL, Prod.mk.injEq] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      rw [Measure.real_def, Measure.map_apply hmA (measurableSet_singleton a), hpre,
        measure_iUnion hdisj fun _ ↦ hmAL (measurableSet_singleton _), tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ρ _)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Measure.real_def, Measure.map_apply hmAL (measurableSet_singleton (a, l))]
    rw [hsum_al]
    by_cases h0 : ρA.real {a} = 0
    · simp [h0]
    · rw [div_self h0]
  have hguess : condGuessingProb σMAL ≤ (2 : ℝ) ^ (-(h - ℓ)) := by
    rw [condGuessingProb_def, Fintype.sum_prod_type]
    have hsplit : ∀ a : A, ∑ l : L,
        Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMAL.real {(m, (a, l))}) ≤
        (2 : ℝ) ^ ℓ * Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) := by
      intro a
      calc
        ∑ l : L, Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMAL.real {(m, (a, l))})
            ≤ ∑ l : L, (2 : ℝ) ^ ℓ *
                Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) *
                (ρAL.real {(a, l)} / ρA.real {a}) := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sup'_le _ _ fun m _ ↦ ?_
          refine (hσ_atom_bound m a l).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun m' : M ↦ σMA.real {(m', a)}) (Finset.mem_univ m))
            (by positivity)) (div_nonneg measureReal_nonneg measureReal_nonneg)
        _ = (2 : ℝ) ^ ℓ * Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) *
            ∑ l : L, (ρAL.real {(a, l)} / ρA.real {a}) := by rw [← Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ ℓ *
            Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) * 1 :=
          mul_le_mul_of_nonneg_left (hAL_sum a) (mul_nonneg (by positivity)
            (le_trans measureReal_nonneg (Finset.le_sup' (fun m : M ↦ σMA.real {(m, a)})
              (Finset.mem_univ (Classical.arbitrary M)))))
        _ = (2 : ℝ) ^ ℓ *
            Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) := mul_one _
    have hMA_le := (le_condMinEntropyBits_iff hσ_pos h).mp hσ_ent
    calc
      ∑ a : A, ∑ l : L,
          Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMAL.real {(m, (a, l))})
          ≤ ∑ a : A, (2 : ℝ) ^ ℓ *
              Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σMA.real {(m, a)}) :=
        Finset.sum_le_sum fun a _ ↦ hsplit a
      _ = (2 : ℝ) ^ ℓ * condGuessingProb σMA := by rw [← Finset.mul_sum]; rfl
      _ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-h) :=
        mul_le_mul_of_nonneg_left hMA_le (by positivity)
      _ = (2 : ℝ) ^ (-(h - ℓ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hmain : IsSmoothCondMinEntropyGe (ε + ε') (h - ℓ) (ρ.map πMAL) :=
    ⟨σMAL, hσMAL_le, hσMAL_univ ▸ hσ_univ, hσMAL_pos,
      (le_condMinEntropyBits_iff hσMAL_pos (h - ℓ)).mpr hguess⟩
  refine ⟨hmain, fun ε_s hε_s hε_s1 ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.logb 2 (1 / ε_s) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (one_le_one_div hε_s hε_s1)
  exact hmain.mono le_rfl (sub_le_self (h - ℓ) hlog_nn)

/-- Markov pruning from average conditional min-entropy `condMinEntropyBits σ ≥ h` to worst-case
per-conditioning min-entropy on an event `G ⊆ B` of complementary mass `< ε'`: every `(m, b)` with
`b ∈ G` satisfies `σ.real {(m, b)} ≤ 2 ^ (-(h - log₂(1 / ε'))) * σ.snd.real {b}`. -/
theorem exists_worstCase_minEntropy_of_avg {M B : Type*} [Fintype M] [Nonempty M] [Fintype B]
    [MeasurableSpace M] [MeasurableSpace B] [MeasurableSingletonClass M]
    [MeasurableSingletonClass B] {σ : Measure (M × B)} [IsFiniteMeasure σ] {h ε' : ℝ}
    (hpos : 0 < σ.real Set.univ) (hε' : 0 < ε') (hent : h ≤ condMinEntropyBits σ) :
    let G : Finset B := Finset.univ.filter fun b : B ↦
      Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, b)}) ≤
        (1 / ε') * (2 : ℝ) ^ (-h) * σ.snd.real {b}
    σ.snd.real ({b : B | b ∉ G}) < ε' ∧
      ∀ b ∈ G, ∀ m : M,
        σ.real {(m, b)} ≤ (2 : ℝ) ^ (-(h - Real.logb 2 (1 / ε'))) * σ.snd.real {b} := by
  intro G
  classical
  have hguess := (le_condMinEntropyBits_iff hpos h).mp hent
  let Gbad : Finset B := Finset.univ.filter fun b : B ↦ b ∉ G
  have hbad : ∀ b ∈ Gbad,
      σ.snd.real {b} < ε' * (2 : ℝ) ^ h *
        Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, b)}) := by
    intro b hb
    have hnot : ¬ Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, b)}) ≤
        (1 / ε') * (2 : ℝ) ^ (-h) * σ.snd.real {b} := by
      simpa [G, Gbad] using (Finset.mem_filter.mp hb).2
    have hgt := lt_of_not_ge hnot
    have hpow : (2 : ℝ) ^ (-h) = ((2 : ℝ) ^ h)⁻¹ := Real.rpow_neg zero_le_two h
    have h2pos : 0 < (2 : ℝ) ^ h := by positivity
    rw [one_div, hpow] at hgt
    nlinarith [mul_pos hε' h2pos,
      show ε' * (2 : ℝ) ^ h * (ε'⁻¹ * ((2 : ℝ) ^ h)⁻¹ * σ.snd.real {b}) = σ.snd.real {b} by
        field_simp [hε'.ne', h2pos.ne']]
  have hcompl_lt : σ.snd.real ({b : B | b ∉ G}) < ε' := by
    have hset : ({b : B | b ∉ G} : Set B) = (Gbad : Set B) := by
      ext b; simp [Gbad]
    have hsum_eq : σ.snd.real ({b : B | b ∉ G}) = ∑ b ∈ Gbad, σ.snd.real {b} := by
      rw [hset, sum_measureReal_singleton Gbad]
    rw [hsum_eq]
    by_cases hne : Gbad.Nonempty
    · calc
        ∑ b ∈ Gbad, σ.snd.real {b}
            < ∑ b ∈ Gbad, ε' * (2 : ℝ) ^ h *
                Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, b)}) :=
          Finset.sum_lt_sum_of_nonempty hne hbad
        _ ≤ ∑ b : B, ε' * (2 : ℝ) ^ h *
            Finset.univ.sup' Finset.univ_nonempty (fun m : M ↦ σ.real {(m, b)}) :=
          Finset.sum_le_univ_sum_of_nonneg fun b ↦ mul_nonneg (by positivity)
            (le_trans measureReal_nonneg (Finset.le_sup' (fun m : M ↦ σ.real {(m, b)})
              (Finset.mem_univ (Classical.arbitrary M))))
        _ = ε' * (2 : ℝ) ^ h * condGuessingProb σ := by rw [← Finset.mul_sum]; rfl
        _ ≤ ε' * (2 : ℝ) ^ h * (2 : ℝ) ^ (-h) :=
          mul_le_mul_of_nonneg_left hguess (by positivity)
        _ = ε' := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
            Real.rpow_zero, mul_one]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact hε'
  refine ⟨hcompl_lt, fun b hb m ↦ ?_⟩
  have hle := (Finset.mem_filter.mp hb).2
  have hm_le : σ.real {(m, b)} ≤ (1 / ε') * (2 : ℝ) ^ (-h) * σ.snd.real {b} :=
    (Finset.le_sup' (fun m' : M ↦ σ.real {(m', b)}) (Finset.mem_univ m)).trans hle
  have hpow_eq : (2 : ℝ) ^ (-(h - Real.logb 2 (1 / ε'))) = (1 / ε') * (2 : ℝ) ^ (-h) := by
    have hlog : (2 : ℝ) ^ Real.logb 2 (1 / ε') = 1 / ε' :=
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (one_div_pos.mpr hε')
    rw [show -(h - Real.logb 2 (1 / ε')) = Real.logb 2 (1 / ε') + (-h) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), hlog]
  rwa [hpow_eq]

/-- Entropy boundary `B_H = (h - ℓ) - h_req` from Section 7.2. -/
def entropyBoundary (h ℓ h_req : ℝ) : ℝ := (h - ℓ) - h_req

/-- Definitional unfolding of `entropyBoundary`. -/
theorem entropyBoundary_def (h ℓ h_req : ℝ) :
    entropyBoundary h ℓ h_req = (h - ℓ) - h_req := by rfl

/-- Characterization of nonnegativity of `entropyBoundary`: `0 ≤ entropyBoundary h ℓ h_req` iff
`h_req ≤ h - ℓ` (corresponding to `entropyDeficit h_req (h - ℓ) = 0`). -/
theorem entropyBoundary_nonneg_iff (h ℓ h_req : ℝ) :
    0 ≤ entropyBoundary h ℓ h_req ↔ h_req ≤ h - ℓ := by
  rw [entropyBoundary_def]; constructor <;> intro h1 <;> linarith

/-- Equivalence between `0 ≤ entropyBoundary h ℓ h_req` and vanishing `entropyDeficit`. -/
theorem entropyBoundary_nonneg_iff_entropyDeficit_eq_zero (h ℓ h_req : ℝ) :
    0 ≤ entropyBoundary h ℓ h_req ↔ entropyDeficit h_req (h - ℓ) = 0 := by
  rw [entropyBoundary_nonneg_iff, entropyDeficit_def, max_eq_left_iff]; constructor <;>
    intro h1 <;> linarith

/-- **Entropy-spending boundary functional (one-step ledger bound)**: using the sharp repaired
clipped deficit `entropyDeficit h_req H_t = max 0 (h_req - H_t)` (`ErrataEntropyAndISS`), any
step leaking at most `ℓ_t` bits and refreshing `r_t` bits with slack `ξ_t` satisfies
`Z_{t+1} ≤ max 0 (Z_t - (r_t - ℓ_t) + ξ_t)`. -/
theorem entropy_spending_one_step (h_req : ℝ) (H r ℓ ξ : ℕ → ℝ)
    (hstep : ∀ t, H (t + 1) ≥ H t + r t - ℓ t - ξ t) (t : ℕ) :
    entropyDeficit h_req (H (t + 1)) ≤
      max 0 (entropyDeficit h_req (H t) - (r t - ℓ t) + ξ t) :=
  entropySpending_repaired h_req (H t) (H (t + 1)) (r t) (ℓ t) (ξ t) (hstep t)

/-- **Entropy-spending ledger step**: combines either the alphabet-size leakage bound or the smooth
max-information leakage bound with `r_t` refreshed bits to yield an explicit smooth conditional
min-entropy `H_next ≥ H_t + r_t - ℓ_t - ξ_t` and the corresponding clipped `entropyDeficit`
bound. -/
theorem entropy_spending_ledger_step {M A L : Type*} [Fintype M] [Nonempty M] [Fintype A]
    [Fintype L] [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace L]
    [MeasurableSingletonClass M] [MeasurableSingletonClass A] [MeasurableSingletonClass L]
    {ρ : Measure (M × A × L)} [IsProbabilityMeasure ρ] {ε ε' h ℓ r ξ h_req H_next : ℝ}
    (h_ent : IsSmoothCondMinEntropyGe ε h (ρ.map (fun p : M × A × L ↦ (p.1, p.2.1))))
    (hle_next : h + r - ℓ - ξ ≤ H_next)
    (h_ledger :
      (∃ S : Finset L, (∀ m a l, l ∉ S → ρ {(m, a, l)} = 0) ∧ (S.card : ℝ) ≤ (2 : ℝ) ^ ℓ ∧
        0 ≤ ξ) ∨
      (0 ≤ ℓ ∧ ε + ε' < 1 ∧ IsSmoothCondMaxInfoLe ε' ℓ ρ ∧ 0 < ε' ∧ ε' ≤ 1 ∧
        Real.logb 2 (1 / ε') ≤ ξ)) :
    IsSmoothCondMinEntropyGe (ε + max 0 ε') (h - ℓ - ξ)
        (ρ.map (fun p : M × A × L ↦ (p.1, (p.2.1, p.2.2)))) ∧
      entropyDeficit h_req H_next ≤ max 0 (entropyDeficit h_req h - (r - ℓ) + ξ) := by
  refine ⟨?_, entropySpending_repaired h_req h H_next r ℓ ξ hle_next⟩
  rcases h_ledger with ⟨S, hS_supp, hS_card, hξ⟩ | ⟨hℓ, hsum, hmax, hε'pos, hε'le1, hξ⟩
  · have h1 := isSmoothCondMinEntropyGe_alphabet_ledger h_ent S hS_supp hS_card
    exact h1.mono (le_add_of_nonneg_right (le_max_left 0 ε')) (sub_le_self _ hξ)
  · have h1 := (isSmoothCondMinEntropyGe_maxInfo_ledger hℓ hsum h_ent hmax).2 ε' hε'pos hε'le1
    rw [max_eq_right hε'pos.le]
    exact h1.mono le_rfl (sub_le_sub_left hξ _)

/-- **Vanishing entropy deficit under divergent net refresh**: when `∑ (r_t - ℓ_t) = +∞` and
negative excursions plus smoothing/estimation slack `max 0 (ℓ_t - r_t) + ξ_t` are summable, the
clipped entropy-deficit functional `Z_t = (h_req - H_t)_+` converges to `0`. -/
theorem entropyDeficit_tendsto_zero_of_net_refresh (h_req : ℝ) (H r ℓ ξ : ℕ → ℝ)
    (hstep : ∀ t, H (t + 1) ≥ H t + r t - ℓ t - ξ t)
    (hξ_nn : ∀ t, 0 ≤ ξ t)
    (hdiv : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, (r t - ℓ t)) atTop atTop)
    (hslack_sum : Summable (fun t ↦ max 0 (ℓ t - r t) + ξ t)) :
    Tendsto (fun t ↦ entropyDeficit h_req (H t)) atTop (𝓝 0) := by
  let Z : ℕ → ℝ := fun t ↦ entropyDeficit h_req (H t)
  let u : ℕ → ℝ := fun t ↦ max 0 (ℓ t - r t) + ξ t
  have hZ_nn : ∀ t, 0 ≤ Z t := fun t ↦ entropyDeficit_nonneg h_req (H t)
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ add_nonneg (le_max_left 0 _) (hξ_nn t)
  have hrec : ∀ t, Z (t + 1) ≤ max 0 (Z t - (r t - ℓ t) + ξ t) :=
    fun t ↦ entropy_spending_one_step h_req H r ℓ ξ hstep t
  have hZ_up : ∀ t, Z (t + 1) ≤ Z t + u t := fun t ↦ by
    have h1 : Z t - (r t - ℓ t) + ξ t ≤ Z t + u t := by
      have hneg : -(r t - ℓ t) ≤ max 0 (ℓ t - r t) := by
        calc -(r t - ℓ t) = ℓ t - r t := by ring
          _ ≤ max 0 (ℓ t - r t) := le_max_right 0 _
      dsimp only [u]; linarith
    exact (hrec t).trans (max_le (add_nonneg (hZ_nn t) (hu_nn t)) h1)
  have hZ_tele : ∀ t₁ t₂, t₁ ≤ t₂ → Z t₂ ≤ Z t₁ + ∑ k ∈ Finset.Ico t₁ t₂, u k := by
    intro t₁ t₂ hle
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right t₁ m)]
      linarith [hZ_up (t₁ + m), ih (Nat.le_add_right t₁ m)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail : ∃ T₀ : ℕ, ∀ s : Finset ℕ, (∀ k ∈ s, T₀ ≤ k) → ∑ k ∈ s, u k < ε / 2 := by
    have hts := hslack_sum.hasSum.tendsto_sum_nat
    have ht : Tendsto (fun N ↦ ∑' k : ℕ, u (k + N)) atTop (𝓝 0) := by
      have heq : (fun N ↦ ∑' k : ℕ, u (k + N)) =
          fun N ↦ (∑' k : ℕ, u k) - ∑ k ∈ Finset.range N, u k := by
        funext N
        have hsum_n : ∑ k ∈ Finset.range N, u k + ∑' k : ℕ, u (k + N) = ∑' k : ℕ, u k := by
          have h1 : HasSum (fun k : ℕ ↦ u (k + N)) ((∑' k : ℕ, u k) - ∑ k ∈ Finset.range N, u k) :=
            (hasSum_nat_add_iff' N).mpr hslack_sum.hasSum
          linarith [h1.tsum_eq]
        linarith
      rw [heq, show (0 : ℝ) = (∑' k : ℕ, u k) - ∑' k : ℕ, u k by ring]
      exact tendsto_const_nhds.sub hts
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun s hs ↦ ?_⟩
    have hle_tsum : ∑ k ∈ s, u k ≤ ∑' k : ℕ, u (k + N) := by
      let s' : Finset ℕ := s.image (fun k ↦ k - N)
      have hsum_eq : ∑ k ∈ s, u k = ∑ j ∈ s', u (j + N) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Nat.sub_add_cancel (hs k hk)]
        · intro x hx y hy hxy
          have hx' := hs x (Finset.mem_coe.mp hx)
          have hy' := hs y (Finset.mem_coe.mp hy)
          have hsub : x - N = y - N := hxy
          calc
            x = x - N + N := (Nat.sub_add_cancel hx').symm
            _ = y - N + N := by rw [hsub]
            _ = y := Nat.sub_add_cancel hy'
      rw [hsum_eq]
      exact (Summable.sum_le_tsum s' (fun j _ ↦ hu_nn (j + N))
        ((summable_nat_add_iff N).mpr hslack_sum))
    exact hle_tsum.trans_lt (hN N le_rfl)
  obtain ⟨N₀, hN₀⟩ := htail
  have hex_small : ∃ t₁ ≥ N₀, Z t₁ < ε / 2 := by
    by_contra hnone
    push Not at hnone
    have hstep_exact : ∀ t ≥ N₀, Z (t + 1) ≤ Z t - (r t - ℓ t) + ξ t := by
      intro t ht
      have hge0 : 0 ≤ Z t - (r t - ℓ t) + ξ t := by
        by_contra hlt
        push Not at hlt
        have hZ1_le0 : Z (t + 1) ≤ 0 := by
          simpa [max_eq_left hlt.le] using hrec t
        have hZ1_ge : ε / 2 ≤ Z (t + 1) := hnone (t + 1) (by omega)
        linarith
      simpa [max_eq_right hge0] using hrec t
    have htele_exact : ∀ n : ℕ,
        Z (N₀ + n) ≤ Z N₀ - ∑ k ∈ Finset.Ico N₀ (N₀ + n), (r k - ℓ k) +
          ∑ k ∈ Finset.Ico N₀ (N₀ + n), ξ k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N₀ n),
          Finset.sum_Ico_succ_top (Nat.le_add_right N₀ n)]
        linarith [hstep_exact (N₀ + n) (Nat.le_add_right N₀ n), ih]
    have hξ_sum : Summable ξ :=
      Summable.of_nonneg_of_le hξ_nn (fun t ↦ le_add_of_nonneg_left (le_max_left 0 _)) hslack_sum
    have hξ_bd : ∀ s : Finset ℕ, ∑ k ∈ s, ξ k ≤ ∑' k, ξ k :=
      fun s ↦ hξ_sum.sum_le_tsum s (fun k _ ↦ hξ_nn k)
    let M_bd : ℝ := Z N₀ + (∑ k ∈ Finset.range N₀, (r k - ℓ k)) + (∑' k, ξ k) + 1
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdiv.eventually (eventually_gt_atTop M_bd))
    let n : ℕ := N₁
    have hge : N₁ ≤ N₀ + n := Nat.le_add_left N₁ N₀
    have hsum_r : M_bd < ∑ k ∈ Finset.range (N₀ + n), (r k - ℓ k) := hN₁ (N₀ + n) hge
    have hsplit_r : ∑ k ∈ Finset.range (N₀ + n), (r k - ℓ k) =
        ∑ k ∈ Finset.range N₀, (r k - ℓ k) + ∑ k ∈ Finset.Ico N₀ (N₀ + n), (r k - ℓ k) :=
      (Finset.sum_range_add_sum_Ico (fun k ↦ r k - ℓ k) (Nat.le_add_right N₀ n)).symm
    have hZ_neg : Z (N₀ + n) < 0 := by
      linarith [htele_exact n, hξ_bd (Finset.Ico N₀ (N₀ + n)), hsplit_r]
    linarith [hZ_nn (N₀ + n)]
  obtain ⟨t₁, ht₁, hZt₁⟩ := hex_small
  refine ⟨t₁, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hZ_nn t)]
  have htail_lt : ∑ k ∈ Finset.Ico t₁ t, u k < ε / 2 :=
    hN₀ (Finset.Ico t₁ t) fun k hk ↦ ht₁.trans (Finset.mem_Ico.mp hk).1
  linarith [hZ_tele t₁ t ht]

/-- Specialization of `entropyDeficit_tendsto_zero_of_net_refresh` when refresh covers leakage
at every step (`∀ t, ℓ t ≤ r t`) and smoothing slack `ξ` is summable. -/
theorem entropyDeficit_tendsto_zero_of_le_refresh (h_req : ℝ) (H r ℓ ξ : ℕ → ℝ)
    (hstep : ∀ t, H (t + 1) ≥ H t + r t - ℓ t - ξ t)
    (hξ_nn : ∀ t, 0 ≤ ξ t) (hle : ∀ t, ℓ t ≤ r t)
    (hdiv : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, (r t - ℓ t)) atTop atTop)
    (hξ_sum : Summable ξ) :
    Tendsto (fun t ↦ entropyDeficit h_req (H t)) atTop (𝓝 0) := by
  refine entropyDeficit_tendsto_zero_of_net_refresh h_req H r ℓ ξ hstep hξ_nn hdiv ?_
  have heq : (fun t ↦ max 0 (ℓ t - r t) + ξ t) = ξ := funext fun t ↦ by
    rw [max_eq_left (sub_nonpos.mpr (hle t)), zero_add]
  rwa [heq]

/-- **Deterministic-encryption distinguishing bound from entropy deficit**: when the base
deterministic-encryption scheme satisfies an advantage bound `ε_base + ρ_det(Z_t)` controlled by
`Z_t = entropyDeficit h_req H_t`, the residual floor under ISS/linear-PL control transfers directly
into the distinguishing advantage bound, and divergent net refresh drives the deficit penalty to
zero. -/
theorem detEnc_advantage_of_entropyDeficit
    {Ω : Type*} {m0 : MeasurableSpace Ω} (prob : Measure Ω) [IsProbabilityMeasure prob]
    (Adv : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (ρ_det : ℕ → ℝ → ℝ) (ε_base : ℕ → ℝ)
    (hbnd : HasBoundaryAdvantageBound prob Adv Z ρ_det ε_base) :
    (∀ t, Adv t ≤ ρ_det t (∫ ω, Z t ω ∂prob) + ε_base t) ∧
    (∀ (h_req : ℝ) (H r ℓ ξ : ℕ → ℝ),
      (∀ t ω, Z t ω = entropyDeficit h_req (H t)) →
      (∀ t, H (t + 1) ≥ H t + r t - ℓ t - ξ t) →
      (∀ t, 0 ≤ ξ t) →
      (∀ t, ℓ t ≤ r t) →
      Tendsto (fun N ↦ ∑ t ∈ Finset.range N, (r t - ℓ t)) atTop atTop →
      Summable ξ →
      Tendsto (fun t ↦ ∫ ω, Z t ω ∂prob) atTop (𝓝 0)) := by
  refine ⟨fun t ↦ (hasBoundaryAdvantageBound_iff.mp hbnd).2 t,
    fun h_req H r ℓ ξ hZ hstep hξ_nn hle hdiv hξ_sum ↦ ?_⟩
  have heq : (fun t ↦ ∫ ω, Z t ω ∂prob) = fun t ↦ entropyDeficit h_req (H t) := funext fun t ↦ by
    simp_rw [hZ t, integral_const, probReal_univ, one_smul]
  rw [heq]
  exact entropyDeficit_tendsto_zero_of_le_refresh h_req H r ℓ ξ hstep hξ_nn hle hdiv hξ_sum

end DeterministicEncryptionEntropy

/-! ### 2. Nonce-Refreshing Authenticated-Encryption State Machines (Section 7.3) -/

section NonceRefreshingAE

/-- Internal state `x = (K, N, c, θ, sid)` of a nonce-refreshing authenticated-encryption
implementation (Section 7.3). -/
@[ext] structure AEState (Key Nonce Cnt Theta SID : Type*) where
  /-- Secret symmetric key `K`. -/ key : Key
  /-- Current nonce `N`. -/ nonce : Nonce
  /-- Monotonic/internal counter `c`. -/ counter : Cnt
  /-- Microarchitectural state `θ`. -/ theta : Theta
  /-- Session identifier `sid`. -/ sid : SID

/-- Equivalence identifying `AEState` with nested Cartesian products. -/
def aeStateEquiv (Key Nonce Cnt Theta SID : Type*) :
    AEState Key Nonce Cnt Theta SID ≃ Key × Nonce × Cnt × Theta × SID where
  toFun s := (s.key, s.nonce, s.counter, s.theta, s.sid)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

instance instMeasurableSpaceAEState {Key Nonce Cnt Theta SID : Type*}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] :
    MeasurableSpace (AEState Key Nonce Cnt Theta SID) :=
  MeasurableSpace.comap (aeStateEquiv Key Nonce Cnt Theta SID) inferInstance

/-- Measurability of `AEState.key`. -/
@[fun_prop] theorem measurable_aeState_key {Key Nonce Cnt Theta SID : Type*}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] :
    Measurable (AEState.key : AEState Key Nonce Cnt Theta SID → Key) :=
  (measurable_iff_comap_le.2 le_rfl).fst

/-- Measurability of `AEState.nonce`. -/
@[fun_prop] theorem measurable_aeState_nonce {Key Nonce Cnt Theta SID : Type*}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] :
    Measurable (AEState.nonce : AEState Key Nonce Cnt Theta SID → Nonce) :=
  (measurable_iff_comap_le.2 le_rfl).snd.fst

/-- Measurability of `AEState.counter`. -/
@[fun_prop] theorem measurable_aeState_counter {Key Nonce Cnt Theta SID : Type*}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] :
    Measurable (AEState.counter : AEState Key Nonce Cnt Theta SID → Cnt) :=
  (measurable_iff_comap_le.2 le_rfl).snd.snd.fst

/-- Measurability of `AEState.theta`. -/
@[fun_prop] theorem measurable_aeState_theta {Key Nonce Cnt Theta SID : Type*}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] :
    Measurable (AEState.theta : AEState Key Nonce Cnt Theta SID → Theta) :=
  (measurable_iff_comap_le.2 le_rfl).snd.snd.snd.fst

/-- Measurability of `AEState.sid`. -/
@[fun_prop] theorem measurable_aeState_sid {Key Nonce Cnt Theta SID : Type*}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] :
    Measurable (AEState.sid : AEState Key Nonce Cnt Theta SID → SID) :=
  (measurable_iff_comap_le.2 le_rfl).snd.snd.snd.snd

/-- Measurable constructor for `AEState`. -/
@[fun_prop] theorem measurable_aeState_mk {α Key Nonce Cnt Theta SID : Type*}
    [MeasurableSpace α] [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID]
    {fk : α → Key} (hfk : Measurable fk) {fn : α → Nonce} (hfn : Measurable fn)
    {fc : α → Cnt} (hfc : Measurable fc) {fθ : α → Theta} (hfθ : Measurable fθ)
    {fs : α → SID} (hfs : Measurable fs) :
    Measurable (fun a ↦ AEState.mk (fk a) (fn a) (fc a) (fθ a) (fs a)) := by
  have hcomp : Measurable (aeStateEquiv Key Nonce Cnt Theta SID ∘
      fun a ↦ AEState.mk (fk a) (fn a) (fc a) (fθ a) (fs a)) :=
    hfk.prodMk (hfn.prodMk (hfc.prodMk (hfθ.prodMk hfs)))
  exact measurable_iff_comap_le.2 (MeasurableSpace.comap_le_iff_le_map.2
    (measurable_iff_comap_le.1 hcomp))

/-- Public AE transcript record `(sid, N, C, T, abort)`. -/
@[ext] structure AETranscript (SID Nonce Ct Tag : Type*) where
  /-- Session identifier. -/ sid : SID
  /-- Public nonce. -/ nonce : Nonce
  /-- Ciphertext. -/ ct : Ct
  /-- Authentication tag. -/ tag : Tag
  /-- Session abort indicator. -/ abort : Bool

/-- Equivalence identifying `AETranscript` with nested Cartesian products. -/
def aeTranscriptEquiv (SID Nonce Ct Tag : Type*) :
    AETranscript SID Nonce Ct Tag ≃ SID × Nonce × Ct × Tag × Bool where
  toFun t := (t.sid, t.nonce, t.ct, t.tag, t.abort)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl; right_inv _ := rfl

instance instMeasurableSpaceAETranscript {SID Nonce Ct Tag : Type*}
    [MeasurableSpace SID] [MeasurableSpace Nonce] [MeasurableSpace Ct] [MeasurableSpace Tag] :
    MeasurableSpace (AETranscript SID Nonce Ct Tag) :=
  MeasurableSpace.comap (aeTranscriptEquiv SID Nonce Ct Tag) inferInstance

/-- Measurability of `AETranscript.mk`. -/
@[fun_prop] theorem measurable_aeTranscript_mk {α SID Nonce Ct Tag : Type*}
    [MeasurableSpace α] [MeasurableSpace SID] [MeasurableSpace Nonce] [MeasurableSpace Ct]
    [MeasurableSpace Tag]
    {fs : α → SID} (hfs : Measurable fs) {fn : α → Nonce} (hfn : Measurable fn)
    {fc : α → Ct} (hfc : Measurable fc) {ft : α → Tag} (hft : Measurable ft)
    {fa : α → Bool} (hfa : Measurable fa) :
    Measurable (fun a ↦ AETranscript.mk (fs a) (fn a) (fc a) (ft a) (fa a)) := by
  have hcomp : Measurable (aeTranscriptEquiv SID Nonce Ct Tag ∘
      fun a ↦ AETranscript.mk (fs a) (fn a) (fc a) (ft a) (fa a)) :=
    hfs.prodMk (hfn.prodMk (hfc.prodMk (hft.prodMk hfa)))
  exact measurable_iff_comap_le.2 (MeasurableSpace.comap_le_iff_le_map.2
    (measurable_iff_comap_le.1 hcomp))

/-- Deterministic transcript observer emitting `(sid, N, C, T, abort)` from `AEState`. -/
@[expose] noncomputable def aeTranscriptObserver {Key Nonce Cnt Theta SID Ct Tag : Type*}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] [MeasurableSpace Ct] [MeasurableSpace Tag]
    (ctOf : AEState Key Nonce Cnt Theta SID → Ct) (hct : Measurable ctOf)
    (tagOf : AEState Key Nonce Cnt Theta SID → Tag) (htag : Measurable tagOf)
    (abortOf : AEState Key Nonce Cnt Theta SID → Bool) (habort : Measurable abortOf)
    (obsNonce : AEState Key Nonce Cnt Theta SID → Nonce) (hnonce : Measurable obsNonce) :
    ObserverChannel (AEState Key Nonce Cnt Theta SID) :=
  detObserver
    (fun x ↦ AETranscript.mk x.sid (obsNonce x) (ctOf x) (tagOf x) (abortOf x))
    (measurable_aeTranscript_mk measurable_aeState_sid hnonce hct htag habort)

/-- A deterministic nonce-refresh transition changing `(N, c, θ)` while preserving the public
transcript map `(sid, obsNonce, C, T, abort)` is a `HasDetHiddenContinuation` under
`{aeTranscriptObserver ...}`. -/
theorem aeRefresh_hasDetHiddenContinuation {Key Nonce Cnt Theta SID Ct Tag : Type u}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] [MeasurableSpace Ct] [MeasurableSpace Tag]
    (ctOf : AEState Key Nonce Cnt Theta SID → Ct) (hct : Measurable ctOf)
    (tagOf : AEState Key Nonce Cnt Theta SID → Tag) (htag : Measurable tagOf)
    (abortOf : AEState Key Nonce Cnt Theta SID → Bool) (habort : Measurable abortOf)
    (obsNonce : AEState Key Nonce Cnt Theta SID → Nonce) (hnonce : Measurable obsNonce)
    (refresh : AEState Key Nonce Cnt Theta SID → AEState Key Nonce Cnt Theta SID)
    (x : AEState Key Nonce Cnt Theta SID)
    (hdiff : (refresh x).nonce ≠ x.nonce ∨ (refresh x).counter ≠ x.counter ∨
      (refresh x).theta ≠ x.theta)
    (hsame_sid : (refresh x).sid = x.sid)
    (hsame_nonce : obsNonce (refresh x) = obsNonce x)
    (hsame_ct : ctOf (refresh x) = ctOf x)
    (hsame_tag : tagOf (refresh x) = tagOf x)
    (hsame_abort : abortOf (refresh x) = abortOf x) :
    HasDetHiddenContinuation
      (Set.singleton (aeTranscriptObserver ctOf hct tagOf htag abortOf habort obsNonce hnonce))
      refresh x := by
  rw [hasDetHiddenContinuation_iff]
  refine ⟨fun hEq ↦ ?_, obsEquiv_detObserver_of_eq _ (by
    rw [hsame_sid, hsame_nonce, hsame_ct, hsame_tag, hsame_abort])⟩
  rcases hdiff with h | h | h <;> exact h (by rw [hEq])

/-- A randomized nonce-refresh kernel supported on states with the same transcript view as `x` and
nonzero mass off `{x}` is an exact `0`-hidden continuation (`HasKernelHiddenContinuation`) under
`{aeTranscriptObserver ...}`. -/
theorem aeRefreshKernel_hasKernelHiddenContinuation {Key Nonce Cnt Theta SID Ct Tag : Type u}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID] [MeasurableSpace Ct] [MeasurableSpace Tag]
    (ctOf : AEState Key Nonce Cnt Theta SID → Ct) (hct : Measurable ctOf)
    (tagOf : AEState Key Nonce Cnt Theta SID → Tag) (htag : Measurable tagOf)
    (abortOf : AEState Key Nonce Cnt Theta SID → Bool) (habort : Measurable abortOf)
    (obsNonce : AEState Key Nonce Cnt Theta SID → Nonce) (hnonce : Measurable obsNonce)
    (K_ref : Kernel (AEState Key Nonce Cnt Theta SID) (AEState Key Nonce Cnt Theta SID))
    [IsMarkovKernel K_ref] (x : AEState Key Nonce Cnt Theta SID)
    (h_supp : K_ref x {x}ᶜ ≠ 0)
    (h_tr : ∀ᵐ y ∂(K_ref x),
      AETranscript.mk y.sid (obsNonce y) (ctOf y) (tagOf y) (abortOf y) =
      AETranscript.mk x.sid (obsNonce x) (ctOf x) (tagOf x) (abortOf x)) :
    let π := aeTranscriptObserver ctOf hct tagOf htag abortOf habort obsNonce hnonce
    HasKernelHiddenContinuation
      ({π} : Set (ObserverChannel (AEState Key Nonce Cnt Theta SID))) K_ref 0 x ∧
      K_ref x {x}ᶜ ≠ 0 := by
  intro π
  refine ⟨hasKernelHiddenContinuation_iff.mpr fun π' hπ' ↦ ?_, h_supp⟩
  rcases Set.mem_singleton_iff.mp hπ' with rfl
  let f : AEState Key Nonce Cnt Theta SID → AETranscript SID Nonce Ct Tag :=
    fun y ↦ AETranscript.mk y.sid (obsNonce y) (ctOf y) (tagOf y) (abortOf y)
  have hf : Measurable f := measurable_aeTranscript_mk measurable_aeState_sid hnonce hct htag habort
  have hbind_eq : (K_ref x).bind (Kernel.deterministic f hf) = (K_ref x).map f := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.deterministic f hf).aemeasurable, Measure.map_apply hf hs]
    have h1 : (fun y ↦ (Kernel.deterministic f hf y) s) = (f ⁻¹' s).indicator 1 := by
      ext y; rw [Kernel.deterministic_apply, Measure.dirac_apply' _ hs]; rfl
    rw [h1, lintegral_indicator (hf hs)]; simp
  have hbind : (K_ref x).bind (π.kernel : AEState Key Nonce Cnt Theta SID →
      Measure (AETranscript SID Nonce Ct Tag)) = π.kernel x := by
    change (K_ref x).bind (Kernel.deterministic f hf) = Kernel.deterministic f hf x
    rw [hbind_eq, Measure.map_congr h_tr, Measure.map_const, measure_univ,
      one_smul, Kernel.deterministic_apply]
  rw [hbind, probTvDist_self]

/-- Compatibility defect bound for an AE transition kernel `K_ae` relative to an observer class
`Pi` (combining transcript observers and side-channel observers): equivalent AE states induce
quotient pushforward laws differing by at most `δ_K` in `probTvDist`, and `δ_K = 0` recovers exact
`IsQuotientCompatible Pi K_ae`. -/
theorem ae_quotient_compatibility_defect {Key Nonce Cnt Theta SID : Type u}
    [MeasurableSpace Key] [MeasurableSpace Nonce] [MeasurableSpace Cnt]
    [MeasurableSpace Theta] [MeasurableSpace SID]
    (Pi : Set (ObserverChannel.{u, v} (AEState Key Nonce Cnt Theta SID)))
    (K_ae : Kernel (AEState Key Nonce Cnt Theta SID) (AEState Key Nonce Cnt Theta SID))
    [IsMarkovKernel K_ae] (δ_K : ℝ)
    (hcompat : ∀ x x', ObsEquiv Pi x x' →
      probTvDist ((K_ae x).map (quotientMap Pi)) ((K_ae x').map (quotientMap Pi)) ≤ δ_K) :
    (∀ x x', ObsEquiv Pi x x' →
      probTvDist ((K_ae x).map (quotientMap Pi)) ((K_ae x').map (quotientMap Pi)) ≤ δ_K) ∧
    (δ_K = 0 → IsQuotientCompatible Pi K_ae) := by
  refine ⟨hcompat, fun hδ ↦ isQuotientCompatible_iff.mpr fun x x' hx ↦ ?_⟩
  subst hδ
  have h0 : probTvDist ((K_ae x).map (quotientMap Pi)) ((K_ae x').map (quotientMap Pi)) = 0 :=
    le_antisymm (hcompat x x' hx) (probTvDist_nonneg _ _)
  have _ : IsProbabilityMeasure ((K_ae x).map (quotientMap Pi)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientMap Pi).aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure ((K_ae x').map (quotientMap Pi)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quotientMap Pi).aemeasurable).2 inferInstance
  ext s hs
  have habs := abs_measureReal_sub_le_probTvDist ((K_ae x).map (quotientMap Pi))
    ((K_ae x').map (quotientMap Pi)) hs
  have hzero_abs : |((K_ae x).map (quotientMap Pi)).real s -
      ((K_ae x').map (quotientMap Pi)).real s| = 0 :=
    le_antisymm (habs.trans_eq h0) (abs_nonneg _)
  have hreal : ((K_ae x).map (quotientMap Pi)).real s =
      ((K_ae x').map (quotientMap Pi)).real s := sub_eq_zero.mp (abs_eq_zero.mp hzero_abs)
  rw [Measure.real_def, Measure.real_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- Scalar AE boundary functional `z_coll + z_leak + z_abort` tracking nonce-collision
probability, leakage-state drift, and abort-label discrepancy (Section 7.3). -/
def aeBoundarySurrogate (z_coll z_leak z_abort : ℝ) : ℝ :=
  z_coll + z_leak + z_abort

/-- Definitional unfolding of `aeBoundarySurrogate`. -/
theorem aeBoundarySurrogate_def (z_coll z_leak z_abort : ℝ) :
    aeBoundarySurrogate z_coll z_leak z_abort = z_coll + z_leak + z_abort := by rfl

/-- Nonnegativity of `aeBoundarySurrogate` when its three constituent components are
nonnegative. -/
theorem aeBoundarySurrogate_nonneg {z_coll z_leak z_abort : ℝ}
    (hc : 0 ≤ z_coll) (hl : 0 ≤ z_leak) (ha : 0 ≤ z_abort) :
    0 ≤ aeBoundarySurrogate z_coll z_leak z_abort := by
  dsimp only [aeBoundarySurrogate]; linarith

/-- **Real/ideal composable advantage bound for nonce-refreshing AE state machines (Section 7.3)**:
specializes `observer_quotient_emulation_step_bound` to an interactive AE game `G` with ideal
quotient functionality `F`, separating the step defects into nonce-misuse/collision defect
`δ_nonce`, observer incompatibility `δ_obs + δ_K + δ_post`, simulator/abort error `δ_sim`, and
side-channel boundary residual `ρ_T(𝔼[z_coll T + z_leak T + z_abort T]) + η_T`. -/
theorem ae_real_ideal_advantage_bound
    (G : InteractiveOQSG.{u, v}) (F : IdealQuotientFunctionality G)
    {Advice : Type u} [MeasurableSpace Advice]
    (𝒞 : InteractiveContext G Advice) (Z : InteractiveEnvironment.{u, v, r} G Advice)
    (S : ObserverScheduler G Advice) (𝒮 : SimulatorAdaptor G F) (lam T : ℕ)
    (δ_nonce δ_obs δ_K δ_post δ_sim η : ℕ → ℝ) (Adv_init : ℝ)
    (hinit : probTvDist (G.initLaw.map (quotientMap G.Pi)) F.initQuotLaw ≤ Adv_init)
    (hstep : ∀ t (x : G.X) (tr : PubTr G t),
      probTvDist ((realStepKernel G 𝒞 S (Z.advice lam) t (x, tr)).map
          (Prod.map (quotientMap G.Pi) id))
        (idealStepKernel G F 𝒮 𝒞 S (Z.advice lam) t (quotientMap G.Pi x, tr)) ≤
        δ_nonce t + (δ_obs t + δ_K t + δ_post t) + δ_sim t + η t)
    {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    (Adv : ℕ → ℝ) (z_coll z_leak z_abort : ℕ → Ω → ℝ) (ρ : ℕ → ℝ → ℝ)
    (hbnd : HasBoundaryAdvantageBound prob Adv
      (fun k ω ↦ aeBoundarySurrogate (z_coll k ω) (z_leak k ω) (z_abort k ω)) ρ η)
    (hη_init : Adv_init ≤ Adv T) :
    compOQSGAdv (Z.distinguisher T) (Z.advice lam)
      (realTraceLaw G 𝒞 S (Z.advice lam) T)
      (idealTraceLaw G F 𝒮 𝒞 S (Z.advice lam) T) ≤
      ∑ t ∈ Finset.range T, δ_nonce t +
        ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t) +
        ∑ t ∈ Finset.range T, δ_sim t +
        ∑ t ∈ Finset.range T, η t +
        ρ T (∫ ω, aeBoundarySurrogate (z_coll T ω) (z_leak T ω) (z_abort T ω) ∂prob) + η T := by
  have hbase := observer_quotient_emulation_step_bound G F 𝒞 Z S 𝒮 lam T
    (fun t ↦ δ_nonce t + δ_obs t) δ_K δ_post δ_sim η Adv_init hinit (fun t x tr ↦ by
      have h1 := hstep t x tr
      linarith)
    prob Adv (fun k ω ↦ aeBoundarySurrogate (z_coll k ω) (z_leak k ω) (z_abort k ω)) ρ hbnd hη_init
  have hsum : ∑ t ∈ Finset.range T, (δ_nonce t + δ_obs t + δ_K t + δ_post t + δ_sim t + η t) =
      ∑ t ∈ Finset.range T, δ_nonce t +
        ∑ t ∈ Finset.range T, (δ_obs t + δ_K t + δ_post t) +
        ∑ t ∈ Finset.range T, δ_sim t + ∑ t ∈ Finset.range T, η t := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

end NonceRefreshingAE

end Papers.arxiv_2607_03610
