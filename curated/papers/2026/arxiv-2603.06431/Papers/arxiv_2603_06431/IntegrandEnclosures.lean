module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Gründler, Moritz Maibaum, Philipp
   Petersen, "Certified and accurate computation of function space norms of deep neural
   networks", arXiv:2603.06431v2, https://arxiv.org/abs/2603.06431. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.BoxEnclosure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2603_06431.SobolevAndBoxes

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrand Enclosures for Sobolev and Energy Norms

Formalizes Subsections 3.2 (`Application to Lebesgue and Sobolev norms`) and 3.3 (`Application to
energy norms`) of Gründler–Maibaum–Petersen (`arXiv:2603.06431` v2):
1. Sobolev integrands `sobolevIntegrand`, integral identity `integral_sobolevIntegrand_rpow`
   (Proposition `prop: lebesgue sobolev integrand`), interval enclosures
   `sobolevIntervalEnclosure` (Proposition `prop: lebesgue sobolev interval enclosure`), and
   box Hölder continuity with exponent `min_{α, i} γ_{α, i}`
   (Proposition `prop: hölder lebesgue sobolev interval enclosure`).
2. Coordinate first/second partial derivatives (`coordPartial`, `coordSecondPartial`,
   `diffOpDerivativeTable`) with bridges to `multiIndexPartialDeriv` and Schwarz symmetry.
3. Nondivergence second-order differential operators `diffOpNonDiv`, PDE residual integrands
   `energyResidual` (`integrableOn_energyResidual`, `integral_energyResidual_rpow`,
   Proposition `prop: energy integrand`), interval enclosures `diffOpIntervalEnclosure` and
   `energyResidualIntervalEnclosure` (`isBoxIntervalEnclosure₁_energyResidualIntervalEnclosure`,
   Proposition `prop: energy interval enclosure`; `isBoxHolder₁_diffOpIntervalEnclosure`,
   Proposition `prop:DiffOpIntervalEnclosure`; and
   `isBoxIntervalEnclosure₁_and_holder_energyResidual`, Proposition `prop: hölder energy`).
-/

public section

namespace Papers.arxiv_2603_06431

open MeasureTheory Set

private lemma integrableOn_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    ∫ x in t, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in t, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrableOn_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_finset_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isBoxHolder₁_sum_any {d : ℕ} {α : Type*} (s : Finset α)
    {Ω : Fin d → NonemptyInterval ℝ}
    {F : α → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C γ : α → ℝ}
    (hF : ∀ a ∈ s, NonemptyInterval.IsBoxHolder₁ Ω (F a) (C a) (γ a)) :
    ∃ C_sum > 0, ∃ γ_sum ∈ Ioc 0 1,
      NonemptyInterval.IsBoxHolder₁ Ω (fun K ↦ ∑ a ∈ s, F a K) C_sum γ_sum := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · refine ⟨1, zero_lt_one, 1, ⟨zero_lt_one, le_rfl⟩,
      (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr
        ⟨zero_lt_one, ⟨zero_lt_one, le_rfl⟩, fun K _ ↦ ?_⟩⟩
    simp only [Finset.sum_empty, NonemptyInterval.length_zero, one_mul, Real.rpow_one]
    exact NonemptyInterval.boxWidth_nonneg K
  · obtain ⟨C_sum, hCpos, hHold⟩ := NonemptyInterval.IsBoxHolder₁.sum s hsne hF
    exact ⟨C_sum, hCpos, s.inf' hsne γ,
      ((NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hHold).2.1, hHold⟩

/-! ### §3.2 Lebesgue and Sobolev Integrands and Interval Enclosures -/

/-- The `W^{k,p}` norm integrand `f_{Φ, k, p}(x) = ∑_{i=1}^m ∑_{|α| ≤ k} |D^α Φ_i(x)|^p`
(Proposition `prop: lebesgue sobolev integrand`). -/
@[expose] noncomputable def sobolevIntegrand {d m : ℕ} (k : ℕ) (p : ℝ)
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ α ∈ MeasureTheory.multiIndicesLe d k, |DΦ α x i| ^ p

lemma sobolevIntegrand_def {d m : ℕ} (k : ℕ) (p : ℝ)
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) :
    sobolevIntegrand k p DΦ =
      fun x ↦ ∑ i : Fin m, ∑ α ∈ MeasureTheory.multiIndicesLe d k, |DΦ α x i| ^ p := rfl

@[simp]
lemma sobolevIntegrand_apply {d m : ℕ} (k : ℕ) (p : ℝ)
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) (x : Fin d → ℝ) :
    sobolevIntegrand k p DΦ x =
      ∑ i : Fin m, ∑ α ∈ MeasureTheory.multiIndicesLe d k, |DΦ α x i| ^ p := rfl

theorem sobolevIntegrand_nonneg {d m : ℕ} (k : ℕ) (p : ℝ)
    (DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ) (x : Fin d → ℝ) :
    0 ≤ sobolevIntegrand k p DΦ x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) p

theorem continuousOn_sobolevIntegrand {d m : ℕ} {k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {S : Set (Fin d → ℝ)} {DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ}
    (hcont : ∀ α ∈ MeasureTheory.multiIndicesLe d k, ∀ i : Fin m,
      ContinuousOn (fun x ↦ DΦ α x i) S) :
    ContinuousOn (sobolevIntegrand k p DΦ) S := by
  rw [sobolevIntegrand_def]
  refine continuousOn_finset_sum' Finset.univ fun i _ ↦
    continuousOn_finset_sum' (MeasureTheory.multiIndicesLe d k) fun α hα ↦ ?_
  intro x hx
  have h1 : ContinuousWithinAt (fun y ↦ |DΦ α y i|) S x := (hcont α hα i x hx).abs
  exact ContinuousWithinAt.rpow_const h1 (.inr hp)

theorem integrableOn_sobolevIntegrand {d m k : ℕ} {p : ℝ} {S : Set (Fin d → ℝ)}
    {Φ : (Fin d → ℝ) → Fin m → ℝ} {DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ}
    (hSob : IsInSobolev k p S Φ DΦ) :
    IntegrableOn (sobolevIntegrand k p DΦ) S volume := by
  rw [isInSobolev_iff] at hSob
  rw [sobolevIntegrand_def]
  exact integrableOn_finset_sum' Finset.univ fun i _ ↦
    integrableOn_finset_sum' (MeasureTheory.multiIndicesLe d k) fun α hα ↦
      (hSob.2.2 α hα i).2

/-- **Proposition `prop: lebesgue sobolev integrand`**: For `Φ ∈ W^{k,p}(Ω; ℝ^m)` (`1 ≤ p < ∞`),
`(∫_Ω f_{Φ, k, p}(x) dx)^{1/p} = ‖Φ‖_{W^{k,p}(Ω; ℝ^m)}`. -/
theorem integral_sobolevIntegrand_rpow {d m k : ℕ} {p : ℝ} {S : Set (Fin d → ℝ)}
    {Φ : (Fin d → ℝ) → Fin m → ℝ} {DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ}
    (hSob : IsInSobolev k p S Φ DΦ) :
    (∫ x in S, sobolevIntegrand k p DΦ x) ^ (1 / p) = sobolevNorm k p S DΦ := by
  rw [isInSobolev_iff] at hSob
  rw [sobolevNorm_def, sobolevIntegrand_def]
  have hint_inner : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IntegrableOn (fun x ↦ ∑ α ∈ MeasureTheory.multiIndicesLe d k, |DΦ α x i| ^ p) S volume :=
    fun i _ ↦ integrableOn_finset_sum' (MeasureTheory.multiIndicesLe d k) fun α hα ↦
      (hSob.2.2 α hα i).2
  rw [setIntegral_finset_sum' Finset.univ hint_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact setIntegral_finset_sum' (MeasureTheory.multiIndicesLe d k) fun α hα ↦
    (hSob.2.2 α hα i).2

/-- Interval enclosure `F_{Φ, k, p}(K) = ∑_{i=1}^m ∑_{|α| ≤ k} |F_{Φ, α, i}(K)|^p` of
`sobolevIntegrand` (Proposition `prop: lebesgue sobolev interval enclosure`). -/
@[expose] noncomputable def sobolevIntervalEnclosure {d m : ℕ} (k : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (F : MultiIndex d → Fin m → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (K : Fin d → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ∑ i : Fin m, ∑ α ∈ MeasureTheory.multiIndicesLe d k,
    NonemptyInterval.absRpowInterval (F α i K) p hp

lemma sobolevIntervalEnclosure_def {d m : ℕ} (k : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (F : MultiIndex d → Fin m → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) :
    sobolevIntervalEnclosure k p hp F =
      fun K ↦ ∑ i : Fin m, ∑ α ∈ MeasureTheory.multiIndicesLe d k,
        NonemptyInterval.absRpowInterval (F α i K) p hp := rfl

@[simp]
lemma sobolevIntervalEnclosure_apply {d m : ℕ} (k : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (F : MultiIndex d → Fin m → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (K : Fin d → NonemptyInterval ℝ) :
    sobolevIntervalEnclosure k p hp F K =
      ∑ i : Fin m, ∑ α ∈ MeasureTheory.multiIndicesLe d k,
        NonemptyInterval.absRpowInterval (F α i K) p hp := rfl

private lemma finset_sum_mono_interval {ι : Type*} (s : Finset ι)
    {f g : ι → NonemptyInterval ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact NonemptyInterval.add_mono_interval (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma finset_sum_mem_interval {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} {F : ι → NonemptyInterval ℝ} (h : ∀ i ∈ s, f i ∈ F i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨le_rfl, le_rfl⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

theorem isBoxInclusionMonotonicOn₁_sobolevIntervalEnclosure {d m k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {Ω : Fin d → NonemptyInterval ℝ}
    {F : MultiIndex d → Fin m → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hmono : ∀ α ∈ MeasureTheory.multiIndicesLe d k, ∀ i : Fin m,
      NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω (F α i)) :
    NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω (sobolevIntervalEnclosure k p hp F) := by
  rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
  intro K' K hK' hK hKK'
  rw [sobolevIntervalEnclosure_apply, sobolevIntervalEnclosure_apply]
  refine finset_sum_mono_interval Finset.univ fun i _ ↦
    finset_sum_mono_interval (MeasureTheory.multiIndicesLe d k) fun α hα ↦ ?_
  have hmi := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff Ω (F α i)).mp (hmono α hα i)
  exact NonemptyInterval.absRpowInterval_mono (hmi K' K hK' hK hKK') p hp

/-- **Proposition `prop: lebesgue sobolev interval enclosure`**: If each `F_{Φ, α, i}` is an
interval enclosure of `D^α Φ_i` on `Ω`, then `sobolevIntervalEnclosure k p hp F` is an interval
enclosure of `sobolevIntegrand k p DΦ` on `Ω`. -/
theorem isBoxIntervalEnclosure₁_sobolevIntervalEnclosure {d m k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {Ω : Fin d → NonemptyInterval ℝ}
    {DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ}
    {F : MultiIndex d → Fin m → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hEnc : ∀ α ∈ MeasureTheory.multiIndicesLe d k, ∀ i : Fin m,
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (fun x ↦ DΦ α x i) (F α i)) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (sobolevIntegrand k p DΦ)
      (sobolevIntervalEnclosure k p hp F) := by
  refine (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr ⟨?_, fun K hK x hx ↦ ?_⟩
  · exact isBoxInclusionMonotonicOn₁_sobolevIntervalEnclosure hp fun α hα i ↦
      ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hEnc α hα i)).1
  · rw [sobolevIntegrand_apply, sobolevIntervalEnclosure_apply]
    refine finset_sum_mem_interval Finset.univ fun i _ ↦
      finset_sum_mem_interval (MeasureTheory.multiIndicesLe d k) fun α hα ↦ ?_
    have hmi := ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hEnc α hα i)).2
    exact NonemptyInterval.absRpow_mem_absRpowInterval (hmi K hK x hx) p hp

/-- Nonemptiness of the index product `{i : Fin m} × {|α| ≤ k}` whenever `0 < m`. -/
lemma sobolevIndexProduct_nonempty {d m k : ℕ} (hm : 0 < m) :
    ((Finset.univ : Finset (Fin m)).product (MeasureTheory.multiIndicesLe d k)).Nonempty := by
  refine ⟨(⟨0, hm⟩, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [MeasureTheory.mem_multiIndicesLe, MeasureTheory.multiIndexAbs_zero]
  exact Nat.zero_le k

/-- **Proposition `prop: hölder lebesgue sobolev interval enclosure`**: If each `F_{Φ, α, i}` is a
Hölder continuous interval enclosure of `D^α Φ_i` on `Ω` with constant `C α i` and exponent
`γ α i ∈ (0, 1]`, and `1 ≤ p` and `0 < m`, then `sobolevIntervalEnclosure` is a Hölder continuous
interval enclosure of `sobolevIntegrand` with exponent `min_{α, i} γ_{α, i}`. -/
theorem isBoxHolder₁_sobolevIntervalEnclosure {d m k : ℕ} (hm : 0 < m) {p : ℝ} (hp : 1 ≤ p)
    {Ω : Fin d → NonemptyInterval ℝ}
    {DΦ : MultiIndex d → (Fin d → ℝ) → Fin m → ℝ}
    {F : MultiIndex d → Fin m → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C γ : MultiIndex d → Fin m → ℝ}
    (hEnc : ∀ α ∈ MeasureTheory.multiIndicesLe d k, ∀ i : Fin m,
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (fun x ↦ DΦ α x i) (F α i))
    (hHold : ∀ α ∈ MeasureTheory.multiIndicesLe d k, ∀ i : Fin m,
      NonemptyInterval.IsBoxHolder₁ Ω (F α i) (C α i) (γ α i)) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (sobolevIntegrand k p DΦ)
        (sobolevIntervalEnclosure k p (by linarith) F) ∧
      ∃ C_tot > 0, NonemptyInterval.IsBoxHolder₁ Ω
        (sobolevIntervalEnclosure k p (by linarith) F) C_tot
        (((Finset.univ : Finset (Fin m)).product (MeasureTheory.multiIndicesLe d k)).inf'
          (sobolevIndexProduct_nonempty hm) fun q ↦ γ q.2 q.1) := by
  refine ⟨isBoxIntervalEnclosure₁_sobolevIntervalEnclosure (by linarith) hEnc, ?_⟩
  let S : Finset (Fin m × MultiIndex d) :=
    (Finset.univ : Finset (Fin m)).product (MeasureTheory.multiIndicesLe d k)
  have hsne : S.Nonempty := sobolevIndexProduct_nonempty hm
  let G : (Fin m × MultiIndex d) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ :=
    fun q K ↦ NonemptyInterval.absRpowInterval (F q.2 q.1 K) p (by linarith)
  let C' : (Fin m × MultiIndex d) → ℝ := fun q ↦
    p * (‖F q.2 q.1 Ω‖ + 1) ^ (p - 1) * C q.2 q.1
  have hG : ∀ q ∈ S, NonemptyInterval.IsBoxHolder₁ Ω (G q) (C' q) (γ q.2 q.1) := by
    intro q hq
    have hα : q.2 ∈ MeasureTheory.multiIndicesLe d k := (Finset.mem_product.mp hq).2
    have hEnc1 := ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hEnc q.2 hα q.1)).1
    exact (hHold q.2 hα q.1).absRpowInterval hEnc1 hp
  obtain ⟨C_tot, hCpos, hSum⟩ := NonemptyInterval.IsBoxHolder₁.sum S hsne hG
  have hSum' := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hSum
  refine ⟨C_tot, hCpos, (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr
    ⟨hSum'.1, hSum'.2.1, fun K hK ↦ ?_⟩⟩
  have hsum_eq : sobolevIntervalEnclosure k p (by linarith) F K = ∑ q ∈ S, G q K := by
    rw [sobolevIntervalEnclosure_apply]
    dsimp only [S, G]
    exact (Finset.sum_product (Finset.univ : Finset (Fin m)) (MeasureTheory.multiIndicesLe d k)
      fun q ↦ (F q.2 q.1 K).absRpowInterval p (by linarith)).symm
  rw [hsum_eq]
  exact hSum'.2.2 K hK

/-! ### §3.3 Coordinate Partials, Nondivergence Differential Operator, and Energy Residuals -/

/-- Classical `i`-th partial derivative `∂_{x_i} Φ(x)` on `Fin d → ℝ`. -/
@[expose] noncomputable def coordPartial {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (i : Fin d)
    (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ Φ x (Pi.single i 1)

lemma coordPartial_def {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    coordPartial Φ i x = fderiv ℝ Φ x (Pi.single i 1) := rfl

@[simp]
lemma coordPartial_apply {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    coordPartial Φ i x = fderiv ℝ Φ x (Pi.single i 1) := rfl

/-- Classical second-order coordinate partial derivative `∂_{x_j}(∂_{x_i} Φ)(x)` on
`Fin d → ℝ`. -/
@[expose] noncomputable def coordSecondPartial {d : ℕ} (Φ : (Fin d → ℝ) → ℝ)
    (i j : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ (coordPartial Φ i) x (Pi.single j 1)

lemma coordSecondPartial_def {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (i j : Fin d) (x : Fin d → ℝ) :
    coordSecondPartial Φ i j x = fderiv ℝ (coordPartial Φ i) x (Pi.single j 1) := rfl

@[simp]
lemma coordSecondPartial_apply {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (i j : Fin d) (x : Fin d → ℝ) :
    coordSecondPartial Φ i j x = fderiv ℝ (coordPartial Φ i) x (Pi.single j 1) := rfl

/-- Bridge between `coordPartial` and `multiIndexPartialDeriv (unitMultiIndex i)`. -/
theorem coordPartial_eq_multiIndexPartialDeriv {d : ℕ} (Φ : (Fin d → ℝ) → ℝ)
    (i : Fin d) (x : Fin d → ℝ) :
    coordPartial Φ i x = multiIndexPartialDeriv (MeasureTheory.unitMultiIndex i) Φ x := by
  rw [multiIndexPartialDeriv_def, TauCeti.PDE.multiIndexPartialDerivEuc_unitMultiIndex,
    TauCeti.PDE.partialDerivEuc_apply, coordPartial_apply]
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ Φ y.ofLp) = Φ ∘ E := rfl
  rw [hfn, E.comp_right_fderiv (x := WithLp.toLp 2 x)]
  change fderiv ℝ Φ x (Pi.single i 1) =
    fderiv ℝ Φ (E (WithLp.toLp 2 x)) (E (EuclideanSpace.single i 1))
  have h1 : E (WithLp.toLp 2 x) = x := rfl
  have h2 : E (EuclideanSpace.single i (1 : ℝ)) = Pi.single i 1 := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [E]
    · simp [E, hk]
  rw [h1, h2]

/-- Symmetry of `coordSecondPartial` (`Φ_{x_i x_j} = Φ_{x_j x_i}`) for `C^2` functions. -/
theorem coordSecondPartial_comm {d : ℕ} {Φ : (Fin d → ℝ) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (i j : Fin d) (x : Fin d → ℝ) :
    coordSecondPartial Φ i j x = coordSecondPartial Φ j i x := by
  have h2 : ContDiffAt ℝ 2 Φ x := hΦ.contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [coordSecondPartial_apply, coordSecondPartial_apply]
  change fderiv ℝ (fun y ↦ fderiv ℝ Φ y (Pi.single i 1)) x (Pi.single j 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ Φ y (Pi.single j 1)) x (Pi.single i 1)
  simp only [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (h2.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Indexed family `Φ_{x_i x_j}` for `i, j ∈ {0, ..., d}` with `Φ_{x_0 x_0} = Φ`,
`Φ_{x_i x_0} = Φ_{x_0 x_i} = Φ_{x_i}`, and `Φ_{x_i x_j}` for `i, j ≥ 1` (§3.3). -/
@[expose] noncomputable def diffOpDerivativeTable {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) :
    Fin (d + 1) → Fin (d + 1) → (Fin d → ℝ) → ℝ :=
  Fin.cases
    (Fin.cases Φ fun j ↦ coordPartial Φ j)
    fun i ↦ Fin.cases (coordPartial Φ i) fun j ↦ coordSecondPartial Φ i j

@[simp]
lemma diffOpDerivativeTable_zero_zero {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) :
    diffOpDerivativeTable Φ 0 0 = Φ := rfl

@[simp]
lemma diffOpDerivativeTable_succ_zero {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (i : Fin d) :
    diffOpDerivativeTable Φ i.succ 0 = coordPartial Φ i := rfl

@[simp]
lemma diffOpDerivativeTable_zero_succ {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (j : Fin d) :
    diffOpDerivativeTable Φ 0 j.succ = coordPartial Φ j := rfl

@[simp]
lemma diffOpDerivativeTable_succ_succ {d : ℕ} (Φ : (Fin d → ℝ) → ℝ) (i j : Fin d) :
    diffOpDerivativeTable Φ i.succ j.succ = coordSecondPartial Φ i j := rfl

/-- Second-order linear partial differential operator in nondivergence form:
`𝒟Φ(x) = -∑_{i,j=1}^d a_{ij}(x) Φ_{x_i x_j}(x) + ∑_{i=1}^d b_i(x) Φ_{x_i}(x) + c(x) Φ(x)`
(Equation `eq:DiffOperator`, `main.tex:859–861`). -/
@[expose] noncomputable def diffOpNonDiv {d : ℕ}
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ)
    (Φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -(∑ i : Fin d, ∑ j : Fin d, a i j x * diffOpDerivativeTable Φ i.succ j.succ x) +
    (∑ i : Fin d, b i x * diffOpDerivativeTable Φ i.succ 0 x) +
    c x * diffOpDerivativeTable Φ 0 0 x

lemma diffOpNonDiv_def {d : ℕ}
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ)
    (Φ : (Fin d → ℝ) → ℝ) :
    diffOpNonDiv a b c Φ =
      fun x ↦ -(∑ i : Fin d, ∑ j : Fin d, a i j x * diffOpDerivativeTable Φ i.succ j.succ x) +
        (∑ i : Fin d, b i x * diffOpDerivativeTable Φ i.succ 0 x) +
        c x * diffOpDerivativeTable Φ 0 0 x := rfl

@[simp]
lemma diffOpNonDiv_apply {d : ℕ}
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ)
    (Φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    diffOpNonDiv a b c Φ x =
      -(∑ i : Fin d, ∑ j : Fin d, a i j x * diffOpDerivativeTable Φ i.succ j.succ x) +
        (∑ i : Fin d, b i x * diffOpDerivativeTable Φ i.succ 0 x) +
        c x * diffOpDerivativeTable Φ 0 0 x := rfl

theorem continuousOn_diffOpNonDiv {d : ℕ} {S : Set (Fin d → ℝ)}
    {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ}
    {Φ : (Fin d → ℝ) → ℝ}
    (ha : ∀ i j, ContinuousOn (a i j) S)
    (hb : ∀ i, ContinuousOn (b i) S)
    (hc : ContinuousOn c S)
    (hΦ : ∀ i j, ContinuousOn (diffOpDerivativeTable Φ i j) S) :
    ContinuousOn (diffOpNonDiv a b c Φ) S := by
  rw [diffOpNonDiv_def]
  refine ((ContinuousOn.neg (continuousOn_finset_sum' Finset.univ fun i _ ↦
    continuousOn_finset_sum' Finset.univ fun j _ ↦
      (ha i j).mul (hΦ i.succ j.succ))).add
    (continuousOn_finset_sum' Finset.univ fun i _ ↦
      (hb i).mul (hΦ i.succ 0))).add (hc.mul (hΦ 0 0))

/-- Interval enclosure `F_{Φ, 𝒟}(K)` of `𝒟Φ` on boxes `K`
(Proposition `prop: energy interval enclosure`, `main.tex:881`). -/
@[expose] noncomputable def diffOpIntervalEnclosure {d : ℕ}
    (A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (K : Fin d → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  -(∑ i : Fin d, ∑ j : Fin d, A i j K * F i.succ j.succ K) +
    (∑ i : Fin d, B i K * F i.succ 0 K) +
    C K * F 0 0 K

lemma diffOpIntervalEnclosure_def {d : ℕ}
    (A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) :
    diffOpIntervalEnclosure A B C F =
      fun K ↦ -(∑ i : Fin d, ∑ j : Fin d, A i j K * F i.succ j.succ K) +
        (∑ i : Fin d, B i K * F i.succ 0 K) +
        C K * F 0 0 K := rfl

@[simp]
lemma diffOpIntervalEnclosure_apply {d : ℕ}
    (A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (K : Fin d → NonemptyInterval ℝ) :
    diffOpIntervalEnclosure A B C F K =
      -(∑ i : Fin d, ∑ j : Fin d, A i j K * F i.succ j.succ K) +
        (∑ i : Fin d, B i K * F i.succ 0 K) +
        C K * F 0 0 K := rfl

private lemma neg_mono_interval {X Y : NonemptyInterval ℝ} (h : X ≤ Y) : -X ≤ -Y :=
  ⟨neg_le_neg h.2, neg_le_neg h.1⟩

private lemma neg_mem_neg_interval {x : ℝ} {X : NonemptyInterval ℝ} (hx : x ∈ X) : -x ∈ -X :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem isBoxInclusionMonotonicOn₁_diffOpIntervalEnclosure {d : ℕ}
    {Ω : Fin d → NonemptyInterval ℝ}
    {A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hmA : ∀ i j, NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω (A i j))
    (hmB : ∀ i, NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω (B i))
    (hmC : NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω C)
    (hmF : ∀ i j, NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω (F i j)) :
    NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω (diffOpIntervalEnclosure A B C F) := by
  rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
  intro K' K hK' hK hKK'
  rw [diffOpIntervalEnclosure_apply, diffOpIntervalEnclosure_apply]
  refine NonemptyInterval.add_mono_interval (NonemptyInterval.add_mono_interval ?_ ?_) ?_
  · refine neg_mono_interval (finset_sum_mono_interval Finset.univ fun i _ ↦
      finset_sum_mono_interval Finset.univ fun j _ ↦ ?_)
    have hA' := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp (hmA i j)
    have hF' := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp (hmF i.succ j.succ)
    exact NonemptyInterval.mul_mono_interval (hA' K' K hK' hK hKK') (hF' K' K hK' hK hKK')
  · refine finset_sum_mono_interval Finset.univ fun i _ ↦ ?_
    have hB' := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp (hmB i)
    have hF' := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp (hmF i.succ 0)
    exact NonemptyInterval.mul_mono_interval (hB' K' K hK' hK hKK') (hF' K' K hK' hK hKK')
  · have hC' := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp hmC
    have hF' := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp (hmF 0 0)
    exact NonemptyInterval.mul_mono_interval (hC' K' K hK' hK hKK') (hF' K' K hK' hK hKK')

/-- Intermediate differential-operator enclosure lemma supporting Propositions
`prop: energy interval enclosure` and `prop:DiffOpIntervalEnclosure`: `diffOpIntervalEnclosure`
is an interval enclosure of `diffOpNonDiv` on `Ω`. -/
theorem isBoxIntervalEnclosure₁_diffOpIntervalEnclosure {d : ℕ}
    {Ω : Fin d → NonemptyInterval ℝ}
    {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ}
    {Φ : (Fin d → ℝ) → ℝ}
    {A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hA : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hF : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (diffOpDerivativeTable Φ i j) (F i j)) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (diffOpNonDiv a b c Φ)
      (diffOpIntervalEnclosure A B C F) := by
  refine (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr ⟨?_, fun K hK x hx ↦ ?_⟩
  · exact isBoxInclusionMonotonicOn₁_diffOpIntervalEnclosure
      (fun i j ↦ ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hA i j)).1)
      (fun i ↦ ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hB i)).1)
      ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp hC).1
      (fun i j ↦ ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hF i j)).1)
  · rw [diffOpNonDiv_apply, diffOpIntervalEnclosure_apply]
    have add_mem : ∀ {r s : ℝ} {I J : NonemptyInterval ℝ}, r ∈ I → s ∈ J → r + s ∈ I + J :=
      fun {r s I J} hr hs ↦ ⟨add_le_add hr.1 hs.1, add_le_add hr.2 hs.2⟩
    refine add_mem (add_mem ?_ ?_) ?_
    · refine neg_mem_neg_interval (finset_sum_mem_interval Finset.univ fun i _ ↦
        finset_sum_mem_interval Finset.univ fun j _ ↦ ?_)
      have hA' := ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hA i j)).2
      have hF' := ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hF i.succ j.succ)).2
      exact NonemptyInterval.mem_mul_of_mem (hA' K hK x hx) (hF' K hK x hx)
    · refine finset_sum_mem_interval Finset.univ fun i _ ↦ ?_
      have hB' := ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hB i)).2
      have hF' := ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hF i.succ 0)).2
      exact NonemptyInterval.mem_mul_of_mem (hB' K hK x hx) (hF' K hK x hx)
    · have hC' := ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp hC).2
      have hF' := ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hF 0 0)).2
      exact NonemptyInterval.mem_mul_of_mem (hC' K hK x hx) (hF' K hK x hx)

/-- **Proposition `prop:DiffOpIntervalEnclosure`**: If coefficient and partial-derivative interval
enclosures are Hölder continuous on `Ω`, then `diffOpIntervalEnclosure` is a Hölder continuous
interval enclosure of `diffOpNonDiv`. -/
theorem isBoxHolder₁_diffOpIntervalEnclosure {d : ℕ}
    {Ω : Fin d → NonemptyInterval ℝ}
    {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ}
    {Φ : (Fin d → ℝ) → ℝ}
    {A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {CA γA : Fin d → Fin d → ℝ}
    {CB γB : Fin d → ℝ}
    {CC γC : ℝ}
    {CF γF : Fin (d + 1) → Fin (d + 1) → ℝ}
    (hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hF_enc : ∀ i j,
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (diffOpDerivativeTable Φ i j) (F i j))
    (hA_hold : ∀ i j, NonemptyInterval.IsBoxHolder₁ Ω (A i j) (CA i j) (γA i j))
    (hB_hold : ∀ i, NonemptyInterval.IsBoxHolder₁ Ω (B i) (CB i) (γB i))
    (hC_hold : NonemptyInterval.IsBoxHolder₁ Ω C CC γC)
    (hF_hold : ∀ i j, NonemptyInterval.IsBoxHolder₁ Ω (F i j) (CF i j) (γF i j)) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (diffOpNonDiv a b c Φ)
        (diffOpIntervalEnclosure A B C F) ∧
      ∃ C_op > 0, ∃ γ_op ∈ Ioc 0 1,
        NonemptyInterval.IsBoxHolder₁ Ω (diffOpIntervalEnclosure A B C F) C_op γ_op := by
  refine ⟨isBoxIntervalEnclosure₁_diffOpIntervalEnclosure hA_enc hB_enc hC_enc hF_enc, ?_⟩
  have hterm2 : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)),
      ∃ Cp > 0, NonemptyInterval.IsBoxHolder₁ Ω
        (fun K ↦ A p.1 p.2 K * F p.1.succ p.2.succ K) Cp
        (min (γA p.1 p.2) (γF p.1.succ p.2.succ)) := fun p _ ↦
    NonemptyInterval.IsBoxHolder₁.mul
      ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hA_enc p.1 p.2)).1
      ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hF_enc p.1.succ p.2.succ)).1
      (hA_hold p.1 p.2) (hF_hold p.1.succ p.2.succ)
  choose Cp2 hCp2pos hCp2 using fun p ↦ hterm2 p (Finset.mem_univ p)
  obtain ⟨C2, _, γ2, _, hS2⟩ := isBoxHolder₁_sum_any (Finset.univ : Finset (Fin d × Fin d))
    fun p _ ↦ hCp2 p
  have hS2' : NonemptyInterval.IsBoxHolder₁ Ω
      (fun K ↦ -(∑ i : Fin d, ∑ j : Fin d, A i j K * F i.succ j.succ K)) C2 γ2 := by
    have hneg := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hS2.neg
    refine (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mpr ⟨hneg.1, hneg.2.1, fun K hK ↦ ?_⟩
    have hsum_eq : (∑ i : Fin d, ∑ j : Fin d, A i j K * F i.succ j.succ K) =
        ∑ p : Fin d × Fin d, A p.1 p.2 K * F p.1.succ p.2.succ K := by
      rw [← Fintype.sum_prod_type']
    simpa [hsum_eq] using hneg.2.2 K hK
  have hterm1 : ∀ i : Fin d,
      ∃ Ci > 0, NonemptyInterval.IsBoxHolder₁ Ω
        (fun K ↦ B i K * F i.succ 0 K) Ci (min (γB i) (γF i.succ 0)) := fun i ↦
    NonemptyInterval.IsBoxHolder₁.mul
      ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hB_enc i)).1
      ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hF_enc i.succ 0)).1
      (hB_hold i) (hF_hold i.succ 0)
  choose Cp1 hCp1pos hCp1 using hterm1
  obtain ⟨C1, _, γ1, _, hS1⟩ := isBoxHolder₁_sum_any (Finset.univ : Finset (Fin d))
    fun i _ ↦ hCp1 i
  obtain ⟨C0, _, hS0⟩ := NonemptyInterval.IsBoxHolder₁.mul
    ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp hC_enc).1
    ((NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp (hF_enc 0 0)).1
    hC_hold (hF_hold 0 0)
  obtain ⟨C12, _, hS12⟩ := hS2'.add hS1
  obtain ⟨C_tot, hC_tot_pos, hS_tot⟩ := hS12.add hS0
  have hS_tot' := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hS_tot
  refine ⟨C_tot, hC_tot_pos, min (min γ2 γ1) (min γC (γF 0 0)), hS_tot'.2.1, ?_⟩
  simpa [diffOpIntervalEnclosure_def] using hS_tot

/-- PDE residual integrand `r_{Φ, p}(x) = |𝒟Φ(x) - g(x)|^p`
(Propositions `prop: energy integrand` and `prop: hölder energy`). -/
@[expose] noncomputable def energyResidual {d : ℕ}
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ)
    (Φ : (Fin d → ℝ) → ℝ)
    (g : (Fin d → ℝ) → ℝ) (p : ℝ) (x : Fin d → ℝ) : ℝ :=
  |diffOpNonDiv a b c Φ x - g x| ^ p

lemma energyResidual_def {d : ℕ}
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ)
    (Φ : (Fin d → ℝ) → ℝ)
    (g : (Fin d → ℝ) → ℝ) (p : ℝ) :
    energyResidual a b c Φ g p = fun x ↦ |diffOpNonDiv a b c Φ x - g x| ^ p := rfl

@[simp]
lemma energyResidual_apply {d : ℕ}
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ)
    (Φ : (Fin d → ℝ) → ℝ)
    (g : (Fin d → ℝ) → ℝ) (p : ℝ) (x : Fin d → ℝ) :
    energyResidual a b c Φ g p x = |diffOpNonDiv a b c Φ x - g x| ^ p := rfl

theorem continuousOn_energyResidual {d : ℕ} {S : Set (Fin d → ℝ)} {p : ℝ} (hp : 0 ≤ p)
    {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ}
    {Φ g : (Fin d → ℝ) → ℝ}
    (ha : ∀ i j, ContinuousOn (a i j) S)
    (hb : ∀ i, ContinuousOn (b i) S)
    (hc : ContinuousOn c S)
    (hg : ContinuousOn g S)
    (hΦ : ∀ i j, ContinuousOn (diffOpDerivativeTable Φ i j) S) :
    ContinuousOn (energyResidual a b c Φ g p) S := by
  rw [energyResidual_def]
  have hsub : ContinuousOn (fun x ↦ diffOpNonDiv a b c Φ x - g x) S :=
    (continuousOn_diffOpNonDiv ha hb hc hΦ).sub hg
  intro x hx
  exact ContinuousWithinAt.rpow_const (hsub x hx).abs (.inr hp)

/-- Integrability of `energyResidual` when `𝒟Φ - g ∈ L^p(S; ℝ)`
(Proposition `prop: energy integrand`, `main.tex:864–874`). -/
theorem integrableOn_energyResidual {d : ℕ} {p : ℝ} {S : Set (Fin d → ℝ)}
    {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ}
    {Φ g : (Fin d → ℝ) → ℝ}
    (hLp : IsInSobolev 0 p S (fun x (_ : Fin 1) ↦ diffOpNonDiv a b c Φ x - g x)
      (fun _ x _ ↦ diffOpNonDiv a b c Φ x - g x)) :
    IntegrableOn (energyResidual a b c Φ g p) S volume := by
  rw [isInSobolev_iff] at hLp
  have h0 : (0 : MultiIndex d) ∈ MeasureTheory.multiIndicesLe d 0 := by
    rw [MeasureTheory.mem_multiIndicesLe, MeasureTheory.multiIndexAbs_zero]
  simpa [energyResidual_def] using (hLp.2.2 0 h0 0).2

/-- **Proposition `prop: energy integrand`** (`main.tex:864–874`):
`(∫_S r_{Φ, p}(x) dx)^{1/p} = ‖𝒟Φ - g‖_{L^p(S; ℝ)}`. -/
theorem integral_energyResidual_rpow {d : ℕ} (p : ℝ) (S : Set (Fin d → ℝ))
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ)
    (c : (Fin d → ℝ) → ℝ)
    (Φ g : (Fin d → ℝ) → ℝ) :
    (∫ x in S, energyResidual a b c Φ g p x) ^ (1 / p) =
      lebesgueNorm p S (fun x (_ : Fin 1) ↦ diffOpNonDiv a b c Φ x - g x) := by
  rw [lebesgueNorm_def, Fintype.sum_unique]
  simp only [energyResidual_apply]

/-- Interval enclosure `R_{Φ, p}(K) = |F_{Φ, 𝒟}(K) - G(K)|^p` of `energyResidual`
(Propositions `prop: energy interval enclosure` and `prop: hölder energy`, `main.tex:919`). -/
@[expose] noncomputable def energyResidualIntervalEnclosure {d : ℕ}
    (A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) (K : Fin d → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  NonemptyInterval.absRpowInterval (diffOpIntervalEnclosure A B C F K - G K) p hp

lemma energyResidualIntervalEnclosure_def {d : ℕ}
    (A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) :
    energyResidualIntervalEnclosure A B C F G p hp =
      fun K ↦ NonemptyInterval.absRpowInterval (diffOpIntervalEnclosure A B C F K - G K) p hp := rfl

@[simp]
lemma energyResidualIntervalEnclosure_apply {d : ℕ}
    (A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ)
    (p : ℝ) (hp : 0 ≤ p) (K : Fin d → NonemptyInterval ℝ) :
    energyResidualIntervalEnclosure A B C F G p hp K =
      NonemptyInterval.absRpowInterval (diffOpIntervalEnclosure A B C F K - G K) p hp := rfl

/-- **Proposition `prop: energy interval enclosure`** (`main.tex:878–890`): If `0 ≤ p` and
`A, B, C, F, G` are interval enclosures of `a, b, c, diffOpDerivativeTable Φ, g` on `Ω`, then
`R_{Φ, p}` is an interval enclosure of `r_{Φ, p}(x) = |𝒟Φ(x) - g(x)|^p` on `Ω`. -/
theorem isBoxIntervalEnclosure₁_energyResidualIntervalEnclosure {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {Ω : Fin d → NonemptyInterval ℝ}
    {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ}
    {Φ g : (Fin d → ℝ) → ℝ}
    {A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hA : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hF : ∀ i j,
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (diffOpDerivativeTable Φ i j) (F i j))
    (hG : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (energyResidual a b c Φ g p)
      (energyResidualIntervalEnclosure A B C F G p hp) := by
  have hOpEnc := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp
    (isBoxIntervalEnclosure₁_diffOpIntervalEnclosure hA hB hC hF)
  have hG' := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp hG
  refine (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mpr ⟨?_, fun K hK x hx ↦ ?_⟩
  · rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
    intro K' K hK' hK hKK'
    have hmOp := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp hOpEnc.1
    have hmG := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp hG'.1
    exact NonemptyInterval.absRpowInterval_mono
      (NonemptyInterval.sub_mono_interval (hmOp K' K hK' hK hKK') (hmG K' K hK' hK hKK')) p hp
  · rw [energyResidual_apply, energyResidualIntervalEnclosure_apply]
    have h1 := hOpEnc.2 K hK x hx
    have h2 := hG'.2 K hK x hx
    have hsub : diffOpNonDiv a b c Φ x - g x ∈ diffOpIntervalEnclosure A B C F K - G K :=
      ⟨sub_le_sub h1.1 h2.2, sub_le_sub h1.2 h2.1⟩
    exact NonemptyInterval.absRpow_mem_absRpowInterval hsub p hp

/-- **Proposition `prop: hölder energy`**: If `1 ≤ p` and all derivative, coefficient, and
source enclosures are Hölder continuous interval enclosures on `Ω`, then `R_{Φ, p}` is a Hölder
continuous interval enclosure of `r_{Φ, p}(x) = |𝒟Φ(x) - g(x)|^p`. -/
theorem isBoxIntervalEnclosure₁_and_holder_energyResidual {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {Ω : Fin d → NonemptyInterval ℝ}
    {a : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {b : Fin d → (Fin d → ℝ) → ℝ}
    {c : (Fin d → ℝ) → ℝ}
    {Φ g : (Fin d → ℝ) → ℝ}
    {A : Fin d → Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {B : Fin d → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {F : Fin (d + 1) → Fin (d + 1) → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {G : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {CA γA : Fin d → Fin d → ℝ}
    {CB γB : Fin d → ℝ}
    {CC γC CG γG : ℝ}
    {CF γF : Fin (d + 1) → Fin (d + 1) → ℝ}
    (hA_enc : ∀ i j, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (a i j) (A i j))
    (hB_enc : ∀ i, NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (b i) (B i))
    (hC_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω c C)
    (hF_enc : ∀ i j,
      NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (diffOpDerivativeTable Φ i j) (F i j))
    (hG_enc : NonemptyInterval.IsBoxIntervalEnclosure₁ Ω g G)
    (hA_hold : ∀ i j, NonemptyInterval.IsBoxHolder₁ Ω (A i j) (CA i j) (γA i j))
    (hB_hold : ∀ i, NonemptyInterval.IsBoxHolder₁ Ω (B i) (CB i) (γB i))
    (hC_hold : NonemptyInterval.IsBoxHolder₁ Ω C CC γC)
    (hF_hold : ∀ i j, NonemptyInterval.IsBoxHolder₁ Ω (F i j) (CF i j) (γF i j))
    (hG_hold : NonemptyInterval.IsBoxHolder₁ Ω G CG γG) :
    NonemptyInterval.IsBoxIntervalEnclosure₁ Ω (energyResidual a b c Φ g p)
        (energyResidualIntervalEnclosure A B C F G p (by linarith)) ∧
      ∃ C_res > 0, ∃ γ_res ∈ Ioc 0 1,
        NonemptyInterval.IsBoxHolder₁ Ω
          (energyResidualIntervalEnclosure A B C F G p (by linarith)) C_res γ_res := by
  obtain ⟨hOpEnc, Cop, _, γop, _, hOpHold⟩ := isBoxHolder₁_diffOpIntervalEnclosure
    hA_enc hB_enc hC_enc hF_enc hA_hold hB_hold hC_hold hF_hold
  have hOpEnc' := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp hOpEnc
  have hG_enc' := (NonemptyInterval.isBoxIntervalEnclosure₁_iff _ _ _).mp hG_enc
  have hSubMono : NonemptyInterval.IsBoxInclusionMonotonicOn₁ Ω
      (fun K ↦ diffOpIntervalEnclosure A B C F K - G K) := by
    rw [NonemptyInterval.isBoxInclusionMonotonicOn₁_iff]
    intro K' K hK' hK hKK'
    have hmOp := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp hOpEnc'.1
    have hmG := (NonemptyInterval.isBoxInclusionMonotonicOn₁_iff _ _).mp hG_enc'.1
    exact NonemptyInterval.sub_mono_interval (hmOp K' K hK' hK hKK') (hmG K' K hK' hK hKK')
  have hEncRes := isBoxIntervalEnclosure₁_energyResidualIntervalEnclosure (p := p) (by linarith)
    hA_enc hB_enc hC_enc hF_enc hG_enc
  obtain ⟨Csub, _, hSubHold⟩ := hOpHold.sub hG_hold
  have hPowHold := hSubHold.absRpowInterval hSubMono hp
  have hPowHold' := (NonemptyInterval.isBoxHolder₁_iff _ _ _ _).mp hPowHold
  refine ⟨hEncRes, _, hPowHold'.1, _, hPowHold'.2.1, ?_⟩
  simpa [energyResidualIntervalEnclosure_def] using hPowHold

end Papers.arxiv_2603_06431

end
