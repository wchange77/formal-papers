module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyi Zheng, Ying Jin, "Online Selective
   Conformal Prediction with Asymmetric Rules: A Permutation Test Approach", arXiv:2602.10018
   (v1), https://arxiv.org/abs/2602.10018v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2602_10018.PEMICore

/-!
# PEMI Extensions: Offline Data, Selection Taxonomies, FCR Control, and Multiple Test Samples

Formalizes the three theoretical generalizations of PErmutation-based Mondrian Conformal
Inference (PEMI) from Sections 2.4–2.6 and Appendix Sections B.2–B.4 of `arXiv:2602.10018v1`:

1. **Incorporating offline data (Section 2.4, Appendix B.2)**: `offlineOnlineData`,
   `isGroupInvariantLaw_offlineOnline`, `liftOfflineSelectionRule`, `pemiOfflinePValueMC`,
   `pemiOfflineRandPValueMC`, `pemiOfflineSetMC`, `pemiOfflineRandSetMC`, `thm_offline_scc`,
   `thm_offline_scc_rand`, and `offline_onlineFixing_perm_preserves_history`.
2. **General selection taxonomies and FCR control (Section 2.5, Appendix B.3)**:
   `selectionTrajectory`, `taxonomySelect`, `pemiTaxRefMC`, `pemiTaxPValueMC`, `pemiTaxSetMC`,
   `thm_taxonomy_scc`, `pemiStrongSetMC`, `pemiStrongCov`, `lemma_strong_scc`,
   `falseCoverageRate`, `StrongSCC`, `FutureSelectionCondIndep`, `thm_fcr_abstract`, `thm_fcr`.
3. **Generalization to multiple test samples (Section 2.6, Appendix B.4)**:
   `multiCalibTestEmbed`, `multiSelAt`, `pemiMultiRefMC`, `pemiMultiPValueMC`, `pemiMultiSetMC`,
   `thm_most_general_scc`, `jointMultiObs`, and `thm_most_general_scc_of_joint_exchangeable`.

## Source correspondence

- Section 2.4 (`method.tex`) and Appendix B.2
  (`appendix.tex`).
- Section 2.5 (`method.tex`) and Appendix B.3 (`appendix.tex`).
- Section 2.6 (`method.tex`) and Appendix B.4
  (`appendix.tex`).

## Formalization Notes

None in this module; statement discrepancies in other sections are documented in
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_10018

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-! ### Shared finite-index Monte Carlo PEMI coverage helpers -/

section FiniteIndexMCHelpers

private lemma isProbMap {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) [IsProbabilityMeasure μ] {f : Ω₁ → Ω₂} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma map_domMulAct_uniformOn {ι : Type*} [Finite ι]
    [MeasurableSpace (Equiv.Perm ι)] [DiscreteMeasurableSpace (Equiv.Perm ι)]
    [MeasurableSpace (DomMulAct (Equiv.Perm ι))]
    [DiscreteMeasurableSpace (DomMulAct (Equiv.Perm ι))] (M : ℕ) :
    (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm ι))).map
        (fun πs : Fin M → Equiv.Perm ι ↦ fun m ↦ DomMulAct.mk (πs m)) =
      Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm ι))) := by
  let _ := Classical.decEq ι; have : Fintype ι := Fintype.ofFinite ι
  rw [pi_uniformOn_univ_eq M, pi_uniformOn_univ_eq M]
  exact (Equiv.piCongrRight fun _ : Fin M ↦ DomMulAct.mk).map_uniformOn_univ

private lemma cond_map_preimage {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ : Measure Ω₁) {f : Ω₁ → Ω₂} (hf : Measurable f) {S : Set Ω₂} (hS : MeasurableSet S) :
    ((μ[|f ⁻¹' S]).map f) = (μ.map f)[|S] := by
  ext A hA; rw [Measure.map_apply hf hA, ProbabilityTheory.cond_apply (hf hS),
    ProbabilityTheory.cond_apply hS, Measure.map_apply hf hS,
    Measure.map_apply hf (hS.inter hA), Set.preimage_inter]

private lemma cond_selMCPValue_gt_ge {ι α : Type*} [Finite ι]
    [MeasurableSpace (Equiv.Perm ι)] [DiscreteMeasurableSpace (Equiv.Perm ι)]
    [MeasurableSpace α] [MulAction (DomMulAct (Equiv.Perm ι)) α]
    [MeasurableConstSMul (DomMulAct (Equiv.Perm ι)) α] {M : ℕ} {P : Measure α}
    [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm ι)) P)
    {sel : α → Bool} (hsel : Measurable sel) {V : α → ℝ} (hV : Measurable V)
    {lvl : ℝ} (hlvl : 0 ≤ lvl) (hpos : P {x : α | sel x = true} ≠ 0) :
    1 - lvl ≤ ((P.prod (Measure.pi fun _ : Fin M ↦
        uniformOn (Set.univ : Set (Equiv.Perm ι))))[|{p | sel p.1 = true}]).real
      {p | lvl < selMCPValue sel V p.1 fun m ↦ DomMulAct.mk (p.2 m)} := by
  let _ := Classical.decEq ι; have : Fintype ι := Fintype.ofFinite ι
  let _ : MeasurableSpace (DomMulAct (Equiv.Perm ι)) := ⊤
  have : DiscreteMeasurableSpace (DomMulAct (Equiv.Perm ι)) := ⟨fun _ ↦ trivial⟩
  let Qp := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm ι))
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm ι))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure Qp := Measure.pi.instIsProbabilityMeasure _
  let φ := Prod.map (id : α → α) (fun πs : Fin M → Equiv.Perm ι ↦ fun m ↦ DomMulAct.mk (πs m))
  have hφ : Measurable φ := measurable_id.prodMap .of_discrete
  let Sp := {p : α × (Fin M → Equiv.Perm ι) | sel p.1 = true}
  let Sa := {q : α × (Fin M → DomMulAct (Equiv.Perm ι)) | sel q.1 = true}
  have hSa : MeasurableSet Sa := (hsel.comp measurable_fst) (measurableSet_singleton true)
  have hSp : Sp = φ ⁻¹' Sa := by ext ⟨x, πs⟩; simp [Sp, Sa, φ]
  have hSp0 : (P.prod Qp) Sp ≠ 0 := by
    rw [show Sp = {x : α | sel x = true} ×ˢ Set.univ by ext ⟨x, πs⟩; simp [Sp],
      Measure.prod_prod, measure_univ, mul_one]; exact hpos
  have : IsProbabilityMeasure ((P.prod Qp)[|Sp]) := cond_isProbabilityMeasure hSp0
  let E := {p : α × (Fin M → Equiv.Perm ι) |
    lvl < selMCPValue sel V p.1 fun m ↦ DomMulAct.mk (p.2 m)}
  let Ea := {q : α × (Fin M → DomMulAct (Equiv.Perm ι)) | selMCPValue sel V q.1 q.2 ≤ lvl}
  have hEa : MeasurableSet Ea :=
    measurableSet_le (measurable_selMCPValue hsel hV) measurable_const
  have hEc : Eᶜ = φ ⁻¹' Ea := by ext ⟨x, πs⟩; simp [E, Ea, φ]
  have hle : ((P.prod Qp)[|Sp]).real Eᶜ ≤ lvl := by
    rw [hEc, Measure.real, ← Measure.map_apply hφ hEa, hSp, cond_map_preimage (P.prod Qp) hφ hSa,
      ← Measure.map_prod_map P Qp measurable_id .of_discrete, Measure.map_id,
      map_domMulAct_uniformOn, ← Measure.real]
    exact cond_measureReal_prod_selMCPValue_le hP hsel hV hlvl hpos
  have hE : MeasurableSet E := by rw [← compl_compl E, hEc]; exact hφ hEa.compl
  have := probReal_add_probReal_compl (μ := (P.prod Qp)[|Sp]) hE; linarith

private lemma cond_pemiDetSetMC_ge {ι 𝒳 𝒴 : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace (Equiv.Perm ι)] [DiscreteMeasurableSpace (Equiv.Perm ι)]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {M : ℕ} {P : Measure (ι → 𝒳 × 𝒴)}
    [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm ι)) P)
    {sel : (ι → 𝒳 × 𝒴) → Bool} (hsel : Measurable sel) {V : (ι → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    (i₀ : ι) {α : ℝ} (hα : 0 ≤ α) (hpos : P {z : ι → 𝒳 × 𝒴 | sel z = true} ≠ 0) :
    1 - α ≤ ((P.prod (Measure.pi fun _ : Fin M ↦
        uniformOn (Set.univ : Set (Equiv.Perm ι))))[|{p | sel p.1 = true}]).real
      {p | (p.1 i₀).2 ∈ pemiDetSetMC sel V i₀ p.1 p.2 α} := by
  convert cond_selMCPValue_gt_ge hP hsel hV hα hpos using 3
  ext ⟨z, πs⟩; exact mem_pemiDetSetMC_true_label sel V i₀ z πs α

private lemma cond_pemiRandSetMC_eq {ι 𝒳 𝒴 : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace (Equiv.Perm ι)] [DiscreteMeasurableSpace (Equiv.Perm ι)]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {M : ℕ} {P : Measure (ι → 𝒳 × 𝒴)}
    [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm ι)) P)
    {sel : (ι → 𝒳 × 𝒴) → Bool} (hsel : Measurable sel) {V : (ι → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    (i₀ : ι) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hpos : P {z : ι → 𝒳 × 𝒴 | sel z = true} ≠ 0) :
    (((P.prod (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm ι)))).prod
        (TauCeti.Probability.uniformMeasure 0 1))[|
          {q : ((ι → 𝒳 × 𝒴) × (Fin M → Equiv.Perm ι)) × ℝ | sel q.1.1 = true}]).real
        {q : ((ι → 𝒳 × 𝒴) × (Fin M → Equiv.Perm ι)) × ℝ |
          (q.1.1 i₀).2 ∈ pemiRandSetMC sel V i₀ q.1.1 q.1.2 q.2 α} = 1 - α := by
  have : Fintype ι := Fintype.ofFinite ι; let _ : MeasurableSpace (DomMulAct (Equiv.Perm ι)) := ⊤
  have : DiscreteMeasurableSpace (DomMulAct (Equiv.Perm ι)) := ⟨fun _ ↦ trivial⟩
  let Qp := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm ι))
  let U := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm ι))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure Qp := Measure.pi.instIsProbabilityMeasure _
  let φ := Prod.map (Prod.map (id : (ι → 𝒳 × 𝒴) → _)
    (fun πs : Fin M → Equiv.Perm ι ↦ fun m ↦ DomMulAct.mk (πs m))) (id : ℝ → ℝ)
  have hφ : Measurable φ := (measurable_id.prodMap .of_discrete).prodMap measurable_id
  let Sp := {q : ((ι → 𝒳 × 𝒴) × (Fin M → Equiv.Perm ι)) × ℝ | sel q.1.1 = true}
  let Sa := {q : ((ι → 𝒳 × 𝒴) × (Fin M → DomMulAct (Equiv.Perm ι))) × ℝ | sel q.1.1 = true}
  have hSa : MeasurableSet Sa :=
    ((hsel.comp measurable_fst).comp measurable_fst) (measurableSet_singleton true)
  have hSp : Sp = φ ⁻¹' Sa := by ext ⟨⟨z, πs⟩, u⟩; simp [Sp, Sa, φ]
  have hSp0 : ((P.prod Qp).prod U) Sp ≠ 0 := by
    rw [show Sp = ({z : ι → 𝒳 × 𝒴 | sel z = true} ×ˢ Set.univ) ×ˢ Set.univ by
      ext ⟨⟨z, πs⟩, u⟩; simp [Sp], Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, mul_one]; exact hpos
  have : IsProbabilityMeasure (((P.prod Qp).prod U)[|Sp]) := cond_isProbabilityMeasure hSp0
  let E := {q : ((ι → 𝒳 × 𝒴) × (Fin M → Equiv.Perm ι)) × ℝ |
    (q.1.1 i₀).2 ∈ pemiRandSetMC sel V i₀ q.1.1 q.1.2 q.2 α}
  let Ea := {q : ((ι → 𝒳 × 𝒴) × (Fin M → DomMulAct (Equiv.Perm ι))) × ℝ |
    selMCRandPValue sel V q.1.1 q.1.2 q.2 ≤ α}
  have hEa : MeasurableSet Ea :=
    measurableSet_le (measurable_selMCRandPValue hsel hV) measurable_const
  have hEc : Eᶜ = φ ⁻¹' Ea := by
    ext ⟨⟨z, πs⟩, u⟩; simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq,
      mem_pemiRandSetMC_true_label, not_lt, Set.mem_preimage, Ea, φ, Prod.map_apply, id_eq]
  have heq : (((P.prod Qp).prod U)[|Sp]).real Eᶜ = α := by
    rw [hEc, Measure.real, ← Measure.map_apply hφ hEa, hSp,
      cond_map_preimage ((P.prod Qp).prod U) hφ hSa,
      ← Measure.map_prod_map (P.prod Qp) U (measurable_id.prodMap .of_discrete) measurable_id,
      ← Measure.map_prod_map P Qp measurable_id .of_discrete, Measure.map_id, Measure.map_id,
      map_domMulAct_uniformOn, ← Measure.real]
    exact cond_measureReal_prod_selMCRandPValue_eq hP hsel hV hα0 hα1 hpos
  have hE : MeasurableSet E := by rw [← compl_compl E, hEc]; exact hφ hEa.compl
  have := probReal_add_probReal_compl (μ := ((P.prod Qp).prod U)[|Sp]) hE; linarith

end FiniteIndexMCHelpers

/-! ### Section 2.4: Incorporating Offline Data -/

section OfflineData

/-- Pack `n_off` offline observations `Z 0, ..., Z (n_off - 1)` and `n + 1` online observations
`Z n_off, ..., Z (n_off + n)` onto `Fin n_off ⊕ Fin (n + 1)`, with `Sum.inr (Fin.last n)`
marking the online test index. -/
def offlineOnlineData {Ω 𝒳 𝒴 : Type*} (Z : ℕ → Ω → 𝒳 × 𝒴) (n_off n : ℕ) (ω : Ω) :
    Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴 :=
  Sum.elim (fun i : Fin n_off ↦ Z i.val ω) (fun j : Fin (n + 1) ↦ Z (n_off + j.val) ω)

theorem offlineOnlineData_def {Ω 𝒳 𝒴 : Type*} (Z : ℕ → Ω → 𝒳 × 𝒴) (n_off n : ℕ) (ω : Ω) :
    offlineOnlineData Z n_off n ω =
      Sum.elim (fun i : Fin n_off ↦ Z i.val ω) (fun j : Fin (n + 1) ↦ Z (n_off + j.val) ω) := by
  rfl

@[simp] theorem offlineOnlineData_inl {Ω 𝒳 𝒴 : Type*} (Z : ℕ → Ω → 𝒳 × 𝒴) (n_off n : ℕ) (ω : Ω)
    (i : Fin n_off) : offlineOnlineData Z n_off n ω (Sum.inl i) = Z i.val ω := by rfl

@[simp] theorem offlineOnlineData_inr {Ω 𝒳 𝒴 : Type*} (Z : ℕ → Ω → 𝒳 × 𝒴) (n_off n : ℕ) (ω : Ω)
    (j : Fin (n + 1)) : offlineOnlineData Z n_off n ω (Sum.inr j) = Z (n_off + j.val) ω := by rfl

/-- Measurability of `offlineOnlineData`. -/
theorem measurable_offlineOnlineData {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {Z : ℕ → Ω → 𝒳 × 𝒴} {n_off n : ℕ}
    (hZ : ∀ k : Fin (n_off + (n + 1)), Measurable (Z k.val)) :
    Measurable (offlineOnlineData Z n_off n) :=
  measurable_pi_iff.2 fun idx ↦ idx.casesOn (fun i ↦ hZ (Fin.castAdd (n + 1) i))
    (fun j ↦ hZ (Fin.natAdd n_off j))

/-- Under finite exchangeability of the combined `n_off + (n + 1)` offline and online
observations, `μ.map (offlineOnlineData Z n_off n)` is invariant under
`DomMulAct (Equiv.Perm (Fin n_off ⊕ Fin (n + 1)))`. -/
theorem isGroupInvariantLaw_offlineOnline {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {μ : Measure Ω} {Z : ℕ → Ω → 𝒳 × 𝒴}
    {n_off n : ℕ} (hexch : TauCeti.Probability.ExchangeableAt μ Z (n_off + (n + 1)))
    (hZ : ∀ k : Fin (n_off + (n + 1)), Measurable (Z k.val)) :
    IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))))
      (μ.map (offlineOnlineData Z n_off n)) := by
  let e : Fin n_off ⊕ Fin (n + 1) ≃ Fin (n_off + (n + 1)) := finSumFinEquiv
  let Φ : (Fin (n_off + (n + 1)) → 𝒳 × 𝒴) → (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) :=
    fun x idx ↦ x (e idx)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun idx ↦ measurable_pi_apply (e idx)
  have hcomp : offlineOnlineData Z n_off n =
      Φ ∘ fun ω (k : Fin (n_off + (n + 1))) ↦ Z k.val ω := by
    funext ω idx; rcases idx with i | j <;> simp [Φ, e]
  have hpre_inv := isGroupInvariantLaw_domMulAct_prefixLaw hexch fun k ↦ (hZ k).aemeasurable
  have hmap_eq : μ.map (offlineOnlineData Z n_off n) =
      (TauCeti.Probability.prefixLaw μ Z (n_off + (n + 1))).map Φ := by
    rw [hcomp, ← Measure.map_map hΦ (measurable_pi_iff.2 fun k ↦ hZ k),
      TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  intro g
  let π : Equiv.Perm (Fin n_off ⊕ Fin (n + 1)) := DomMulAct.mk.symm g
  let σ : Equiv.Perm (Fin (n_off + (n + 1))) := e.permCongr π
  have hcomm : (fun z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴 ↦ g • z) ∘ Φ =
      Φ ∘ (fun x : Fin (n_off + (n + 1)) → 𝒳 × 𝒴 ↦ DomMulAct.mk σ • x) := by
    funext x idx; change x (e (π idx)) = x (σ (e idx)); simp [σ, Equiv.permCongr_apply]
  rw [hmap_eq, Measure.map_map (measurable_const_smul g) hΦ, hcomm,
    ← Measure.map_map hΦ (measurable_const_smul (DomMulAct.mk σ)), hpre_inv (DomMulAct.mk σ)]

/-- Lift an offline-plus-online selection rule `S` to `Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴`. -/
def liftOfflineSelectionRule {𝒳 𝒴 : Type*} {n_off n : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) : Bool :=
  S (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j.castSucc)) (z (Sum.inr (Fin.last n))).1

theorem liftOfflineSelectionRule_def {𝒳 𝒴 : Type*} {n_off n : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) : liftOfflineSelectionRule S z =
      S (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j.castSucc))
        (z (Sum.inr (Fin.last n))).1 := by rfl

theorem measurable_liftOfflineSelectionRule {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {n_off n : ℕ}
    {S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : Measurable fun p : (Fin n_off → 𝒳 × 𝒴) × (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ S p.1 p.2.1 p.2.2) :
    Measurable (liftOfflineSelectionRule S) := by
  rw [show liftOfflineSelectionRule S = fun z ↦
      S (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j.castSucc)) (z (Sum.inr (Fin.last n))).1 from
    funext fun z ↦ liftOfflineSelectionRule_def S z]
  have hg : Measurable fun z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴 ↦
      (fun i : Fin n_off ↦ z (Sum.inl i), fun j : Fin n ↦ z (Sum.inr j.castSucc),
        (z (Sum.inr (Fin.last n))).1) :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      ((measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Sum.inr j.castSucc)).prodMk
        (measurable_fst.comp (measurable_pi_apply (Sum.inr (Fin.last n)))))
  exact hS.comp hg

/-- Deterministic Monte Carlo PEMI $p$-value incorporating offline data
(`eq: rand dtm offline pvalue`). -/
noncomputable def pemiOfflinePValueMC {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) : ℝ :=
  pemiPValueMC (liftOfflineSelectionRule S) V (Sum.inr (Fin.last n)) z y πs

/-- Randomized Monte Carlo PEMI $p$-value incorporating offline data (`method.tex:207`). -/
noncomputable def pemiOfflineRandPValueMC {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (u : ℝ) : ℝ :=
  pemiRandPValueMC (liftOfflineSelectionRule S) V (Sum.inr (Fin.last n)) z y πs u

/-- Deterministic Monte Carlo PEMI prediction set incorporating offline data
(`eq: rand dtm offline interval`). -/
noncomputable def pemiOfflineSetMC {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (α : ℝ) : Set 𝒴 :=
  pemiDetSetMC (liftOfflineSelectionRule S) V (Sum.inr (Fin.last n)) z πs α

/-- Randomized Monte Carlo PEMI prediction set incorporating offline data (`method.tex:207`). -/
noncomputable def pemiOfflineRandSetMC {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (u α : ℝ) : Set 𝒴 :=
  pemiRandSetMC (liftOfflineSelectionRule S) V (Sum.inr (Fin.last n)) z πs u α

theorem pemiOfflinePValueMC_def {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) :
    pemiOfflinePValueMC S V z y πs =
      pemiPValueMC (liftOfflineSelectionRule S) V (Sum.inr (Fin.last n)) z y πs := by rfl

theorem pemiOfflineRandPValueMC_def {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (u : ℝ) :
    pemiOfflineRandPValueMC S V z y πs u =
      pemiRandPValueMC (liftOfflineSelectionRule S) V (Sum.inr (Fin.last n)) z y πs u := by rfl

theorem pemiOfflineSetMC_def {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (α : ℝ) :
    pemiOfflineSetMC S V z πs α =
      pemiDetSetMC (liftOfflineSelectionRule S) V (Sum.inr (Fin.last n)) z πs α := by rfl

theorem pemiOfflineRandSetMC_def {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (u α : ℝ) :
    pemiOfflineRandSetMC S V z πs u α =
      pemiRandSetMC (liftOfflineSelectionRule S) V (Sum.inr (Fin.last n)) z πs u α := by rfl

@[simp] theorem mem_pemiOfflineSetMC_iff {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (α : ℝ) (y : 𝒴) :
    y ∈ pemiOfflineSetMC S V z πs α ↔ α < pemiOfflinePValueMC S V z y πs := by
  simp only [pemiOfflineSetMC_def, pemiOfflinePValueMC_def, mem_pemiDetSetMC_iff]

@[simp] theorem mem_pemiOfflineRandSetMC_iff {𝒳 𝒴 : Type*} {n_off n M : ℕ}
    (S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) (u α : ℝ) (y : 𝒴) :
    y ∈ pemiOfflineRandSetMC S V z πs u α ↔ α < pemiOfflineRandPValueMC S V z y πs u := by
  simp only [pemiOfflineRandSetMC_def, pemiOfflineRandPValueMC_def, mem_pemiRandSetMC_iff]

/-- **Theorem 2 (`thm: offline scc`, `eq:thm offline dtm`)**: when the combined `n_off` offline
and `n + 1` online observations are exchangeable, `pemiOfflineSetMC` achieves finite-sample
selection-conditional coverage at least `1 - α`. -/
theorem thm_offline_scc {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → 𝒳 × 𝒴}
    {n_off n M : ℕ} (hexch : TauCeti.Probability.ExchangeableAt μ Z (n_off + (n + 1)))
    (hZ : ∀ k : Fin (n_off + (n + 1)), Measurable (Z k.val))
    {S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : Measurable fun p : (Fin n_off → 𝒳 × 𝒴) × (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α)
    (hpos : μ {ω | liftOfflineSelectionRule S (offlineOnlineData Z n_off n ω) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) := ⊤
    (((μ.map (offlineOnlineData Z n_off n)).prod
        (Measure.pi fun _ : Fin M ↦
          uniformOn (Set.univ : Set (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))))))[|
        {p | liftOfflineSelectionRule S p.1 = true}]).real
        {p | (p.1 (Sum.inr (Fin.last n))).2 ∈ pemiOfflineSetMC S V p.1 p.2 α} ≥ 1 - α := by
  intro _
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have hd := measurable_offlineOnlineData hZ
  have : IsProbabilityMeasure (μ.map (offlineOnlineData Z n_off n)) := isProbMap μ hd
  have hs := measurable_liftOfflineSelectionRule hS
  refine cond_pemiDetSetMC_ge (isGroupInvariantLaw_offlineOnline hexch hZ) hs hV
    (Sum.inr (Fin.last n)) hα ?_
  rwa [show {z | liftOfflineSelectionRule S z = true} = liftOfflineSelectionRule S ⁻¹' {true} from
    rfl, Measure.map_apply hd (hs (measurableSet_singleton true))]

/-- **Exact randomized coverage with offline data (`method.tex:207`)**: with independent
tie-breaking `U ~ Unif([0, 1])`, `pemiOfflineRandSetMC` achieves exact selection-conditional
coverage `1 - α` for all `α ∈ [0, 1]`. -/
theorem thm_offline_scc_rand {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → 𝒳 × 𝒴}
    {n_off n M : ℕ} (hexch : TauCeti.Probability.ExchangeableAt μ Z (n_off + (n + 1)))
    (hZ : ∀ k : Fin (n_off + (n + 1)), Measurable (Z k.val))
    {S : (Fin n_off → 𝒳 × 𝒴) → (Fin n → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : Measurable fun p : (Fin n_off → 𝒳 × 𝒴) × (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {V : (Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hpos : μ {ω | liftOfflineSelectionRule S (offlineOnlineData Z n_off n ω) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) := ⊤
    ((((μ.map (offlineOnlineData Z n_off n)).prod
        (Measure.pi fun _ : Fin M ↦
          uniformOn (Set.univ : Set (Equiv.Perm (Fin n_off ⊕ Fin (n + 1)))))).prod
        (TauCeti.Probability.uniformMeasure 0 1))[|
        {q | liftOfflineSelectionRule S q.1.1 = true}]).real
        {q | (q.1.1 (Sum.inr (Fin.last n))).2 ∈
          pemiOfflineRandSetMC S V q.1.1 q.1.2 q.2 α} = 1 - α := by
  intro _
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin n_off ⊕ Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have hd := measurable_offlineOnlineData hZ
  have : IsProbabilityMeasure (μ.map (offlineOnlineData Z n_off n)) := isProbMap μ hd
  have hs := measurable_liftOfflineSelectionRule hS
  refine cond_pemiRandSetMC_eq (isGroupInvariantLaw_offlineOnline hexch hZ) hs hV
    (Sum.inr (Fin.last n)) hα0 hα1 ?_
  rwa [show {z | liftOfflineSelectionRule S z = true} = liftOfflineSelectionRule S ⁻¹' {true} from
    rfl, Measure.map_apply hd (hs (measurableSet_singleton true))]

/-- **History preservation under online-fixing permutations (`method.tex:209`)**: any permutation
`π` of `Fin n_off ⊕ Fin (n + 1)` fixing all earlier online slots `Sum.inr j.castSucc` preserves
every earlier online observation `Z_1, ..., Z_{t-1}` under `pemiPermute`. -/
theorem offline_onlineFixing_perm_preserves_history {𝒳 𝒴 : Type*} {n_off n : ℕ}
    (z : Fin n_off ⊕ Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴)
    (π : Equiv.Perm (Fin n_off ⊕ Fin (n + 1)))
    (hfix : ∀ j : Fin n, π (Sum.inr j.castSucc) = Sum.inr j.castSucc) (j : Fin n) :
    pemiPermute (Sum.inr (Fin.last n)) z y π (Sum.inr j.castSucc) = z (Sum.inr j.castSucc) := by
  rw [pemiPermute_apply, hfix j, replaceAt_of_ne _ _ _
    fun h ↦ Fin.castSucc_ne_last j (Sum.inr.inj h)]

end OfflineData

/-! ### Section 2.5: General Selection Taxonomy and FCR Control -/

section TaxonomyAndFCR

/-- Selection trajectory `(S_0(z), ..., S_n(z)) : Fin (n + 1) → Bool` induced by a prefix
family of online selection rules `S_seq`. -/
def selectionTrajectory {𝒳 𝒴 : Type*} {n : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (z : Fin (n + 1) → 𝒳 × 𝒴) : Fin (n + 1) → Bool :=
  fun i ↦ S_seq i (fun j : Fin i.val ↦ z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (z i).1

theorem selectionTrajectory_def {𝒳 𝒴 : Type*} {n : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool) (z : Fin (n + 1) → 𝒳 × 𝒴) :
    selectionTrajectory S_seq z =
      fun i ↦ S_seq i (fun j : Fin i.val ↦ z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (z i).1 := by
  rfl

@[simp] theorem selectionTrajectory_apply {𝒳 𝒴 : Type*} {n : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (i : Fin (n + 1)) : selectionTrajectory S_seq z i =
      S_seq i (fun j : Fin i.val ↦ z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (z i).1 := by rfl

theorem measurable_selectionTrajectory {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n : ℕ} {S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : ∀ i : Fin (n + 1),
      Measurable fun p : (Fin i.val → 𝒳 × 𝒴) × 𝒳 ↦ S_seq i p.1 p.2) :
    Measurable (selectionTrajectory S_seq) := by
  rw [show selectionTrajectory S_seq = fun z i ↦
      S_seq i (fun j : Fin i.val ↦ z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (z i).1 from
    funext fun z ↦ selectionTrajectory_def S_seq z]
  refine measurable_pi_iff.2 fun i : Fin (n + 1) ↦ ?_
  have hg : Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦
      (fun j : Fin i.val ↦ z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩, (z i).1) :=
    (measurable_pi_iff.2 fun j : Fin i.val ↦
      measurable_pi_apply (⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ : Fin (n + 1))).prodMk
      (measurable_fst.comp (measurable_pi_apply i))
  exact (hS i).comp hg

/-- Combined selection-and-taxonomy indicator
`S_{n+1}(z) = true ∧ selectionTrajectory S_seq z ∈ 𝒮`. -/
noncomputable def taxonomySelect {𝒳 𝒴 : Type*} {n : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (z : Fin (n + 1) → 𝒳 × 𝒴) : Bool := by
  classical exact (decide (selectionTrajectory S_seq z (Fin.last n) = true ∧
    selectionTrajectory S_seq z ∈ 𝒮))

theorem taxonomySelect_def {𝒳 𝒴 : Type*} {n : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (z : Fin (n + 1) → 𝒳 × 𝒴) : taxonomySelect S_seq 𝒮 z = (by
      classical exact (decide (selectionTrajectory S_seq z (Fin.last n) = true ∧
        selectionTrajectory S_seq z ∈ 𝒮))) := by rfl

@[simp] theorem taxonomySelect_eq_true_iff {𝒳 𝒴 : Type*} {n : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (z : Fin (n + 1) → 𝒳 × 𝒴) :
    taxonomySelect S_seq 𝒮 z = true ↔
      selectionTrajectory S_seq z (Fin.last n) = true ∧ selectionTrajectory S_seq z ∈ 𝒮 := by
  classical simp [taxonomySelect_def]

theorem measurable_taxonomySelect {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n : ℕ} {S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : ∀ i : Fin (n + 1),
      Measurable fun p : (Fin i.val → 𝒳 × 𝒴) × 𝒳 ↦ S_seq i p.1 p.2)
    (𝒮 : Set (Fin (n + 1) → Bool)) : Measurable (taxonomySelect S_seq 𝒮) := by
  classical
  have h : taxonomySelect S_seq 𝒮 =
      (fun traj : Fin (n + 1) → Bool ↦ decide (traj (Fin.last n) = true ∧ traj ∈ 𝒮)) ∘
        selectionTrajectory S_seq := by
    funext z; rw [taxonomySelect_def, Function.comp_apply]
  rw [h]; exact Measurable.of_discrete.comp (measurable_selectionTrajectory hS)

/-- Taxonomy-restricted Monte Carlo PEMI reference set (`method.tex:228`). -/
noncomputable def pemiTaxRefMC {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) : Finset (Option (Fin M)) :=
  pemiRefOpt (taxonomySelect S_seq 𝒮) (Fin.last n) z y πs

/-- Taxonomy-restricted Monte Carlo PEMI $p$-value (`method.tex:230`). -/
noncomputable def pemiTaxPValueMC {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin (n + 1))) : ℝ :=
  pemiPValueMC (taxonomySelect S_seq 𝒮) V (Fin.last n) z y πs

/-- Taxonomy-restricted Monte Carlo PEMI prediction set
$\widehat{\mathcal{C}}_{\alpha,t}(\mathfrak{S})$ (`method.tex:230`). -/
noncomputable def pemiTaxSetMC {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : Set 𝒴 :=
  pemiDetSetMC (taxonomySelect S_seq 𝒮) V (Fin.last n) z πs α

theorem pemiTaxRefMC_def {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) : pemiTaxRefMC S_seq 𝒮 z y πs =
      pemiRefOpt (taxonomySelect S_seq 𝒮) (Fin.last n) z y πs := by rfl

theorem pemiTaxPValueMC_def {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin (n + 1))) :
    pemiTaxPValueMC S_seq 𝒮 V z y πs =
      pemiPValueMC (taxonomySelect S_seq 𝒮) V (Fin.last n) z y πs := by rfl

theorem pemiTaxSetMC_def {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) :
    pemiTaxSetMC S_seq 𝒮 V z πs α =
      pemiDetSetMC (taxonomySelect S_seq 𝒮) V (Fin.last n) z πs α := by rfl

@[simp] theorem mem_pemiTaxSetMC_iff {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝒮 : Set (Fin (n + 1) → Bool)) (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) (y : 𝒴) :
    y ∈ pemiTaxSetMC S_seq 𝒮 V z πs α ↔ α < pemiTaxPValueMC S_seq 𝒮 V z y πs := by
  simp only [pemiTaxSetMC_def, pemiTaxPValueMC_def, mem_pemiDetSetMC_iff]

/-- **Taxonomy-conditional coverage (`eq:scc_taxonomy`)**: for any pre-specified collection
`𝒮` of selection trajectories, `pemiTaxSetMC` achieves coverage at least `1 - α` conditional on
`S_t = 1` and `(S_1, ..., S_t) ∈ 𝒮`. -/
theorem thm_taxonomy_scc {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → 𝒳 × 𝒴}
    {n M : ℕ} (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : ∀ i : Fin (n + 1),
      Measurable fun p : (Fin i.val → 𝒳 × 𝒴) × 𝒳 ↦ S_seq i p.1 p.2)
    (𝒮 : Set (Fin (n + 1) → Bool))
    {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α)
    (hpos : μ {ω | selectionTrajectory S_seq (obsPrefix Z n ω) (Fin.last n) = true ∧
      selectionTrajectory S_seq (obsPrefix Z n ω) ∈ 𝒮} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    (((μ.map (obsPrefix Z n)).prod
        (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))))[|
        {p | selectionTrajectory S_seq p.1 (Fin.last n) = true ∧
          selectionTrajectory S_seq p.1 ∈ 𝒮}]).real
        {p | (p.1 (Fin.last n)).2 ∈ pemiTaxSetMC S_seq 𝒮 V p.1 p.2 α} ≥ 1 - α := by
  intro _; have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have hpre := measurable_obsPrefix hZ
  have : IsProbabilityMeasure (μ.map (obsPrefix Z n)) := isProbMap μ hpre
  have hinv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1))))
      (μ.map (obsPrefix Z n)) := by
    rw [map_obsPrefix_eq_prefixLaw]
    exact isGroupInvariantLaw_domMulAct_prefixLaw hexch fun i ↦ (hZ i).aemeasurable
  have hpos' : (μ.map (obsPrefix Z n)) {z | taxonomySelect S_seq 𝒮 z = true} ≠ 0 := by
    have hset : {z : Fin (n + 1) → 𝒳 × 𝒴 | taxonomySelect S_seq 𝒮 z = true} =
        selectionTrajectory S_seq ⁻¹' {traj | traj (Fin.last n) = true ∧ traj ∈ 𝒮} := by
      ext z; simp
    rw [hset, Measure.map_apply hpre ((measurable_selectionTrajectory hS) (.of_discrete))]
    exact hpos
  simpa only [taxonomySelect_eq_true_iff, pemiTaxSetMC_def] using
    cond_pemiDetSetMC_ge hinv (measurable_taxonomySelect hS 𝒮) hV (Fin.last n) hα hpos'

/-- Strong-SCC Monte Carlo PEMI prediction set $\widehat{\mathcal{C}}_{\alpha,t}^{\mathrm{str}}$
using the singleton taxonomy `{selectionTrajectory S_seq z}` (`eq: fcr prediction set`). -/
noncomputable def pemiStrongSetMC {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : Set 𝒴 :=
  pemiTaxSetMC S_seq {selectionTrajectory S_seq z} V z πs α

/-- Boolean coverage indicator for `pemiStrongSetMC` at test slot `Fin.last n`. -/
noncomputable def pemiStrongCov {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : Bool := by
  classical exact decide ((z (Fin.last n)).2 ∈ pemiStrongSetMC S_seq V z πs α)

theorem pemiStrongSetMC_def {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : pemiStrongSetMC S_seq V z πs α =
      pemiTaxSetMC S_seq {selectionTrajectory S_seq z} V z πs α := by rfl

theorem pemiStrongCov_def {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : pemiStrongCov S_seq V z πs α = (by
      classical exact decide ((z (Fin.last n)).2 ∈ pemiStrongSetMC S_seq V z πs α)) := by rfl

@[simp] theorem pemiStrongCov_eq_true_iff {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : pemiStrongCov S_seq V z πs α = true ↔
      (z (Fin.last n)).2 ∈ pemiStrongSetMC S_seq V z πs α := by
  classical simp [pemiStrongCov_def]

@[simp] theorem pemiStrongCov_eq_false_iff {𝒳 𝒴 : Type*} {n M : ℕ}
    (S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool)
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : pemiStrongCov S_seq V z πs α = false ↔
      (z (Fin.last n)).2 ∉ pemiStrongSetMC S_seq V z πs α := by
  classical simp [pemiStrongCov_def]

/-- **Lemma 2 (`lemma_strong_scc`, `eq: strong scc`, `appendix.tex:378-383`)**: for any past
selection trajectory `s_hist : Fin n → Bool`, `pemiStrongSetMC` achieves coverage at least
`1 - α` conditional on `(S_1, ..., S_{t-1}) = s_hist` and `S_t = 1`. -/
theorem lemma_strong_scc {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℕ → Ω → 𝒳 × 𝒴}
    {n M : ℕ} (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + 1))
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i.val))
    {S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : ∀ i : Fin (n + 1),
      Measurable fun p : (Fin i.val → 𝒳 × 𝒴) × 𝒳 ↦ S_seq i p.1 p.2)
    {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α)
    (s_hist : Fin n → Bool)
    (hpos : μ {ω | (∀ i : Fin n,
        selectionTrajectory S_seq (obsPrefix Z n ω) i.castSucc = s_hist i) ∧
      selectionTrajectory S_seq (obsPrefix Z n ω) (Fin.last n) = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    (((μ.map (obsPrefix Z n)).prod
        (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))))[|
        {p | (∀ i : Fin n, selectionTrajectory S_seq p.1 i.castSucc = s_hist i) ∧
          selectionTrajectory S_seq p.1 (Fin.last n) = true}]).real
        {p | (p.1 (Fin.last n)).2 ∈ pemiStrongSetMC S_seq V p.1 p.2 α} ≥ 1 - α := by
  intro _; have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have hiff : ∀ traj : Fin (n + 1) → Bool,
      ((∀ i : Fin n, traj i.castSucc = s_hist i) ∧ traj (Fin.last n) = true) ↔
        (traj (Fin.last n) = true ∧
          traj ∈ ({Fin.snoc s_hist true} : Set (Fin (n + 1) → Bool))) := by
    intro traj; simp only [Set.mem_singleton_iff]
    refine ⟨fun ⟨hp, hl⟩ ↦ ⟨hl, ?_⟩, fun ⟨hl, h⟩ ↦ ⟨fun i ↦ by simp [h], hl⟩⟩
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [hl, hp]
  let S_ev := {p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) |
    (∀ i : Fin n, selectionTrajectory S_seq p.1 i.castSucc = s_hist i) ∧
      selectionTrajectory S_seq p.1 (Fin.last n) = true}
  have htax := thm_taxonomy_scc (M := M) hexch hZ hS {Fin.snoc s_hist true} hV hα (by
    convert hpos using 2; ext ω; exact (hiff _).symm)
  rw [show {p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) |
      selectionTrajectory S_seq p.1 (Fin.last n) = true ∧
      selectionTrajectory S_seq p.1 ∈ ({Fin.snoc s_hist true} : Set (Fin (n + 1) → Bool))} =
      S_ev by ext p; exact (hiff _).symm] at htax
  have hS_meas : MeasurableSet S_ev := by
    change MeasurableSet ((selectionTrajectory S_seq ∘ Prod.fst) ⁻¹'
      {traj : Fin (n + 1) → Bool |
        (∀ i : Fin n, traj i.castSucc = s_hist i) ∧ traj (Fin.last n) = true})
    exact ((measurable_selectionTrajectory hS).comp measurable_fst) (.of_discrete)
  refine htax.trans_eq ?_
  rw [Measure.real, Measure.real, ProbabilityTheory.cond_apply hS_meas,
    ProbabilityTheory.cond_apply hS_meas]
  congr 3; ext p
  simp only [Set.mem_inter_iff, S_ev, Set.mem_ofPred_eq, pemiStrongSetMC_def]
  refine ⟨fun ⟨hp, hm⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hm⟩ ↦ ⟨hp, ?_⟩⟩
  all_goals
    have ht : selectionTrajectory S_seq p.1 = Fin.snoc s_hist true := by
      simpa using ((hiff (selectionTrajectory S_seq p.1)).1 hp).2
    first | rwa [ht] | rwa [← ht]

/-- False coverage rate (FCR) over horizon `T` (`eq:thm fcr`). -/
noncomputable def falseCoverageRate {Ω : Type*} [MeasurableSpace Ω] (T : ℕ)
    (S cov : Fin T → Ω → Bool) (P : Measure Ω) : ℝ := by
  classical exact (∫ ω,
    ((Finset.univ.filter fun t : Fin T ↦ S t ω = true ∧ cov t ω = false).card : ℝ) /
      max 1 ((Finset.univ.filter fun t : Fin T ↦ S t ω = true).card : ℝ) ∂P)

theorem falseCoverageRate_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ)
    (S cov : Fin T → Ω → Bool) (P : Measure Ω) : falseCoverageRate T S cov P = (by
      classical exact (∫ ω,
        ((Finset.univ.filter fun t : Fin T ↦ S t ω = true ∧ cov t ω = false).card : ℝ) /
          max 1 ((Finset.univ.filter fun t : Fin T ↦ S t ω = true).card : ℝ) ∂P)) := by rfl

/-- Strong selection-conditional coverage (`eq: strong scc`). -/
def StrongSCC {Ω : Type*} [MeasurableSpace Ω] (T : ℕ)
    (S cov : Fin T → Ω → Bool) (P : Measure Ω) (α : ℝ) : Prop :=
  ∀ (t : Fin T) (s : Fin t.val → Bool),
    P {ω | (∀ i : Fin t.val, S ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ ω = s i) ∧
      S t ω = true} ≠ 0 →
    (P[|{ω | (∀ i : Fin t.val, S ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ ω = s i) ∧
        S t ω = true}]).real {ω | cov t ω = false} ≤ α

/-- Conditional independence of `cov t` and `{S_k}_{k > t}` given `(S_0, ..., S_t)`
(`thm: fcr`). -/
def FutureSelectionCondIndep {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (T : ℕ) (S cov : Fin T → Ω → Bool) (hS : ∀ k : Fin T, Measurable (S k))
    (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ∀ t : Fin T,
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun ω (i : Fin (t.val + 1)) ↦
        S ⟨i.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 i.isLt) t.isLt⟩ ω) inferInstance)
      (Measurable.comap_le (measurable_pi_iff.2 fun _ ↦ hS _))
      (cov t) (fun ω (j : {k : Fin T // t < k}) ↦ S j.1 ω) P

private abbrev leIdx {T : ℕ} (t : Fin T) (i : Fin (t.val + 1)) : Fin T :=
  ⟨i.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 i.isLt) t.isLt⟩

private abbrev ltIdx {T : ℕ} (t : Fin T) (i : Fin t.val) : Fin T :=
  ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩

private lemma integrable_fdpRatio {Ω : Type*} [MeasurableSpace Ω] (T : ℕ)
    {S cov : Fin T → Ω → Bool} (hS : ∀ k : Fin T, Measurable (S k))
    (hcov : ∀ k : Fin T, Measurable (cov k)) (P : Measure Ω) [IsFiniteMeasure P] :
    Integrable (fun ω : Ω ↦ (by
      classical exact (
        ((Finset.univ.filter fun t : Fin T ↦ S t ω = true ∧ cov t ω = false).card : ℝ) /
          max 1 ((Finset.univ.filter fun t : Fin T ↦ S t ω = true).card : ℝ)))) P := by
  classical
  have hmeas : Measurable fun ω : Ω ↦
      ((Finset.univ.filter fun t : Fin T ↦ S t ω = true ∧ cov t ω = false).card : ℝ) /
        max 1 ((Finset.univ.filter fun t : Fin T ↦ S t ω = true).card : ℝ) := by
    refine ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp ?_).div
      (measurable_const.max ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp ?_))
    · rw [show (fun ω : Ω ↦
          (Finset.univ.filter fun t : Fin T ↦ S t ω = true ∧ cov t ω = false).card) =
          fun ω ↦ ∑ t : Fin T, if S t ω = true ∧ cov t ω = false then (1 : ℕ) else 0 by
        ext ω; rw [Finset.card_filter]]
      exact Finset.measurable_sum Finset.univ fun t _ ↦ Measurable.ite
        (((hS t) (measurableSet_singleton true)).inter ((hcov t) (measurableSet_singleton false)))
        measurable_const measurable_const
    · rw [show (fun ω : Ω ↦ (Finset.univ.filter fun t : Fin T ↦ S t ω = true).card) =
          fun ω ↦ ∑ t : Fin T, if S t ω = true then (1 : ℕ) else 0 by
        ext ω; rw [Finset.card_filter]]
      exact Finset.measurable_sum Finset.univ fun t _ ↦
        Measurable.ite ((hS t) (measurableSet_singleton true)) measurable_const measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable (T : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_le_self (Nat.cast_nonneg _) (le_max_left 1 _)).trans
    (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))

private lemma measurable_comap_const {Ω β : Type*} [MeasurableSpace β] {f : Ω → β}
    {g : Ω → ℝ} (hg : Measurable[MeasurableSpace.comap f inferInstance] g)
    {ω₁ ω₂ : Ω} (hf : f ω₁ = f ω₂) : g ω₁ = g ω₂ := by
  obtain ⟨U, -, hU⟩ := hg (measurableSet_singleton (g ω₁))
  have h1 : f ω₁ ∈ U := by change ω₁ ∈ f ⁻¹' U; rw [hU]; rfl
  have h2 : ω₂ ∈ f ⁻¹' U := by change f ω₂ ∈ U; rw [← hf]; exact h1
  rw [hU] at h2; exact h2.symm

private lemma probReal_inter_fiber_eq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → β} (hf : Measurable f)
    {A B : Set Ω} (hA : MeasurableSet A)
    (hBm : MeasurableSet[MeasurableSpace.comap f inferInstance] B) {c : ℝ}
    (hc : ∀ ω ∈ B,
      P[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap f inferInstance] ω = c) :
    P.real (A ∩ B) = c * P.real B := by
  have hm := Measurable.comap_le hf
  rw [Set.inter_comm, ← mul_one (P.real (B ∩ A)), ← smul_eq_mul, ← setIntegral_const,
    ← setIntegral_indicator (μ := P) (s := B) (f := fun _ : Ω ↦ (1 : ℝ)) hA,
    ← setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hA) hBm,
    setIntegral_congr_fun (hm _ hBm) hc, setIntegral_const, smul_eq_mul, mul_comm]

private lemma condIndepFun_atom_split {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℕ) {S cov : Fin T → Ω → Bool}
    (hS : ∀ k : Fin T, Measurable (S k)) (hcov : ∀ k : Fin T, Measurable (cov k))
    (hCI : FutureSelectionCondIndep T S cov hS P) (t : Fin T) (s : Fin T → Bool) :
    P.real ({ω | cov t ω = false} ∩ {ω | ∀ k : Fin T, S k ω = s k}) *
      P.real {ω | ∀ i : Fin (t.val + 1), S (leIdx t i) ω = s (leIdx t i)} =
    P.real ({ω | cov t ω = false} ∩
      {ω | ∀ i : Fin (t.val + 1), S (leIdx t i) ω = s (leIdx t i)}) *
      P.real {ω | ∀ k : Fin T, S k ω = s k} := by
  let hist : Ω → (Fin (t.val + 1) → Bool) := fun ω i ↦ S (leIdx t i) ω
  let fut : Ω → ({k : Fin T // t < k} → Bool) := fun ω j ↦ S j.1 ω
  have hhist : Measurable hist := measurable_pi_iff.2 fun _ ↦ hS _
  have hfut : Measurable fut := measurable_pi_iff.2 fun j : {k : Fin T // t < k} ↦ hS j.1
  have hmHist : MeasurableSpace.comap hist inferInstance ≤ ‹MeasurableSpace Ω› :=
    Measurable.comap_le hhist
  let Ecov : Set Ω := {ω | cov t ω = false}
  let Efut : Set Ω := {ω | ∀ j : {k : Fin T // t < k}, S j.1 ω = s j.1}
  let Ehist : Set Ω := {ω | ∀ i : Fin (t.val + 1), hist ω i = s (leIdx t i)}
  have hEcov_m : MeasurableSet[MeasurableSpace.comap (cov t) inferInstance] Ecov :=
    ⟨{false}, .of_discrete, rfl⟩
  have hEfut_m : MeasurableSet[MeasurableSpace.comap fut inferInstance] Efut :=
    ⟨{y | ∀ j, y j = s j.1}, .of_discrete, by ext ω; simp [Efut, fut]⟩
  have hEhist_m : MeasurableSet[MeasurableSpace.comap hist inferInstance] Ehist :=
    ⟨{y | ∀ i, y i = s (leIdx t i)}, .of_discrete, by ext ω; simp [Ehist, hist]⟩
  have hfull : Efut ∩ Ehist = {ω | ∀ k : Fin T, S k ω = s k} := by
    ext ω; simp only [Set.mem_inter_iff, Efut, Ehist, hist, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hf, hh⟩ k ↦ ?_, fun hall ↦ ⟨fun j ↦ hall j.1, fun i ↦ hall _⟩⟩
    by_cases hk : k.val < t.val + 1
    · exact hh ⟨k.val, hk⟩
    · exact hf ⟨k, Nat.lt_of_not_ge fun hle ↦ hk (Nat.lt_succ_of_le hle)⟩
  have hae := (condIndepFun_iff _ hmHist (cov t) fut (hcov t) hfut P).1
    (hCI t) Ecov Efut hEcov_m hEfut_m
  rcases Ehist.eq_empty_or_nonempty with hemp | ⟨ω₀, hω₀⟩
  · simp [Measure.real, show {ω | ∀ i, S (leIdx t i) ω = s (leIdx t i)} = ∅ from hemp,
      show {ω | ∀ k : Fin T, S k ω = s k} = ∅ by rw [← hfull, hemp, Set.inter_empty]]
  · have hc_gen : ∀ (A : Set Ω) ω, ω ∈ Ehist →
        P[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap hist inferInstance] ω =
          P[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap hist inferInstance] ω₀ :=
      fun A ω hω ↦ measurable_comap_const (stronglyMeasurable_condExp (μ := P)
        (m := MeasurableSpace.comap hist inferInstance) (f := A.indicator 1)).measurable
        (funext fun i ↦ (hω i).trans (hω₀ i).symm)
    have hEcov : MeasurableSet Ecov := (hcov t) (measurableSet_singleton false)
    have hEfut : MeasurableSet Efut := (Measurable.comap_le hfut) _ hEfut_m
    have hint12 : P.real (Ecov ∩ (Efut ∩ Ehist)) =
        (P[Ecov.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap hist inferInstance] ω₀ *
          P[Efut.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap hist inferInstance] ω₀) *
          P.real Ehist := by
      rw [← Set.inter_assoc, Set.inter_comm (Ecov ∩ Efut),
        ← mul_one (P.real (Ehist ∩ (Ecov ∩ Efut))), ← smul_eq_mul,
        ← setIntegral_const, ← setIntegral_indicator (hEcov.inter hEfut),
        ← setIntegral_condExp hmHist ((integrable_const (1 : ℝ)).indicator (hEcov.inter hEfut))
          hEhist_m,
        setIntegral_congr_ae (hmHist _ hEhist_m) (hae.mono fun ω hω hm ↦ by
          rw [hω, Pi.mul_apply, hc_gen Ecov ω hm, hc_gen Efut ω hm]),
        setIntegral_const, smul_eq_mul, mul_comm]
    have hint1 := probReal_inter_fiber_eq hhist hEcov hEhist_m (hc_gen Ecov)
    have hint2 := probReal_inter_fiber_eq hhist hEfut hEhist_m (hc_gen Efut)
    rw [← hfull, hint12, hint1, hint2]; ring

/-- **Abstract FCR control theorem (`thm: fcr`, `appendix.tex:429-468`)**: any sequence of
selection decisions `S` and coverage indicators `cov` satisfying `StrongSCC` and
`FutureSelectionCondIndep` controls the false coverage rate at level `α`. -/
theorem thm_fcr_abstract {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℕ) {S cov : Fin T → Ω → Bool}
    (hS : ∀ k : Fin T, Measurable (S k)) (hcov : ∀ k : Fin T, Measurable (cov k))
    {α : ℝ} (hα : 0 ≤ α) (hSCC : StrongSCC T S cov P α)
    (hCI : FutureSelectionCondIndep T S cov hS P) : falseCoverageRate T S cov P ≤ α := by
  classical
  rw [falseCoverageRate_def]
  let f : Ω → ℝ := fun ω ↦
    ((Finset.univ.filter fun t : Fin T ↦ S t ω = true ∧ cov t ω = false).card : ℝ) /
      max 1 ((Finset.univ.filter fun t : Fin T ↦ S t ω = true).card : ℝ)
  let atom : (Fin T → Bool) → Set Ω := fun s ↦ {ω | ∀ k : Fin T, S k ω = s k}
  have hatom_meas : ∀ s : Fin T → Bool, MeasurableSet (atom s) := fun s ↦ by
    have hpre : atom s = (fun ω k ↦ S k ω) ⁻¹' {s} := by ext ω; simp [atom, funext_iff]
    rw [hpre]; exact (measurable_pi_iff.2 hS) (.of_discrete)
  have hpart : (Set.univ : Set Ω) = ⋃ s ∈ (Finset.univ : Finset (Fin T → Bool)), atom s :=
    (Set.eq_univ_of_forall fun ω ↦
      Set.mem_iUnion₂.2 ⟨fun k ↦ S k ω, Finset.mem_univ _, fun _ ↦ rfl⟩).symm
  have hdisj : ((Finset.univ : Finset (Fin T → Bool)) : Set (Fin T → Bool)).PairwiseDisjoint
      atom := fun s₁ _ s₂ _ hne ↦
    Set.disjoint_left.2 fun ω h1 h2 ↦ hne (funext fun k ↦ (h1 k).symm.trans (h2 k))
  have hatom_bound : ∀ s : Fin T → Bool, ∫ ω in atom s, f ω ∂P ≤ α * P.real (atom s) := fun s ↦ by
    let selSet : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ s t = true
    by_cases hN0 : selSet.card = 0
    · have hzero : Set.EqOn f 0 (atom s) := fun ω hω ↦ by
        have hemp : (Finset.univ.filter fun t : Fin T ↦ S t ω = true ∧ cov t ω = false) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]; intro hSt
          have ht_m : t ∈ selSet := Finset.mem_filter.2 ⟨Finset.mem_univ t, (hω t).symm.trans hSt⟩
          exact absurd (Finset.card_pos.2 ⟨t, ht_m⟩) (by rw [hN0]; exact Nat.not_lt_zero 0)
        simp [f, hemp]
      rw [setIntegral_congr_fun (hatom_meas s) hzero]; simp only [Pi.zero_apply, integral_zero]
      exact mul_nonneg hα measureReal_nonneg
    · have hNpos : (0 : ℝ) < selSet.card := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
      have hconst : Set.EqOn f (fun ω ↦ (selSet.card : ℝ)⁻¹ *
          ∑ t ∈ selSet, (cov t ⁻¹' {false}).indicator (fun _ : Ω ↦ (1 : ℝ)) ω) (atom s) :=
        fun ω hω ↦ by
          have hden : max (1 : ℝ) ((Finset.univ.filter fun t : Fin T ↦ S t ω = true).card : ℝ) =
              (selSet.card : ℝ) := by
            rw [show (Finset.univ.filter fun t : Fin T ↦ S t ω = true) = selSet by
              ext t; simp [selSet, hω t], max_eq_right]
            exact_mod_cast Nat.pos_of_ne_zero hN0
          have hnum : ((Finset.univ.filter fun t : Fin T ↦
              S t ω = true ∧ cov t ω = false).card : ℝ) =
              ∑ t ∈ selSet, (cov t ⁻¹' {false}).indicator (fun _ : Ω ↦ (1 : ℝ)) ω := by
            rw [show (Finset.univ.filter fun t : Fin T ↦ S t ω = true ∧ cov t ω = false) =
                selSet.filter fun t ↦ cov t ω = false by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, selSet, hω t],
              Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases hc : cov t ω = false <;> simp [hc]
          simp only [f, hden, hnum, div_eq_inv_mul]
      rw [setIntegral_congr_fun (hatom_meas s) hconst, integral_const_mul,
        integral_finsetSum selSet fun t _ ↦ ((integrable_const (1 : ℝ)).indicator
          ((hcov t) (measurableSet_singleton false))).integrableOn]
      have hterm : ∀ t ∈ selSet,
          ∫ ω in atom s, (cov t ⁻¹' {false}).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P ≤
            α * P.real (atom s) := fun t ht ↦ by
        have hst : s t = true := (Finset.mem_filter.1 ht).2
        rw [setIntegral_indicator ((hcov t) (measurableSet_singleton false)),
          setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm (atom s)]
        let s_hist : Fin t.val → Bool := fun i ↦ s (ltIdx t i)
        let H_t : Set Ω := {ω | (∀ i : Fin t.val, S (ltIdx t i) ω = s_hist i) ∧ S t ω = true}
        have hH_eq : H_t = {ω | ∀ i : Fin (t.val + 1), S (leIdx t i) ω = s (leIdx t i)} := by
          ext ω; simp only [H_t, s_hist, Set.mem_ofPred_eq]
          refine ⟨fun ⟨hp, hl⟩ i ↦ ?_,
            fun hall ↦ ⟨fun i ↦ hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩⟩
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 i.isLt) with hlt | heq
            · exact hp ⟨i.val, hlt⟩
            · have hi : leIdx t i = t := Fin.ext heq; rw [hi, hl, hst]
          · simpa [hst] using hall ⟨t.val, Nat.lt_succ_self t.val⟩
        by_cases hH0 : P H_t = 0
        · have hsub : atom s ⊆ H_t := fun ω hω ↦ ⟨fun i ↦ hω _, (hω t).trans hst⟩
          have ha0 := measure_mono_null hsub hH0
          simp [Measure.real, measure_mono_null Set.inter_subset_right ha0, ha0]
        · have hH_meas : MeasurableSet H_t := by
            rw [show H_t = (fun ω (i : Fin (t.val + 1)) ↦ S (leIdx t i) ω) ⁻¹'
                {fun i : Fin (t.val + 1) ↦ s (leIdx t i)} by rw [hH_eq]; ext ω; simp [funext_iff]]
            exact (measurable_pi_iff.2 fun _ ↦ hS _) (.of_discrete)
          have hH_pos : 0 < P.real H_t := ENNReal.toReal_pos hH0 (measure_ne_top P H_t)
          have hscc_t : P.real ({ω | cov t ω = false} ∩ H_t) ≤ α * P.real H_t := by
            have h1 := hSCC t s_hist hH0
            rw [Measure.real, ProbabilityTheory.cond_apply hH_meas, ENNReal.toReal_mul,
              ENNReal.toReal_inv, Set.inter_comm, ← Measure.real, ← Measure.real,
              inv_mul_le_iff₀ hH_pos, mul_comm] at h1
            exact h1
          have hsplit := condIndepFun_atom_split T hS hcov hCI t s
          rw [← hH_eq] at hsplit
          refine le_of_mul_le_mul_right ?_ hH_pos
          calc P.real ({ω | cov t ω = false} ∩ atom s) * P.real H_t
              = P.real ({ω | cov t ω = false} ∩ H_t) * P.real (atom s) := hsplit
            _ ≤ (α * P.real H_t) * P.real (atom s) :=
                mul_le_mul_of_nonneg_right hscc_t measureReal_nonneg
            _ = (α * P.real (atom s)) * P.real H_t := by ring
      calc (selSet.card : ℝ)⁻¹ * ∑ t ∈ selSet,
              ∫ ω in atom s, (cov t ⁻¹' {false}).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P
          ≤ (selSet.card : ℝ)⁻¹ * ∑ _t ∈ selSet, α * P.real (atom s) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.2 hNpos.le)
        _ = α * P.real (atom s) := by
            simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
  have hsum_atoms : ∑ s : Fin T → Bool, P.real (atom s) = 1 := by
    have hms := measure_biUnion_finset (μ := P) hdisj (fun s _ ↦ hatom_meas s)
    rw [← hpart, measure_univ] at hms
    simpa [Measure.real, ENNReal.toReal_sum (fun s _ ↦ measure_ne_top P _)] using
      (congrArg ENNReal.toReal hms).symm
  calc ∫ ω, f ω ∂P
      = ∑ s : Fin T → Bool, ∫ ω in atom s, f ω ∂P := by
        rw [← setIntegral_univ, hpart, integral_biUnion_finset Finset.univ
          (fun s _ ↦ hatom_meas s) hdisj
          (fun s _ ↦ (integrable_fdpRatio T hS hcov P).integrableOn)]
    _ ≤ ∑ s : Fin T → Bool, α * P.real (atom s) := Finset.sum_le_sum fun s _ ↦ hatom_bound s
    _ = α := by rw [← Finset.mul_sum, hsum_atoms, mul_one]

private lemma exchangeableAt_of_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Z : ℕ → Ω → α} {m T : ℕ} (hexch : TauCeti.Probability.ExchangeableAt P Z T)
    (hZ : ∀ k : Fin T, AEMeasurable (Z k.val) P) (hm : m ≤ T) :
    TauCeti.Probability.ExchangeableAt P Z m := by
  intro σ
  let f : Fin m ↪ Fin T := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  let τ : Equiv.Perm (Fin T) := σ.extendDomain (Equiv.ofInjective f f.injective)
  have hτ : ∀ i : Fin m, τ (Fin.castLE hm i) = Fin.castLE hm (σ i) := fun i ↦ by
    simpa [τ, f] using Equiv.Perm.extendDomain_apply_image σ (Equiv.ofInjective f f.injective) i
  have hblk : TauCeti.Probability.blockLaw P Z (fun i : Fin m ↦ (σ i).val) =
      (TauCeti.Probability.blockLaw P Z (fun j : Fin T ↦ (τ j).val)).map
        (fun x : Fin T → α ↦ fun i : Fin m ↦ x (Fin.castLE hm i)) := by
    rw [TauCeti.Probability.map_blockLaw_reindex P (fun j : Fin T ↦ (τ j).val) (Fin.castLE hm)
      (fun j ↦ hZ (τ j))]
    congr 1; ext i; simp [Function.comp_apply, hτ i]
  rw [hblk, hexch τ, TauCeti.Probability.map_prefixLaw_castLE P hm hZ]

private lemma measurableSet_perm_pred {α G : Type*} [MeasurableSpace α] [Countable G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {M : ℕ} (m : Fin M)
    {R : α → G → Prop} (hR : ∀ g : G, MeasurableSet {x : α | R x g}) :
    MeasurableSet {p : α × (Fin M → G) | R p.1 (p.2 m)} := by
  have hrew : {p : α × (Fin M → G) | R p.1 (p.2 m)} =
      ⋃ g : G, {p : α × (Fin M → G) | p.2 m = g} ∩ {p : α × (Fin M → G) | R p.1 g} := by
    ext ⟨x, gs⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨gs m, rfl, h⟩, fun ⟨g, hg, h⟩ ↦ hg ▸ h⟩
  rw [hrew]
  refine MeasurableSet.iUnion fun g ↦ MeasurableSet.inter ?_ ((hR g).preimage measurable_fst)
  exact ((measurable_pi_apply (X := fun _ : Fin M ↦ G) m).comp measurable_snd)
    (measurableSet_singleton g)

private lemma measurable_pemiStrongCov {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n M : ℕ} [MeasurableSpace (Equiv.Perm (Fin (n + 1)))]
    [DiscreteMeasurableSpace (Equiv.Perm (Fin (n + 1)))]
    {S_seq : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hS : ∀ i : Fin (n + 1),
      Measurable fun p : (Fin i.val → 𝒳 × 𝒴) × 𝒳 ↦ S_seq i p.1 p.2)
    {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) (α : ℝ) :
    Measurable fun p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) ↦
      pemiStrongCov S_seq V p.1 p.2 α := by
  classical
  have htraj := measurable_selectionTrajectory hS
  have hperm_act : ∀ π : Equiv.Perm (Fin (n + 1)),
      Measurable fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ DomMulAct.mk π • z := fun π ↦
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply (π k)
  have hsel_perm : ∀ m : Fin M,
      MeasurableSet {p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) |
        taxonomySelect S_seq {selectionTrajectory S_seq p.1}
          (DomMulAct.mk (p.2 m) • p.1) = true} := fun m ↦ by
    refine measurableSet_perm_pred (R := fun z π ↦
      taxonomySelect S_seq {selectionTrajectory S_seq z} (DomMulAct.mk π • z) = true) m fun π ↦ ?_
    simp only [taxonomySelect_eq_true_iff, Set.mem_singleton_iff]; rw [Set.ofPred_and]
    exact (((measurable_pi_apply (Fin.last n)).comp (htraj.comp (hperm_act π)))
      (measurableSet_singleton true)).inter
      (measurableSet_eq_fun (htraj.comp (hperm_act π)) htraj)
  have hcount : ∀ (R : (Fin (n + 1) → 𝒳 × 𝒴) → Equiv.Perm (Fin (n + 1)) → Prop),
      (∀ m, MeasurableSet {p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) |
        R p.1 (p.2 m)}) →
      Measurable fun p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (n + 1))) ↦
        (((1 : ℕ) + ∑ m : Fin M, if R p.1 (p.2 m) then (1 : ℕ) else 0 : ℕ) : ℝ) := fun _ hR ↦
    (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_const.add (Finset.measurable_sum Finset.univ fun m _ ↦
        Measurable.ite (hR m) measurable_const measurable_const))
  have href_meas := hcount (fun z π ↦ taxonomySelect S_seq {selectionTrajectory S_seq z}
    (DomMulAct.mk π • z) = true) hsel_perm
  have hge_meas := hcount (fun z π ↦ taxonomySelect S_seq {selectionTrajectory S_seq z}
      (DomMulAct.mk π • z) = true ∧ V z ≤ V (DomMulAct.mk π • z)) fun m ↦
    (hsel_perm m).inter (measurableSet_perm_pred
      (R := fun z π ↦ V z ≤ V (DomMulAct.mk π • z)) m fun π ↦
      measurableSet_le hV (hV.comp (hperm_act π)))
  have htrue : MeasurableSet ((fun p : (Fin (n + 1) → 𝒳 × 𝒴) ×
      (Fin M → Equiv.Perm (Fin (n + 1))) ↦ pemiStrongCov S_seq V p.1 p.2 α) ⁻¹' {true}) := by
    convert measurableSet_lt (f := fun _ ↦ α) measurable_const (hge_meas.div href_meas) using 1
    ext ⟨z, πs⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Pi.div_apply,
      pemiStrongCov_eq_true_iff, pemiStrongSetMC_def, pemiTaxSetMC_def, mem_pemiDetSetMC_iff,
      pemiPValueMC_true_label, selMCPValue_def, selMCGeCount_def, selMCRefCard_def, one_smul,
      le_refl, ↓reduceIte, Finset.card_filter]
    congr!
  intro A _
  rw [show A = (if true ∈ A then {true} else ∅) ∪ (if false ∈ A then {false} else ∅) by
    ext b; cases b <;> simp, Set.preimage_union]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact htrue
    · simp
  · split_ifs
    · convert htrue.compl using 1; ext p; simp
    · simp

/-- **Theorem 3 (`thm: fcr`, `method.tex:244-246`)**: under exchangeability of
`(Z_0, ..., Z_{T-1})` and conditional independence of future selection decisions
`{S_{t'}}_{t' > t}` from the coverage indicator of `pemiStrongSetMC` given `(S_0, ..., S_t)`,
the PEMI sequence controls FCR at `α`. -/
theorem thm_fcr {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → 𝒳 × 𝒴} {T M : ℕ}
    (hexch : TauCeti.Probability.ExchangeableAt P Z T)
    (hZ : ∀ k : Fin T, Measurable (Z k.val))
    (S_seq : (i : ℕ) → (Fin i → 𝒳 × 𝒴) → 𝒳 → Bool)
    (hS : ∀ i : Fin T, Measurable fun p : (Fin i.val → 𝒳 × 𝒴) × 𝒳 ↦ S_seq i.val p.1 p.2)
    (V_seq : (t : Fin T) → (Fin (t.val + 1) → 𝒳 × 𝒴) → ℝ)
    (hV : ∀ t : Fin T, Measurable (V_seq t)) {α : ℝ} (hα : 0 ≤ α) :
    let _ : ∀ t : Fin T, MeasurableSpace (Equiv.Perm (Fin (t.val + 1))) := fun _ ↦ ⊤
    let Q := P.prod (Measure.pi fun t : Fin T ↦
      Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (t.val + 1)))))
    FutureSelectionCondIndep T
      (fun t q ↦ S_seq t.val (fun j : Fin t.val ↦ Z j.val q.1) (Z t.val q.1).1)
      (fun t q ↦ pemiStrongCov (fun i : Fin (t.val + 1) ↦ S_seq i.val) (V_seq t)
        (obsPrefix Z t.val q.1) (q.2 t) α)
      (fun t ↦ (hS t).comp (Measurable.prodMk
        (measurable_pi_iff.2 fun j ↦ (hZ ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩).comp measurable_fst)
        (measurable_fst.comp ((hZ t).comp measurable_fst)))) Q →
    falseCoverageRate T
      (fun t q ↦ S_seq t.val (fun j : Fin t.val ↦ Z j.val q.1) (Z t.val q.1).1)
      (fun t q ↦ pemiStrongCov (fun i : Fin (t.val + 1) ↦ S_seq i.val) (V_seq t)
        (obsPrefix Z t.val q.1) (q.2 t) α) Q ≤ α := by
  intro _ _ hCI
  have _ : ∀ t : Fin T, DiscreteMeasurableSpace (Equiv.Perm (Fin (t.val + 1))) :=
    fun _ ↦ ⟨fun _ ↦ trivial⟩
  let Q_t : (t : Fin T) → Measure (Fin M → Equiv.Perm (Fin (t.val + 1))) := fun t ↦
    Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (t.val + 1))))
  have : ∀ t : Fin T, IsProbabilityMeasure (Q_t t) := fun t ↦ by
    have := isProbabilityMeasure_uniformOn (Set.finite_univ : (Set.univ : Set (Equiv.Perm
      (Fin (t.val + 1)))).Finite) Set.univ_nonempty
    exact Measure.pi.instIsProbabilityMeasure _
  let Q_all := Measure.pi Q_t
  have : IsProbabilityMeasure Q_all := Measure.pi.instIsProbabilityMeasure _
  let S_prod : Fin T → (Ω × ((t : Fin T) → Fin M → Equiv.Perm (Fin (t.val + 1)))) → Bool :=
    fun t q ↦ S_seq t.val (fun j : Fin t.val ↦ Z j.val q.1) (Z t.val q.1).1
  let cov_prod : Fin T → (Ω × ((t : Fin T) → Fin M → Equiv.Perm (Fin (t.val + 1)))) → Bool :=
    fun t q ↦ pemiStrongCov (fun i : Fin (t.val + 1) ↦ S_seq i.val) (V_seq t)
      (obsPrefix Z t.val q.1) (q.2 t) α
  have hS_prod : ∀ t : Fin T, Measurable (S_prod t) := fun t ↦ (hS t).comp (Measurable.prodMk
    (measurable_pi_iff.2 fun j ↦ (hZ ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩).comp measurable_fst)
    (measurable_fst.comp ((hZ t).comp measurable_fst)))
  have hcov_prod : ∀ t : Fin T, Measurable (cov_prod t) := fun t ↦
    (measurable_pemiStrongCov (S_seq := fun i : Fin (t.val + 1) ↦ S_seq i.val)
      (fun i ↦ hS (leIdx t i)) (hV t) α).comp
      ((measurable_obsPrefix fun i ↦ hZ (leIdx t i)).prodMap
        (measurable_pi_apply (X := fun s : Fin T ↦ Fin M → Equiv.Perm (Fin (s.val + 1))) t))
  refine thm_fcr_abstract T hS_prod hcov_prod hα (fun t s_hist hpos ↦ ?_) hCI
  let S_pref : (i : Fin (t.val + 1)) → (Fin i.val → 𝒳 × 𝒴) → 𝒳 → Bool := fun i ↦ S_seq i.val
  have hS_pref : ∀ i : Fin (t.val + 1),
      Measurable fun p : (Fin i.val → 𝒳 × 𝒴) × 𝒳 ↦ S_pref i p.1 p.2 := fun i ↦ hS (leIdx t i)
  have hZ_pref : ∀ i : Fin (t.val + 1), Measurable (Z i.val) := fun i ↦ hZ (leIdx t i)
  let ψ := Prod.map (obsPrefix Z t.val)
    (fun πs_all : (s : Fin T) → Fin M → Equiv.Perm (Fin (s.val + 1)) ↦ πs_all t)
  have hψ : Measurable ψ := (measurable_obsPrefix hZ_pref).prodMap (measurable_pi_apply t)
  have hmap_ψ : (P.prod Q_all).map ψ = (P.map (obsPrefix Z t.val)).prod (Q_t t) := by
    rw [← Measure.map_prod_map P Q_all (measurable_obsPrefix hZ_pref) (measurable_pi_apply t),
      (measurePreserving_eval Q_t t).map_eq]
  let E_pref := {p : (Fin (t.val + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (t.val + 1))) |
    (∀ i : Fin t.val, selectionTrajectory S_pref p.1 i.castSucc = s_hist i) ∧
      selectionTrajectory S_pref p.1 (Fin.last t.val) = true}
  have hE_pref_meas : MeasurableSet E_pref := by
    change MeasurableSet ((selectionTrajectory S_pref ∘ Prod.fst) ⁻¹'
      {traj : Fin (t.val + 1) → Bool |
        (∀ i : Fin t.val, traj i.castSucc = s_hist i) ∧ traj (Fin.last t.val) = true})
    exact ((measurable_selectionTrajectory hS_pref).comp measurable_fst) (.of_discrete)
  have hpre_E : ψ ⁻¹' E_pref =
      {q : Ω × ((s : Fin T) → Fin M → Equiv.Perm (Fin (s.val + 1))) |
        (∀ i : Fin t.val, S_prod (ltIdx t i) q = s_hist i) ∧ S_prod t q = true} := by
    ext ⟨ω, πs_all⟩; simp [ψ, E_pref, S_prod, S_pref, selectionTrajectory]
  have hpos_pref : P {ω | (∀ i : Fin t.val,
      selectionTrajectory S_pref (obsPrefix Z t.val ω) i.castSucc = s_hist i) ∧
      selectionTrajectory S_pref (obsPrefix Z t.val ω) (Fin.last t.val) = true} ≠ 0 := by
    rwa [← hpre_E, show ψ ⁻¹' E_pref = {ω | (∀ i : Fin t.val,
        selectionTrajectory S_pref (obsPrefix Z t.val ω) i.castSucc = s_hist i) ∧
      selectionTrajectory S_pref (obsPrefix Z t.val ω) (Fin.last t.val) = true} ×ˢ Set.univ by
      ext ⟨ω, πs_all⟩; simp [ψ, E_pref], Measure.prod_prod, measure_univ, mul_one] at hpos
  let M_pref := {p : (Fin (t.val + 1) → 𝒳 × 𝒴) × (Fin M → Equiv.Perm (Fin (t.val + 1))) |
    (p.1 (Fin.last t.val)).2 ∉ pemiStrongSetMC S_pref (V_seq t) p.1 p.2 α}
  have hM_pref_meas : MeasurableSet M_pref := by
    rw [show M_pref = (fun p ↦ pemiStrongCov S_pref (V_seq t) p.1 p.2 α) ⁻¹' {false} by
      ext p; simp [M_pref]]
    exact (measurable_pemiStrongCov hS_pref (hV t) α) (measurableSet_singleton false)
  have hpre_M : ψ ⁻¹' M_pref =
      {q : Ω × ((s : Fin T) → Fin M → Equiv.Perm (Fin (s.val + 1))) | cov_prod t q = false} := by
    ext ⟨ω, πs_all⟩; simp [ψ, M_pref, cov_prod, S_pref]
  have : IsProbabilityMeasure (((P.map (obsPrefix Z t.val)).prod (Q_t t))[|E_pref]) :=
    cond_isProbabilityMeasure (by
      rw [← hmap_ψ, Measure.map_apply hψ hE_pref_meas, hpre_E]; exact hpos)
  have hcov_ge := lemma_strong_scc (M := M) (exchangeableAt_of_le hexch
    (fun k ↦ (hZ k).aemeasurable) (Nat.succ_le_of_lt t.isLt))
    hZ_pref hS_pref (hV t) hα s_hist hpos_pref
  rw [← hpre_E, ← hpre_M, Measure.real, ← Measure.map_apply hψ hM_pref_meas,
    cond_map_preimage (P.prod Q_all) hψ hE_pref_meas, hmap_ψ, ← Measure.real]
  have := probReal_add_probReal_compl
    (μ := ((P.map (obsPrefix Z t.val)).prod (Q_t t))[|E_pref]) hM_pref_meas
  rw [show M_prefᶜ = {p | (p.1 (Fin.last t.val)).2 ∈ pemiStrongSetMC S_pref (V_seq t) p.1 p.2 α}
    by ext p; simp [M_pref]] at this; linarith

end TaxonomyAndFCR

/-! ### Section 2.6: Generalization to Multiple Test Samples -/

section MultipleTestSamples

/-- Embed `(z, dc)` into `(D_calib, D_test)` by placing `(z (Fin.last n)).1` at test slot `j`
and `dc ⟨l, h⟩` at `l ≠ j`. -/
def multiCalibTestEmbed {𝒳 𝒴 : Type*} {n m : ℕ} (j : Fin m)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (dc : {l : Fin m // l ≠ j} → 𝒳) :
    (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳) :=
  (fun i : Fin n ↦ z i.castSucc,
   fun l : Fin m ↦ if h : l = j then (z (Fin.last n)).1 else dc ⟨l, h⟩)

theorem multiCalibTestEmbed_def {𝒳 𝒴 : Type*} {n m : ℕ} (j : Fin m)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (dc : {l : Fin m // l ≠ j} → 𝒳) :
    multiCalibTestEmbed j z dc = (fun i : Fin n ↦ z i.castSucc,
      fun l : Fin m ↦ if h : l = j then (z (Fin.last n)).1 else dc ⟨l, h⟩) := by rfl

@[simp] theorem multiCalibTestEmbed_fst_apply {𝒳 𝒴 : Type*} {n m : ℕ} (j : Fin m)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (dc : {l : Fin m // l ≠ j} → 𝒳) (i : Fin n) :
    (multiCalibTestEmbed j z dc).1 i = z i.castSucc := by rfl

@[simp] theorem multiCalibTestEmbed_snd_self {𝒳 𝒴 : Type*} {n m : ℕ} (j : Fin m)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (dc : {l : Fin m // l ≠ j} → 𝒳) :
    (multiCalibTestEmbed j z dc).2 j = (z (Fin.last n)).1 := by simp [multiCalibTestEmbed_def]

@[simp] theorem multiCalibTestEmbed_snd_of_ne {𝒳 𝒴 : Type*} {n m : ℕ} (j : Fin m)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (dc : {l : Fin m // l ≠ j} → 𝒳) {l : Fin m} (hl : l ≠ j) :
    (multiCalibTestEmbed j z dc).2 l = dc ⟨l, hl⟩ := by simp [multiCalibTestEmbed_def, hl]

theorem measurable_multiCalibTestEmbed {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m : ℕ} (j : Fin m) :
    Measurable fun p : (Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳) ↦
      multiCalibTestEmbed j p.1 p.2 := by
  refine Measurable.prodMk
    (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst)
    (measurable_pi_iff.2 fun l ↦ ?_)
  by_cases hl : l = j
  · simp only [hl, ↓reduceDIte]
    exact measurable_fst.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst)
  · simp only [hl, ↓reduceDIte]
    exact (measurable_pi_apply (⟨l, hl⟩ : {l : Fin m // l ≠ j})).comp measurable_snd

/-- Selection indicator `j ∈ S_multi D_calib D_test` induced on `(z, dc)`. -/
def multiSelAt {𝒳 𝒴 : Type*} {n m : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (j : Fin m) (dc : {l : Fin m // l ≠ j} → 𝒳) (z : Fin (n + 1) → 𝒳 × 𝒴) : Bool :=
  let p := multiCalibTestEmbed j z dc
  decide (j ∈ S_multi p.1 p.2)

theorem multiSelAt_def {𝒳 𝒴 : Type*} {n m : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (j : Fin m) (dc : {l : Fin m // l ≠ j} → 𝒳) (z : Fin (n + 1) → 𝒳 × 𝒴) :
    multiSelAt S_multi j dc z =
      let p := multiCalibTestEmbed j z dc; decide (j ∈ S_multi p.1 p.2) := by rfl

@[simp] theorem multiSelAt_eq_true_iff {𝒳 𝒴 : Type*} {n m : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (j : Fin m) (dc : {l : Fin m // l ≠ j} → 𝒳) (z : Fin (n + 1) → 𝒳 × 𝒴) :
    multiSelAt S_multi j dc z = true ↔
      j ∈ S_multi (multiCalibTestEmbed j z dc).1 (multiCalibTestEmbed j z dc).2 := by
  simp [multiSelAt_def]

/-- Monte Carlo PEMI reference set for test sample `j` (`method.tex:278`). -/
noncomputable def pemiMultiRefMC {𝒳 𝒴 : Type*} {n m M : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (j : Fin m) (z : Fin (n + 1) → 𝒳 × 𝒴) (dc : {l : Fin m // l ≠ j} → 𝒳)
    (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin (n + 1))) : Finset (Option (Fin M)) :=
  pemiRefOpt (multiSelAt S_multi j dc) (Fin.last n) z y πs

/-- Monte Carlo PEMI $p$-value for test sample `j` (`eq: most general prediction set`). -/
noncomputable def pemiMultiPValueMC {𝒳 𝒴 : Type*} {n m M : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (j : Fin m) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (dc : {l : Fin m // l ≠ j} → 𝒳) (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin (n + 1))) : ℝ :=
  pemiPValueMC (multiSelAt S_multi j dc) V (Fin.last n) z y πs

/-- Monte Carlo PEMI prediction set $\widehat{\mathcal{C}}_{\alpha, n+j}$ for test sample `j`
(`eq: most general prediction set`). -/
noncomputable def pemiMultiSetMC {𝒳 𝒴 : Type*} {n m M : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (j : Fin m) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (dc : {l : Fin m // l ≠ j} → 𝒳) (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) : Set 𝒴 :=
  pemiDetSetMC (multiSelAt S_multi j dc) V (Fin.last n) z πs α

theorem pemiMultiRefMC_def {𝒳 𝒴 : Type*} {n m M : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (j : Fin m) (z : Fin (n + 1) → 𝒳 × 𝒴) (dc : {l : Fin m // l ≠ j} → 𝒳) (y : 𝒴)
    (πs : Fin M → Equiv.Perm (Fin (n + 1))) : pemiMultiRefMC S_multi j z dc y πs =
      pemiRefOpt (multiSelAt S_multi j dc) (Fin.last n) z y πs := by rfl

theorem pemiMultiPValueMC_def {𝒳 𝒴 : Type*} {n m M : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (j : Fin m) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (dc : {l : Fin m // l ≠ j} → 𝒳) (y : 𝒴) (πs : Fin M → Equiv.Perm (Fin (n + 1))) :
    pemiMultiPValueMC S_multi V j z dc y πs =
      pemiPValueMC (multiSelAt S_multi j dc) V (Fin.last n) z y πs := by rfl

theorem pemiMultiSetMC_def {𝒳 𝒴 : Type*} {n m M : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (j : Fin m) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (dc : {l : Fin m // l ≠ j} → 𝒳) (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) :
    pemiMultiSetMC S_multi V j z dc πs α =
      pemiDetSetMC (multiSelAt S_multi j dc) V (Fin.last n) z πs α := by rfl

@[simp] theorem mem_pemiMultiSetMC_iff {𝒳 𝒴 : Type*} {n m M : ℕ}
    (S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m))
    (V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (j : Fin m) (z : Fin (n + 1) → 𝒳 × 𝒴)
    (dc : {l : Fin m // l ≠ j} → 𝒳) (πs : Fin M → Equiv.Perm (Fin (n + 1))) (α : ℝ) (y : 𝒴) :
    y ∈ pemiMultiSetMC S_multi V j z dc πs α ↔ α < pemiMultiPValueMC S_multi V j z dc y πs := by
  simp only [pemiMultiSetMC_def, pemiMultiPValueMC_def, mem_pemiDetSetMC_iff]

private theorem measurable_multiSelAt {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m : ℕ} (j : Fin m) {S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)}
    (hS : Measurable fun p : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳) ↦ S_multi p.1 p.2) :
    Measurable fun p : (Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳) ↦
      multiSelAt S_multi j p.2 p.1 :=
  (Measurable.of_discrete (f := fun fs : Finset (Fin m) ↦ decide (j ∈ fs))).comp
    (hS.comp (measurable_multiCalibTestEmbed j))

private structure MultiSampleState (𝒳 𝒴 : Type*) (n m : ℕ) (j : Fin m) where
  z : Fin (n + 1) → 𝒳 × 𝒴
  dc : {l : Fin m // l ≠ j} → 𝒳

private def multiSampleStateEquiv (𝒳 𝒴 : Type*) (n m : ℕ) (j : Fin m) :
    MultiSampleState 𝒳 𝒴 n m j ≃ (Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳) :=
  { toFun := fun s ↦ (s.z, s.dc), invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private instance instMeasurableSpaceMultiSampleState {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {n m : ℕ} {j : Fin m} :
    MeasurableSpace (MultiSampleState 𝒳 𝒴 n m j) :=
  MeasurableSpace.comap (multiSampleStateEquiv 𝒳 𝒴 n m j) inferInstance

private def multiSampleStateMeasEquiv {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (n m : ℕ) (j : Fin m) :
    MultiSampleState 𝒳 𝒴 n m j ≃ᵐ (Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳) where
  toEquiv := multiSampleStateEquiv 𝒳 𝒴 n m j
  measurable_toFun := Measurable.of_comap_le le_rfl
  measurable_invFun := Measurable.of_comap_le (by
    dsimp only [instMeasurableSpaceMultiSampleState]
    rw [MeasurableSpace.comap_comp]; simp [MeasurableSpace.comap_id])

private instance instMulActionMultiSampleState {𝒳 𝒴 : Type*} {n m : ℕ} {j : Fin m} :
    MulAction (DomMulAct (Equiv.Perm (Fin (n + 1)))) (MultiSampleState 𝒳 𝒴 n m j) :=
  { smul := fun g s ↦ ⟨g • s.z, s.dc⟩,
    one_smul := fun ⟨_, _⟩ ↦ rfl, mul_smul := fun _ _ ⟨_, _⟩ ↦ rfl }

private instance instMeasurableConstSMulMultiSampleState {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {n m : ℕ} {j : Fin m} :
    MeasurableConstSMul (DomMulAct (Equiv.Perm (Fin (n + 1)))) (MultiSampleState 𝒳 𝒴 n m j) where
  measurable_const_smul g := Measurable.of_comap_le (by
    dsimp only [instMeasurableSpaceMultiSampleState]
    rw [MeasurableSpace.comap_comp]
    exact (((measurable_const_smul g).prodMap measurable_id).comp
      (multiSampleStateMeasEquiv n m j).measurable).comap_le)

private theorem multiSampleState_coverage {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m M : ℕ} [MeasurableSpace (Equiv.Perm (Fin (n + 1)))]
    [DiscreteMeasurableSpace (Equiv.Perm (Fin (n + 1)))] (j : Fin m)
    {P_pair : Measure ((Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳))}
    [IsProbabilityMeasure P_pair]
    (hinv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1))))
      (P_pair.map (multiSampleStateMeasEquiv n m j).symm))
    {S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)}
    (hS : Measurable fun p : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳) ↦ S_multi p.1 p.2)
    {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α)
    (hpos : P_pair {p | multiSelAt S_multi j p.2 p.1 = true} ≠ 0) :
    ((P_pair.prod (Measure.pi fun _ : Fin M ↦
        uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))))[|
        {q | multiSelAt S_multi j q.1.2 q.1.1 = true}]).real
        {q | (q.1.1 (Fin.last n)).2 ∈ pemiMultiSetMC S_multi V j q.1.1 q.1.2 q.2 α} ≥ 1 - α := by
  let _ : MeasurableSpace (DomMulAct (Equiv.Perm (Fin (n + 1)))) := ⊤
  have : DiscreteMeasurableSpace (DomMulAct (Equiv.Perm (Fin (n + 1)))) := ⟨fun _ ↦ trivial⟩
  let e := multiSampleStateMeasEquiv (𝒳 := 𝒳) (𝒴 := 𝒴) n m j
  let P_st := P_pair.map e.symm
  have : IsProbabilityMeasure P_st := isProbMap P_pair e.symm.measurable
  let Qp := Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  let sel_st : MultiSampleState 𝒳 𝒴 n m j → Bool := fun s ↦ multiSelAt S_multi j s.dc s.z
  let V_st : MultiSampleState 𝒳 𝒴 n m j → ℝ := fun s ↦ V s.z
  have hsel_st : Measurable sel_st := (measurable_multiSelAt j hS).comp e.measurable
  have hV_st : Measurable V_st := (hV.comp measurable_fst).comp e.measurable
  have hpos_st : P_st {s | sel_st s = true} ≠ 0 := by
    rw [show {s | sel_st s = true} = sel_st ⁻¹' {true} from rfl,
      Measure.map_apply e.symm.measurable (hsel_st (measurableSet_singleton true))]
    exact hpos
  let ψ := Prod.map e.symm (id : (Fin M → Equiv.Perm (Fin (n + 1))) → _)
  have hψ : Measurable ψ := e.symm.measurable.prodMap measurable_id
  have hmap_ψ : (P_pair.prod Qp).map ψ = P_st.prod Qp := by
    rw [← Measure.map_prod_map P_pair Qp e.symm.measurable measurable_id, Measure.map_id]
  let Sa := {r : MultiSampleState 𝒳 𝒴 n m j × (Fin M → Equiv.Perm (Fin (n + 1))) |
    sel_st r.1 = true}
  have hSa : MeasurableSet Sa := (hsel_st.comp measurable_fst) (measurableSet_singleton true)
  let Ea := {r : MultiSampleState 𝒳 𝒴 n m j × (Fin M → Equiv.Perm (Fin (n + 1))) |
    α < selMCPValue sel_st V_st r.1 fun m ↦ DomMulAct.mk (r.2 m)}
  have hEa : MeasurableSet Ea :=
    measurableSet_lt measurable_const ((measurable_selMCPValue hsel_st hV_st).comp
      (measurable_id.prodMap (Measurable.of_discrete (f := fun πs : Fin M →
        Equiv.Perm (Fin (n + 1)) ↦ fun m ↦ DomMulAct.mk (πs m)))))
  have hEp : {q : ((Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳)) ×
      (Fin M → Equiv.Perm (Fin (n + 1))) |
      (q.1.1 (Fin.last n)).2 ∈ pemiMultiSetMC S_multi V j q.1.1 q.1.2 q.2 α} = ψ ⁻¹' Ea := by
    ext ⟨⟨z, dc⟩, πs⟩
    have hval : selMCPValue sel_st V_st (e.symm (z, dc)) (fun m ↦ DomMulAct.mk (πs m)) =
        selMCPValue (multiSelAt S_multi j dc) V z (fun m ↦ DomMulAct.mk (πs m)) := by
      simp only [selMCPValue_def, selMCGeCount_def, selMCRefCard_def]; rfl
    simp only [Set.mem_ofPred_eq, mem_pemiMultiSetMC_iff, pemiMultiPValueMC_def,
      pemiPValueMC_true_label, Set.mem_preimage, Ea, ψ, Prod.map_apply, id_eq, hval]
  rw [ge_iff_le, show {q : ((Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳)) ×
      (Fin M → Equiv.Perm (Fin (n + 1))) |
      multiSelAt S_multi j q.1.2 q.1.1 = true} = ψ ⁻¹' Sa from rfl, hEp,
    Measure.real, ← Measure.map_apply hψ hEa,
    cond_map_preimage (P_pair.prod Qp) hψ hSa, hmap_ψ, ← Measure.real]
  exact cond_selMCPValue_gt_ge hinv hsel_st hV_st hα hpos_st

/-- **Theorem 4 (`thm: most general scc`, `eq: thm most general dtm`)**: when the calibration and
target test point `(Z_1, ..., Z_n, Z_{n+j})` are exchangeable conditional on the remaining test
covariates `D_j^c = (X_{n+l})_{l ≠ j}` (represented by a Markov kernel `κ`), `pemiMultiSetMC`
achieves finite-sample selection-conditional coverage at least `1 - α`. -/
theorem thm_most_general_scc {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m M : ℕ} (j : Fin m)
    {ν : Measure ({l : Fin m // l ≠ j} → 𝒳)} [IsProbabilityMeasure ν]
    {κ : ProbabilityTheory.Kernel ({l : Fin m // l ≠ j} → 𝒳) (Fin (n + 1) → 𝒳 × 𝒴)}
    [IsMarkovKernel κ]
    (hκ : ∀ dc : {l : Fin m // l ≠ j} → 𝒳,
      IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin (n + 1)))) (κ dc))
    {S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)}
    (hS : Measurable fun p : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳) ↦ S_multi p.1 p.2)
    {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α)
    (hpos : ((ν ⊗ₘ κ).map Prod.swap) {p | multiSelAt S_multi j p.2 p.1 = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    ((((ν ⊗ₘ κ).map Prod.swap).prod
        (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))))[|
        {q : ((Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳)) ×
            (Fin M → Equiv.Perm (Fin (n + 1))) |
          multiSelAt S_multi j q.1.2 q.1.1 = true}]).real
        {q : ((Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳)) ×
            (Fin M → Equiv.Perm (Fin (n + 1))) |
          (q.1.1 (Fin.last n)).2 ∈ pemiMultiSetMC S_multi V j q.1.1 q.1.2 q.2 α} ≥ 1 - α := by
  intro _; have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure ((ν ⊗ₘ κ).map Prod.swap) := isProbMap (ν ⊗ₘ κ) measurable_swap
  let e := multiSampleStateMeasEquiv (𝒳 := 𝒳) (𝒴 := 𝒴) n m j
  refine multiSampleState_coverage j (fun g ↦ ?_) hS hV hα hpos
  ext s hs
  have hsmul : Measurable (fun st : MultiSampleState 𝒳 𝒴 n m j ↦ g • st) :=
    measurable_const_smul g
  have h2 : MeasurableSet (Prod.swap ⁻¹' (e.symm ⁻¹' s)) :=
    measurable_swap (e.symm.measurable hs)
  rw [Measure.map_apply hsmul hs, Measure.map_apply e.symm.measurable (hsmul hs),
    Measure.map_apply e.symm.measurable hs, Measure.map_apply measurable_swap (e.symm.measurable
    (hsmul hs)), Measure.map_apply measurable_swap (e.symm.measurable hs),
    Measure.compProd_apply (measurable_swap (e.symm.measurable (hsmul hs))),
    Measure.compProd_apply h2]
  refine lintegral_congr fun dc ↦ ?_
  rw [show Prod.mk dc ⁻¹' (Prod.swap ⁻¹' (e.symm ⁻¹' ((fun st ↦ g • st) ⁻¹' s))) =
      (fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ g • z) ⁻¹' (Prod.mk dc ⁻¹' (Prod.swap ⁻¹' (e.symm ⁻¹' s))) by
      ext z; rfl,
    ← Measure.map_apply (measurable_const_smul g) (measurable_prodMk_left h2), hκ dc g]

/-- Extract `(Z_0, ..., Z_{n-1}, Z_{n+j})` and `(X_{n+l})_{l ≠ j}` from `Z` (`method.tex:295`). -/
def jointMultiObs {Ω 𝒳 𝒴 : Type*} (Z : ℕ → Ω → 𝒳 × 𝒴) (n m : ℕ) (j : Fin m) (ω : Ω) :
    (Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳) :=
  (Fin.snoc (fun i : Fin n ↦ Z i.val ω) (Z (n + j.val) ω),
   fun l : {l : Fin m // l ≠ j} ↦ (Z (n + l.1.val) ω).1)

theorem jointMultiObs_def {Ω 𝒳 𝒴 : Type*} (Z : ℕ → Ω → 𝒳 × 𝒴) (n m : ℕ) (j : Fin m) (ω : Ω) :
    jointMultiObs Z n m j ω = (Fin.snoc (fun i : Fin n ↦ Z i.val ω) (Z (n + j.val) ω),
      fun l : {l : Fin m // l ≠ j} ↦ (Z (n + l.1.val) ω).1) := by rfl

theorem measurable_jointMultiObs {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {Z : ℕ → Ω → 𝒳 × 𝒴} {n m : ℕ} (j : Fin m)
    (hZ : ∀ k : Fin (n + m), Measurable (Z k.val)) : Measurable (jointMultiObs Z n m j) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_)
    (measurable_pi_iff.2 fun l ↦ measurable_fst.comp (hZ (Fin.natAdd n l.1)))
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · simpa [jointMultiObs_def] using hZ (Fin.natAdd n j)
  · simpa [jointMultiObs_def] using hZ (Fin.castAdd m i₀)

private def multiSplitEquiv {n m : ℕ} (j : Fin m) :
    Fin (n + 1) ⊕ {l : Fin m // l ≠ j} ≃ Fin (n + m) where
  toFun := Sum.elim (Fin.lastCases (Fin.natAdd n j) (Fin.castAdd m)) fun l ↦ Fin.natAdd n l.1
  invFun k := Fin.addCases (fun i : Fin n ↦ Sum.inl i.castSucc)
    (fun l : Fin m ↦ if h : l = j then Sum.inl (Fin.last n) else Sum.inr ⟨l, h⟩) k
  left_inv x := by
    rcases x with i | l
    · exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
    · simp [l.2]
  right_inv k := Fin.addCases (fun _ ↦ by simp) (fun l ↦ by by_cases h : l = j <;> simp [h]) k

/-- **Deduction from standard joint exchangeability (`method.tex:295`)**: if `(Z_1, ..., Z_{n+m})`
are jointly exchangeable, then `pemiMultiSetMC` achieves finite-sample selection-conditional
coverage at least `1 - α` for every test sample `j`. -/
theorem thm_most_general_scc_of_joint_exchangeable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → 𝒳 × 𝒴} {n m M : ℕ} (j : Fin m)
    (hexch : TauCeti.Probability.ExchangeableAt μ Z (n + m))
    (hZ : ∀ k : Fin (n + m), Measurable (Z k.val))
    {S_multi : (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m)}
    (hS : Measurable fun p : (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳) ↦ S_multi p.1 p.2)
    {V : (Fin (n + 1) → 𝒳 × 𝒴) → ℝ} (hV : Measurable V) {α : ℝ} (hα : 0 ≤ α)
    (hpos : μ {ω | multiSelAt S_multi j (jointMultiObs Z n m j ω).2
      (jointMultiObs Z n m j ω).1 = true} ≠ 0) :
    let _ : MeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⊤
    (((μ.map (jointMultiObs Z n m j)).prod
        (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))))[|
        {q : ((Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳)) ×
            (Fin M → Equiv.Perm (Fin (n + 1))) |
          multiSelAt S_multi j q.1.2 q.1.1 = true}]).real
        {q : ((Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳)) ×
            (Fin M → Equiv.Perm (Fin (n + 1))) |
          (q.1.1 (Fin.last n)).2 ∈ pemiMultiSetMC S_multi V j q.1.1 q.1.2 q.2 α} ≥ 1 - α := by
  intro _; have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin (n + 1))) := ⟨fun _ ↦ trivial⟩
  have hobs := measurable_jointMultiObs j hZ
  have : IsProbabilityMeasure (μ.map (jointMultiObs Z n m j)) := isProbMap μ hobs
  let e_st := multiSampleStateMeasEquiv (𝒳 := 𝒳) (𝒴 := 𝒴) n m j
  let e_idx := multiSplitEquiv (n := n) (m := m) j
  let Ψ : (Fin (n + m) → 𝒳 × 𝒴) → MultiSampleState 𝒳 𝒴 n m j := fun w ↦
    ⟨fun i : Fin (n + 1) ↦ w (e_idx (Sum.inl i)),
     fun l : {l : Fin m // l ≠ j} ↦ (w (e_idx (Sum.inr l))).1⟩
  have hΨ : Measurable Ψ := Measurable.of_comap_le (by
    dsimp only [instMeasurableSpaceMultiSampleState]; rw [MeasurableSpace.comap_comp]
    exact ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply (e_idx (Sum.inl i))).prodMk
      (measurable_pi_iff.2 fun l ↦
        measurable_fst.comp (measurable_pi_apply (e_idx (Sum.inr l))))).comap_le)
  have hcomp : e_st.symm ∘ jointMultiObs Z n m j =
      Ψ ∘ fun ω (k : Fin (n + m)) ↦ Z k.val ω := by
    funext ω; apply e_st.injective
    refine Prod.ext (funext fun i ↦ ?_) (funext fun l ↦ ?_)
    · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;>
        simp [e_st, multiSampleStateMeasEquiv, multiSampleStateEquiv, jointMultiObs_def, Ψ,
          e_idx, multiSplitEquiv]
    · simp [e_st, multiSampleStateMeasEquiv, multiSampleStateEquiv, jointMultiObs_def, Ψ,
        e_idx, multiSplitEquiv]
  have hmap_st : (μ.map (jointMultiObs Z n m j)).map e_st.symm =
      (TauCeti.Probability.prefixLaw μ Z (n + m)).map Ψ := by
    rw [Measure.map_map e_st.symm.measurable hobs, hcomp,
      ← Measure.map_map hΨ (measurable_pi_iff.2 fun k ↦ hZ k),
      TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  have hpre_inv := isGroupInvariantLaw_domMulAct_prefixLaw hexch fun k ↦ (hZ k).aemeasurable
  refine multiSampleState_coverage j (fun g ↦ ?_) hS hV hα ?_
  · let π : Equiv.Perm (Fin (n + 1)) := DomMulAct.mk.symm g
    let σ : Equiv.Perm (Fin (n + m)) := e_idx.permCongr (Equiv.Perm.sumCongr π 1)
    have hcomm : (fun st : MultiSampleState 𝒳 𝒴 n m j ↦ g • st) ∘ Ψ =
        Ψ ∘ (fun w : Fin (n + m) → 𝒳 × 𝒴 ↦ DomMulAct.mk σ • w) := by
      funext w; apply e_st.injective
      refine Prod.ext (funext fun i ↦ ?_) (funext fun l ↦ ?_)
      · change w (e_idx (Sum.inl (π i))) = w (σ (e_idx (Sum.inl i))); simp [σ]
      · change (w (e_idx (Sum.inr l))).1 = (w (σ (e_idx (Sum.inr l)))).1; simp [σ]
    rw [hmap_st, Measure.map_map (measurable_const_smul g) hΨ, hcomm,
      ← Measure.map_map hΨ (measurable_const_smul (DomMulAct.mk σ)), hpre_inv (DomMulAct.mk σ)]
  · rwa [show {p | multiSelAt S_multi j p.2 p.1 = true} =
          (fun p : (Fin (n + 1) → 𝒳 × 𝒴) × ({l : Fin m // l ≠ j} → 𝒳) ↦
            multiSelAt S_multi j p.2 p.1) ⁻¹' {true} from rfl,
      Measure.map_apply hobs ((measurable_multiSelAt j hS) (measurableSet_singleton true))]

end MultipleTestSamples

end Papers.arxiv_2602_10018
