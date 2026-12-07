module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09291.CausalITE
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Observational and Randomized ITE Extensions (Corollaries 5.1, 5.3, and 5.4)

Complements `Papers.arxiv_2307_09291.CausalITE` for Section 5 (`ite.tex`) of Jin and Candès
(`arXiv:2307.09291v1`) under standard Lean axioms: deterministic unweighted BH
(`ite_randomized_bh_{tieInclusive_fdr_le,det_fdr_le_of_ae_ne,det_fdr_le_of_atomless}`), Erratum 1
(`ite_randomized_bh_strict_tie_counterexample`), atomless strict-`<` Corollary 5.3
(`ite_weight_{Dtm,Homo,Hete}_fdr_le_of_atomless`), and Corollary 5.4 extensions
(`ite_estPropensity_{tieHomo,tieHete}_fdr_le`,
`ite_estPropensity_{Dtm,Homo,Hete}_fdr_le_of_atomless`).
-/

public section

open MeasureTheory ProbabilityTheory Set Statistics Filter
open scoped ENNReal Finset

namespace Papers.arxiv_2307_09291

section Helpers

private lemma ite_qjoint_and_pi {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ_pop : Measure Ω} [IsProbabilityMeasure μ_pop] {X : Ω → 𝒳}
    {O : Bool → Ω → 𝒴} {A : Ω → Bool} (hX : Measurable X) (hO₀ : Measurable (O false))
    (hO₁ : Measurable (O true)) (hA : Measurable A) (hπ_pos : 0 < μ_pop {ω | A ω = true})
    (hπ_lt : μ_pop {ω | A ω = true} < 1) :
    IsProbabilityMeasure
        ((μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))) ∧
      ((μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))).map Prod.fst =
        (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω)) ∧
      0 < μ_pop.real {ω | A ω = true} ∧ μ_pop.real {ω | A ω = true} < 1 := by
  have hS₁_m : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  have hc : {ω | A ω = true}ᶜ = {ω | A ω = false} := by ext ω; cases h : A ω <;> simp [h]
  have hS₀ : μ_pop {ω | A ω = false} ≠ 0 := by
    rw [← hc, measure_compl hS₁_m (measure_ne_top μ_pop _), measure_univ]
    exact (tsub_pos_of_lt hπ_lt).ne'
  have _ : IsProbabilityMeasure (μ_pop[|{ω | A ω = false}]) := cond_isProbabilityMeasure hS₀
  have hXO₀ : Measurable fun ω ↦ ((X ω, O true ω), O false ω) := (hX.prodMk hO₁).prodMk hO₀
  have h0 : 0 < μ_pop.real {ω | A ω = false} := ENNReal.toReal_pos hS₀ (measure_ne_top μ_pop _)
  have hs := measureReal_union (μ := μ_pop) disjoint_compl_right hS₁_m.compl
  rw [Set.union_compl_self, probReal_univ, hc] at hs
  refine ⟨(Measure.isProbabilityMeasure_map_iff hXO₀.aemeasurable).mpr inferInstance,
    (Measure.map_map measurable_fst hXO₀).trans rfl,
    ENNReal.toReal_pos hπ_pos.ne' (measure_ne_top μ_pop _), by linarith⟩

private lemma iIndepFun_of_map {ι Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {φ : Ω → α} (hφ : Measurable φ) {F : ι → α → β}
    (hF : ∀ k, Measurable (F k)) (h_ind : iIndepFun F (μ.map φ)) :
    iIndepFun (fun k ω ↦ F k (φ ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h_ind ⊢; intro S sets hsets
  rw [show μ (⋂ k ∈ S, (fun ω ↦ F k (φ ω)) ⁻¹' sets k) = (μ.map φ) (⋂ k ∈ S, F k ⁻¹' sets k)
      from by rw [Measure.map_apply hφ (Finset.measurableSet_biInter S fun k hk ↦
        hF k (hsets k hk))]; congr 1; ext ω; simp, h_ind S hsets]
  exact Finset.prod_congr rfl fun k hk ↦ by rw [Measure.map_apply hφ (hF k (hsets k hk))]; rfl

private lemma indepFun_of_map {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {φ : Ω → α} (hφ : Measurable φ)
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g)
    (h_ind : IndepFun f g (μ.map φ)) : IndepFun (f ∘ φ) (g ∘ φ) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h_ind ⊢; intro s t hs ht
  rw [show (f ∘ φ) ⁻¹' s ∩ (g ∘ φ) ⁻¹' t = φ ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) from rfl,
    ← Measure.map_apply hφ ((hf hs).inter (hg ht)), h_ind s t hs ht,
    Measure.map_apply hφ (hf hs), Measure.map_apply hφ (hg ht)]; rfl

private lemma ite_obs_laws_of_map {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {n m : ℕ} (P : Measure (𝒳 × 𝒴)) {Q_joint : Measure ((𝒳 × 𝒴) × 𝒴)}
    {Q : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q_joint]
    (hQ_eq : Q_joint.map Prod.fst = Q) {μ : Measure Ω}
    {φ : Ω → (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)} (hφ : Measurable φ)
    (hmap : μ.map φ = (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)) :
    Measurable (fun ω ↦ (φ ω).1) ∧ Measurable (fun ω l ↦ ((φ ω).2 l).1) ∧
      Measurable (fun ω l ↦ ((φ ω).2 l).2) ∧ (∀ i : Fin n, μ.map (fun ω ↦ (φ ω).1 i) = P) ∧
      (∀ j : Fin m, μ.map (fun ω ↦ ((φ ω).2 j).1) = Q) ∧ (∀ j : Fin m, iIndepFun (fun
        (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ (φ ω).1 i)
          (fun l ↦ if l = j then ((φ ω).2 j).1 else (((φ ω).2 l).1.1, ((φ ω).2 l).2)) k) μ) := by
  refine ⟨measurable_fst.comp hφ, measurable_pi_iff.mpr fun l ↦ measurable_fst.comp
      ((measurable_pi_apply l).comp (measurable_snd.comp hφ)), measurable_pi_iff.mpr fun l ↦
      measurable_snd.comp ((measurable_pi_apply l).comp (measurable_snd.comp hφ)), fun i ↦ ?_,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [show (fun ω ↦ (φ ω).1 i) = ((fun f : Fin n → 𝒳 × 𝒴 ↦ f i) ∘ Prod.fst) ∘ φ from rfl,
      ← Measure.map_map ((measurable_pi_apply i).comp measurable_fst) hφ, hmap,
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq]
  · rw [show (fun ω ↦ ((φ ω).2 j).1) =
        (Prod.fst ∘ (fun f : Fin m → (𝒳 × 𝒴) × 𝒴 ↦ f j) ∘ Prod.snd) ∘ φ from rfl,
      ← Measure.map_map (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)) hφ,
      hmap, ← Measure.map_map measurable_fst ((measurable_pi_apply j).comp measurable_snd),
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin m ↦ Q_joint) j).map_eq, hQ_eq]
  · let mp1 : MeasurePreserving (fun f (i : Fin n) ↦ (Sum.inl (f i) : 𝒳 × 𝒴 ⊕ (𝒳 × 𝒴) × 𝒴))
        (Measure.pi fun _ ↦ P) (Measure.pi fun _ ↦ P.map Sum.inl) :=
      ⟨measurable_pi_iff.mpr fun i ↦ measurable_inl.comp (measurable_pi_apply i),
        Measure.pi_map_pi fun _ ↦ measurable_inl.aemeasurable⟩
    let mp2 : MeasurePreserving (fun g (l : Fin m) ↦ (Sum.inr (g l) : 𝒳 × 𝒴 ⊕ (𝒳 × 𝒴) × 𝒴))
        (Measure.pi fun _ ↦ Q_joint) (Measure.pi fun _ ↦ Q_joint.map Sum.inr) :=
      ⟨measurable_pi_iff.mpr fun l ↦ measurable_inr.comp (measurable_pi_apply l),
        Measure.pi_map_pi fun _ ↦ measurable_inr.aemeasurable⟩
    let ψ : Fin n ⊕ Fin m → 𝒳 × 𝒴 ⊕ (𝒳 × 𝒴) × 𝒴 → 𝒳 × 𝒴 := fun k ↦ match k with
      | Sum.inl _ => Sum.elim id fun p ↦ p.1
      | Sum.inr l => Sum.elim id fun p ↦ if l = j then p.1 else (p.1.1, p.2)
    have hψ (k : Fin n ⊕ Fin m) : Measurable (ψ k) := by
      cases k with
      | inl _ => exact measurable_id.sumElim measurable_fst
      | inr l => by_cases hlj : l = j <;> simp only [ψ, hlj, ↓reduceIte]
                 exacts [measurable_id.sumElim measurable_fst,
                   measurable_id.sumElim
                     ((measurable_fst.comp measurable_fst).prodMk measurable_snd)]
    have _ : IsProbabilityMeasure (P.map (Sum.inl : 𝒳 × 𝒴 → 𝒳 × 𝒴 ⊕ (𝒳 × 𝒴) × 𝒴)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_inl (α := 𝒳 × 𝒴)
        (β := (𝒳 × 𝒴) × 𝒴)).aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure
        (Q_joint.map (Sum.inr : (𝒳 × 𝒴) × 𝒴 → 𝒳 × 𝒴 ⊕ (𝒳 × 𝒴) × 𝒴)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_inr (α := 𝒳 × 𝒴)
        (β := (𝒳 × 𝒴) × 𝒴)).aemeasurable).mpr inferInstance
    let F : Fin n ⊕ Fin m → (Fin n → 𝒳 × 𝒴 ⊕ (𝒳 × 𝒴) × 𝒴) ×
        (Fin m → 𝒳 × 𝒴 ⊕ (𝒳 × 𝒴) × 𝒴) → 𝒳 × 𝒴 :=
      fun k p ↦ ψ k (Sum.elim (fun i ↦ p.1 i) (fun l ↦ p.2 l) k)
    have hind := (iIndepFun_sum_prod_pi (P := P.map Sum.inl) (Q := Q_joint.map Sum.inr)
      (n := n) (m := m)).comp ψ hψ
    rw [show (fun k ↦ ψ k ∘ fun ω ↦ Sum.elim (fun i ↦ ω.1 i) (fun l ↦ ω.2 l) k) = F from rfl,
      ← (mp1.prod mp2).map_eq] at hind
    have hF (k : Fin n ⊕ Fin m) : Measurable (F k) := by cases k with
      | inl i => exact (hψ (Sum.inl i)).comp ((measurable_pi_apply i).comp measurable_fst)
      | inr l => exact (hψ (Sum.inr l)).comp ((measurable_pi_apply l).comp measurable_snd)
    have hind_raw : iIndepFun (fun (k : Fin n ⊕ Fin m)
          (d : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) ↦ Sum.elim (fun i ↦ d.1 i)
        (fun l ↦ if l = j then (d.2 j).1 else ((d.2 l).1.1, (d.2 l).2)) k)
        ((Measure.pi fun _ ↦ P).prod (Measure.pi fun _ ↦ Q_joint)) := by
      convert iIndepFun_of_map (mp1.prod mp2).measurable hF hind using 2 with k
      cases k with | inl i => rfl | inr l => funext d; by_cases hlj : l = j <;> simp [F, ψ, hlj]
    refine iIndepFun_of_map hφ (fun k ↦ ?_) (hmap ▸ hind_raw); cases k with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr l => by_cases hlj : l = j <;> simp only [Sum.elim_inr, hlj, ↓reduceIte]
               exacts [measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd),
                 (measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply l).comp
                   measurable_snd))).prodMk (measurable_snd.comp ((measurable_pi_apply l).comp
                   measurable_snd))]

private lemma unitInterval_real_Iic_le (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure.real (Set.Iic u) ≤ u := by
  have hi : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min 1 u) := by
    ext x; simp [le_min_iff, and_comm, and_left_comm]
  rw [Measure.real, unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iic, hi,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min zero_le_one hu.1)]
  exact min_le_right 1 u

private lemma ite_obs_homo_unif {Ω_d : Type*} [MeasurableSpace Ω_d] {μ_d : Measure Ω_d}
    [IsProbabilityMeasure μ_d] (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (μ_d.prod unitIntervalMeasure).real {ω | ω.2 ≤ u} ≤ u := by
  rw [show {ω : Ω_d × ℝ | ω.2 ≤ u} = Set.univ ×ˢ Set.Iic u from by ext ω; simp,
    Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real]
  exact unitInterval_real_Iic_le u hu

private lemma ite_obs_hete_unif {Ω_d : Type*} [MeasurableSpace Ω_d] {m : ℕ}
    {μ_d : Measure Ω_d} [IsProbabilityMeasure μ_d] :
    (∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (μ_d.prod (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure)).real {ω | ω.2 j ≤ u} ≤ u) ∧
      iIndepFun (fun j (ω : Ω_d × (Fin m → ℝ)) ↦ ω.2 j)
        (μ_d.prod (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure)) := by
  refine ⟨fun j u hu ↦ ?_, iIndepFun_of_map measurable_snd (fun j ↦ measurable_pi_apply j) ?_⟩
  · rw [show {ω : Ω_d × (Fin m → ℝ) | ω.2 j ≤ u} =
        Set.univ ×ˢ ((fun f : Fin m → ℝ ↦ f j) ⁻¹' Set.Iic u) from by ext ω; simp,
      Measure.real, Measure.prod_prod, measure_univ, one_mul,
      ← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic,
      (measurePreserving_eval (fun _ : Fin m ↦ unitIntervalMeasure) j).map_eq, ← Measure.real]
    exact unitInterval_real_Iic_le u hu
  · rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

end Helpers

section DeterministicBH

variable {𝒳 𝒴 Ω_pop : Type*}

private lemma pval_const_one_swap_mono {n : ℕ} (R : ℝ → ℝ → Prop) [DecidableRel R]
    (hR : ∀ {a b c : ℝ}, a ≤ b → R b c → R a c) (V : 𝒳 → 𝒴 → ℝ) (z : Fin (n + 1) → 𝒳 × 𝒴)
    {k₁ k₂ : Fin (n + 1)} (hk : V (z k₁).1 (z k₁).2 ≤ V (z k₂).1 (z k₂).2) (v_test : ℝ) :
    ((∑ i : Fin n, if R (V ((z ∘ Equiv.swap k₁ (Fin.last n)) (Fin.castSucc i)).1
            ((z ∘ Equiv.swap k₁ (Fin.last n)) (Fin.castSucc i)).2) v_test
          then (1 : ℝ) else 0) + 1) / ((n : ℝ) + 1) ≤
      ((∑ i : Fin n, if R (V ((z ∘ Equiv.swap k₂ (Fin.last n)) (Fin.castSucc i)).1
            ((z ∘ Equiv.swap k₂ (Fin.last n)) (Fin.castSucc i)).2) v_test
          then (1 : ℝ) else 0) + 1) / ((n : ℝ) + 1) := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hs (k : Fin (n + 1)) : (∑ i : Fin n, if R (V ((z ∘ Equiv.swap k (Fin.last n))
      (Fin.castSucc i)).1 ((z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i)).2) v_test
      then (1 : ℝ) else 0) + (if R (V (z k).1 (z k).2) v_test then (1 : ℝ) else 0) =
      ∑ i : Fin (n + 1), if R (V (z i).1 (z i).2) v_test then (1 : ℝ) else 0 :=
    (by rw [Fin.sum_univ_castSucc]; simp [Function.comp_apply] : _ =
      ∑ i : Fin (n + 1), if R (V (z (Equiv.swap k (Fin.last n) i)).1
        (z (Equiv.swap k (Fin.last n) i)).2) v_test then (1 : ℝ) else 0).trans
      (Equiv.sum_comp (Equiv.swap k (Fin.last n))
        fun i ↦ if R (V (z i).1 (z i).2) v_test then (1 : ℝ) else 0)
  have hle : (if R (V (z k₂).1 (z k₂).2) v_test then (1 : ℝ) else 0) ≤
      if R (V (z k₁).1 (z k₁).2) v_test then (1 : ℝ) else 0 := by
    split_ifs with h₂ h₁ h₁; exacts [le_rfl, absurd (hR hk h₂) h₁, zero_le_one, le_rfl]
  linarith [hs k₁, hs k₂]

private lemma sum_pval_inv_antitone_le {n m' : ℕ} {q : ℝ} (hq : 0 ≤ q) (V : 𝒳 → 𝒴 → ℝ)
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun_swap : ∀ (z : Fin (n + 1) → 𝒳 × 𝒴) {k₁ k₂ : Fin (n + 1)},
      V (z k₁).1 (z k₁).2 ≤ V (z k₂).1 (z k₂).2 → ∀ x c,
      pFun (fun i ↦ (z ∘ Equiv.swap k₁ (Fin.last n)) (Fin.castSucc i)) x c ≤
        pFun (fun i ↦ (z ∘ Equiv.swap k₂ (Fin.last n)) (Fin.castSucc i)) x c)
    (z : Fin (n + 1) → 𝒳 × 𝒴) (rest : Fin m' → (𝒳 × 𝒴) × 𝒴) (j : Fin (m' + 1)) :
    let pVec (k : Fin (n + 1)) (l : Fin (m' + 1)) : ℝ := if hlj : l = j then 0 else pFun
      (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
      (rest ((finSuccAboveEquiv j).symm ⟨l, hlj⟩)).1.1
      (rest ((finSuccAboveEquiv j).symm ⟨l, hlj⟩)).2
    let K (k : Fin (n + 1)) : ℕ := stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (pVec k) j
    ∑ k : Fin (n + 1), (if oracleTieInclusiveConformalPVal (fun _ ↦ 1) V
        (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
        ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ bhThreshold (Fin (m' + 1)) q (K k)
      then (K k : ℝ)⁻¹ else 0) ≤ (q / ((m' : ℝ) + 1)) * ((n : ℝ) + 1) := by
  classical
  intro pVec K
  have hK_anti {k₁ k₂ : Fin (n + 1)} (hk : V (z k₁).1 (z k₁).2 ≤ V (z k₂).1 (z k₂).2) :
      K k₂ ≤ K k₁ := by
    dsimp only [K]; rw [stepUpLeaveOneOutCount_def, stepUpLeaveOneOutCount_def]
    refine Finset.sup_le fun r hr ↦ ?_; split_ifs with hc
    · refine le_trans ?_ (Finset.le_sup hr)
      have hcard := Finset.card_le_card (s := Finset.univ.erase j |>.filter
          (pVec k₂ · ≤ bhThreshold (Fin (m' + 1)) q r))
        (t := Finset.univ.erase j |>.filter (pVec k₁ · ≤ bhThreshold (Fin (m' + 1)) q r))
        fun l hl ↦ by
          rw [Finset.mem_filter] at hl ⊢; have hlj : l ≠ j := (Finset.mem_erase.mp hl.1).1
          exact ⟨hl.1, le_trans (by simp only [pVec, hlj, ↓reduceDIte]; exact hpFun_swap z hk _ _)
            hl.2⟩
      simp [hc.trans (Nat.add_le_add_left hcard 1)]
    · exact Nat.zero_le _
  set S := Finset.univ.filter fun k : Fin (n + 1) ↦ oracleTieInclusiveConformalPVal (fun _ ↦ 1) V
    (fun i : Fin n ↦ (z ∘ Equiv.swap k (Fin.last n)) (Fin.castSucc i))
    ((z ∘ Equiv.swap k (Fin.last n)) (Fin.last n)) ≤ bhThreshold (Fin (m' + 1)) q (K k)
  rw [← Finset.sum_filter]; change ∑ k ∈ S, (K k : ℝ)⁻¹ ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨km, hkm, hkmax⟩ := S.exists_max_image (fun k ↦ V (z k).1 (z k).2) hS
    have hk_pos : (0 : ℝ) < (K km : ℝ) :=
      Nat.cast_pos.mpr (one_le_stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) _ j)
    have h_inv := (Finset.sum_le_sum fun k hk ↦ inv_anti₀ hk_pos
      (Nat.cast_le.mpr (hK_anti (hkmax k hk)))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h_sub : (#S : ℝ) ≤ ∑ i : Fin (n + 1),
        if V (z i).1 (z i).2 ≤ V (z km).1 (z km).2 then (1 : ℝ) else 0 := by
      refine (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, hkmax k hk⟩) : (#S : ℝ) ≤ _).trans_eq ?_
      rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have ho := (Finset.mem_filter.mp hkm).2
    rw [oracleTieInclusiveConformalPVal_swap_eq (fun _ ↦ 1) V z km,
      bhThreshold_def, Fintype.card_fin] at ho
    rw [show (∑ _i : Fin (n + 1), (1 : ℝ)) = (n : ℝ) + 1 by simp] at ho; push_cast at ho
    have hnum := h_sub.trans ((div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp ho)
    have hm_pos : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
    calc ∑ k ∈ S, (K k : ℝ)⁻¹ ≤ (#S : ℝ) * (K km : ℝ)⁻¹ := h_inv
      _ ≤ ((q * (K km : ℝ) / ((m' : ℝ) + 1)) * ((n : ℝ) + 1)) * (K km : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hk_pos.le)
      _ = (q / ((m' : ℝ) + 1)) * ((n : ℝ) + 1) := by field_simp [hk_pos.ne', hm_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp only [hS, Finset.sum_empty]; positivity

private lemma ite_randomized_bh_core_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m' : ℕ} {P : Measure (𝒳 × 𝒴)} {Q_joint : Measure ((𝒳 × 𝒴) × 𝒴)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q_joint] (hQj_P : Q_joint.map Prod.fst = P)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun_meas : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2)
    (hpFun_swap : ∀ (z : Fin (n + 1) → 𝒳 × 𝒴) {k₁ k₂ : Fin (n + 1)},
      V (z k₁).1 (z k₁).2 ≤ V (z k₂).1 (z k₂).2 → ∀ x c,
      pFun (fun i ↦ (z ∘ Equiv.swap k₁ (Fin.last n)) (Fin.castSucc i)) x c ≤
        pFun (fun i ↦ (z ∘ Equiv.swap k₂ (Fin.last n)) (Fin.castSucc i)) x c)
    (j : Fin (m' + 1)) :
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin (m' + 1) ↦ Q_joint)
    (∫ ω, (if oracleTieInclusiveConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 j).1 ≤
          bhThreshold (Fin (m' + 1)) q (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
            (fun l ↦ pFun ω.1 (ω.2 l).1.1 (ω.2 l).2) j)
      then (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
        (fun l ↦ pFun ω.1 (ω.2 l).1.1 (ω.2 l).2) j : ℝ)⁻¹ else 0) ∂μ) ≤ q / ((m' : ℝ) + 1) := by
  classical
  intro μ
  let μ_rest : Measure (Fin m' → (𝒳 × 𝒴) × 𝒴) := Measure.pi fun _ ↦ Q_joint
  let μ_bag : Measure (Fin (n + 1) → 𝒳 × 𝒴) := Measure.pi fun _ ↦ P
  let φ : (Fin n → 𝒳 × 𝒴) × (Fin (m' + 1) → (𝒳 × 𝒴) × 𝒴) →
      (Fin (n + 1) → 𝒳 × 𝒴) × (Fin m' → (𝒳 × 𝒴) × 𝒴) :=
    fun ω ↦ (Fin.snoc (α := fun _ ↦ 𝒳 × 𝒴) ω.1 (ω.2 j).1, fun l ↦ ω.2 (j.succAbove l))
  have hφ_meas : Measurable φ := by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk
      (measurable_pi_iff.mpr fun l ↦ (measurable_pi_apply _).comp measurable_snd)
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
    | cast i' =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i').comp measurable_fst
  have h_map_φ : μ.map φ = μ_bag.prod μ_rest := by
    let snoc_eq := (MeasurableEquiv.prodComm (α := Fin n → 𝒳 × 𝒴) (β := 𝒳 × 𝒴)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ 𝒳 × 𝒴) (Fin.last n)).symm
    have hg : MeasurePreserving (Prod.map (snoc_eq ∘ Prod.map id Prod.fst)
        (id : (Fin m' → (𝒳 × 𝒴) × 𝒴) → _)) (((Measure.pi fun _ ↦ P).prod Q_joint).prod μ_rest)
        (μ_bag.prod μ_rest) :=
      (((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) (Fin.last n)).symm.comp
        ⟨measurable_swap, Measure.prod_swap⟩).comp ((MeasurePreserving.id _).prod
        ⟨measurable_fst, hQj_P⟩)).prod (MeasurePreserving.id _)
    rw [show φ = Prod.map (snoc_eq ∘ Prod.map id Prod.fst) (id : (Fin m' → (𝒳 × 𝒴) × 𝒴) → _) ∘
        MeasurableEquiv.prodAssoc.symm ∘ ((MeasurableEquiv.refl (Fin n → 𝒳 × 𝒴)).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ (𝒳 × 𝒴) × 𝒴) j)) from
      funext fun ω ↦ Prod.ext (Fin.insertNth_last' (ω.2 j).1 ω.1).symm rfl]
    exact (hg.comp ((measurePreserving_prodAssoc (Measure.pi fun _ ↦ P) Q_joint μ_rest).symm.comp
      ((MeasurePreserving.id _).prod
        (measurePreserving_piFinSuccAbove (fun _ ↦ Q_joint) j)))).map_eq
  let G : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin m' → (𝒳 × 𝒴) × 𝒴) → ℝ := fun s ↦
    let K := stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (fun l ↦
      if hlj : l = j then 0 else pFun (fun i ↦ s.1 (Fin.castSucc i))
        (s.2 ((finSuccAboveEquiv j).symm ⟨l, hlj⟩)).1.1
        (s.2 ((finSuccAboveEquiv j).symm ⟨l, hlj⟩)).2) j
    if oracleTieInclusiveConformalPVal (fun _ ↦ 1) V (fun i : Fin n ↦ s.1 (Fin.castSucc i))
        (s.1 (Fin.last n)) ≤ bhThreshold (Fin (m' + 1)) q K then (K : ℝ)⁻¹ else 0
  have hG_meas : Measurable G := by
    have hs1 : Measurable fun s : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin m' → (𝒳 × 𝒴) × 𝒴) ↦
        fun i : Fin n ↦ s.1 (Fin.castSucc i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Fin.castSucc i)).comp measurable_fst
    have hp_s (l : Fin (m' + 1)) : Measurable fun s :
        (Fin (n + 1) → 𝒳 × 𝒴) × (Fin m' → (𝒳 × 𝒴) × 𝒴) ↦ if hlj : l = j then 0 else
          pFun (fun i : Fin n ↦ s.1 (Fin.castSucc i))
            (s.2 ((finSuccAboveEquiv j).symm ⟨l, hlj⟩)).1.1
            (s.2 ((finSuccAboveEquiv j).symm ⟨l, hlj⟩)).2 := by
      by_cases hlj : l = j <;> simp only [hlj, ↓reduceDIte]
      · exact measurable_const
      · have hs2 : Measurable fun s : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin m' → (𝒳 × 𝒴) × 𝒴) ↦
            s.2 ((finSuccAboveEquiv j).symm ⟨l, hlj⟩) := (measurable_pi_apply _).comp measurable_snd
        exact hpFun_meas.comp (hs1.prodMk
          ((measurable_fst.comp (measurable_fst.comp hs2)).prodMk (measurable_snd.comp hs2)))
    have hK_s := measurable_stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) hp_s j
    have ho_s := measurable_oracleTieInclusiveConformalPVal (w := fun _ : 𝒳 ↦ (1 : ℝ))
      measurable_const hV_meas hs1 ((measurable_pi_apply (Fin.last n)).comp measurable_fst)
    exact Measurable.ite (measurableSet_le ho_s ((Measurable.of_discrete
      (f := bhThreshold (Fin (m' + 1)) q)).comp hK_s))
      ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hK_s) measurable_const
  have h_G_eq (ω) : (if oracleTieInclusiveConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 j).1 ≤
      bhThreshold (Fin (m' + 1)) q (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
        (fun l ↦ pFun ω.1 (ω.2 l).1.1 (ω.2 l).2) j)
    then (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
      (fun l ↦ pFun ω.1 (ω.2 l).1.1 (ω.2 l).2) j : ℝ)⁻¹ else 0) = G (φ ω) := by
    have hs1 : (fun i : Fin n ↦ (φ ω).1 (Fin.castSucc i)) = ω.1 := funext fun i ↦ by simp [φ]
    have hK_eq := stepUpLeaveOneOutCount_congr (bhThreshold (Fin (m' + 1)) q)
      (p := fun l ↦ pFun ω.1 (ω.2 l).1.1 (ω.2 l).2)
      (q := fun l ↦ if hlj : l = j then 0 else
        pFun (fun i : Fin n ↦ (φ ω).1 (Fin.castSucc i))
          ((φ ω).2 ((finSuccAboveEquiv j).symm ⟨l, hlj⟩)).1.1
          ((φ ω).2 ((finSuccAboveEquiv j).symm ⟨l, hlj⟩)).2) (i := j) fun l hlj ↦ by
      have hidx : j.succAbove ((finSuccAboveEquiv j).symm ⟨l, hlj⟩) = l :=
        congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨l, hlj⟩)
      simp only [hlj, ↓reduceDIte]; dsimp only [φ]; rw [hs1, hidx]
    dsimp only [G]; rw [← hK_eq, hs1]; simp [φ]
  simp_rw [h_G_eq]; rw [← integral_map hφ_meas.aemeasurable hG_meas.aestronglyMeasurable, h_map_φ]
  have hG_bd (s) : ‖G s‖ ≤ 1 := by
    dsimp only [G]; split_ifs
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_stepUpLeaveOneOutCount _ _ j)
    · simp
  have hG_int : Integrable G (μ_bag.prod μ_rest) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ hG_bd)
  rw [integral_prod_symm G hG_int]
  refine (integral_mono hG_int.integral_prod_right (integrable_const (q / ((m' : ℝ) + 1)))
    fun rest ↦ ?_).trans_eq (by simp [integral_const, probReal_univ])
  let e (k : Fin (n + 1)) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ 𝒳 × 𝒴) (Equiv.swap k (Fin.last n))
  have heq (k) : (fun z : Fin (n + 1) → 𝒳 × 𝒴 ↦ G (z ∘ Equiv.swap k (Fin.last n), rest)) =
      (fun z ↦ G (z, rest)) ∘ e k := by
    ext z; congr 2; funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have h_swap_int (k) : (∫ z, G (z, rest) ∂μ_bag) =
      ∫ z, G (z ∘ Equiv.swap k (Fin.last n), rest) ∂μ_bag := by
    rw [heq k]; exact ((measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ P)
      (Equiv.swap k (Fin.last n))).integral_comp' (fun z ↦ G (z, rest))).symm
  have h_int_k (k) : Integrable (fun z ↦ G (z ∘ Equiv.swap k (Fin.last n), rest)) μ_bag := by
    rw [heq k]; exact Integrable.of_bound
      ((hG_meas.comp ((e k).measurable.prodMk measurable_const)).aestronglyMeasurable) 1
      (ae_of_all _ fun _ ↦ hG_bd _)
  have h_sum_eq : (∫ z, G (z, rest) ∂μ_bag) * ((n : ℝ) + 1) =
      ∫ z, ∑ k : Fin (n + 1), G (z ∘ Equiv.swap k (Fin.last n), rest) ∂μ_bag := by
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ h_int_k k,
      Finset.sum_congr rfl fun k _ ↦ (h_swap_int k).symm, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  have h_bd_int : (∫ z, ∑ k : Fin (n + 1), G (z ∘ Equiv.swap k (Fin.last n), rest) ∂μ_bag) ≤
      (q / ((m' : ℝ) + 1)) * ((n : ℝ) + 1) := by
    simpa [integral_const, probReal_univ] using integral_mono
      (MeasureTheory.integrable_finsetSum _ fun k _ ↦ h_int_k k)
      (integrable_const ((q / ((m' : ℝ) + 1)) * ((n : ℝ) + 1))) fun z ↦
      sum_pval_inv_antitone_le hq V pFun hpFun_swap z rest j
  exact le_of_mul_le_mul_right (h_sum_eq.symm ▸ h_bd_int) (by positivity)

private lemma ite_randomized_bh_fdr_core [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool} (hX : Measurable X)
    (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    (hind : IndepFun A (fun ω ↦ (X ω, O true ω)) μ_pop)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ}
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q)
    (pFun : (Fin n → 𝒳 × 𝒴) → 𝒳 → 𝒴 → ℝ)
    (hpFun_meas : Measurable fun x : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ pFun x.1 x.2.1 x.2.2)
    (hpFun_swap : ∀ (z : Fin (n + 1) → 𝒳 × 𝒴) {k₁ k₂ : Fin (n + 1)},
      V (z k₁).1 (z k₁).2 ≤ V (z k₂).1 (z k₂).2 → ∀ x c,
      pFun (fun i ↦ (z ∘ Equiv.swap k₁ (Fin.last n)) (Fin.castSucc i)) x c ≤
        pFun (fun i ↦ (z ∘ Equiv.swap k₂ (Fin.last n)) (Fin.castSucc i)) x c)
    (h_ae_orc : ∀ j : Fin m, ∀ᵐ ω ∂((Measure.pi fun _ : Fin n ↦
          (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))).prod
        (Measure.pi fun _ : Fin m ↦ (μ_pop[|{ω | A ω = false}]).map
          (fun ω ↦ ((X ω, O true ω), O false ω)))), (ω.2 j).1.2 ≤ (ω.2 j).2 →
        oracleTieInclusiveConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 j).1 ≤
          pFun ω.1 (ω.2 j).1.1 (ω.2 j).2) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
    ∫ ω, wcsEmpiricalFDP (bhRejectionSet q (fun l ↦ pFun ω.1 (ω.2 l).1.1 (ω.2 l).2))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ ≤ q := by
  classical
  cases m with
  | zero =>
    intro P Q_joint μ
    have h0 (ω : (Fin n → 𝒳 × 𝒴) × (Fin 0 → (𝒳 × 𝒴) × 𝒴)) :
        wcsEmpiricalFDP (bhRejectionSet q (fun l ↦ pFun ω.1 (ω.2 l).1.1 (ω.2 l).2))
          (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) = 0 := by
      rw [wcsEmpiricalFDP_def, Finset.filter_eq_empty_iff.mpr fun j _ ↦ Fin.elim0 j]; simp
    simp_rw [h0, integral_zero]; exact hq
  | succ m' =>
    intro P Q_joint μ
    obtain ⟨_, hQ_eq, _, _⟩ := ite_qjoint_and_pi hX hO₀ hO₁ hA hπ_pos hπ_lt
    have ⟨hPQ, hcov_ind⟩ := iteCovariateShift_of_indepFun hX hO₁ hA hπ_pos hπ_lt hind
    have _ := hcov_ind.isProbabilityMeasure_left
    have hQj_P : Q_joint.map Prod.fst = P := hQ_eq.trans hPQ.symm
    let p_rv (ω : (Fin n → 𝒳 × 𝒴) × (Fin (m' + 1) → (𝒳 × 𝒴) × 𝒴)) (l : Fin (m' + 1)) : ℝ :=
      pFun ω.1 (ω.2 l).1.1 (ω.2 l).2
    have h2l (l : Fin (m' + 1)) : Measurable fun ω :
        (Fin n → 𝒳 × 𝒴) × (Fin (m' + 1) → (𝒳 × 𝒴) × 𝒴) ↦ ω.2 l :=
      (measurable_pi_apply l).comp measurable_snd
    have hp_meas (l : Fin (m' + 1)) : Measurable fun ω ↦ p_rv ω l := hpFun_meas.comp
      (measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp (h2l l))).prodMk
        (measurable_snd.comp (h2l l))))
    have hFDP_int : Integrable (fun ω ↦
        wcsEmpiricalFDP (bhRejectionSet q (p_rv ω)) (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2)) μ := by
      refine Integrable.of_bound ?_ 1 (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (wcsEmpiricalFDP_nonneg _ _)]; exact wcsEmpiricalFDP_le_one _ _)
      simp_rw [wcsEmpiricalFDP_eq_sum]
      refine (Finset.measurable_fun_sum _ fun j _ ↦ ?_).aestronglyMeasurable
      have hR_m := measurable_stepUpSet (bhThreshold (Fin (m' + 1)) q) hp_meas
      exact Measurable.ite (((Set.toFinite {S : Finset (Fin (m' + 1)) |
        j ∈ S}).measurableSet.preimage hR_m).inter (hY_le.preimage
          ((measurable_snd.comp (measurable_fst.comp (h2l j))).prodMk
            (measurable_snd.comp (h2l j)))))
        ((Measurable.of_discrete (f := fun S : Finset (Fin (m' + 1)) ↦
          (max (#S : ℝ) 1)⁻¹)).comp hR_m) measurable_const
    have hg_int (j : Fin (m' + 1)) : Integrable (fun ω ↦
        if oracleTieInclusiveConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 j).1 ≤ bhThreshold (Fin (m' + 1))
          q (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_rv ω) j)
        then (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_rv ω) j : ℝ)⁻¹ else 0)
        μ := by
      have ho := measurable_oracleTieInclusiveConformalPVal (w := fun _ : 𝒳 ↦ (1 : ℝ))
        measurable_const hV_meas measurable_fst (measurable_fst.comp (h2l j))
      have hK := measurable_stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) hp_meas j
      refine Integrable.of_bound (Measurable.ite (measurableSet_le ho ((Measurable.of_discrete
        (f := bhThreshold (Fin (m' + 1)) q)).comp hK)) ((Measurable.of_discrete
          (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hK) measurable_const).aestronglyMeasurable 1
        (ae_of_all μ fun ω ↦ by
          split_ifs
          · rw [Real.norm_of_nonneg (by positivity)]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_stepUpLeaveOneOutCount _ _ j)
          · simp)
    have h_ae_le : (fun ω ↦
        wcsEmpiricalFDP (bhRejectionSet q (p_rv ω)) (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2)) ≤ᵐ[μ]
        fun ω ↦ ∑ j : Fin (m' + 1), if oracleTieInclusiveConformalPVal (fun _ ↦ 1) V ω.1
            (ω.2 j).1 ≤ bhThreshold (Fin (m' + 1)) q
              (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_rv ω) j)
          then (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_rv ω) j : ℝ)⁻¹
          else 0 := by
      filter_upwards [ae_all_iff.mpr h_ae_orc] with ω hω_orc
      rw [wcsEmpiricalFDP_eq_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hjH : (ω.2 j).1.2 ≤ (ω.2 j).2
      · have horc := hω_orc j hjH; have hloo := bhRejectionSet_inv_card_eq_leaveOneOut hq (p_rv ω) j
        by_cases hjR : j ∈ bhRejectionSet q (p_rv ω)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hjR, hjH⟩ h]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hjR h] at hloo
          have hp_le : p_rv ω j ≤ bhThreshold (Fin (m' + 1)) q
              (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_rv ω) j) := by
            by_contra hgt; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt] at hloo
            exact (by positivity : (0 : ℝ) < (max (#(bhRejectionSet q (p_rv ω)) : ℝ) 1)⁻¹).ne'
              hloo
          rw [hloo, ite_eq_left_iff.mpr fun h ↦ absurd hp_le h,
            ite_eq_left_iff.mpr fun h ↦ absurd (horc.trans hp_le) h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hjR]
          split_ifs <;> [exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hjH]
        split_ifs <;> [exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl]
    calc ∫ ω, wcsEmpiricalFDP (bhRejectionSet q (p_rv ω)) (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ
      ≤ ∫ ω, ∑ j : Fin (m' + 1), _ ∂μ := integral_mono_ae hFDP_int
          (MeasureTheory.integrable_finsetSum _ fun j _ ↦ hg_int j) h_ae_le
      _ = ∑ j : Fin (m' + 1), ∫ ω, _ ∂μ := MeasureTheory.integral_finsetSum _ fun j _ ↦ hg_int j
      _ ≤ ∑ _j : Fin (m' + 1), q / ((m' : ℝ) + 1) := Finset.sum_le_sum fun j _ ↦
          ite_randomized_bh_core_le hQj_P hV_meas hq pFun hpFun_meas hpFun_swap j
      _ = q := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          field_simp

/-- **Corollary 5.1 (`\label{cor:ite_randomized}`, deterministic tie-inclusive unweighted BH)**. -/
theorem ite_randomized_bh_tieInclusive_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool} (hX : Measurable X)
    (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    (hind : IndepFun A (fun ω ↦ (X ω, O true ω)) μ_pop)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ}
    (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
    let p_tie (ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) (l : Fin m) : ℝ :=
      tieInclusiveConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 l).1.1 (ω.2 l).2
    ∫ ω, wcsEmpiricalFDP (bhRejectionSet q (p_tie ω))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ ≤ q :=
  ite_randomized_bh_fdr_core hX hO₀ hO₁ hA hπ_pos hπ_lt hind hY_le hV_meas hq
    (tieInclusiveConformalPVal (fun _ ↦ 1) V) (measurable_tieInclusiveConformalPVal measurable_const
      hV_meas measurable_fst (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd))
    (fun z _ _ hk x c ↦ by
      rw [tieInclusiveConformalPVal_def, tieInclusiveConformalPVal_def,
        tieInclusivePValFromScores_def, tieInclusivePValFromScores_def]
      simpa using pval_const_one_swap_mono (· ≤ ·) (fun h1 h2 ↦ h1.trans h2) V z hk (V x c))
    (fun _ ↦ ae_of_all _ fun _ hj ↦
      oracleTieInclusiveConformalPVal_le_of_le (fun _ ↦ zero_le_one) hV_mono _ _ hj)

/-- **Corollary 5.1 (`\label{cor:ite_randomized}`, strict-`<` unweighted BH under a.s. no ties)**.
-/
theorem ite_randomized_bh_det_fdr_le_of_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool} (hX : Measurable X)
    (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    (hind : IndepFun A (fun ω ↦ (X ω, O true ω)) μ_pop)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ}
    (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) (h_no_ties : ∀ j : Fin m, ∀ᵐ ω ∂((Measure.pi fun _ : Fin n ↦
          (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))).prod
        (Measure.pi fun _ : Fin m ↦ (μ_pop[|{ω | A ω = false}]).map
          (fun ω ↦ ((X ω, O true ω), O false ω)))),
      ∀ i : Fin n, V (ω.1 i).1 (ω.1 i).2 ≠ V (ω.2 j).1.1 (ω.2 j).1.2) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
    let p_det (ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) (l : Fin m) : ℝ :=
      weightedConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 l).1.1 (ω.2 l).2
    ∫ ω, wcsEmpiricalFDP (bhRejectionSet q (p_det ω))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ ≤ q := by
  refine ite_randomized_bh_fdr_core hX hO₀ hO₁ hA hπ_pos hπ_lt hind hY_le hV_meas hq
    (weightedConformalPVal (fun _ ↦ 1) V) (measurable_weightedConformalPVal measurable_const hV_meas
      measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
    (fun z _ _ hk x c ↦ by
      rw [weightedConformalPVal_def, weightedConformalPVal_def, weightedPValFromScores_def,
        weightedPValFromScores_def]
      simpa using pval_const_one_swap_mono (· < ·) (fun h1 h2 ↦ lt_of_le_of_lt h1 h2) V z hk
        (V x c))
    (fun j ↦ ?_)
  filter_upwards [h_no_ties j] with ω hω hj
  rw [← oracleWeightedConformalPVal_eq_oracleTieInclusiveConformalPVal_of_ne _ V ω.1 (ω.2 j).1 hω]
  exact oracleWeightedConformalPVal_le_of_le (fun _ ↦ zero_le_one) hV_mono _ _ hj

/-- **Corollary 5.1 (`\label{cor:ite_randomized}`, strict-`<` unweighted BH, atomless `V`)**. -/
theorem ite_randomized_bh_det_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop}
    [IsProbabilityMeasure μ_pop] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    (hind : IndepFun A (fun ω ↦ (X ω, O true ω)) μ_pop)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ}
    (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    (hP_atom : ∀ v : ℝ, ((μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω)))
      {z | V z.1 z.2 = v} = 0) {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
    let p_det (ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) (l : Fin m) : ℝ :=
      weightedConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 l).1.1 (ω.2 l).2
    ∫ ω, wcsEmpiricalFDP (bhRejectionSet q (p_det ω))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ ≤ q := by
  intro P Q_joint μ p_det
  obtain ⟨_, hQ_eq, _, _⟩ := ite_qjoint_and_pi hX hO₀ hO₁ hA hπ_pos hπ_lt
  obtain ⟨_, hcov⟩ := iteCovariateShift_of_indepFun hX hO₁ hA hπ_pos hπ_lt hind
  have _ := hcov.isProbabilityMeasure_left
  obtain ⟨hZc, hZt, hc, hcl, htl, hi⟩ := ite_obs_laws_of_map P hQ_eq measurable_id Measure.map_id
  exact ite_randomized_bh_det_fdr_le_of_ae_ne hX hO₀ hO₁ hA hπ_pos hπ_lt hind hY_le hV_mono hV_meas
    hq fun j ↦ ae_ne_scores_of_atomless hcov hV_meas hP_atom hZc hZt
      (fun l ↦ (map_and_indepFun_of_iIndepFun hZc hZt hc hcl htl hi l).1) j

/-- **Erratum 1 (`ite.tex:79-86`, Corollary 5.1 under score ties)**: strict-`<` BH gives
`FDR = 1 > 3 / 4` while tie-inclusive BH gives `FDR = 0` when `O(1) ≡ O(0) ≡ 0`. -/
theorem ite_randomized_bh_strict_tie_counterexample :
    let μ_b : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let μ_pop : Measure (Bool × Bool) := μ_b.prod μ_b
    let X : Bool × Bool → Bool := Prod.fst; let A : Bool × Bool → Bool := Prod.snd
    let O : Bool → Bool × Bool → ℝ := fun _ _ ↦ 0; let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin 1 ↦ P).prod (Measure.pi fun _ : Fin 1 ↦ Q_joint)
    let p_det (ω : (Fin 1 → Bool × ℝ) × (Fin 1 → (Bool × ℝ) × ℝ)) (l : Fin 1) : ℝ :=
      weightedConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 l).1.1 (ω.2 l).2
    let p_tie (ω : (Fin 1 → Bool × ℝ) × (Fin 1 → (Bool × ℝ) × ℝ)) (l : Fin 1) : ℝ :=
      tieInclusiveConformalPVal (fun _ ↦ 1) V ω.1 (ω.2 l).1.1 (ω.2 l).2
    IsProbabilityMeasure μ_pop ∧ 0 < μ_pop {ω | A ω = true} ∧ μ_pop {ω | A ω = true} < 1 ∧
      IndepFun A (fun ω ↦ (X ω, O true ω)) μ_pop ∧ IsMonotoneScore V ∧
      Measurable (Function.uncurry V) ∧
      ((3 / 4 : ℝ) < ∫ ω, wcsEmpiricalFDP (bhRejectionSet (3 / 4) (p_det ω))
        (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ) ∧
      ((∫ ω, wcsEmpiricalFDP (bhRejectionSet (3 / 4) (p_tie ω))
        (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ) = 0) := by
  intro μ_b μ_pop X A O V P Q_joint μ p_det p_tie
  have hμb : IsProbabilityMeasure μ_b := ⟨by
    simp only [μ_b, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]; exact ENNReal.add_halves 1⟩
  have hpop : IsProbabilityMeasure μ_pop := Measure.prod.instIsProbabilityMeasure μ_b μ_b
  have hAt : μ_pop {ω | A ω = true} = 1 / 2 := by
    rw [show {ω : Bool × Bool | A ω = true} = Set.univ ×ˢ {true} from by ext ω; simp [A],
      Measure.prod_prod, measure_univ, one_mul]; simp [μ_b]
  have hπ_pos : 0 < μ_pop {ω | A ω = true} := by rw [hAt]; norm_num
  have hπ_lt : μ_pop {ω | A ω = true} < 1 := by
    rw [hAt]; exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  have hind : IndepFun A (fun ω ↦ (X ω, O true ω)) μ_pop :=
    (indepFun_prod measurable_id measurable_id).symm.comp measurable_id
      (measurable_id.prodMk measurable_const)
  obtain ⟨hQj, _, _, _⟩ := ite_qjoint_and_pi (O := O) measurable_fst measurable_const
    measurable_const measurable_snd hπ_pos hπ_lt
  have _ : IsProbabilityMeasure P := (iteCovariateShift_of_indepFun measurable_fst
    measurable_const measurable_snd hπ_pos hπ_lt hind).2.isProbabilityMeasure_left
  have hae : ∀ᵐ ω ∂μ, (ω.1 0).2 = 0 ∧ (ω.2 0).1.2 = 0 ∧ (ω.2 0).2 = 0 := by
    refine (ae_iff.mpr ?_).and (ae_iff.mpr ?_)
    · have hSP : MeasurableSet {z : Bool × ℝ | z.2 = 0}ᶜ :=
        (measurableSet_eq_fun measurable_snd measurable_const).compl
      rw [show {ω : (Fin 1 → Bool × ℝ) × (Fin 1 → (Bool × ℝ) × ℝ) | ¬(ω.1 0).2 = 0} =
          ((fun f : Fin 1 → Bool × ℝ ↦ f 0) ∘ Prod.fst) ⁻¹' {z : Bool × ℝ | z.2 = 0}ᶜ from rfl,
        ← Measure.map_apply ((measurable_pi_apply 0).comp measurable_fst) hSP,
        ← Measure.map_map (measurable_pi_apply 0) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 1 ↦ P) 0).map_eq,
        Measure.map_apply (measurable_fst.prodMk measurable_const) hSP]; simp
    · have hSQ : MeasurableSet {z : (Bool × ℝ) × ℝ | z.1.2 = 0 ∧ z.2 = 0}ᶜ :=
        ((measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
          (measurableSet_eq_fun measurable_snd measurable_const)).compl
      rw [show {ω : (Fin 1 → Bool × ℝ) × (Fin 1 → (Bool × ℝ) × ℝ) |
            ¬((ω.2 0).1.2 = 0 ∧ (ω.2 0).2 = 0)} = ((fun f : Fin 1 → (Bool × ℝ) × ℝ ↦ f 0) ∘
              Prod.snd) ⁻¹' {z : (Bool × ℝ) × ℝ | z.1.2 = 0 ∧ z.2 = 0}ᶜ from rfl,
        ← Measure.map_apply ((measurable_pi_apply 0).comp measurable_snd) hSQ,
        ← Measure.map_map (measurable_pi_apply 0) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, (measurePreserving_eval (fun _ : Fin 1 ↦ Q_joint) 0).map_eq,
        Measure.map_apply ((measurable_fst.prodMk measurable_const).prodMk measurable_const) hSQ]
      simp
  have hdet_ae : (fun ω ↦ wcsEmpiricalFDP (bhRejectionSet (3 / 4) (p_det ω))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2)) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae] with ω ⟨hcal0, hy0, hc0⟩
    have hp_val : p_det ω = fun _ ↦ (1 / 2 : ℝ) := funext fun l ↦ by
      rw [Subsingleton.elim l 0]; dsimp only [p_det, V]; rw [weightedConformalPVal_def,
        weightedPValFromScores_def, Fin.sum_univ_one, Fin.sum_univ_one, hcal0, hc0]; norm_num
    have hcnt : stepUpCount (bhThreshold (Fin 1) (3 / 4)) (p_det ω) = 1 := le_antisymm
      ((stepUpCount_le_card _ _).trans_eq (Fintype.card_fin 1))
      (le_stepUpCount_of_le_card_filter _ _ le_rfl (by decide) (by
        rw [show (Finset.univ.filter fun l : Fin 1 ↦ p_det ω l ≤ bhThreshold (Fin 1) (3 / 4) 1) =
          Finset.univ from by ext l; rw [hp_val]; simp [bhThreshold_def]; norm_num]; simp))
    have hR : bhRejectionSet (3 / 4) (p_det ω) = {0} := by
      ext l; rw [Subsingleton.elim l 0, bhRejectionSet_def, mem_stepUpSet_iff, hcnt, hp_val,
        bhThreshold_def]; simp; norm_num
    have hfilt : @Finset.filter (Fin 1) (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2)
        (Classical.decPred _) ({0} : Finset (Fin 1)) = {0} := by
      ext j; rw [Subsingleton.elim j 0, @Finset.mem_filter _ _ (Classical.decPred _) _ _]
      simp [hy0, hc0]
    rw [wcsEmpiricalFDP_def, hR, hfilt]; norm_num
  have htie_ae : (fun ω ↦ wcsEmpiricalFDP (bhRejectionSet (3 / 4) (p_tie ω))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae] with ω ⟨hcal0, _, hc0⟩
    have hp_val : p_tie ω = fun _ ↦ (1 : ℝ) := funext fun l ↦ by
      rw [Subsingleton.elim l 0]; dsimp only [p_tie, V]; rw [tieInclusiveConformalPVal_def,
        tieInclusivePValFromScores_def, Fin.sum_univ_one, Fin.sum_univ_one, hcal0, hc0]; norm_num
    have hcnt0 : stepUpCount (bhThreshold (Fin 1) (3 / 4)) (p_tie ω) = 0 := by
      by_contra hpos
      have hcard := stepUpCount_le_card_filter_of_pos (bhThreshold (Fin 1) (3 / 4)) (p_tie ω)
        (Nat.pos_of_ne_zero hpos)
      have hle1 := (stepUpCount_le_card (bhThreshold (Fin 1) (3 / 4)) (p_tie ω)).trans_eq
        (Fintype.card_fin 1)
      have heq1 : stepUpCount (bhThreshold (Fin 1) (3 / 4)) (p_tie ω) = 1 := by omega
      rw [heq1, hp_val, show (Finset.univ.filter fun _ : Fin 1 ↦ (1 : ℝ) ≤
        bhThreshold (Fin 1) (3 / 4) 1) = ∅ from by ext l; simp [bhThreshold_def]; norm_num,
        Finset.card_empty] at hcard; omega
    have hR0 : bhRejectionSet (3 / 4) (p_tie ω) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun j hj ↦ by
        rw [bhRejectionSet_def, mem_stepUpSet_iff, hcnt0, bhThreshold_def, hp_val] at hj
        norm_num at hj
    rw [wcsEmpiricalFDP_def, hR0]; simp
  refine ⟨hpop, hπ_pos, hπ_lt, hind, fun _ _ _ h ↦ h, measurable_snd, ?_, ?_⟩
  · rw [integral_congr_ae hdet_ae, integral_const, probReal_univ, smul_eq_mul, mul_one]; norm_num
  · rw [integral_congr_ae htie_ae, integral_zero]

end DeterministicBH

section AtomlessAndEstPropensity

variable {𝒳 𝒴 Ω_pop Ω_est : Type*}

private def iteAllProj {n m : ℕ} (d : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) :
    (Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴) × (Fin m → 𝒴) :=
  (d.1, fun l ↦ (d.2 l).1, fun l ↦ (d.2 l).2)

private lemma measurable_iteAllProj [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n m : ℕ} :
    Measurable (iteAllProj (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n) (m := m)) :=
  measurable_fst.prodMk ((measurable_pi_iff.mpr fun l ↦ measurable_fst.comp
    ((measurable_pi_apply l).comp measurable_snd)).prodMk (measurable_pi_iff.mpr fun l ↦
    measurable_snd.comp ((measurable_pi_apply l).comp measurable_snd)))

private lemma ite_prop_scale_eq (π c : ℝ) (hc : 0 < c) (hπ0 : 0 < π) (hπ1 : π < 1) (e : 𝒳 → ℝ) :
    (π / ((1 - π) * c)) ≠ 0 ∧
      (fun x ↦ (π / ((1 - π) * c)) * (c * ((1 - e x) / e x))) = iteWeight π e :=
  ⟨by have := sub_pos.mpr hπ1; positivity, funext fun x ↦ by
    rw [iteWeight_def]; field_simp [hc.ne', (sub_pos.mpr hπ1).ne']⟩

private lemma ite_weight_prod_laws [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω_pop]
    (n m : ℕ) {P Q : Measure (𝒳 × 𝒴)} {Q_joint : Measure ((𝒳 × 𝒴) × 𝒴)}
    (hP : IsProbabilityMeasure P) (hQj : IsProbabilityMeasure Q_joint)
    (hQ_eq : Q_joint.map Prod.fst = Q) (μ_R : Measure Ω_pop) [IsProbabilityMeasure μ_R] :
    let μ := ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)).prod μ_R
    Measurable (fun ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_pop ↦ ω.1.1) ∧
    Measurable (fun ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_pop ↦
      fun l ↦ (ω.1.2 l).1) ∧
    Measurable (fun ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_pop ↦
      fun l ↦ (ω.1.2 l).2) ∧
    (∀ i : Fin n, μ.map (fun ω ↦ ω.1.1 i) = P) ∧ (∀ j : Fin m, μ.map (fun ω ↦ (ω.1.2 j).1) = Q) ∧
    (∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ ω.1.1 i)
      (fun l ↦ if l = j then (ω.1.2 j).1 else ((ω.1.2 l).1.1, (ω.1.2 l).2)) k) μ) ∧
    IndepFun Prod.snd (fun ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_pop ↦
      iteAllProj ω.1) μ := by
  intro μ
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ P).prod
    (Measure.pi fun _ : Fin m ↦ Q_joint)) := Measure.prod.instIsProbabilityMeasure _ _
  have hmap : μ.map Prod.fst = (Measure.pi fun _ : Fin n ↦ P).prod
      (Measure.pi fun _ : Fin m ↦ Q_joint) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  obtain ⟨hZc, hZt, hc, hcl, htl, hi⟩ := ite_obs_laws_of_map P hQ_eq measurable_fst hmap
  exact ⟨hZc, hZt, hc, hcl, htl, hi,
    (indepFun_prod measurable_id measurable_id).symm.comp measurable_id measurable_iteAllProj⟩

/-- **Corollary 5.3 (`\label{cor:ite_weight}`, strict-`<` deterministic, atomless `V`)**. -/
theorem ite_weight_Dtm_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop}
    [IsProbabilityMeasure μ_pop] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop) {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1) {c : ℝ}
    (hc_pos : 0 < c) (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ}
    (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    (hP_atom : ∀ v : ℝ, ((μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω)))
      {z | V z.1 z.2 = v} = 0) {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
    ∫ ω, wcsEmpiricalFDP (wcsAlgDtmSet q (fun x ↦ c * ((1 - e x) / e x)) V ω.1
        (fun l ↦ (ω.2 l).1.1) (fun l ↦ (ω.2 l).2))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ ≤ q := by
  intro P Q_joint μ
  obtain ⟨_, hQ_eq, hπ0, hπ1⟩ := ite_qjoint_and_pi hX hO₀ hO₁ hA hπ_pos hπ_lt
  have hcov :=
    iteCovariateShift_of_isUnconfounded hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt
  have _ := hcov.isProbabilityMeasure_left
  obtain ⟨hκ, hw⟩ := ite_prop_scale_eq (μ_pop.real {ω | A ω = true}) c hc_pos hπ0 hπ1 e
  simp_rw [show ∀ ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴),
      wcsAlgDtmSet q (fun x ↦ c * ((1 - e x) / e x)) V ω.1 (fun l ↦ (ω.2 l).1.1)
        (fun l ↦ (ω.2 l).2) = wcsAlgDtmSet q (iteWeight (μ_pop.real {ω | A ω = true}) e) V ω.1
        (fun l ↦ (ω.2 l).1.1) (fun l ↦ (ω.2 l).2) from
    fun ω ↦ by rw [← wcsAlgDtmSet_const_mul hκ, hw]]
  obtain ⟨hZc, hZt, hc, hcl, htl, hi⟩ := ite_obs_laws_of_map P hQ_eq measurable_id Measure.map_id
  exact wcsAlgDtmSet_fdr_le_of_atomless hcov hV_mono hV_meas hP_atom hq hZc hZt hc hY_le hcl htl hi

/-- **Corollary 5.3 (`\label{cor:ite_weight}`, strict-`<` homogeneous, atomless `V`)**. -/
theorem ite_weight_Homo_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop}
    [IsProbabilityMeasure μ_pop] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop) {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1) {c : ℝ}
    (hc_pos : 0 < c) (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ}
    (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    (hP_atom : ∀ v : ℝ, ((μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω)))
      {z | V z.1 z.2 = v} = 0) {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)).prod
      unitIntervalMeasure
    ∫ ω, wcsEmpiricalFDP (wcsAlgHomoSet q (fun x ↦ c * ((1 - e x) / e x)) V ω.1.1
        (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2)
      (fun j ↦ (ω.1.2 j).1.2 ≤ (ω.1.2 j).2) ∂μ ≤ q := by
  intro P Q_joint μ
  obtain ⟨hQj, hQ_eq, hπ0, hπ1⟩ := ite_qjoint_and_pi hX hO₀ hO₁ hA hπ_pos hπ_lt
  have hcov :=
    iteCovariateShift_of_isUnconfounded hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt
  have _ := hcov.isProbabilityMeasure_left; have _ := hQj
  obtain ⟨hκ, hw⟩ := ite_prop_scale_eq (μ_pop.real {ω | A ω = true}) c hc_pos hπ0 hπ1 e
  simp_rw [show ∀ ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × ℝ,
      wcsAlgHomoSet q (fun x ↦ c * ((1 - e x) / e x)) V ω.1.1 (fun l ↦ (ω.1.2 l).1.1)
        (fun l ↦ (ω.1.2 l).2) ω.2 = wcsAlgHomoSet q (iteWeight (μ_pop.real {ω | A ω = true}) e)
        V ω.1.1 (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2 from
    fun ω ↦ by rw [← wcsAlgHomoSet_const_mul hκ, hw]]
  obtain ⟨hZc, hZt, hc, hcl, htl, hi, hind⟩ := ite_weight_prod_laws n m
    hcov.isProbabilityMeasure_left hQj hQ_eq unitIntervalMeasure
  exact wcsAlgHomoSet_fdr_le_of_atomless hcov hV_mono hV_meas hP_atom hq hZc hZt hc hY_le
    hcl htl hi measurable_snd ite_obs_homo_unif hind

/-- **Corollary 5.3 (`\label{cor:ite_weight}`, strict-`<` heterogeneous, atomless `V`)**. -/
theorem ite_weight_Hete_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop}
    [IsProbabilityMeasure μ_pop] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop) {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1) {c : ℝ}
    (hc_pos : 0 < c) (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ}
    (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    (hP_atom : ∀ v : ℝ, ((μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω)))
      {z | V z.1 z.2 = v} = 0) {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)).prod
      (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure)
    ∫ ω, wcsEmpiricalFDP (wcsAlgHeteSet q (fun x ↦ c * ((1 - e x) / e x)) V ω.1.1
        (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2)
      (fun j ↦ (ω.1.2 j).1.2 ≤ (ω.1.2 j).2) ∂μ ≤ q := by
  intro P Q_joint μ
  obtain ⟨hQj, hQ_eq, hπ0, hπ1⟩ := ite_qjoint_and_pi hX hO₀ hO₁ hA hπ_pos hπ_lt
  have hcov :=
    iteCovariateShift_of_isUnconfounded hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt
  have _ := hcov.isProbabilityMeasure_left; have _ := hQj
  obtain ⟨hκ, hw⟩ := ite_prop_scale_eq (μ_pop.real {ω | A ω = true}) c hc_pos hπ0 hπ1 e
  simp_rw [show ∀ ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × (Fin m → ℝ),
      wcsAlgHeteSet q (fun x ↦ c * ((1 - e x) / e x)) V ω.1.1 (fun l ↦ (ω.1.2 l).1.1)
        (fun l ↦ (ω.1.2 l).2) ω.2 = wcsAlgHeteSet q (iteWeight (μ_pop.real {ω | A ω = true}) e)
        V ω.1.1 (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2 from
    fun ω ↦ by rw [← wcsAlgHeteSet_const_mul hκ, hw]]
  obtain ⟨hZc, hZt, hc, hcl, htl, hi, hind⟩ := ite_weight_prod_laws n m
    hcov.isProbabilityMeasure_left hQj hQ_eq (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure)
  exact wcsAlgHeteSet_fdr_le_of_atomless hcov hV_mono hV_meas hP_atom hq hZc hZt hc hY_le
    hcl htl hi measurable_snd ite_obs_hete_unif.1 hind ite_obs_hete_unif.2

private lemma ite_est_weights_setup [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace Ω_est]
    {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴}
    {A : Ω_pop → Bool} (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true))
    (hA : Measurable A) (hUnc : IsUnconfounded A (O false) (O true)
      (MeasurableSpace.comap X inferInstance) hX.comap_le μ_pop) {e : 𝒳 → ℝ}
    (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1) (he_ae : (fun ω ↦ e (X ω))
      =ᵐ[μ_pop] propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {e_hat : Ω_est → 𝒳 → ℝ} (hehat_meas : Measurable (Function.uncurry e_hat))
    (hehat_bounds : ∀ t x, 0 < e_hat t x ∧ e_hat t x < 1)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (((1 - e x) * e_hat t x) /
      (e x * (1 - e_hat t x))) ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x))))
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e) {c : ℝ} (hc_pos : 0 < c) :
    let π := μ_pop.real {ω | A ω = true}
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    (IsProbabilityMeasure P ∧ IsProbabilityMeasure Q_joint ∧ Q_joint.map Prod.fst = Q ∧
      IsCovariateShift P Q (iteWeight π e)) ∧
      Measurable (Function.uncurry fun t x ↦ iteWeight π (e_hat t) x) ∧
      (∀ t x, 0 < iteWeight π (e_hat t) x) ∧
      (∀ t, BddAbove (Set.range fun x ↦ max (iteWeight π (e_hat t) x / iteWeight π e x)
        (iteWeight π e x / iteWeight π (e_hat t) x))) ∧
      (∀ t, weightRatioSup (iteWeight π (e_hat t)) (iteWeight π e) =
        propensityOddsRatioSup (e_hat t) e) ∧
      (Measurable fun t ↦ weightRatioSup (iteWeight π (e_hat t)) (iteWeight π e)) ∧
      (∀ t, (π / ((1 - π) * c)) ≠ 0 ∧ (fun x ↦ (π / ((1 - π) * c)) *
        (c * ((1 - e_hat t x) / e_hat t x))) = iteWeight π (e_hat t)) := by
  obtain ⟨hQj, hQ_eq, hπ0, hπ1⟩ := ite_qjoint_and_pi hX hO₀ hO₁ hA hπ_pos hπ_lt
  set π := μ_pop.real {ω | A ω = true}
  have hcov :=
    iteCovariateShift_of_isUnconfounded hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt
  have hwr (t : Ω_est) : weightRatioSup (iteWeight π (e_hat t)) (iteWeight π e) =
      propensityOddsRatioSup (e_hat t) e :=
    weightRatioSup_iteWeight_eq_propensityOddsRatioSup hπ0.ne' (sub_pos.mpr hπ1).ne'
      (fun x ↦ ⟨(he_bounds x).1.ne', (sub_pos.mpr (he_bounds x).2).ne'⟩)
      (fun x ↦ ⟨(hehat_bounds t x).1.ne', (sub_pos.mpr (hehat_bounds t x).2).ne'⟩)
  refine ⟨⟨hcov.isProbabilityMeasure_left, hQj, hQ_eq, hcov⟩,
    (measurable_const.mul (measurable_const.sub hehat_meas)).div (measurable_const.mul hehat_meas),
    fun t x ↦ by have := sub_pos.mpr hπ1; have := (hehat_bounds t x).1
                 have := sub_pos.mpr (hehat_bounds t x).2; rw [iteWeight_def]; positivity,
    fun t ↦ ?_, hwr, by simp_rw [hwr]; exact hγ_meas,
    fun t ↦ ite_prop_scale_eq π c hc_pos hπ0 hπ1 (e_hat t)⟩
  have heq (x) : max (iteWeight π (e_hat t) x / iteWeight π e x)
      (iteWeight π e x / iteWeight π (e_hat t) x) =
      max (((1 - e x) * e_hat t x) / (e x * (1 - e_hat t x)))
        ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x)) := by
    have h1 := (he_bounds x).1.ne'; have h2 := (sub_pos.mpr (he_bounds x).2).ne'
    have h3 := (hehat_bounds t x).1.ne'; have h4 := (sub_pos.mpr (hehat_bounds t x).2).ne'
    rw [iteWeight_def, iteWeight_def, show ((π * (1 - e_hat t x)) / ((1 - π) * e_hat t x)) /
        ((π * (1 - e x)) / ((1 - π) * e x)) = (e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x)
        from by field_simp [hπ0.ne', (sub_pos.mpr hπ1).ne', h1, h2, h3, h4],
      show ((π * (1 - e x)) / ((1 - π) * e x)) / ((π * (1 - e_hat t x)) / ((1 - π) * e_hat t x)) =
        ((1 - e x) * e_hat t x) / (e x * (1 - e_hat t x)) from by
        field_simp [hπ0.ne', (sub_pos.mpr hπ1).ne', h1, h2, h3, h4], max_comm]
  simp_rw [heq]; exact hγ_bdd t

private lemma ite_est_rhs_finish [MeasurableSpace Ω_est] [MeasurableSpace Ω_pop]
    {μ_est : Measure Ω_est} {μ : Measure Ω_pop} {θ : Ω_pop → Ω_est} (hθ : Measurable θ)
    (hmap : μ.map θ = μ_est) {e_hat : Ω_est → 𝒳 → ℝ} {e : 𝒳 → ℝ}
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e) (q : ℝ) (m : ℕ) {lhs : ℝ}
    (hbd : lhs ≤ ∫ ω, estWeightFDRFactor q (propensityOddsRatioSup (e_hat (θ ω)) e) m ∂μ) :
    lhs ≤ ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est := by
  have hfm : Measurable fun t : Ω_est ↦
      estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m := by
    simp only [estWeightFDRFactor_def]
    exact measurable_const.mul ((hγ_meas.pow_const 2).div (measurable_const.add
      ((measurable_const.mul ((hγ_meas.pow_const 2).sub measurable_const)).div_const _)))
  exact hbd.trans_eq ((integral_map hθ.aemeasurable hfm.aestronglyMeasurable).symm ▸ by rw [hmap])

private lemma ite_est_ae_ne [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω_pop]
    {n m : ℕ} {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (hcov : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV_meas : Measurable (Function.uncurry V))
    (hP_atom : ∀ v, P {z | V z.1 z.2 = v} = 0)
    {μ : Measure Ω_pop} [IsProbabilityMeasure μ] {Z_cal : Ω_pop → Fin n → 𝒳 × 𝒴}
    {Z_test : Ω_pop → Fin m → 𝒳 × 𝒴} {c_test : Ω_pop → Fin m → 𝒴} (hZc : Measurable Z_cal)
    (hZt : Measurable Z_test) (hc : Measurable c_test) (hcl : ∀ i, μ.map (fun ω ↦ Z_cal ω i) = P)
    (htl : ∀ j, μ.map (fun ω ↦ Z_test ω j) = Q)
    (hi : ∀ j, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ Z_cal ω i)
      (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ) :
    ∀ j, ∀ᵐ ω ∂μ, ∀ i, V (Z_cal ω i).1 (Z_cal ω i).2 ≠ V (Z_test ω j).1 (Z_test ω j).2 :=
  fun j ↦ ae_ne_scores_of_atomless hcov hV_meas hP_atom hZc hZt
    (fun l ↦ (map_and_indepFun_of_iIndepFun hZc hZt hc hcl htl hi l).1) j

private lemma ite_estPropensity_R_core [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace Ω_est] {n m : ℕ}
    {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop] {μ_est : Measure Ω_est}
    [IsProbabilityMeasure μ_est] {Ω_R : Type*} [MeasurableSpace Ω_R] (μ_R : Measure Ω_R)
    [IsProbabilityMeasure μ_R] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop) {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {e_hat : Ω_est → 𝒳 → ℝ} (hehat_meas : Measurable (Function.uncurry e_hat))
    (hehat_bounds : ∀ t x, 0 < e_hat t x ∧ e_hat t x < 1)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (((1 - e x) * e_hat t x) /
      (e x * (1 - e_hat t x))) ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x))))
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e) {c : ℝ} (hc_pos : 0 < c)
    (q : ℝ) (alg : (𝒳 → ℝ) → (Fin n → 𝒳 × 𝒴) → (Fin m → 𝒳) → (Fin m → 𝒴) → Ω_R → Finset (Fin m))
    (halg_mul : ∀ {κ : ℝ}, κ ≠ 0 → ∀ w' Zc Xt ct r, alg (fun x ↦ κ * w' x) Zc Xt ct r =
      alg w' Zc Xt ct r)
    (hbound : let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
      let Q := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω))
      let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
      let π := μ_pop.real {ω | A ω = true}
      let μ := (μ_est.prod ((Measure.pi fun _ : Fin n ↦ P).prod
        (Measure.pi fun _ : Fin m ↦ Q_joint))).prod μ_R
      IsProbabilityMeasure P → IsProbabilityMeasure Q_joint →
      IsCovariateShift P Q (iteWeight π e) →
      Measurable (Function.uncurry fun t x ↦ iteWeight π (e_hat t) x) →
      (∀ t x, 0 < iteWeight π (e_hat t) x) →
      (∀ t, BddAbove (Set.range fun x ↦ max (iteWeight π (e_hat t) x / iteWeight π e x)
        (iteWeight π e x / iteWeight π (e_hat t) x))) →
      (Measurable fun t ↦ weightRatioSup (iteWeight π (e_hat t)) (iteWeight π e)) →
      Measurable (fun ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R ↦ ω.1.1) →
      Measurable
        (fun ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R ↦ ω.1.2.1) →
      Measurable (fun ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R ↦
        fun l ↦ (ω.1.2.2 l).1) →
      Measurable (fun ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R ↦
        fun l ↦ (ω.1.2.2 l).2) →
      IndepFun (fun ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R ↦ ω.1.1)
        (fun ω ↦ (ω.1.2.1, fun l ↦ (ω.1.2.2 l).1,
        fun l ↦ (ω.1.2.2 l).2)) μ → (∀ i : Fin n, μ.map (fun ω ↦ ω.1.2.1 i) = P) →
      (∀ j : Fin m, μ.map (fun ω ↦ (ω.1.2.2 j).1) = Q) →
      (∀ j : Fin m, iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦ Sum.elim (fun i ↦ ω.1.2.1 i)
        (fun l ↦ if l = j then (ω.1.2.2 j).1 else ((ω.1.2.2 l).1.1, (ω.1.2.2 l).2)) k) μ) →
      IndepFun Prod.snd (fun ω ↦ (ω.1.1, (ω.1.2.1, fun l ↦ (ω.1.2.2 l).1,
        fun l ↦ (ω.1.2.2 l).2))) μ →
      ∫ ω, wcsEmpiricalFDP (alg (iteWeight π (e_hat ω.1.1)) ω.1.2.1
          (fun l ↦ (ω.1.2.2 l).1.1) (fun l ↦ (ω.1.2.2 l).2) ω.2)
        (fun j ↦ (ω.1.2.2 j).1.2 ≤ (ω.1.2.2 j).2) ∂μ ≤
        ∫ ω, estWeightFDRFactor q (weightRatioSup (iteWeight π (e_hat ω.1.1))
          (iteWeight π e)) m ∂μ) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (μ_est.prod ((Measure.pi fun _ : Fin n ↦ P).prod
      (Measure.pi fun _ : Fin m ↦ Q_joint))).prod μ_R
    ∫ ω, wcsEmpiricalFDP (alg (fun x ↦ c * ((1 - e_hat ω.1.1 x) / e_hat ω.1.1 x)) ω.1.2.1
        (fun l ↦ (ω.1.2.2 l).1.1) (fun l ↦ (ω.1.2.2 l).2) ω.2)
      (fun j ↦ (ω.1.2.2 j).1.2 ≤ (ω.1.2.2 j).2) ∂μ ≤
      ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est := by
  intro P Q_joint μ
  obtain ⟨⟨hP, hQj, hQ_eq, hcov⟩, hwm', hwp, hwb, hwr, hwm, hsc⟩ := ite_est_weights_setup hX hO₀ hO₁
    hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt hehat_meas hehat_bounds hγ_bdd hγ_meas hc_pos
  let μ_data := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
  have _ : IsProbabilityMeasure μ_data := Measure.prod.instIsProbabilityMeasure _ _
  have _ : IsProbabilityMeasure (μ_est.prod μ_data) := Measure.prod.instIsProbabilityMeasure _ _
  have hfst : μ.map Prod.fst = μ_est.prod μ_data := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap : μ.map (fun ω ↦ ω.1.2) = μ_data := by
    rw [show (fun ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R ↦ ω.1.2) =
        Prod.snd ∘ Prod.fst from rfl, ← Measure.map_map measurable_snd measurable_fst, hfst,
      Measure.map_snd_prod, measure_univ, one_smul]
  obtain ⟨hZc, hZt, hc, hcl, htl, hi⟩ :=
    ite_obs_laws_of_map P hQ_eq (measurable_snd.comp measurable_fst) hmap
  have hθ : Measurable (fun ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R ↦
      ω.1.1) := measurable_fst.comp measurable_fst
  have hind_e := indepFun_of_map measurable_fst measurable_fst
    (measurable_iteAllProj.comp measurable_snd)
    (hfst ▸ (indepFun_prod measurable_id measurable_id).comp measurable_id measurable_iteAllProj)
  have hest_map : μ.map (fun ω ↦ ω.1.1) = μ_est := by
    rw [show (fun ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R ↦ ω.1.1) =
        Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst, hfst,
      Measure.map_fst_prod, measure_univ, one_smul]
  simp_rw [show ∀ ω : (Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_R,
      alg (fun x ↦ c * ((1 - e_hat ω.1.1 x) / e_hat ω.1.1 x)) ω.1.2.1 (fun l ↦ (ω.1.2.2 l).1.1)
        (fun l ↦ (ω.1.2.2 l).2) ω.2 = alg (iteWeight (μ_pop.real {ω | A ω = true})
        (e_hat ω.1.1)) ω.1.2.1 (fun l ↦ (ω.1.2.2 l).1.1) (fun l ↦ (ω.1.2.2 l).2) ω.2 from
    fun ω ↦ by rw [← halg_mul (hsc ω.1.1).1, (hsc ω.1.1).2]]
  have hbd := hbound hP hQj hcov hwm' hwp hwb hwm hθ hZc hZt hc hind_e hcl htl hi
    ((indepFun_prod measurable_id measurable_id).symm.comp measurable_id
      (measurable_fst.prodMk (measurable_iteAllProj.comp measurable_snd)))
  simp_rw [hwr] at hbd; exact ite_est_rhs_finish hθ hest_map hγ_meas q m hbd

/-- **Repaired Corollary 5.4 (`ite.tex:150-162`, homogeneous pruning, tie-inclusive)**. -/
theorem ite_estPropensity_tieHomo_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace Ω_est] {n m : ℕ}
    (hm : 0 < m) {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop] {μ_est : Measure Ω_est}
    [IsProbabilityMeasure μ_est] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop) {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {e_hat : Ω_est → 𝒳 → ℝ} (hehat_meas : Measurable (Function.uncurry e_hat))
    (hehat_bounds : ∀ t x, 0 < e_hat t x ∧ e_hat t x < 1)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (((1 - e x) * e_hat t x) /
      (e x * (1 - e_hat t x))) ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x))))
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e) {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (μ_est.prod ((Measure.pi fun _ : Fin n ↦ P).prod
      (Measure.pi fun _ : Fin m ↦ Q_joint))).prod unitIntervalMeasure
    ∫ ω, wcsEmpiricalFDP (wcsAlgTieHomoSet q (fun x ↦ c * ((1 - e_hat ω.1.1 x) / e_hat ω.1.1 x))
        V ω.1.2.1 (fun l ↦ (ω.1.2.2 l).1.1) (fun l ↦ (ω.1.2.2 l).2) ω.2)
      (fun j ↦ (ω.1.2.2 j).1.2 ≤ (ω.1.2.2 j).2) ∂μ ≤
      ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est :=
  ite_estPropensity_R_core unitIntervalMeasure hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos
    hπ_lt hehat_meas hehat_bounds hγ_bdd hγ_meas hc_pos q (fun w' Zc Xt ct r ↦
      wcsAlgTieHomoSet q w' V Zc Xt ct r) (fun hκ w' ↦ wcsAlgTieHomoSet_const_mul hκ q w' V)
    fun hP hQj hcov hwm' hwp hwb hwm hθ hZc hZt hc hind_e hcl htl hi hsnd_ind ↦ by
      have _ := hP; have _ := hQj
      exact wcsAlgTieHomoSet_randomEstWeight_fdr_le hm hcov hθ hwm' hwp hwb hwm hV_mono hV_meas hq
        hZc hZt hc hY_le hind_e hcl htl hi measurable_snd ite_obs_homo_unif hsnd_ind

/-- **Repaired Corollary 5.4 (`ite.tex:150-162`, heterogeneous pruning, tie-inclusive)**. -/
theorem ite_estPropensity_tieHete_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace Ω_est] {n m : ℕ}
    (hm : 0 < m) {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop] {μ_est : Measure Ω_est}
    [IsProbabilityMeasure μ_est] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop) {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {e_hat : Ω_est → 𝒳 → ℝ} (hehat_meas : Measurable (Function.uncurry e_hat))
    (hehat_bounds : ∀ t x, 0 < e_hat t x ∧ e_hat t x < 1)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (((1 - e x) * e_hat t x) /
      (e x * (1 - e_hat t x))) ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x))))
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e) {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (μ_est.prod ((Measure.pi fun _ : Fin n ↦ P).prod
      (Measure.pi fun _ : Fin m ↦ Q_joint))).prod (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure)
    ∫ ω, wcsEmpiricalFDP (wcsAlgTieHeteSet q (fun x ↦ c * ((1 - e_hat ω.1.1 x) / e_hat ω.1.1 x))
        V ω.1.2.1 (fun l ↦ (ω.1.2.2 l).1.1) (fun l ↦ (ω.1.2.2 l).2) ω.2)
      (fun j ↦ (ω.1.2.2 j).1.2 ≤ (ω.1.2.2 j).2) ∂μ ≤
      ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est :=
  ite_estPropensity_R_core (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure) hX hO₀ hO₁ hA hUnc
    he_meas he_bounds he_ae hπ_pos hπ_lt hehat_meas hehat_bounds hγ_bdd hγ_meas hc_pos q
    (fun w' Zc Xt ct r ↦ wcsAlgTieHeteSet q w' V Zc Xt ct r)
    (fun hκ w' ↦ wcsAlgTieHeteSet_const_mul hκ q w' V)
    fun hP hQj hcov hwm' hwp hwb hwm hθ hZc hZt hc hind_e hcl htl hi hsnd_ind ↦ by
      have _ := hP; have _ := hQj
      exact wcsAlgTieHeteSet_randomEstWeight_fdr_le hm hcov hθ hwm' hwp hwb hwm hV_mono hV_meas hq
        hZc hZt hc hY_le hind_e hcl htl hi measurable_snd ite_obs_hete_unif.1 hsnd_ind
        ite_obs_hete_unif.2

/-- **Repaired Corollary 5.4 (`ite.tex:150-162`, strict-`<` deterministic, atomless `V`)**. -/
theorem ite_estPropensity_Dtm_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace Ω_est]
    {n m : ℕ} (hm : 0 < m) {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {μ_est : Measure Ω_est} [IsProbabilityMeasure μ_est] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴}
    {A : Ω_pop → Bool} (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true))
    (hA : Measurable A) (hUnc : IsUnconfounded A (O false) (O true)
      (MeasurableSpace.comap X inferInstance) hX.comap_le μ_pop) {e : 𝒳 → ℝ}
    (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1) (he_ae : (fun ω ↦ e (X ω))
      =ᵐ[μ_pop] propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {e_hat : Ω_est → 𝒳 → ℝ} (hehat_meas : Measurable (Function.uncurry e_hat))
    (hehat_bounds : ∀ t x, 0 < e_hat t x ∧ e_hat t x < 1)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (((1 - e x) * e_hat t x) /
      (e x * (1 - e_hat t x))) ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x))))
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e) {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) (hP_atom : ∀ v : ℝ,
      ((μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))) {z | V z.1 z.2 = v} = 0)
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := μ_est.prod ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint))
    ∫ ω, wcsEmpiricalFDP (wcsAlgDtmSet q (fun x ↦ c * ((1 - e_hat ω.1 x) / e_hat ω.1 x))
        V ω.2.1 (fun l ↦ (ω.2.2 l).1.1) (fun l ↦ (ω.2.2 l).2))
      (fun j ↦ (ω.2.2 j).1.2 ≤ (ω.2.2 j).2) ∂μ ≤
      ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est := by
  intro P Q_joint μ
  obtain ⟨⟨hP, hQj, hQ_eq, hcov⟩, hwm', hwp, hwb, hwr, hwm, hsc⟩ := ite_est_weights_setup hX hO₀ hO₁
    hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt hehat_meas hehat_bounds hγ_bdd hγ_meas hc_pos
  have _ := hP; have _ := hQj
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ P).prod
    (Measure.pi fun _ : Fin m ↦ Q_joint)) := Measure.prod.instIsProbabilityMeasure _ _
  have _ : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  simp_rw [show ∀ ω : Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴),
      wcsAlgDtmSet q (fun x ↦ c * ((1 - e_hat ω.1 x) / e_hat ω.1 x)) V ω.2.1
        (fun l ↦ (ω.2.2 l).1.1) (fun l ↦ (ω.2.2 l).2) =
      wcsAlgDtmSet q (iteWeight (μ_pop.real {ω | A ω = true}) (e_hat ω.1)) V ω.2.1
        (fun l ↦ (ω.2.2 l).1.1) (fun l ↦ (ω.2.2 l).2) from
    fun ω ↦ by rw [← wcsAlgDtmSet_const_mul (hsc ω.1).1, (hsc ω.1).2]]
  have hmap_snd : μ.map Prod.snd =
      (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  obtain ⟨hZc, hZt, hc, hcl, htl, hi⟩ := ite_obs_laws_of_map P hQ_eq measurable_snd hmap_snd
  have hbd := wcsAlgDtmSet_randomEstWeight_fdr_le_of_ae_ne hm hcov measurable_fst hwm' hwp hwb hwm
    hV_mono hV_meas hq hZc hZt hc hY_le ((indepFun_prod measurable_id measurable_id).comp
      measurable_id (measurable_iteAllProj (𝒳 := 𝒳) (𝒴 := 𝒴) (n := n) (m := m))) hcl htl hi
    (ite_est_ae_ne hcov hV_meas hP_atom hZc hZt hc hcl htl hi)
  simp_rw [hwr] at hbd
  have hmap_fst : μ.map Prod.fst = μ_est := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact ite_est_rhs_finish measurable_fst hmap_fst hγ_meas q m hbd

/-- **Repaired Corollary 5.4 (`ite.tex:150-162`, strict-`<` homogeneous, atomless `V`)**. -/
theorem ite_estPropensity_Homo_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace Ω_est]
    {n m : ℕ} (hm : 0 < m) {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {μ_est : Measure Ω_est} [IsProbabilityMeasure μ_est] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴}
    {A : Ω_pop → Bool} (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true))
    (hA : Measurable A) (hUnc : IsUnconfounded A (O false) (O true)
      (MeasurableSpace.comap X inferInstance) hX.comap_le μ_pop) {e : 𝒳 → ℝ}
    (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1) (he_ae : (fun ω ↦ e (X ω))
      =ᵐ[μ_pop] propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {e_hat : Ω_est → 𝒳 → ℝ} (hehat_meas : Measurable (Function.uncurry e_hat))
    (hehat_bounds : ∀ t x, 0 < e_hat t x ∧ e_hat t x < 1)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (((1 - e x) * e_hat t x) /
      (e x * (1 - e_hat t x))) ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x))))
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e) {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) (hP_atom : ∀ v : ℝ,
      ((μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))) {z | V z.1 z.2 = v} = 0)
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (μ_est.prod ((Measure.pi fun _ : Fin n ↦ P).prod
      (Measure.pi fun _ : Fin m ↦ Q_joint))).prod unitIntervalMeasure
    ∫ ω, wcsEmpiricalFDP (wcsAlgHomoSet q (fun x ↦ c * ((1 - e_hat ω.1.1 x) / e_hat ω.1.1 x))
        V ω.1.2.1 (fun l ↦ (ω.1.2.2 l).1.1) (fun l ↦ (ω.1.2.2 l).2) ω.2)
      (fun j ↦ (ω.1.2.2 j).1.2 ≤ (ω.1.2.2 j).2) ∂μ ≤
      ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est :=
  ite_estPropensity_R_core unitIntervalMeasure hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos
    hπ_lt hehat_meas hehat_bounds hγ_bdd hγ_meas hc_pos q (fun w' Zc Xt ct r ↦
      wcsAlgHomoSet q w' V Zc Xt ct r) (fun hκ w' ↦ wcsAlgHomoSet_const_mul hκ q w' V)
    fun hP hQj hcov hwm' hwp hwb hwm hθ hZc hZt hc hind_e hcl htl hi hsnd_ind ↦ by
      have _ := hP; have _ := hQj
      exact wcsAlgHomoSet_randomEstWeight_fdr_le_of_ae_ne hm hcov hθ hwm' hwp hwb hwm hV_mono
        hV_meas hq hZc hZt hc hY_le hind_e hcl htl hi
        (ite_est_ae_ne hcov hV_meas hP_atom hZc hZt hc hcl htl hi)
        measurable_snd ite_obs_homo_unif hsnd_ind

/-- **Repaired Corollary 5.4 (`ite.tex:150-162`, strict-`<` heterogeneous, atomless `V`)**. -/
theorem ite_estPropensity_Hete_fdr_le_of_atomless [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace Ω_est]
    {n m : ℕ} (hm : 0 < m) {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {μ_est : Measure Ω_est} [IsProbabilityMeasure μ_est] {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴}
    {A : Ω_pop → Bool} (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true))
    (hA : Measurable A) (hUnc : IsUnconfounded A (O false) (O true)
      (MeasurableSpace.comap X inferInstance) hX.comap_le μ_pop) {e : 𝒳 → ℝ}
    (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1) (he_ae : (fun ω ↦ e (X ω))
      =ᵐ[μ_pop] propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {e_hat : Ω_est → 𝒳 → ℝ} (hehat_meas : Measurable (Function.uncurry e_hat))
    (hehat_bounds : ∀ t x, 0 < e_hat t x ∧ e_hat t x < 1)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦ max (((1 - e x) * e_hat t x) /
      (e x * (1 - e_hat t x))) ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x))))
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e) {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V)
    (hV_meas : Measurable (Function.uncurry V)) (hP_atom : ∀ v : ℝ,
      ((μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))) {z | V z.1 z.2 = v} = 0)
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (μ_est.prod ((Measure.pi fun _ : Fin n ↦ P).prod
      (Measure.pi fun _ : Fin m ↦ Q_joint))).prod (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure)
    ∫ ω, wcsEmpiricalFDP (wcsAlgHeteSet q (fun x ↦ c * ((1 - e_hat ω.1.1 x) / e_hat ω.1.1 x))
        V ω.1.2.1 (fun l ↦ (ω.1.2.2 l).1.1) (fun l ↦ (ω.1.2.2 l).2) ω.2)
      (fun j ↦ (ω.1.2.2 j).1.2 ≤ (ω.1.2.2 j).2) ∂μ ≤
      ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est :=
  ite_estPropensity_R_core (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure) hX hO₀ hO₁ hA hUnc
    he_meas he_bounds he_ae hπ_pos hπ_lt hehat_meas hehat_bounds hγ_bdd hγ_meas hc_pos q
    (fun w' Zc Xt ct r ↦ wcsAlgHeteSet q w' V Zc Xt ct r)
    (fun hκ w' ↦ wcsAlgHeteSet_const_mul hκ q w' V)
    fun hP hQj hcov hwm' hwp hwb hwm hθ hZc hZt hc hind_e hcl htl hi hsnd_ind ↦ by
      have _ := hP; have _ := hQj
      exact wcsAlgHeteSet_randomEstWeight_fdr_le_of_ae_ne hm hcov hθ hwm' hwp hwb hwm hV_mono
        hV_meas hq hZc hZt hc hY_le hind_e hcl htl hi
        (ite_est_ae_ne hcov hV_meas hP_atom hZc hZt hc hcl htl hi)
        measurable_snd ite_obs_hete_unif.1 hsnd_ind ite_obs_hete_unif.2

end AtomlessAndEstPropensity

end Papers.arxiv_2307_09291
