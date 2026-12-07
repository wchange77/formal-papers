module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, Sangeeth Geetha
   Jayaprakash, Rodrigo Ordoñez, "Rate-Distortion under Neural Tracking of Speech: A Directed
   Redundancy Approach", arXiv:2501.16762 (v1), https://arxiv.org/abs/2501.16762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16762.DirectedRedundancy

/-!
# ℝ-Valued Witnesses and Process-Wide Counterexample to Lemma 1

Constructs an explicit `ℝ`-valued two-fair-coin stochastic model (`twoCoinMeasure` on
`Bool × Bool`, embedded into `ℝ`) realizing both:

1. **Non-vacuous positive directed redundancy**
   (`exists_real_directedRedundancy_pos_and_le_upperBound`): distinct `ℝ`-valued measurable
   processes `φ, X, Y, Z` with $Y \ne X$, self-sufficient causal statistics, and
   $0 < I^{\mathrm{red}}(X; Y; Z) = \log 2 \le \mathrm{directedRedundancyUpperBound}$.
2. **Process-wide counterexample to Lemma 1**
   (`exists_real_causalSufficientStatProcess_directedRedundancy_gt_upperBound`): `ℝ`-valued
   measurable processes `φ, X, Y, Z : ℕ → Ω → ℝ` satisfying the causal Markov graph
   $\phi \to (X, Y) \to Z$ at every step `k : ℕ`, together with distinct minimal causal
   sufficient statistics `T_XZ, T_YZ` (`IsCausalSufficientStatProcess`) minimizing both the
   Definition 1 transfer-entropy objective and the information-bottleneck objective at every
   step `k : ℕ`, for which at `n = 1` (`prefixSlice _ 1`) we have
   $I^{\mathrm{red}}(X; Y; Z) = \log 2 > 0 = \mathrm{directedRedundancyUpperBound}$.

## Source correspondence & errata

`main.tex` (`arXiv:2501.16762v1`), Section 3, Lemma 1 (`\label{lem:ub1}`, lines 169–177).
See `README.md#formalization-notes` for full analysis.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2501_16762

section RealTwoCoinCounterexample

private def twoCoinMeasure : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private instance instIsProbabilityMeasureTwoCoinMeasure :
    IsProbabilityMeasure twoCoinMeasure := by
  dsimp [twoCoinMeasure]; infer_instance

private lemma twoCoinMeasure_fst : twoCoinMeasure.map Prod.fst = uniformBoolMeasure := by
  dsimp [twoCoinMeasure]; rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma twoCoinMeasure_snd : twoCoinMeasure.map Prod.snd = uniformBoolMeasure := by
  dsimp [twoCoinMeasure]; rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma twoCoinMeasure_indep :
    (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[twoCoinMeasure] (Prod.snd : Bool × Bool → Bool) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    show twoCoinMeasure.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = twoCoinMeasure from
      Measure.map_id,
    twoCoinMeasure_fst, twoCoinMeasure_snd]
  rfl

private lemma mutualInfoRV_fst_fst_twoCoin :
    mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.fst twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
  have hmap : twoCoinMeasure.map (fun ω : Bool × Bool ↦ (ω.1, ω.1)) = diagonalBoolMeasure := by
    rw [diagonalBoolMeasure_def, ← twoCoinMeasure_fst,
      Measure.map_map (measurable_id'.prodMk measurable_id') measurable_fst]
    rfl
  rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure]

private lemma mutualInfoRV_snd_snd_twoCoin :
    mutualInfoRV (Prod.snd : Bool × Bool → Bool) Prod.snd twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
  have hmap : twoCoinMeasure.map (fun ω : Bool × Bool ↦ (ω.2, ω.2)) = diagonalBoolMeasure := by
    rw [diagonalBoolMeasure_def, ← twoCoinMeasure_snd,
      Measure.map_map (measurable_id'.prodMk measurable_id') measurable_snd]
    rfl
  rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure]

private lemma mutualInfoRV_fst_id_twoCoin :
    mutualInfoRV (Prod.fst : Bool × Bool → Bool) id twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
  have hindep : (fun ω : Bool × Bool ↦ (ω.1, ω.1)) ⟂ᵢ[twoCoinMeasure] Prod.snd :=
    twoCoinMeasure_indep.comp₀ measurable_fst.aemeasurable measurable_snd.aemeasurable
      (measurable_id.prodMk measurable_id).aemeasurable measurable_id.aemeasurable
  change mutualInfoRV Prod.fst (fun ω : Bool × Bool ↦ (ω.1, ω.2)) twoCoinMeasure = _
  rw [mutualInfoRV_prod_right_of_indepFun measurable_fst.aemeasurable measurable_snd.aemeasurable
    measurable_fst.aemeasurable hindep, mutualInfoRV_fst_fst_twoCoin]

private def bitReal (b : Bool) : ℝ := if b then 1 else 0
private def pairReal (p : Bool × Bool) : ℝ := 2 * bitReal p.1 + bitReal p.2

private def unbitReal (x : ℝ) : Bool := if x = 1 then true else false
private def unpairReal (x : ℝ) : Bool × Bool :=
  if x = 3 then (true, true)
  else if x = 2 then (true, false)
  else if x = 1 then (false, true)
  else (false, false)

private lemma measurable_bitReal : Measurable bitReal :=
  Measurable.ite (measurableSet_singleton true) measurable_const measurable_const

private lemma measurable_pairReal : Measurable pairReal :=
  ((measurable_bitReal.comp measurable_fst).const_mul 2).add
    (measurable_bitReal.comp measurable_snd)

private lemma measurable_unbitReal : Measurable unbitReal :=
  Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const

private lemma measurable_unpairReal : Measurable unpairReal :=
  Measurable.ite (measurableSet_singleton (3 : ℝ)) measurable_const <|
    Measurable.ite (measurableSet_singleton (2 : ℝ)) measurable_const <|
      Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const

private lemma unbitReal_bitReal (b : Bool) : unbitReal (bitReal b) = b := by
  cases b <;> norm_num [bitReal, unbitReal]

private lemma unpairReal_pairReal (p : Bool × Bool) : unpairReal (pairReal p) = p := by
  rcases p with ⟨_ | _, _ | _⟩ <;> norm_num [pairReal, unpairReal, bitReal]

private lemma mutualInfoRV_comp_retract_right
    {Ω' α' β' β'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace α'] [MeasurableSpace β']
    [MeasurableSpace β''] {P : Measure Ω'} [IsProbabilityMeasure P]
    {X : Ω' → α'} {Y : Ω' → β'} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {g : β' → β''} {rg : β'' → β'} (hg : Measurable g) (hrg : Measurable rg)
    (hginv : ∀ b, rg (g b) = b) :
    mutualInfoRV X (g ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_comp_le hX hY measurable_id hg) ?_
  have hback := mutualInfoRV_comp_le hX (hg.comp_aemeasurable hY) measurable_id hrg
  have h2 : rg ∘ (g ∘ Y) = Y := funext fun ω ↦ hginv (Y ω)
  rwa [h2] at hback

private lemma condMutualInfoRV_comp_retract_left_right
    {Ω' α' β' γ' α'' β'' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ']
    [MeasurableSpace α''] [StandardBorelSpace α''] [Nonempty α'']
    [MeasurableSpace β''] [StandardBorelSpace β''] [Nonempty β'']
    {P : Measure Ω'} [IsProbabilityMeasure P]
    {X : Ω' → α'} {Y : Ω' → β'} {U : Ω' → γ'}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    {f : α' → α''} {rf : α'' → α'} (hf : Measurable f) (hrf : Measurable rf)
    (hfinv : ∀ a, rf (f a) = a)
    {g : β' → β''} {rg : β'' → β'} (hg : Measurable g) (hrg : Measurable rg)
    (hginv : ∀ b, rg (g b) = b) :
    condMutualInfoRV (f ∘ X) (g ∘ Y) U P = condMutualInfoRV X Y U P := by
  refine le_antisymm (condMutualInfoRV_comp_le hX hY hU hf hg) ?_
  have hback := condMutualInfoRV_comp_le (hf.comp_aemeasurable hX) (hg.comp_aemeasurable hY) hU
    hrf hrg
  have h1 : rf ∘ (f ∘ X) = X := funext fun ω ↦ hfinv (X ω)
  have h2 : rg ∘ (g ∘ Y) = Y := funext fun ω ↦ hginv (Y ω)
  rwa [h1, h2] at hback

private lemma condMutualInfoRV_comp_cond_const
    {Ω' α' β' γ' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
    [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β'] [MeasurableSpace γ']
    {P : Measure Ω'} [IsProbabilityMeasure P] {X : Ω' → α'} {Y : Ω' → β'}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (c : γ') :
    condMutualInfoRV X Y (fun _ ↦ c) P = mutualInfoRV X Y P := by
  have hchain := mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX hY
    (aemeasurable_const : AEMeasurable (fun _ : Ω' ↦ c) P)
  have hindep : X ⟂ᵢ[P] (fun _ : Ω' ↦ c) := indepFun_const_right X c
  rw [(mutualInfoRV_eq_zero_iff_indepFun hX aemeasurable_const).mpr hindep, zero_add] at hchain
  have h1 : mutualInfoRV X (fun ω ↦ (c, Y ω)) P = mutualInfoRV X Y P :=
    mutualInfoRV_comp_retract_right hX hY (measurable_const.prodMk measurable_id)
      measurable_snd fun _ ↦ rfl
  rw [← hchain, h1]

private lemma condMutualInfoRV_pair_snd_twoCoin_eq
    {γ' : Type*} [MeasurableSpace γ'] {f : Bool → γ'} (hf : Measurable f)
    {U : Bool × Bool → γ'} (hU : U = f ∘ Prod.fst) :
    condMutualInfoRV (id : Bool × Bool → Bool × Bool) Prod.snd U twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
  subst hU
  have hUm : Measurable (f ∘ (Prod.fst : Bool × Bool → Bool)) := hf.comp measurable_fst
  have hYU : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[twoCoinMeasure] (f ∘ Prod.fst) :=
    twoCoinMeasure_indep.symm.comp₀ measurable_snd.aemeasurable measurable_fst.aemeasurable
      measurable_id.aemeasurable hf.aemeasurable
  rw [condMutualInfoRV_eq_mutualInfoRV_prod_of_indepFun measurable_id.aemeasurable
    measurable_snd.aemeasurable hUm.aemeasurable hYU]
  have ha := mutualInfoRV_comp_retract_right (P := twoCoinMeasure) measurable_snd.aemeasurable
    (measurable_id : Measurable (id : Bool × Bool → Bool × Bool)).aemeasurable
    (hUm.prodMk measurable_id) measurable_snd fun _ ↦ rfl
  have hb := mutualInfoRV_comp_retract_right (P := twoCoinMeasure) measurable_snd.aemeasurable
    (measurable_id : Measurable (id : Bool × Bool → Bool × Bool)).aemeasurable
    measurable_swap measurable_swap fun ⟨_, _⟩ ↦ rfl
  have hindep2 : (fun ω : Bool × Bool ↦ (ω.2, ω.2)) ⟂ᵢ[twoCoinMeasure] Prod.fst :=
    twoCoinMeasure_indep.symm.comp₀ measurable_snd.aemeasurable measurable_fst.aemeasurable
      (measurable_id.prodMk measurable_id).aemeasurable measurable_id.aemeasurable
  calc mutualInfoRV Prod.snd (fun ω ↦ ((f ∘ Prod.fst) ω, id ω)) twoCoinMeasure
      = mutualInfoRV Prod.snd (id : Bool × Bool → Bool × Bool) twoCoinMeasure := ha
    _ = mutualInfoRV Prod.snd (Prod.swap ∘ id) twoCoinMeasure := hb.symm
    _ = ENNReal.ofReal (Real.log 2) := by
      change mutualInfoRV Prod.snd (fun ω : Bool × Bool ↦ (ω.2, ω.1)) twoCoinMeasure = _
      rw [mutualInfoRV_prod_right_of_indepFun measurable_snd.aemeasurable
        measurable_fst.aemeasurable measurable_snd.aemeasurable hindep2,
        mutualInfoRV_snd_snd_twoCoin]

private lemma condMutualInfoRV_neg_left {G β γ : Type*} [MeasurableSpace G] [InvolutiveNeg G]
    [MeasurableNeg G] [StandardBorelSpace G] [Nonempty G] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {X : Bool × Bool → G} {Y : Bool × Bool → β} {U : Bool × Bool → γ}
    (hX : AEMeasurable X twoCoinMeasure) (hY : AEMeasurable Y twoCoinMeasure)
    (hU : AEMeasurable U twoCoinMeasure) :
    condMutualInfoRV (MeasurableEquiv.neg G ∘ X) Y U twoCoinMeasure =
      condMutualInfoRV X Y U twoCoinMeasure :=
  condMutualInfoRV_comp_equiv (MeasurableEquiv.neg G) (MeasurableEquiv.refl β) hX hY hU

private lemma condMutualInfoRV_neg_right {α G γ : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace G] [InvolutiveNeg G] [MeasurableNeg G]
    [StandardBorelSpace G] [Nonempty G] [MeasurableSpace γ]
    {X : Bool × Bool → α} {Y : Bool × Bool → G} {U : Bool × Bool → γ}
    (hX : AEMeasurable X twoCoinMeasure) (hY : AEMeasurable Y twoCoinMeasure)
    (hU : AEMeasurable U twoCoinMeasure) :
    condMutualInfoRV X (MeasurableEquiv.neg G ∘ Y) U twoCoinMeasure =
      condMutualInfoRV X Y U twoCoinMeasure :=
  condMutualInfoRV_comp_equiv (MeasurableEquiv.refl α) (MeasurableEquiv.neg G) hX hY hU

private def cφ : ℕ → Bool × Bool → ℝ
  | 0 => pairReal
  | _ + 1 => fun _ ↦ 0

private def cX : ℕ → Bool × Bool → ℝ
  | 0 => pairReal
  | 1 => bitReal ∘ Prod.snd
  | _ + 2 => fun _ ↦ 0

private def cY (k : ℕ) (ω : Bool × Bool) : ℝ := -(cX k ω)

private def cZ : ℕ → Bool × Bool → ℝ
  | 0 => fun _ ↦ 0
  | 1 => bitReal ∘ Prod.fst
  | _ + 2 => bitReal ∘ Prod.snd

private def cTX : ℕ → Bool × Bool → ℝ
  | 0 => bitReal ∘ Prod.fst
  | 1 => bitReal ∘ Prod.snd
  | _ + 2 => fun _ ↦ 0

private def cTY (k : ℕ) (ω : Bool × Bool) : ℝ := -(cTX k ω)

private lemma measurable_cφ : ∀ k, Measurable (cφ k)
  | 0 => measurable_pairReal
  | _ + 1 => measurable_const

private lemma measurable_cX : ∀ k, Measurable (cX k)
  | 0 => measurable_pairReal
  | 1 => measurable_bitReal.comp measurable_snd
  | _ + 2 => measurable_const

private lemma measurable_cY (k : ℕ) : Measurable (cY k) := (measurable_cX k).neg

private lemma measurable_cZ : ∀ k, Measurable (cZ k)
  | 0 => measurable_const
  | 1 => measurable_bitReal.comp measurable_fst
  | _ + 2 => measurable_bitReal.comp measurable_snd

private lemma measurable_cTX : ∀ k, Measurable (cTX k)
  | 0 => measurable_bitReal.comp measurable_fst
  | 1 => measurable_bitReal.comp measurable_snd
  | _ + 2 => measurable_const

private lemma measurable_cTY (k : ℕ) : Measurable (cTY k) := (measurable_cTX k).neg

private lemma meas_prefix {X : ℕ → Bool × Bool → ℝ} (hX : ∀ m, Measurable (X m)) (k : ℕ) :
    ∀ i : Fin (k + 1), Measurable (prefixSlice X k i) := fun i ↦ by
  rw [prefixSlice_def]; exact hX i.1

private lemma ae_prefix {X : ℕ → Bool × Bool → ℝ} (hX : ∀ m, Measurable (X m)) (k : ℕ) :
    ∀ i : Fin (k + 1), AEMeasurable (prefixSlice X k i) twoCoinMeasure := fun i ↦
  (meas_prefix hX k i).aemeasurable

private lemma processPast_prefixSlice_neg {X Y : ℕ → Bool × Bool → ℝ}
    (hXY : ∀ m ω, Y m ω = -(X m ω)) (k : ℕ) :
    processPast (prefixSlice Y k) =
      (MeasurableEquiv.neg (Fin k → ℝ)) ∘ processPast (prefixSlice X k) := by
  ext ω i; simp only [Function.comp_apply, processPast_apply, prefixSlice_apply,
    MeasurableEquiv.neg_apply, Pi.neg_apply, hXY]

private lemma processCurr_prefixSlice_neg {X Y : ℕ → Bool × Bool → ℝ}
    (hXY : ∀ m ω, Y m ω = -(X m ω)) (k : ℕ) :
    processCurr (prefixSlice Y k) = (MeasurableEquiv.neg ℝ) ∘ processCurr (prefixSlice X k) := by
  ext ω; simp only [Function.comp_apply, processCurr_apply, prefixSlice_apply,
    MeasurableEquiv.neg_apply, hXY]

private lemma transferEntropy_neg_right {X Y Y' : ℕ → Bool × Bool → ℝ}
    (hXm : ∀ m, Measurable (X m)) (hYm : ∀ m, Measurable (Y m))
    (hYY' : ∀ m ω, Y' m ω = -(Y m ω)) (k : ℕ) :
    transferEntropy (prefixSlice X k) (prefixSlice Y' k) twoCoinMeasure =
      transferEntropy (prefixSlice X k) (prefixSlice Y k) twoCoinMeasure := by
  rw [transferEntropy_def, processCurr_prefixSlice_neg hYY', processPast_prefixSlice_neg hYY',
    condMutualInfoRV_neg_right (aemeasurable_processPast (ae_prefix hXm k))
      (aemeasurable_processCurr (ae_prefix hYm k))
      ((MeasurableEquiv.neg (Fin k → ℝ)).measurable.comp_aemeasurable
        (aemeasurable_processPast (ae_prefix hYm k))),
    condMutualInfoRV_comp_cond_equiv (MeasurableEquiv.neg (Fin k → ℝ))
      (aemeasurable_processPast (ae_prefix hXm k))
      (aemeasurable_processCurr (ae_prefix hYm k))
      (aemeasurable_processPast (ae_prefix hYm k)),
    ← transferEntropy_def]

private lemma exists_curr_cZ_eq_comp_past_cX (k : ℕ) :
    ∃ h : (Fin k → ℝ) → ℝ, Measurable h ∧
      processCurr (prefixSlice cZ k) = h ∘ processPast (prefixSlice cX k) := by
  rcases k with _ | _ | m
  · refine ⟨fun _ ↦ 0, measurable_const, ?_⟩; ext ω; simp [cZ]
  · refine ⟨fun p ↦ bitReal (unpairReal (p 0)).1,
      measurable_bitReal.comp (measurable_fst.comp
        (measurable_unpairReal.comp (measurable_pi_apply 0))), ?_⟩
    ext ω; simp only [Function.comp_apply, processCurr_apply, processPast_apply, prefixSlice_apply,
      Fin.val_last, Fin.val_castSucc, cZ, cX, unpairReal_pairReal]
  · refine ⟨fun p ↦ p ⟨1, by omega⟩, measurable_pi_apply _, ?_⟩
    ext ω; simp only [Function.comp_apply, processCurr_apply, processPast_apply, prefixSlice_apply,
      Fin.val_last, Fin.val_castSucc, cZ, cX]

private lemma isCausalSufficientStat_neg_left {m : ℕ}
    {X X' T Z : Fin (m + 1) → Bool × Bool → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hTm : ∀ i, Measurable (T i)) (hZm : ∀ i, Measurable (Z i))
    (hXeq : processPast X' = (MeasurableEquiv.neg (Fin m → ℝ)) ∘ processPast X)
    (h : IsCausalSufficientStat X Z T twoCoinMeasure) :
    IsCausalSufficientStat X' Z T twoCoinMeasure := by
  rw [isCausalSufficientStat_iff]
  refine ⟨?_, ?_⟩
  · rw [hXeq, condMutualInfoRV_neg_left (aemeasurable_processPast fun i ↦ (hXm i).aemeasurable)
      (aemeasurable_processCurr fun i ↦ (hZm i).aemeasurable)
      ((aemeasurable_processPast fun i ↦ (hTm i).aemeasurable).prodMk
        (aemeasurable_processPast fun i ↦ (hZm i).aemeasurable))]
    exact h.condMutualInfo_eq_zero
  · rw [h.transferEntropy_eq, transferEntropy_def, transferEntropy_def, hXeq]
    exact (condMutualInfoRV_neg_left (aemeasurable_processPast fun i ↦ (hXm i).aemeasurable)
      (aemeasurable_processCurr fun i ↦ (hZm i).aemeasurable)
      (aemeasurable_processPast fun i ↦ (hZm i).aemeasurable)).symm

private lemma isCausalSufficientStat_neg_right {m : ℕ}
    {X T T' Z : Fin (m + 1) → Bool × Bool → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hTm : ∀ i, Measurable (T i)) (hZm : ∀ i, Measurable (Z i))
    (hTeq : processPast T' = (MeasurableEquiv.neg (Fin m → ℝ)) ∘ processPast T)
    (h : IsCausalSufficientStat X Z T twoCoinMeasure) :
    IsCausalSufficientStat X Z T' twoCoinMeasure := by
  rw [isCausalSufficientStat_iff]
  have hcond :
      (fun ω ↦ (processPast T' ω, processPast Z ω)) =
        ((MeasurableEquiv.neg (Fin m → ℝ)).prodCongr (MeasurableEquiv.refl (Fin m → ℝ))) ∘
          fun ω ↦ (processPast T ω, processPast Z ω) :=
    funext fun ω ↦ Prod.ext (congrFun hTeq ω) rfl
  refine ⟨?_, ?_⟩
  · rw [hcond, condMutualInfoRV_comp_cond_equiv
      ((MeasurableEquiv.neg (Fin m → ℝ)).prodCongr (MeasurableEquiv.refl (Fin m → ℝ)))
      (aemeasurable_processPast fun i ↦ (hXm i).aemeasurable)
      (aemeasurable_processCurr fun i ↦ (hZm i).aemeasurable)
      ((aemeasurable_processPast fun i ↦ (hTm i).aemeasurable).prodMk
        (aemeasurable_processPast fun i ↦ (hZm i).aemeasurable))]
    exact h.condMutualInfo_eq_zero
  · rw [transferEntropy_def, hTeq,
      condMutualInfoRV_neg_left (aemeasurable_processPast fun i ↦ (hTm i).aemeasurable)
        (aemeasurable_processCurr fun i ↦ (hZm i).aemeasurable)
        (aemeasurable_processPast fun i ↦ (hZm i).aemeasurable),
      ← transferEntropy_def, h.transferEntropy_eq]

private lemma isCausalSufficientStatProcess_cX_cTX :
    IsCausalSufficientStatProcess cX cZ cTX twoCoinMeasure := by
  rw [isCausalSufficientStatProcess_iff]
  intro k
  rcases k with _ | m
  · have hpX : processPast (prefixSlice cX 0) = fun _ ↦ default := by ext ω i; exact Fin.elim0 i
    have hpT : processPast (prefixSlice cTX 0) = fun _ ↦ default := by ext ω i; exact Fin.elim0 i
    have hpZ : processPast (prefixSlice cZ 0) = fun _ ↦ default := by ext ω i; exact Fin.elim0 i
    rw [isCausalSufficientStat_iff]
    refine ⟨?_, (transferEntropy_prefixSlice_zero _ _ _).trans
      (transferEntropy_prefixSlice_zero _ _ _).symm⟩
    rw [hpX, hpT, hpZ]
    exact condMutualInfoRV_const_left _
      (aemeasurable_processCurr (ae_prefix measurable_cZ 0)) aemeasurable_const
  · let f : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun p i ↦
      if i.1 = 0 then bitReal (unpairReal (p 0)).1
      else if _ : i.1 = 1 then p ⟨1, by omega⟩
      else 0
    have hf : Measurable f := Measurable.of_eval fun i ↦ by
      dsimp [f]; split_ifs
      · exact measurable_bitReal.comp
          (measurable_fst.comp (measurable_unpairReal.comp (measurable_pi_apply 0)))
      · exact measurable_pi_apply _
      · exact measurable_const
    have hpast : processPast (prefixSlice cTX (m + 1)) =
        f ∘ processPast (prefixSlice cX (m + 1)) := by
      ext ω i
      simp only [Function.comp_apply, processPast_apply, prefixSlice_apply, Fin.val_castSucc, f]
      rcases i with ⟨_ | _ | j, hj⟩ <;> simp [cTX, cX, unpairReal_pairReal]
    rw [isCausalSufficientStat_of_past_comp (ae_prefix measurable_cX (m + 1))
      (ae_prefix measurable_cZ (m + 1)) hf hpast]
    let g : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) → ℝ :=
      if hm : m = 0 then fun q ↦ q.1 0 else fun q ↦ q.1 ⟨1, by omega⟩
    have hg : Measurable g := by
      dsimp [g]; split_ifs <;> exact (measurable_pi_apply _).comp measurable_fst
    have hcurr : processCurr (prefixSlice cZ (m + 1)) =
        g ∘ fun ω ↦ (processPast (prefixSlice cTX (m + 1)) ω,
          processPast (prefixSlice cZ (m + 1)) ω) := by
      ext ω; cases m <;>
        simp only [Function.comp_apply, processCurr_apply, processPast_apply, prefixSlice_apply,
          Fin.val_last, Fin.val_castSucc, g, dite_true, dite_false, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, cZ, cTX]
    rw [hcurr]
    exact condMutualInfoRV_comp_cond_right_eq_zero
      (aemeasurable_processPast (ae_prefix measurable_cX (m + 1)))
      ((aemeasurable_processPast (ae_prefix measurable_cTX (m + 1))).prodMk
        (aemeasurable_processPast (ae_prefix measurable_cZ (m + 1)))) hg

private lemma isCausalSufficientStatProcess_cY_cTY :
    IsCausalSufficientStatProcess cY cZ cTY twoCoinMeasure :=
  (isCausalSufficientStatProcess_iff _ _ _ _).mpr fun m ↦
    isCausalSufficientStat_neg_right (meas_prefix measurable_cY m)
      (meas_prefix measurable_cTX m) (meas_prefix measurable_cZ m)
      (processPast_prefixSlice_neg (fun _ _ ↦ rfl) m)
      (isCausalSufficientStat_neg_left (meas_prefix measurable_cX m)
        (meas_prefix measurable_cTX m) (meas_prefix measurable_cZ m)
        (processPast_prefixSlice_neg (fun _ _ ↦ rfl) m)
        (isCausalSufficientStatProcess_cX_cTX.apply m))

private lemma te_cφ_cZ_one :
    transferEntropy (prefixSlice cφ 1) (prefixSlice cZ 1) twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
  rw [transferEntropy_fin_two (ae_prefix measurable_cφ 1) (ae_prefix measurable_cZ 1),
    prefixSlice_def, prefixSlice_def]
  change condMutualInfoRV (pairReal ∘ id) (bitReal ∘ Prod.fst) (fun _ ↦ (0 : ℝ))
      twoCoinMeasure = _
  rw [condMutualInfoRV_comp_retract_left_right measurable_id.aemeasurable
      measurable_fst.aemeasurable aemeasurable_const measurable_pairReal measurable_unpairReal
      unpairReal_pairReal measurable_bitReal measurable_unbitReal unbitReal_bitReal,
    condMutualInfoRV_comp_cond_const measurable_id.aemeasurable measurable_fst.aemeasurable (0 : ℝ),
    mutualInfoRV_comm measurable_id.aemeasurable measurable_fst.aemeasurable,
    mutualInfoRV_fst_id_twoCoin]

private lemma te_cTX_cZ_one :
    transferEntropy (prefixSlice cTX 1) (prefixSlice cZ 1) twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
  rw [transferEntropy_fin_two (ae_prefix measurable_cTX 1) (ae_prefix measurable_cZ 1),
    prefixSlice_def, prefixSlice_def]
  change condMutualInfoRV (bitReal ∘ Prod.fst) (bitReal ∘ Prod.fst) (fun _ ↦ (0 : ℝ))
      twoCoinMeasure = _
  rw [condMutualInfoRV_comp_retract_left_right measurable_fst.aemeasurable
      measurable_fst.aemeasurable aemeasurable_const measurable_bitReal measurable_unbitReal
      unbitReal_bitReal measurable_bitReal measurable_unbitReal unbitReal_bitReal,
    condMutualInfoRV_comp_cond_const measurable_fst.aemeasurable measurable_fst.aemeasurable
      (0 : ℝ),
    mutualInfoRV_fst_fst_twoCoin]

private lemma te_cφ_cTX_one :
    transferEntropy (prefixSlice cφ 1) (prefixSlice cTX 1) twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
  rw [transferEntropy_fin_two (ae_prefix measurable_cφ 1) (ae_prefix measurable_cTX 1),
    prefixSlice_def, prefixSlice_def]
  change condMutualInfoRV (pairReal ∘ id) (bitReal ∘ Prod.snd) (bitReal ∘ Prod.fst)
      twoCoinMeasure = _
  rw [condMutualInfoRV_comp_retract_left_right measurable_id.aemeasurable
      measurable_snd.aemeasurable (measurable_bitReal.comp measurable_fst).aemeasurable
      measurable_pairReal measurable_unpairReal unpairReal_pairReal measurable_bitReal
      measurable_unbitReal unbitReal_bitReal]
  exact condMutualInfoRV_pair_snd_twoCoin_eq measurable_bitReal rfl

private lemma te_cφ_cX_one :
    transferEntropy (prefixSlice cφ 1) (prefixSlice cX 1) twoCoinMeasure = 0 := by
  let g : (Fin 1 → ℝ) → ℝ := fun p ↦ bitReal (unpairReal (p 0)).2
  have hg : Measurable g :=
    measurable_bitReal.comp
      (measurable_snd.comp (measurable_unpairReal.comp (measurable_pi_apply 0)))
  have hcurr : processCurr (prefixSlice cX 1) =ᵐ[twoCoinMeasure]
      g ∘ processPast (prefixSlice cX 1) :=
    Filter.Eventually.of_forall fun ω ↦ by
      simp only [Function.comp_apply, processCurr_apply, processPast_apply, prefixSlice_apply,
        Fin.val_last, Fin.val_castSucc, g, cX, unpairReal_pairReal]
  exact transferEntropy_eq_zero_of_curr_comp_past
    (ae_prefix measurable_cφ 1) (ae_prefix measurable_cX 1) hg hcurr

private lemma log_two_le_mutualInfo_cTX_cTY_one :
    ENNReal.ofReal (Real.log 2) ≤
      mutualInfoRV (processTuple (prefixSlice cTX 1)) (processTuple (prefixSlice cTY 1))
        twoCoinMeasure := by
  let fx : (Fin 2 → ℝ) → Bool := fun p ↦ unbitReal (p 0)
  let fy : (Fin 2 → ℝ) → Bool := fun p ↦ unbitReal (-(p 0))
  have hfx : Measurable fx := measurable_unbitReal.comp (measurable_pi_apply 0)
  have hfy : Measurable fy :=
    measurable_unbitReal.comp (measurable_neg.comp (measurable_pi_apply 0))
  have hdpi := mutualInfoRV_comp_le (aemeasurable_processTuple (ae_prefix measurable_cTX 1))
    (aemeasurable_processTuple (ae_prefix measurable_cTY 1)) hfx hfy
  have h1 : fx ∘ processTuple (prefixSlice cTX 1) = Prod.fst := by
    ext ω; simp only [Function.comp_apply, processTuple_apply, prefixSlice_apply, fx, cTX,
      unbitReal_bitReal]
  have h2 : fy ∘ processTuple (prefixSlice cTY 1) = Prod.fst := by
    ext ω; simp only [Function.comp_apply, processTuple_apply, prefixSlice_apply, fy, cTY, cTX,
      neg_neg, unbitReal_bitReal]
  rwa [h1, h2, mutualInfoRV_fst_fst_twoCoin] at hdpi

private lemma directedRedundancy_cφ_cZ_cTX_cTY_one :
    directedRedundancy (prefixSlice cφ 1) (prefixSlice cZ 1)
        (prefixSlice cTX 1) (prefixSlice cTY 1) twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
  have hφTY : transferEntropy (prefixSlice cφ 1) (prefixSlice cTY 1) twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) :=
    (transferEntropy_neg_right measurable_cφ measurable_cTX (fun _ _ ↦ rfl) 1).trans te_cφ_cTX_one
  have hTYZ : transferEntropy (prefixSlice cTY 1) (prefixSlice cZ 1) twoCoinMeasure =
      ENNReal.ofReal (Real.log 2) := by
    rw [transferEntropy_def, processPast_prefixSlice_neg (X := cTX) (Y := cTY) (fun _ _ ↦ rfl) 1,
      condMutualInfoRV_neg_left (aemeasurable_processPast (ae_prefix measurable_cTX 1))
        (aemeasurable_processCurr (ae_prefix measurable_cZ 1))
        (aemeasurable_processPast (ae_prefix measurable_cZ 1)),
      ← transferEntropy_def, te_cTX_cZ_one]
  rw [directedRedundancy_def, te_cφ_cZ_one, te_cφ_cTX_one, hφTY, te_cTX_cZ_one, hTYZ,
    min_eq_left log_two_le_mutualInfo_cTX_cTY_one, min_self, min_self, min_self, min_self]

private lemma te_cTX_le_cmi_any (k : ℕ) (S : ℕ → Bool × Bool → ℝ) (hSm : ∀ m, Measurable (S m))
    (hS : IsCausalSufficientStatProcess cX cZ S twoCoinMeasure) :
    transferEntropy (prefixSlice cTX k) (prefixSlice cZ k) twoCoinMeasure ≤
      condMutualInfoRV (processPast (prefixSlice S k)) (processPast (prefixSlice cX k))
        (processPast (prefixSlice cZ k)) twoCoinMeasure := by
  obtain ⟨g, hg, hZ⟩ := exists_curr_cZ_eq_comp_past_cX k
  rw [isCausalSufficientStatProcess_cX_cTX.transferEntropy_eq k, ← hS.transferEntropy_eq k,
    transferEntropy_def, hZ]
  simpa only [Function.id_comp] using condMutualInfoRV_comp_le
    (aemeasurable_processPast (ae_prefix hSm k))
    (aemeasurable_processPast (ae_prefix measurable_cX k))
    (aemeasurable_processPast (ae_prefix measurable_cZ k)) measurable_id hg

private lemma bottleneck_cTX_le_any (k : ℕ) (S : ℕ → Bool × Bool → ℝ)
    (hSm : ∀ m, Measurable (S m)) (hS : IsCausalSufficientStatProcess cX cZ S twoCoinMeasure) :
    condMutualInfoRV (processPast (prefixSlice cTX k)) (processPast (prefixSlice cX k))
        (processPast (prefixSlice cZ k)) twoCoinMeasure ≤
      condMutualInfoRV (processPast (prefixSlice S k)) (processPast (prefixSlice cX k))
        (processPast (prefixSlice cZ k)) twoCoinMeasure := by
  rcases k with _ | _ | _ | m
  · have hpast : processPast (prefixSlice cTX 0) = fun _ ↦ default := by ext ω i; exact Fin.elim0 i
    rw [hpast, condMutualInfoRV_const_left _
      (aemeasurable_processPast (ae_prefix measurable_cX 0))
      (aemeasurable_processPast (ae_prefix measurable_cZ 0))]
    exact zero_le
  · have hp1 : processPast (prefixSlice cTX 1) = (fun b _ ↦ bitReal b) ∘ Prod.fst := by
      ext ω i; fin_cases i; simp [cTX]
    have hp2 : processPast (prefixSlice cX 1) = (fun q _ ↦ pairReal q) ∘ id := by
      ext ω i; fin_cases i; simp [cX]
    have hp3 : processPast (prefixSlice cZ 1) = fun _ _ ↦ (0 : ℝ) := by
      ext ω i; fin_cases i; simp [cZ]
    have hlhs : condMutualInfoRV (processPast (prefixSlice cTX 1)) (processPast (prefixSlice cX 1))
        (processPast (prefixSlice cZ 1)) twoCoinMeasure = ENNReal.ofReal (Real.log 2) := by
      rw [hp1, hp2, hp3,
        condMutualInfoRV_comp_retract_left_right measurable_fst.aemeasurable
          measurable_id.aemeasurable aemeasurable_const
          (Measurable.of_eval fun _ ↦ measurable_bitReal)
          (measurable_unbitReal.comp (measurable_pi_apply 0)) (fun b ↦ by simp [unbitReal_bitReal])
          (Measurable.of_eval fun _ ↦ measurable_pairReal)
          (measurable_unpairReal.comp (measurable_pi_apply 0))
          (fun p ↦ by simp [unpairReal_pairReal]),
        condMutualInfoRV_comp_cond_const measurable_fst.aemeasurable measurable_id.aemeasurable _,
        mutualInfoRV_fst_id_twoCoin]
    rw [hlhs, ← te_cTX_cZ_one]; exact te_cTX_le_cmi_any 1 S hSm hS
  · let zPastFn : Bool → Fin 2 → ℝ := fun b i ↦ if i.1 = 0 then 0 else bitReal b
    have hzPastFn : Measurable zPastFn := Measurable.of_eval fun i ↦ by
      fin_cases i <;> simp only [zPastFn] <;> [exact measurable_const; exact measurable_bitReal]
    have hZpast : processPast (prefixSlice cZ 2) = zPastFn ∘ Prod.fst := by
      ext ω i; fin_cases i <;> simp [zPastFn, cZ]
    let txFn : (Bool × Bool) → Fin 2 → ℝ := fun p i ↦ if i.1 = 0 then bitReal p.1 else bitReal p.2
    have htxFn : Measurable txFn := Measurable.of_eval fun i ↦ by
      fin_cases i <;> simp only [txFn] <;>
        [exact measurable_bitReal.comp measurable_fst; exact measurable_bitReal.comp measurable_snd]
    let untxFn : (Fin 2 → ℝ) → Bool × Bool := fun p ↦ (unbitReal (p 0), unbitReal (p 1))
    have huntxFn : Measurable untxFn :=
      (measurable_unbitReal.comp (measurable_pi_apply 0)).prodMk
        (measurable_unbitReal.comp (measurable_pi_apply 1))
    have huntx_tx : ∀ p, untxFn (txFn p) = p := fun p ↦ by simp [untxFn, txFn, unbitReal_bitReal]
    have hpT : processPast (prefixSlice cTX 2) = txFn ∘ id := by
      ext ω i; fin_cases i <;> simp [txFn, cTX]
    have hte_TX : transferEntropy (prefixSlice cTX 2) (prefixSlice cZ 2) twoCoinMeasure =
        ENNReal.ofReal (Real.log 2) := by
      have hpZcurr : processCurr (prefixSlice cZ 2) = bitReal ∘ Prod.snd := by ext ω; simp [cZ]
      rw [transferEntropy_def, hpT, hpZcurr,
        condMutualInfoRV_comp_retract_left_right measurable_id.aemeasurable
          measurable_snd.aemeasurable (aemeasurable_processPast (ae_prefix measurable_cZ 2))
          htxFn huntxFn huntx_tx measurable_bitReal measurable_unbitReal unbitReal_bitReal]
      exact condMutualInfoRV_pair_snd_twoCoin_eq hzPastFn hZpast
    have hlhs : condMutualInfoRV (processPast (prefixSlice cTX 2)) (processPast (prefixSlice cX 2))
        (processPast (prefixSlice cZ 2)) twoCoinMeasure = ENNReal.ofReal (Real.log 2) := by
      let xFn : (Bool × Bool) → Fin 2 → ℝ := fun p i ↦ if i.1 = 0 then pairReal p else bitReal p.2
      have hxFn : Measurable xFn := Measurable.of_eval fun i ↦ by
        fin_cases i <;> simp only [xFn] <;>
          [exact measurable_pairReal; exact measurable_bitReal.comp measurable_snd]
      have hpX : processPast (prefixSlice cX 2) = xFn ∘ id := by
        ext ω i; fin_cases i <;> simp [xFn, cX]
      rw [hpT, hpX,
        condMutualInfoRV_comp_retract_left_right measurable_id.aemeasurable
          measurable_id.aemeasurable (aemeasurable_processPast (ae_prefix measurable_cZ 2))
          htxFn huntxFn huntx_tx hxFn (measurable_unpairReal.comp (measurable_pi_apply 0))
          (fun p ↦ by simp [xFn, unpairReal_pairReal])]
      have hfst_det : Prod.fst = (fun p : Fin 2 → ℝ ↦ unbitReal (p 1)) ∘
          processPast (prefixSlice cZ 2) := by
        ext ω; simp only [Function.comp_apply, processPast_apply, prefixSlice_apply,
          Fin.val_castSucc, cZ, unbitReal_bitReal]
      have hzero1 : condMutualInfoRV (id : Bool × Bool → Bool × Bool) Prod.fst
          (processPast (prefixSlice cZ 2)) twoCoinMeasure = 0 := by
        rw [hfst_det]
        exact condMutualInfoRV_comp_cond_right_eq_zero measurable_id.aemeasurable
          (aemeasurable_processPast (ae_prefix measurable_cZ 2))
          (measurable_unbitReal.comp (measurable_pi_apply 1))
      have hZ_past_det : (fun ω ↦ (Prod.fst ω, processPast (prefixSlice cZ 2) ω)) =
          (fun b : Bool ↦ (b, zPastFn b)) ∘ Prod.fst :=
        funext fun ω ↦ Prod.ext rfl (funext fun i ↦ by
          fin_cases i <;> simp [zPastFn, processPast_apply, prefixSlice_apply, cZ])
      change condMutualInfoRV (id : Bool × Bool → Bool × Bool)
          (fun ω : Bool × Bool ↦ (ω.1, ω.2)) (processPast (prefixSlice cZ 2)) twoCoinMeasure = _
      rw [condMutualInfoRV_prod_right_eq_add measurable_id.aemeasurable measurable_fst.aemeasurable
          measurable_snd.aemeasurable (aemeasurable_processPast (ae_prefix measurable_cZ 2)),
        hzero1, zero_add, condMutualInfoRV_pair_snd_twoCoin_eq (measurable_id.prodMk hzPastFn)
          hZ_past_det]
    rw [hlhs, ← hte_TX]; exact te_cTX_le_cmi_any 2 S hSm hS
  · let g₃ : (Fin (m + 3) → ℝ) → (Fin (m + 3) → ℝ) := fun p i ↦
      if i.1 = 0 then pairReal (unbitReal (p ⟨1, by omega⟩), unbitReal (p ⟨2, by omega⟩))
      else if i.1 = 1 then p ⟨2, by omega⟩
      else 0
    have hg₃ : Measurable g₃ := Measurable.of_eval fun i ↦ by
      dsimp [g₃]; split_ifs
      · exact measurable_pairReal.comp ((measurable_unbitReal.comp (measurable_pi_apply _)).prodMk
          (measurable_unbitReal.comp (measurable_pi_apply _)))
      · exact measurable_pi_apply _
      · exact measurable_const
    have hX₃ :
        processPast (prefixSlice cX (m + 3)) = g₃ ∘ processPast (prefixSlice cZ (m + 3)) := by
      ext ω i
      simp only [Function.comp_apply, processPast_apply, prefixSlice_apply, Fin.val_castSucc, g₃]
      rcases i with ⟨_ | _ | j, hj⟩ <;> simp [cX, cZ, unbitReal_bitReal]
    rw [hX₃, condMutualInfoRV_comp_cond_right_eq_zero
      (aemeasurable_processPast (ae_prefix measurable_cTX (m + 3)))
      (aemeasurable_processPast (ae_prefix measurable_cZ (m + 3))) hg₃]
    exact zero_le

private lemma bottleneck_cTY_le_any (k : ℕ) (S : ℕ → Bool × Bool → ℝ)
    (hSm : ∀ m, Measurable (S m)) (hS : IsCausalSufficientStatProcess cY cZ S twoCoinMeasure) :
    condMutualInfoRV (processPast (prefixSlice cTY k)) (processPast (prefixSlice cY k))
        (processPast (prefixSlice cZ k)) twoCoinMeasure ≤
      condMutualInfoRV (processPast (prefixSlice S k)) (processPast (prefixSlice cY k))
        (processPast (prefixSlice cZ k)) twoCoinMeasure := by
  have hS_suff : IsCausalSufficientStatProcess cX cZ S twoCoinMeasure :=
    (isCausalSufficientStatProcess_iff _ _ _ _).mpr fun m ↦
      isCausalSufficientStat_neg_left (meas_prefix measurable_cY m)
        (meas_prefix hSm m) (meas_prefix measurable_cZ m) (by
          rw [processPast_prefixSlice_neg (X := cX) (Y := cY) (fun _ _ ↦ rfl) m]
          ext ω i; simp only [Function.comp_apply, MeasurableEquiv.neg_apply, Pi.neg_apply,
            neg_neg]) (hS.apply m)
  rw [processPast_prefixSlice_neg (X := cTX) (Y := cTY) (fun _ _ ↦ rfl) k,
    processPast_prefixSlice_neg (X := cX) (Y := cY) (fun _ _ ↦ rfl) k,
    condMutualInfoRV_comp_equiv (MeasurableEquiv.neg (Fin k → ℝ)) (MeasurableEquiv.neg (Fin k → ℝ))
      (aemeasurable_processPast (ae_prefix measurable_cTX k))
      (aemeasurable_processPast (ae_prefix measurable_cX k))
      (aemeasurable_processPast (ae_prefix measurable_cZ k)),
    condMutualInfoRV_neg_right (aemeasurable_processPast (ae_prefix hSm k))
      (aemeasurable_processPast (ae_prefix measurable_cX k))
      (aemeasurable_processPast (ae_prefix measurable_cZ k))]
  exact bottleneck_cTX_le_any k S hSm hS_suff

private lemma cZ_markov_from_cX_cY (k : ℕ) :
    condMutualInfoRV (processPast (prefixSlice cφ k)) (processCurr (prefixSlice cZ k))
      (fun ω ↦ ((processPast (prefixSlice cX k) ω, processPast (prefixSlice cY k) ω),
        processPast (prefixSlice cZ k) ω)) twoCoinMeasure = 0 := by
  obtain ⟨h, hh, hcurr⟩ := exists_curr_cZ_eq_comp_past_cX k
  rw [hcurr]
  exact condMutualInfoRV_comp_cond_right_eq_zero
    (aemeasurable_processPast (ae_prefix measurable_cφ k))
    (((aemeasurable_processPast (ae_prefix measurable_cX k)).prodMk
      (aemeasurable_processPast (ae_prefix measurable_cY k))).prodMk
      (aemeasurable_processPast (ae_prefix measurable_cZ k)))
    (hh.comp (measurable_fst.comp measurable_fst))

/-- **Non-vacuous `ℝ`-valued positive directed-redundancy witness**: there exist a probability
measure `P` and `ℝ`-valued measurable processes `φ, X, Y, Z` (with `Y ≠ X`) satisfying
`IsCausalSufficientStat X Z X P`, `IsCausalSufficientStat Y Z Y P`,
`0 < directedRedundancy φ Z X Y P = ENNReal.ofReal (Real.log 2)`, and
`directedRedundancy φ Z X Y P ≤ directedRedundancyUpperBound φ X Y Z P`. -/
theorem exists_real_directedRedundancy_pos_and_le_upperBound :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (φ X Y Z : Fin 2 → Bool × Bool → ℝ),
      Y ≠ X ∧
      (∀ k, Measurable (φ k)) ∧ (∀ k, Measurable (X k)) ∧
      (∀ k, Measurable (Y k)) ∧ (∀ k, Measurable (Z k)) ∧
      IsCausalSufficientStat X Z X P ∧
      IsCausalSufficientStat Y Z Y P ∧
      directedRedundancy φ Z X Y P = ENNReal.ofReal (Real.log 2) ∧
      0 < directedRedundancy φ Z X Y P ∧
      directedRedundancy φ Z X Y P ≤ directedRedundancyUpperBound φ X Y Z P := by
  have hne : prefixSlice cTY 1 ≠ prefixSlice cTX 1 := by
    intro h
    have h0 := congrFun (congrFun h 0) (true, false)
    norm_num [prefixSlice_apply, cTY, cTX, bitReal] at h0
  refine ⟨twoCoinMeasure, inferInstance, prefixSlice cφ 1, prefixSlice cTX 1,
    prefixSlice cTY 1, prefixSlice cZ 1, hne,
    meas_prefix measurable_cφ 1, meas_prefix measurable_cTX 1,
    meas_prefix measurable_cTY 1, meas_prefix measurable_cZ 1,
    isCausalSufficientStat_self (ae_prefix measurable_cTX 1) (ae_prefix measurable_cZ 1),
    isCausalSufficientStat_self (ae_prefix measurable_cTY 1) (ae_prefix measurable_cZ 1),
    directedRedundancy_cφ_cZ_cTX_cTY_one, ?_,
    directedRedundancy_self_le_upperBound _ _ _ _ _⟩
  rw [directedRedundancy_cφ_cZ_cTX_cTY_one]
  exact ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))

/-- **Full `ℝ`-valued process-wide counterexample to Lemma 1**:
there exist a probability measure `P`, `ℝ`-valued measurable processes `φ, X, Y, Z : ℕ → Ω → ℝ`,
and distinct causal minimal sufficient statistics `T_XZ, T_YZ : ℕ → Ω → ℝ` (`Y ≠ X`, `T_XZ ≠ X`,
`T_YZ ≠ Y`) such that:
1. `(φ, X, Y, Z)` satisfies the causal Markov graph `φ → (X, Y) → Z` at every step `k : ℕ`;
2. `T_XZ` and `T_YZ` satisfy `IsCausalSufficientStatProcess` for all `k : ℕ`;
3. `T_XZ` and `T_YZ` minimize both the literal transfer-entropy objective
   `S ↦ transferEntropy (prefixSlice S k) (prefixSlice Z k) P` and the information-bottleneck
   objective `S ↦ I(S^{k-1}; X^{k-1} | Z^{k-1})` over all `IsCausalSufficientStatProcess`
   competitors at every step `k : ℕ`;
4. At horizon `n = 1` (`prefixSlice _ 1`), `directedRedundancy = ENNReal.ofReal (Real.log 2) > 0`
   while `directedRedundancyUpperBound = 0`. -/
theorem exists_real_causalSufficientStatProcess_directedRedundancy_gt_upperBound :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (φ X Y Z T_XZ T_YZ : ℕ → Bool × Bool → ℝ),
      Y ≠ X ∧ T_XZ ≠ X ∧ T_YZ ≠ Y ∧
      (∀ k, Measurable (φ k)) ∧ (∀ k, Measurable (X k)) ∧
      (∀ k, Measurable (Y k)) ∧ (∀ k, Measurable (Z k)) ∧
      (∀ k, Measurable (T_XZ k)) ∧ (∀ k, Measurable (T_YZ k)) ∧
      (∀ k, condMutualInfoRV (processPast (prefixSlice φ k)) (processCurr (prefixSlice Z k))
        (fun ω ↦ ((processPast (prefixSlice X k) ω, processPast (prefixSlice Y k) ω),
          processPast (prefixSlice Z k) ω)) P = 0) ∧
      IsCausalSufficientStatProcess X Z T_XZ P ∧
      IsCausalSufficientStatProcess Y Z T_YZ P ∧
      (∀ k (S : ℕ → Bool × Bool → ℝ), (∀ m, Measurable (S m)) →
        IsCausalSufficientStatProcess X Z S P →
        transferEntropy (prefixSlice T_XZ k) (prefixSlice Z k) P ≤
          transferEntropy (prefixSlice S k) (prefixSlice Z k) P ∧
        condMutualInfoRV (processPast (prefixSlice T_XZ k)) (processPast (prefixSlice X k))
            (processPast (prefixSlice Z k)) P ≤
          condMutualInfoRV (processPast (prefixSlice S k)) (processPast (prefixSlice X k))
            (processPast (prefixSlice Z k)) P) ∧
      (∀ k (S : ℕ → Bool × Bool → ℝ), (∀ m, Measurable (S m)) →
        IsCausalSufficientStatProcess Y Z S P →
        transferEntropy (prefixSlice T_YZ k) (prefixSlice Z k) P ≤
          transferEntropy (prefixSlice S k) (prefixSlice Z k) P ∧
        condMutualInfoRV (processPast (prefixSlice T_YZ k)) (processPast (prefixSlice Y k))
            (processPast (prefixSlice Z k)) P ≤
          condMutualInfoRV (processPast (prefixSlice S k)) (processPast (prefixSlice Y k))
            (processPast (prefixSlice Z k)) P) ∧
      directedRedundancy (prefixSlice φ 1) (prefixSlice Z 1)
          (prefixSlice T_XZ 1) (prefixSlice T_YZ 1) P = ENNReal.ofReal (Real.log 2) ∧
      directedRedundancyUpperBound (prefixSlice φ 1) (prefixSlice X 1)
          (prefixSlice Y 1) (prefixSlice Z 1) P = 0 ∧
      directedRedundancyUpperBound (prefixSlice φ 1) (prefixSlice X 1)
          (prefixSlice Y 1) (prefixSlice Z 1) P <
        directedRedundancy (prefixSlice φ 1) (prefixSlice Z 1)
          (prefixSlice T_XZ 1) (prefixSlice T_YZ 1) P := by
  have hneYX : cY ≠ cX := by
    intro h
    have h0 := congrFun (congrFun h 0) (true, false)
    norm_num [cY, cX, pairReal, bitReal] at h0
  have hneTXX : cTX ≠ cX := by
    intro h
    have h0 := congrFun (congrFun h 0) (false, true)
    norm_num [cTX, cX, pairReal, bitReal] at h0
  have hneTYY : cTY ≠ cY := by
    intro h
    have h0 := congrFun (congrFun h 0) (false, true)
    norm_num [cTY, cY, cTX, cX, pairReal, bitReal] at h0
  have hφY : transferEntropy (prefixSlice cφ 1) (prefixSlice cY 1) twoCoinMeasure = 0 :=
    (transferEntropy_neg_right measurable_cφ measurable_cX (fun _ _ ↦ rfl) 1).trans te_cφ_cX_one
  have hub :
      directedRedundancyUpperBound (prefixSlice cφ 1) (prefixSlice cX 1)
          (prefixSlice cY 1) (prefixSlice cZ 1) twoCoinMeasure = 0 := by
    rw [directedRedundancyUpperBound_def, te_cφ_cX_one, hφY]
    simp only [zero_le, min_eq_left, min_eq_right]
  refine ⟨twoCoinMeasure, inferInstance, cφ, cX, cY, cZ, cTX, cTY,
    hneYX, hneTXX, hneTYY, measurable_cφ, measurable_cX, measurable_cY, measurable_cZ,
    measurable_cTX, measurable_cTY, cZ_markov_from_cX_cY,
    isCausalSufficientStatProcess_cX_cTX, isCausalSufficientStatProcess_cY_cTY,
    fun k S hSm hS ↦ ⟨isCausalSufficientStatProcess_cX_cTX.isMinOn_sufficiencyConstraint k
        (fun m ↦ hS.transferEntropy_eq m),
      bottleneck_cTX_le_any k S hSm hS⟩,
    fun k S hSm hS ↦ ⟨isCausalSufficientStatProcess_cY_cTY.isMinOn_sufficiencyConstraint k
        (fun m ↦ hS.transferEntropy_eq m),
      bottleneck_cTY_le_any k S hSm hS⟩,
    directedRedundancy_cφ_cZ_cTX_cTY_one, hub, ?_⟩
  rw [hub, directedRedundancy_cφ_cZ_cTX_cTY_one]
  exact ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))

end RealTwoCoinCounterexample

end Papers.arxiv_2501_16762

end
