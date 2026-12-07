module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linara Adilova, Henning Petzka, Asja
   Fischer, Bernhard C. Geiger, "Geometric and Information Compression of Representations in
   Deep Learning", arXiv:2606.21593 (v1), https://arxiv.org/abs/2606.21593. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21593.Defs
public import PaperLib.Geometry.RealAnalytic.LogIntegrability
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.DataProcessing
public import PaperLib.NumericalAnalysis.NeuralNetwork.Analytic
public import Mathlib.Probability.Kernel.Composition.ParallelComp

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Finiteness of Mutual Information in Continuous Dropout Neural Networks

Formalization of Proposition 1 (`prop:finiteExp`, `appendix.tex:51-53`), Theorem 1
(`thm:finiteMI`, `methodology.tex:41-44`), and the Data Processing Remark (`methodology.tex:55`)
from Linara Adilova, Henning Petzka, Asja Fischer, and Bernhard C. Geiger,
*Geometric and Information Compression of Representations in Deep Learning* (`arXiv:2606.21593v1`),
using only standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main results

- `Papers.arxiv_2606_21593.prop_finiteExp`: Proposition 1 (`appendix.tex:51-53`) for any
  non-identically-zero real-analytic function $f : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{R}$
  and input $X$ having bounded density $p$ supported in a compact set $K$: $\log |f(X)|$ is
  integrable under $P$.
- `Papers.arxiv_2606_21593.prop_finiteExp_ann`: Proposition 1 specialized to a bundled
  neural network `Φ : NeuralNetwork.ANN` with real-analytic activation `a`.
- `Papers.arxiv_2606_21593.productCoordinateKernel`: coordinatewise product Markov kernel
  expressing conditional independence of dropout noise coordinates given $X$.
- `Papers.arxiv_2606_21593.thm_finiteMI`, `Papers.arxiv_2606_21593.thm_finiteMI_analytic`:
  Theorem 1 (`methodology.tex:41-44`) proving $I(X; Z) < \infty$ for $Z = f(X) \circ D(X)$
  where $f$ is a nonzero real-analytic neural network realization, $X$ has bounded compactly
  supported density `p`, and conditionally given $X$, the noise coordinates $D_i(X)$ are
  independent with square-integrable laws, uniformly bounded conditional second moments, and
  essentially bounded differential entropies.
- `Papers.arxiv_2606_21593.dataProcessing_dropout_finiteMI`,
  `Papers.arxiv_2606_21593.dataProcessing_dropout_comp_finiteMI`: Data Processing Remark
  (`methodology.tex:55`) showing any representation $W$ downstream of $Z$ via a Markov chain
  $X \to Z \to W$ or deterministic map $W = g \circ Z$ satisfies $I(X; W) < \infty$.
- `Papers.arxiv_2606_21593.exists_finiteMI_witness`: non-degenerate intended-domain witness
  for `thm_finiteMI` using a 2-layer `Real.tanh` network, uniform input law on $[0, 1]^2$, and
  independent `gaussianReal 1 1` dropout coordinates.

## Source correspondence

- `appendix.tex` (Section `app:proof`, ): `prop_finiteExp`,
  `prop_finiteExp_ann`.
- `methodology.tex` (Section 3.1, , Remark at L55):
  `thm_finiteMI`, `thm_finiteMI_analytic`, `dataProcessing_dropout_finiteMI`,
  `dataProcessing_dropout_comp_finiteMI`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Filter InformationTheory MeasureTheory NeuralNetwork ProbabilityTheory Real Set

namespace Papers.arxiv_2606_21593

section PropositionOne

/-- **Proposition 1 (`appendix.tex`, )**: for any non-identically-zero
real-analytic function $f : \mathbb{R}^n \to \mathbb{R}$ and continuous random variable
$X : \Omega \to \mathbb{R}^n$ whose law is `(volume : Measure (Fin n → ℝ)).withDensity (fun x ↦
ENNReal.ofReal (p x))` with bounded measurable density $0 \le p(x) \le C_p$ supported in a compact
set $K \subseteq \mathbb{R}^n$, $\log |f(X)|$ is $P$-integrable (hence $\mathbb{E}[\log |f(X)|]$
is finite). Note that compactness of $K$ alone suffices; connectedness of $K$ in `appendix.tex`
is not needed once analyticity holds globally on $\mathbb{R}^n$. -/
theorem prop_finiteExp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X : Ω → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hf_nz : ∃ x : Fin n → ℝ, f x ≠ 0)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {p : (Fin n → ℝ) → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_bdd : ∃ Cp : ℝ, ∀ x ∈ K, p x ≤ Cp)
    (hp_supp : ∀ x ∉ K, p x = 0)
    (hX : AEMeasurable X P)
    (hLaw : P.map X = (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    Integrable (fun ω ↦ Real.log |f (X ω)|) P := by
  obtain ⟨Cp, hCp⟩ := hp_bdd
  have hne : ∃ x ∈ (Set.univ : Set (Fin n → ℝ)), f x ≠ 0 := by
    obtain ⟨x, hx⟩ := hf_nz
    exact ⟨x, mem_univ x, hx⟩
  have hint_prod : Integrable (fun x : Fin n → ℝ ↦ p x * Real.log |f x|) volume :=
    hf.integrable_log_abs_withDensity isOpen_univ isPreconnected_univ hne hK (subset_univ K)
      hp_meas.aestronglyMeasurable
      ⟨Cp, fun x hx ↦ by rw [abs_of_nonneg (hp_nonneg x)]; exact hCp x hx⟩
      hp_supp
  have hofReal_meas : Measurable fun x : Fin n → ℝ ↦ ENNReal.ofReal (p x) :=
    ENNReal.measurable_ofReal.comp hp_meas
  have hofReal_lt : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), ENNReal.ofReal (p x) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hint_law : Integrable (fun x : Fin n → ℝ ↦ Real.log |f x|) (P.map X) := by
    rw [hLaw, integrable_withDensity_iff hofReal_meas hofReal_lt]
    refine hint_prod.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp_nonneg x), mul_comm]
  have hf_meas : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ Real.log |f x|) (P.map X) :=
    hint_law.aestronglyMeasurable
  exact (integrable_map_measure hf_meas hX).mp hint_law

/-- **Proposition 1 specialized to neural networks**: for a bundled `ANN` with non-constant
real-analytic activation `a` whose realization $x \mapsto \Phi(x; a)_i$ does not vanish identically,
$\log |\Phi(X; a)_i|$ is $P$-integrable when $X$ has a bounded compactly supported density. -/
theorem prop_finiteExp_ann {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Φ : ANN) {a : ℝ → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ)
    (i : Fin Φ.outDim) (hf_nz : ∃ x : Fin Φ.inDim → ℝ, Φ.realize a x i ≠ 0)
    {X : Ω → (Fin Φ.inDim → ℝ)}
    {K : Set (Fin Φ.inDim → ℝ)} (hK : IsCompact K)
    {p : (Fin Φ.inDim → ℝ) → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_bdd : ∃ Cp : ℝ, ∀ x ∈ K, p x ≤ Cp)
    (hp_supp : ∀ x ∉ K, p x = 0)
    (hX : AEMeasurable X P)
    (hLaw : P.map X =
      (volume : Measure (Fin Φ.inDim → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    Integrable (fun ω ↦ Real.log |Φ.realize a (X ω) i|) P :=
  prop_finiteExp (Φ.analyticOnNhd_realize_coord ha i) hf_nz hK hp_meas hp_nonneg hp_bdd hp_supp
    hX hLaw

end PropositionOne

section TheoremOneHelpers

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → β} (hg : Measurable g) : IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measurable_scaleKernel {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] :
    Measurable fun x : Fin n → ℝ ↦ (κ x).map fun t : ℝ ↦ f x * t := by
  let pairFn : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ f p.1 * p.2
  have hm_pair : Measurable pairFn := (hf.comp measurable_fst).mul measurable_snd
  let hm_lift : Kernel (Fin n → ℝ) ((Fin n → ℝ) × ℝ) :=
    Kernel.deterministic id measurable_id ×ₖ κ
  let ζ : Kernel (Fin n → ℝ) ℝ := hm_lift.map pairFn
  have heq : (ζ : (Fin n → ℝ) → Measure ℝ) =
      fun x : Fin n → ℝ ↦ (κ x).map fun t : ℝ ↦ f x * t := by
    ext1 x
    change (hm_lift.map pairFn) x = (κ x).map fun t : ℝ ↦ f x * t
    rw [Kernel.map_apply _ hm_pair]
    change ((Kernel.deterministic id measurable_id ×ₖ κ) x).map pairFn =
      (κ x).map fun t : ℝ ↦ f x * t
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_map hm_pair measurable_prodMk_left]
    rfl
  exact heq ▸ ζ.measurable

private noncomputable def scaleKernel {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] : Kernel (Fin n → ℝ) ℝ :=
  { toFun := fun x ↦ (κ x).map fun t : ℝ ↦ f x * t
    measurable' := measurable_scaleKernel f hf κ }

private instance instIsMarkovKernel_scaleKernel {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] :
    IsMarkovKernel (scaleKernel f hf κ) :=
  ⟨fun x ↦ isProbabilityMeasure_map_of_measurable (measurable_const_mul (f x))⟩

private lemma measurable_pi_kernel_fin_local :
    ∀ (d : ℕ) {n : ℕ} (κ : Fin d → Kernel (Fin n → ℝ) ℝ) [∀ i, IsMarkovKernel (κ i)],
      Measurable fun x : Fin n → ℝ ↦ Measure.pi fun i : Fin d ↦ κ i x
  | 0, _, κ, _ => by
    have hconst : (fun x : Fin _ → ℝ ↦ Measure.pi fun i : Fin 0 ↦ κ i x) =
        fun _ ↦ Measure.dirac Fin.elim0 := by
      ext1 x
      exact Measure.pi_of_empty fun i ↦ κ i x
    rw [hconst]
    exact measurable_const
  | d + 1, n, κ, _ => by
    let i₀ : Fin (d + 1) := 0
    let η : Kernel (Fin n → ℝ) (Fin d → ℝ) :=
      { toFun := fun x ↦ Measure.pi fun j : Fin d ↦ κ (i₀.succAbove j) x
        measurable' := measurable_pi_kernel_fin_local d (fun j ↦ κ (i₀.succAbove j)) }
    have hη_markov : IsMarkovKernel η :=
      ⟨fun x ↦ Measure.pi.instIsProbabilityMeasure fun j ↦ κ (i₀.succAbove j) x⟩
    let eβ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i₀).symm
    let ζ : Kernel (Fin n → ℝ) (Fin (d + 1) → ℝ) := (κ i₀ ×ₖ η).map eβ
    have hζ_eq : (ζ : (Fin n → ℝ) → Measure (Fin (d + 1) → ℝ)) =
        fun x ↦ Measure.pi fun i : Fin (d + 1) ↦ κ i x := by
      ext1 x
      change ((κ i₀ ×ₖ η).map eβ) x = Measure.pi fun i : Fin (d + 1) ↦ κ i x
      rw [Kernel.map_apply _ eβ.measurable, Kernel.prod_apply]
      exact (measurePreserving_piFinSuccAbove (fun i ↦ κ i x) i₀).symm.map_eq
    exact hζ_eq ▸ ζ.measurable

/-- Independent coordinate product Markov kernel `x ↦ ⨂ i, κ i x`. -/
noncomputable def productCoordinateKernel {n d : ℕ}
    (κ : Fin d → Kernel (Fin n → ℝ) ℝ) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (Fin n → ℝ) (Fin d → ℝ) :=
  { toFun := fun x ↦ Measure.pi fun i : Fin d ↦ κ i x
    measurable' := measurable_pi_kernel_fin_local d κ }

@[simp] theorem productCoordinateKernel_apply {n d : ℕ}
    (κ : Fin d → Kernel (Fin n → ℝ) ℝ) [∀ i, IsMarkovKernel (κ i)] (x : Fin n → ℝ) :
    productCoordinateKernel κ x = Measure.pi fun i : Fin d ↦ κ i x := by
  change (Kernel.mk (fun x ↦ Measure.pi fun i : Fin d ↦ κ i x)
    (measurable_pi_kernel_fin_local d κ)) x = _
  rfl

instance instIsMarkovKernel_productCoordinateKernel {n d : ℕ}
    (κ : Fin d → Kernel (Fin n → ℝ) ℝ) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (productCoordinateKernel κ) :=
  ⟨fun x ↦ by rw [productCoordinateKernel_apply]; infer_instance⟩

private lemma map_hadamardProd_compProd_pi {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → (Fin n → ℝ)} {D : Ω → (Fin d → ℝ)}
    (hX : AEMeasurable X P) (hD : AEMeasurable D P)
    {f : (Fin n → ℝ) → (Fin d → ℝ)} (hf : Measurable f)
    (κD : Fin d → Kernel (Fin n → ℝ) ℝ) [∀ i, IsMarkovKernel (κD i)]
    (hCond : P.map (fun ω ↦ (X ω, D ω)) = P.map X ⊗ₘ productCoordinateKernel κD) :
    P.map (fun ω ↦ (X ω, dropoutRepresentation f X D ω)) =
      P.map X ⊗ₘ productCoordinateKernel (fun i ↦ scaleKernel (fun x ↦ f x i)
        ((measurable_pi_apply i).comp hf) (κD i)) := by
  classical
  let φ : (Fin n → ℝ) × (Fin d → ℝ) → (Fin n → ℝ) × (Fin d → ℝ) :=
    fun p ↦ (p.1, hadamardProd (f p.1) p.2)
  have hφ : Measurable φ :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦ by
      have hi : (fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ hadamardProd (f p.1) p.2 i) =
          fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ f p.1 i * p.2 i := by
        ext p; exact hadamardProd_apply (f p.1) p.2 i
      rw [hi]
      exact ((measurable_pi_apply i).comp (hf.comp measurable_fst)).mul
        ((measurable_pi_apply i).comp measurable_snd))
  have hLHS : P.map (fun ω ↦ (X ω, dropoutRepresentation f X D ω)) =
      (P.map fun ω ↦ (X ω, D ω)).map φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hX.prodMk hD)]
    refine Measure.map_congr (ae_of_all _ fun ω ↦ ?_)
    dsimp [φ]
    rw [dropoutRepresentation_def]
  rw [hLHS, hCond]
  let κZ := productCoordinateKernel (fun i ↦ scaleKernel (fun x ↦ f x i)
    ((measurable_pi_apply i).comp hf) (κD i))
  have hmeas_X : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine (Measure.ext_prod fun {s} {t} hs ht ↦ ?_)
  rw [Measure.map_apply hφ (hs.prod ht), Measure.compProd_apply (hφ (hs.prod ht)),
    Measure.compProd_apply_prod hs ht]
  have hpre : ∀ x : Fin n → ℝ,
      Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) =
        if x ∈ s then (fun u : Fin d → ℝ ↦ hadamardProd (f x) u) ⁻¹' t else ∅ := fun x ↦ by
    ext u
    by_cases hx : x ∈ s
    · simp [φ, hx]
    · simp [φ, hx]
  have hpoint : ∀ x : Fin n → ℝ,
      productCoordinateKernel κD x (Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t))) =
        s.indicator (fun y ↦ κZ y t) x := fun x ↦ by
    rw [hpre x]
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx, Set.indicator_of_mem hx, productCoordinateKernel_apply]
      change (Measure.pi fun i ↦ κD i x) ((fun u ↦ hadamardProd (f x) u) ⁻¹' t) =
        (Measure.pi fun i ↦ (κD i x).map fun r ↦ f x i * r) t
      have hm_scale : ∀ i : Fin d, Measurable (fun r : ℝ ↦ f x i * r) := fun i ↦
        measurable_const_mul (f x i)
      have hpi_eq : (Measure.pi fun i ↦ κD i x).map (fun u i ↦ f x i * u i) =
          Measure.pi fun i ↦ (κD i x).map fun r ↦ f x i * r :=
        Measure.pi_map_pi fun i ↦ (hm_scale i).aemeasurable
      have hm_mul : Measurable (fun u : Fin d → ℝ ↦ fun i : Fin d ↦ f x i * u i) :=
        Measurable.of_eval fun i ↦ (hm_scale i).comp (measurable_pi_apply i)
      rw [← hpi_eq, Measure.map_apply hm_mul ht]
      congr 1
      ext u
      simp [hadamardProd_def]
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx, measure_empty]
  simp_rw [hpoint]
  exact lintegral_indicator hs (fun y ↦ κZ y t)

private lemma klDiv_map_zero_mul_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    InformationTheory.klDiv (μ.map fun t : ℝ ↦ (0 : ℝ) * t) (Measure.dirac (0 : ℝ)) = 0 := by
  have h0 : (fun t : ℝ ↦ (0 : ℝ) * t) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext t; simp
  rw [h0, Measure.map_const, measure_univ, one_smul, klDiv_self]

private lemma klDiv_map_const_mul_gaussian_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : c ≠ 0) {M C : ℝ}
    (hmem : MemLp (id : ℝ → ℝ) 2 μ) (hsec : ∫ t : ℝ, t ^ 2 ∂μ ≤ M)
    (hent_lower : -C ≤ (diffEntropy μ).toReal) (hent_ne_bot : diffEntropy μ ≠ ⊥) :
    klDiv (μ.map (c * ·)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (C + 2⁻¹ * (c ^ 2 * M + Real.log (2 * Real.pi)) + (-Real.log |c|)) := by
  have hmul_meas : Measurable (fun t : ℝ ↦ c * t) := measurable_const_mul c
  have hmap_prob : IsProbabilityMeasure (μ.map (c * ·)) :=
    isProbabilityMeasure_map_of_measurable hmul_meas
  have hmap_mem : MemLp (id : ℝ → ℝ) 2 (μ.map (c * ·)) := by
    refine (memLp_two_iff_integrable_sq stronglyMeasurable_id.aestronglyMeasurable).mpr ?_
    rw [integrable_map_measure (by fun_prop) hmul_meas.aemeasurable]
    have hsq : Integrable (fun t : ℝ ↦ t ^ 2) μ := hmem.integrable_sq
    simpa [Function.comp_def, mul_pow] using hsq.const_mul (c ^ 2)
  have hbridge := klDiv_gaussianReal_eq_neg_diffEntropy_add hmap_mem 0 one_ne_zero
  rw [diffEntropy_map_const_mul hc] at hbridge
  have hent_ne_top : diffEntropy μ ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hmem
  have hent_coe : diffEntropy μ = ((diffEntropy μ).toReal : EReal) :=
    (EReal.coe_toReal hent_ne_top hent_ne_bot).symm
  have hsq_map : ∫ x : ℝ, (x - 0) ^ 2 ∂(μ.map (c * ·)) = c ^ 2 * ∫ t : ℝ, t ^ 2 ∂μ := by
    simp_rw [sub_zero]
    rw [integral_map hmul_meas.aemeasurable (by fun_prop)]
    have hpow : (fun x : ℝ ↦ (c * x) ^ 2) = fun x : ℝ ↦ c ^ 2 * x ^ 2 := by
      ext x; ring
    change ∫ x : ℝ, (c * x) ^ 2 ∂μ = _
    rw [hpow, integral_const_mul]
  have hsq_le : ∫ x : ℝ, (x - 0) ^ 2 ∂(μ.map (c * ·)) ≤ c ^ 2 * M := by
    rw [hsq_map]
    exact mul_le_mul_of_nonneg_left hsec (sq_nonneg c)
  rw [hent_coe] at hbridge
  have hsum_coe : (((diffEntropy μ).toReal : EReal) + (Real.log |c| : EReal)) =
      (((diffEntropy μ).toReal + Real.log |c| : ℝ) : EReal) := rfl
  rw [hsum_coe] at hbridge
  have hneg_coe : -(((diffEntropy μ).toReal + Real.log |c| : ℝ) : EReal) =
      ((-(diffEntropy μ).toReal - Real.log |c| : ℝ) : EReal) := by
    rw [← EReal.coe_neg]
    congr 1
    ring
  rw [hneg_coe] at hbridge
  have hkl_coe : (klDiv (μ.map (c * ·)) (gaussianReal 0 1) : EReal) =
      ((-(diffEntropy μ).toReal - Real.log |c| +
        (2 * ((1 : ℝ≥0) : ℝ))⁻¹ * ∫ x, (x - 0) ^ 2 ∂(μ.map (c * ·)) +
          2⁻¹ * Real.log (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) : ℝ) : EReal) := by
    rw [hbridge, ← EReal.coe_add]
    congr 1
    ring
  have hkl_ne_top : klDiv (μ.map (c * ·)) (gaussianReal 0 1) ≠ ∞ := by
    intro htop
    rw [htop] at hkl_coe
    exact EReal.coe_ne_top _ hkl_coe.symm
  have hkl_real : (klDiv (μ.map (c * ·)) (gaussianReal 0 1)).toReal =
      -(diffEntropy μ).toReal - Real.log |c| +
        2⁻¹ * ∫ x, (x - 0) ^ 2 ∂(μ.map (c * ·)) + 2⁻¹ * Real.log (2 * Real.pi) := by
    have hlhs : (klDiv (μ.map (c * ·)) (gaussianReal 0 1) : EReal) =
        (((klDiv (μ.map (c * ·)) (gaussianReal 0 1)).toReal : ℝ) : EReal) :=
      (EReal.coe_ennreal_toReal hkl_ne_top).symm
    rw [hlhs] at hkl_coe
    have h1 := EReal.coe_eq_coe_iff.mp hkl_coe
    rw [NNReal.coe_one, mul_one, mul_one] at h1
    exact h1
  have hle_real : (klDiv (μ.map (c * ·)) (gaussianReal 0 1)).toReal ≤
      C + 2⁻¹ * (c ^ 2 * M + Real.log (2 * Real.pi)) + (-Real.log |c|) := by
    rw [hkl_real]
    have h1 : -(diffEntropy μ).toReal ≤ C := by linarith
    have h2 : 2⁻¹ * ∫ x, (x - 0) ^ 2 ∂(μ.map (c * ·)) ≤ 2⁻¹ * (c ^ 2 * M) :=
      mul_le_mul_of_nonneg_left hsq_le (by norm_num)
    linarith
  rw [← ENNReal.ofReal_toReal hkl_ne_top]
  exact ENNReal.ofReal_le_ofReal hle_real

private lemma integrable_withDensity_of_isCompact {n : ℕ}
    {P_X : Measure (Fin n → ℝ)} [IsProbabilityMeasure P_X]
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {p : (Fin n → ℝ) → ℝ} (hp_supp : ∀ x ∉ K, p x = 0)
    (hp_meas : Measurable p)
    (hLaw : P_X = (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    Integrable g P_X := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := g) hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable B ?_
  have hsupp_ae : ∀ᵐ x ∂P_X, x ∈ K := by
    rw [hLaw]
    exact (ae_withDensity_iff (f := fun x ↦ ENNReal.ofReal (p x))
      (ENNReal.measurable_ofReal.comp hp_meas)).mpr (ae_of_all _ fun x hx ↦ by
        by_contra hxK
        apply hx
        simp [hp_supp x hxK])
  filter_upwards [hsupp_ae] with x hxK
  exact hB x hxK

private lemma lintegral_bound_log_abs_lt_top {n : ℕ}
    {P_X : Measure (Fin n → ℝ)} [IsProbabilityMeasure P_X]
    {fi : (Fin n → ℝ) → ℝ}
    (hfi : AnalyticOnNhd ℝ fi Set.univ) (hfi_nz : ∃ x : Fin n → ℝ, fi x ≠ 0)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {p : (Fin n → ℝ) → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_bdd : ∃ Cp : ℝ, ∀ x ∈ K, p x ≤ Cp)
    (hp_supp : ∀ x ∉ K, p x = 0)
    (hLaw : P_X = (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    {M C : ℝ} :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (C + 2⁻¹ * ((fi x) ^ 2 * M + Real.log (2 * Real.pi)) +
      (-Real.log |fi x|)) ∂P_X) < ∞ := by
  have hint_const : Integrable (fun _ : Fin n → ℝ ↦ C + 2⁻¹ * Real.log (2 * Real.pi)) P_X :=
    integrable_const _
  have hfi_cont : Continuous fi := hfi.continuous
  have hint_sq : Integrable (fun x : Fin n → ℝ ↦ 2⁻¹ * ((fi x) ^ 2 * M)) P_X :=
    integrable_withDensity_of_isCompact
      (((hfi_cont.pow 2).mul continuous_const).const_mul 2⁻¹) hK hp_supp hp_meas hLaw
  have hint_log : Integrable (fun x : Fin n → ℝ ↦ Real.log |fi x|) P_X :=
    prop_finiteExp hfi hfi_nz hK hp_meas hp_nonneg hp_bdd hp_supp aemeasurable_id
      (by simpa using hLaw)
  have hint_tot : Integrable (fun x : Fin n → ℝ ↦
      C + 2⁻¹ * ((fi x) ^ 2 * M + Real.log (2 * Real.pi)) + (-Real.log |fi x|)) P_X := by
    have hsum := (hint_const.add hint_sq).add hint_log.neg
    refine hsum.congr (ae_of_all _ fun x ↦ ?_)
    change (C + 2⁻¹ * Real.log (2 * Real.pi)) + 2⁻¹ * ((fi x) ^ 2 * M) + -(Real.log |fi x|) =
      C + 2⁻¹ * ((fi x) ^ 2 * M + Real.log (2 * Real.pi)) + -(Real.log |fi x|)
    ring
  exact hint_tot.lintegral_lt_top

private lemma lintegral_finset_sum_local {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : Measure α)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)), ih]
    exact fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)

end TheoremOneHelpers

section TheoremOneAndDataProcessing

/-- **Theorem 1 (`methodology.tex`, )**:
General real-analytic map formulation for $Z = f(X) \circ D(X)$ where $f : \mathbb{R}^n \to
\mathbb{R}^d$ is real-analytic on $\mathbb{R}^n$, $X$ has bounded measurable density $p$
supported in a compact set $K \subseteq \mathbb{R}^n$, and conditionally given $X = x$ the
dropout coordinates $D_i(X)$ are independent with kernels $\kappa_i(x)$ having square-integrable
laws, second moments bounded by $M$, and differential entropies essentially bounded by $C$.
Then $I(X; Z) < \infty$. (Non-vanishing of every coordinate is handled automatically by splitting
on whether `f · i` vanishes identically, since identically zero coordinates have `I = 0`.) -/
theorem thm_finiteMI_analytic {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → (Fin n → ℝ)} {D : Ω → (Fin d → ℝ)}
    {f : (Fin n → ℝ) → (Fin d → ℝ)}
    (hf : AnalyticOnNhd ℝ f Set.univ)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {p : (Fin n → ℝ) → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_bdd : ∃ Cp : ℝ, ∀ x ∈ K, p x ≤ Cp)
    (hp_supp : ∀ x ∉ K, p x = 0)
    (hX : AEMeasurable X P) (hD : AEMeasurable D P)
    (hLaw : P.map X = (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (κD : Fin d → Kernel (Fin n → ℝ) ℝ) [∀ i, IsMarkovKernel (κD i)]
    (hCondIndep : P.map (fun ω ↦ (X ω, D ω)) = P.map X ⊗ₘ productCoordinateKernel κD)
    (M C : ℝ)
    (hMemLp : ∀ i : Fin d, ∀ᵐ x ∂(P.map X), MemLp (id : ℝ → ℝ) 2 (κD i x))
    (hSecMom : ∀ i : Fin d, ∀ᵐ x ∂(P.map X), ∫ t : ℝ, t ^ 2 ∂(κD i x) ≤ M)
    (hEntNeBot : ∀ i : Fin d, ∀ᵐ x ∂(P.map X), diffEntropy (κD i x) ≠ ⊥)
    (hEntBound : ∀ i : Fin d, ∀ᵐ x ∂(P.map X), |(diffEntropy (κD i x)).toReal| ≤ C) :
    mutualInfoRV X (dropoutRepresentation f X D) P < ∞ := by
  classical
  have hf_cont : Continuous f := hf.continuous
  have hf_meas : Measurable f := hf_cont.measurable
  let κZ := productCoordinateKernel (fun i ↦ scaleKernel (fun x ↦ f x i)
    ((measurable_pi_apply i).comp hf_meas) (κD i))
  have hLawZ : P.map (fun ω ↦ (X ω, dropoutRepresentation f X D ω)) = P.map X ⊗ₘ κZ :=
    map_hadamardProd_compProd_pi hX hD hf_meas κD hCondIndep
  have hPX_prob : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let νCoord : Fin d → Measure ℝ := fun i ↦
    if ∃ x : Fin n → ℝ, f x i ≠ 0 then gaussianReal 0 1 else Measure.dirac 0
  have hνCoord_prob : ∀ i : Fin d, IsProbabilityMeasure (νCoord i) := fun i ↦ by
    dsimp [νCoord]
    split_ifs <;> infer_instance
  let ν : Measure (Fin d → ℝ) := Measure.pi νCoord
  have hν_prob : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure νCoord
  have hMI_le : mutualInfoRV X (dropoutRepresentation f X D) P ≤
      ∫⁻ x, klDiv (κZ x) ν ∂(P.map X) := by
    rw [mutualInfoRV_def, hLawZ, ← channelMutualInfo_def]
    exact channelMutualInfo_le_lintegral_klDiv (P.map X) κZ ν
  have hkl_sum : ∀ x : Fin n → ℝ,
      klDiv (κZ x) ν = ∑ i : Fin d,
        klDiv ((κD i x).map fun t : ℝ ↦ f x i * t) (νCoord i) := fun x ↦ by
    change klDiv (Measure.pi fun i : Fin d ↦ (κD i x).map fun t : ℝ ↦ f x i * t)
      (Measure.pi νCoord) = _
    have hprob_i : ∀ i : Fin d, IsProbabilityMeasure ((κD i x).map fun t : ℝ ↦ f x i * t) :=
      fun i ↦ isProbabilityMeasure_map_of_measurable (measurable_const_mul (f x i))
    exact klDiv_pi_eq_sum _ νCoord
  have hmeas_i : ∀ i : Fin d,
      Measurable fun x : Fin n → ℝ ↦
        klDiv ((κD i x).map fun t : ℝ ↦ f x i * t) (νCoord i) := fun i ↦
    Kernel.measurable_klDiv
      (scaleKernel (fun x ↦ f x i) ((measurable_pi_apply i).comp hf_meas) (κD i))
      (Kernel.const _ (νCoord i))
  have hsum_lint : ∫⁻ x, klDiv (κZ x) ν ∂(P.map X) =
      ∑ i : Fin d, ∫⁻ x, klDiv ((κD i x).map fun t : ℝ ↦ f x i * t) (νCoord i) ∂(P.map X) := by
    simp_rw [hkl_sum]
    exact lintegral_finset_sum_local Finset.univ (P.map X)
      (fun i x ↦ klDiv ((κD i x).map fun t : ℝ ↦ f x i * t) (νCoord i)) fun i _ ↦ hmeas_i i
  have hcoord_lt : ∀ i : Fin d,
      (∫⁻ x, klDiv ((κD i x).map fun t : ℝ ↦ f x i * t) (νCoord i) ∂(P.map X)) < ∞ := by
    intro i
    by_cases hnz : ∃ x : Fin n → ℝ, f x i ≠ 0
    · have hν_eq : νCoord i = gaussianReal 0 1 := by simp [νCoord, hnz]
      have hfi_an : AnalyticOnNhd ℝ (fun x : Fin n → ℝ ↦ f x i) Set.univ :=
        (analyticOnNhd_pi_iff.mp hf) i
      have hae_nz : ∀ᵐ x ∂(P.map X), f x i ≠ 0 := by
        have hvol_zero : (volume : Measure (Fin n → ℝ))
            {x ∈ (Set.univ : Set (Fin n → ℝ)) | f x i = 0} = 0 :=
          hfi_an.volume_setOf_eq_zero_pi isPreconnected_univ
            (by obtain ⟨x₀, hx₀⟩ := hnz; exact ⟨x₀, mem_univ x₀, hx₀⟩)
        have hae_vol : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), f x i ≠ 0 := by
          rw [ae_iff]
          convert hvol_zero using 2
          ext x
          simp
        rw [hLaw]
        exact (ae_withDensity_iff (f := fun y : Fin n → ℝ ↦ ENNReal.ofReal (p y))
          (ENNReal.measurable_ofReal.comp hp_meas)).mpr (by
            filter_upwards [hae_vol] with x hx _
            exact hx)
      have hae_bd : (fun x : Fin n → ℝ ↦
          klDiv ((κD i x).map fun t : ℝ ↦ f x i * t) (νCoord i)) ≤ᵐ[P.map X]
          fun x : Fin n → ℝ ↦ ENNReal.ofReal
            (C + 2⁻¹ * ((f x i) ^ 2 * M + Real.log (2 * Real.pi)) + (-Real.log |f x i|)) := by
        filter_upwards [hae_nz, hMemLp i, hSecMom i, hEntNeBot i, hEntBound i] with
          x hx_ne hmem hsec hbot hbd
        rw [hν_eq]
        have hlow : -C ≤ (diffEntropy (κD i x)).toReal := (abs_le.mp hbd).1
        exact klDiv_map_const_mul_gaussian_le hx_ne hmem hsec hlow hbot
      refine (lintegral_mono_ae hae_bd).trans_lt ?_
      exact lintegral_bound_log_abs_lt_top hfi_an hnz hK hp_meas hp_nonneg hp_bdd hp_supp hLaw
    · push Not at hnz
      have hν_eq : νCoord i = Measure.dirac 0 := by simp [νCoord, hnz]
      have hzero_fn : (fun x : Fin n → ℝ ↦
          klDiv ((κD i x).map fun t : ℝ ↦ f x i * t) (νCoord i)) = fun _ ↦ 0 := by
        ext x
        rw [hnz x, hν_eq]
        exact klDiv_map_zero_mul_dirac
      rw [hzero_fn, lintegral_zero]
      exact ENNReal.zero_lt_top
  refine hMI_le.trans_lt ?_
  rw [hsum_lint]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ hcoord_lt i

/-- **Theorem 1 (`methodology.tex`, )**:
Bundled neural-network formulation for a deterministic DNN `Φ : NeuralNetwork.ANN`
with real-analytic activation `a`, continuous dropout representation $Z = \Phi(X; a) \circ D(X)$,
bounded compactly supported input density `p`, and conditionally independent noise coordinates
$D_i(X)$ given $X$ with uniformly bounded conditional second moments and essentially bounded
differential entropies. Concludes $I(X; Z) < \infty$ (unconditionally, including degenerate
coordinates where $Z_i = 0$ identically). -/
theorem thm_finiteMI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Φ : ANN) {a : ℝ → ℝ} (ha : AnalyticOnNhd ℝ a Set.univ)
    {X : Ω → (Fin Φ.inDim → ℝ)} {D : Ω → (Fin Φ.outDim → ℝ)}
    {K : Set (Fin Φ.inDim → ℝ)} (hK : IsCompact K)
    {p : (Fin Φ.inDim → ℝ) → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_bdd : ∃ Cp : ℝ, ∀ x ∈ K, p x ≤ Cp)
    (hp_supp : ∀ x ∉ K, p x = 0)
    (hX : AEMeasurable X P) (hD : AEMeasurable D P)
    (hLaw : P.map X =
      (volume : Measure (Fin Φ.inDim → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (κD : Fin Φ.outDim → Kernel (Fin Φ.inDim → ℝ) ℝ) [∀ i, IsMarkovKernel (κD i)]
    (hCondIndep : P.map (fun ω ↦ (X ω, D ω)) = P.map X ⊗ₘ productCoordinateKernel κD)
    (M C : ℝ)
    (hMemLp : ∀ i : Fin Φ.outDim, ∀ᵐ x ∂(P.map X), MemLp (id : ℝ → ℝ) 2 (κD i x))
    (hSecMom : ∀ i : Fin Φ.outDim, ∀ᵐ x ∂(P.map X), ∫ t : ℝ, t ^ 2 ∂(κD i x) ≤ M)
    (hEntNeBot : ∀ i : Fin Φ.outDim, ∀ᵐ x ∂(P.map X), diffEntropy (κD i x) ≠ ⊥)
    (hEntBound : ∀ i : Fin Φ.outDim, ∀ᵐ x ∂(P.map X), |(diffEntropy (κD i x)).toReal| ≤ C) :
    mutualInfoRV X (dropoutRepresentation (Φ.realize a) X D) P < ∞ :=
  thm_finiteMI_analytic (Φ.analyticOnNhd_realize ha) hK hp_meas hp_nonneg hp_bdd hp_supp hX hD
    hLaw κD hCondIndep M C hMemLp hSecMom hEntNeBot hEntBound

/-- **Data Processing Remark (`methodology.tex:55`)**:
Any latent representation $W$ downstream of the dropout representation $Z$ forming a Markov
chain $X \to Z \to W$ (`condMutualInfoRV X W Z P = 0`) also has finite mutual information with
the input: $I(X; W) < \infty$. -/
theorem dataProcessing_dropout_finiteMI {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {X : Ω → (Fin n → ℝ)} {Z : Ω → (Fin d → ℝ)} {W : Ω → γ}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hW : AEMeasurable W P)
    (hMarkov : condMutualInfoRV X W Z P = 0)
    (hFinite : mutualInfoRV X Z P < ∞) :
    mutualInfoRV X W P < ∞ := by
  have h1 : mutualInfoRV W X P ≤ mutualInfoRV Z X P :=
    mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero hZ hX hW hMarkov
  rw [mutualInfoRV_comm hW hX, mutualInfoRV_comm hZ hX] at h1
  exact h1.trans_lt hFinite

/-- **Deterministic Data Processing Remark (`methodology.tex:55`)**:
For any measurable downstream layer $g : \mathbb{R}^d \to \gamma$ applied to the dropout
representation $Z$, $I(X; g(Z)) \le I(X; Z) < \infty$. -/
theorem dataProcessing_dropout_comp_finiteMI {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {X : Ω → (Fin n → ℝ)} {Z : Ω → (Fin d → ℝ)} {g : (Fin d → ℝ) → γ}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hg : Measurable g)
    (hFinite : mutualInfoRV X Z P < ∞) :
    mutualInfoRV X (g ∘ Z) P < ∞ := by
  have hcomp : mutualInfoRV (id ∘ X) (g ∘ Z) P ≤ mutualInfoRV X Z P :=
    mutualInfoRV_comp_le hX hZ measurable_id hg
  exact hcomp.trans_lt hFinite

end TheoremOneAndDataProcessing

section Witness

/-- Non-degenerate intended-domain witness for Proposition 1 (`prop_finiteExp_ann`) and
Theorem 1 (`thm_finiteMI`): a 2-layer `Real.tanh` neural network chain $f : \mathbb{R}^2 \to
\mathbb{R}^2$, continuous uniform input $X$ on the compact unit square $[0, 1]^2$, and
independent $\mathcal{N}(1, 1)$ Gaussian dropout noise coordinates $D_0, D_1$, satisfying every
standing hypothesis and yielding finite mutual information $I(X; Z) < \infty$. -/
theorem exists_finiteMI_witness :
    ∃ (c : ANNChain 2 2) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P)
      (X D : Ω → (Fin 2 → ℝ)) (K : Set (Fin 2 → ℝ)) (p : (Fin 2 → ℝ) → ℝ)
      (κD : Fin 2 → Kernel (Fin 2 → ℝ) ℝ) (_ : ∀ i, IsMarkovKernel (κD i)),
      c.length = 2 ∧
      (∃ x : Fin 2 → ℝ, c.realize Real.tanh x ≠ 0) ∧
      IsCompact K ∧ Measurable p ∧ (∀ x, 0 ≤ p x) ∧ (∃ Cp, ∀ x ∈ K, p x ≤ Cp) ∧
      (∀ x ∉ K, p x = 0) ∧ AEMeasurable X P ∧ AEMeasurable D P ∧
      P.map X = (volume : Measure (Fin 2 → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧
      (P.map (fun ω ↦ (X ω, D ω)) = P.map X ⊗ₘ productCoordinateKernel κD) ∧
      mutualInfoRV X (dropoutRepresentation (c.realize Real.tanh) X D) P < ∞ := by
  let L₁ : AffineLayer 2 2 :=
    { weight := 1
      bias := fun _ ↦ 0 }
  let L₂ : AffineLayer 2 2 :=
    { weight := 1
      bias := fun _ ↦ 0 }
  let c : ANNChain 2 2 := ANNChain.cons L₁ (ANNChain.single L₂)
  let K : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
  let p : (Fin 2 → ℝ) → ℝ := K.indicator (fun _ ↦ 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hp_meas : Measurable p := measurable_const.indicator hK.measurableSet
  have hp_nonneg : ∀ x, 0 ≤ p x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hp_bdd : ∃ Cp : ℝ, ∀ x ∈ K, p x ≤ Cp := ⟨1, fun x hx ↦ by simp [p, hx]⟩
  have hp_supp : ∀ x ∉ K, p x = 0 := fun x hx ↦ Set.indicator_of_notMem hx _
  let μX : Measure (Fin 2 → ℝ) := (volume : Measure (Fin 2 → ℝ)).withDensity
    (fun x ↦ ENNReal.ofReal (p x))
  have hvolK : (volume : Measure (Fin 2 → ℝ)) K = 1 := by
    rw [show K = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) from rfl, volume_pi_pi]
    simp
  have hμX_prob : IsProbabilityMeasure μX := by
    refine ⟨?_⟩
    change ((volume : Measure (Fin 2 → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (p x))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have heq : (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (p x)) = K.indicator (fun _ ↦ 1) := by
      ext x
      by_cases hx : x ∈ K
      · simp [p, hx]
      · simp [p, hx]
    rw [heq, lintegral_indicator hK.measurableSet, setLIntegral_one, hvolK]
  let νD : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1
  have hνD_prob : IsProbabilityMeasure νD := inferInstance
  let P : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := μX.prod νD
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let X : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := Prod.fst
  let D : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) := Prod.snd
  let κD : Fin 2 → Kernel (Fin 2 → ℝ) ℝ := fun _ ↦ Kernel.const (Fin 2 → ℝ) (gaussianReal 1 1)
  have hκD : ∀ i : Fin 2, IsMarkovKernel (κD i) := fun _ ↦ inferInstance
  have hLaw : P.map X = μX := by
    change (μX.prod νD).map Prod.fst = μX
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hCondIndep : P.map (fun ω ↦ (X ω, D ω)) = P.map X ⊗ₘ productCoordinateKernel κD := by
    have hid : (fun ω : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (X ω, D ω)) = id := rfl
    rw [hid, Measure.map_id, hLaw]
    have hconst : productCoordinateKernel κD = Kernel.const (Fin 2 → ℝ) νD := by
      ext1 x
      rw [productCoordinateKernel_apply, Kernel.const_apply]
      rfl
    rw [hconst, Measure.compProd_const]
  have hnz : ∃ x : Fin 2 → ℝ, c.realize Real.tanh x ≠ 0 := by
    refine ⟨fun _ ↦ 1, ?_⟩
    intro h0
    have hcoord := congrFun h0 0
    have hsinh1 : 0 < Real.sinh 1 := by
      rw [Real.sinh_eq]
      have hpos : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have htanh1 : Real.tanh 1 ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact (div_pos hsinh1 (Real.cosh_pos 1)).ne'
    have hval : c.realize Real.tanh (fun _ ↦ 1) 0 = Real.tanh 1 := by
      simp [c, L₁, L₂, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def]
    rw [hval] at hcoord
    exact htanh1 hcoord
  let M : ℝ := 2
  let C : ℝ := |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * 1)| + 1
  have hMemLp : ∀ i : Fin 2, ∀ᵐ x ∂(P.map X), MemLp (id : ℝ → ℝ) 2 (κD i x) := fun _ ↦
    ae_of_all _ fun _ ↦ memLp_id_gaussianReal 2
  have hSecMom : ∀ i : Fin 2, ∀ᵐ x ∂(P.map X), ∫ t : ℝ, t ^ 2 ∂(κD i x) ≤ M := fun _ ↦
    ae_of_all _ fun _ ↦ by
      have hsq : ∫ t : ℝ, (t - 1) ^ 2 ∂gaussianReal 1 1 = ((1 : ℝ≥0) : ℝ) := by
        simpa using (variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable).symm.trans
          (by simp)
      have hid1 : ∫ t : ℝ, t ∂gaussianReal 1 1 = 1 := by simp
      have hsq2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 1 1 = 2 := by
        have hint1 : Integrable (fun t : ℝ ↦ (t - 1) ^ 2) (gaussianReal 1 1) :=
          ((memLp_id_gaussianReal 2).sub (memLp_const 1)).integrable_sq
        have hint_id : Integrable (fun t : ℝ ↦ t) (gaussianReal 1 1) :=
          (memLp_id_gaussianReal 2).integrable one_le_two
        have hint2 : Integrable (fun t : ℝ ↦ 2 * t - 1) (gaussianReal 1 1) :=
          (hint_id.const_mul 2).sub (integrable_const 1)
        have heq : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ (t - 1) ^ 2 + (2 * t - 1) := by
          ext t; ring
        have hlin : ∫ t : ℝ, (2 * t - 1) ∂gaussianReal 1 1 = 1 := by
          rw [integral_sub (hint_id.const_mul 2) (integrable_const 1),
            integral_const_mul, hid1, integral_const, probReal_univ, smul_eq_mul, one_mul]
          norm_num
        rw [heq, integral_add hint1 hint2, hsq, hlin]
        norm_num
      change ∫ t : ℝ, t ^ 2 ∂gaussianReal 1 1 ≤ M
      rw [hsq2]
  have hEntNeBot : ∀ i : Fin 2, ∀ᵐ x ∂(P.map X), diffEntropy (κD i x) ≠ ⊥ := fun _ ↦
    ae_of_all _ fun _ ↦ by
      change diffEntropy (gaussianReal 1 1) ≠ ⊥
      rw [diffEntropy_gaussianReal 1 one_ne_zero]
      exact EReal.coe_ne_bot _
  have hEntBound : ∀ i : Fin 2, ∀ᵐ x ∂(P.map X), |(diffEntropy (κD i x)).toReal| ≤ C := fun _ ↦
    ae_of_all _ fun _ ↦ by
      change |(diffEntropy (gaussianReal 1 1)).toReal| ≤ C
      rw [diffEntropy_gaussianReal 1 one_ne_zero, EReal.toReal_coe]
      norm_num [C]
  exact ⟨c, (Fin 2 → ℝ) × (Fin 2 → ℝ), inferInstance, P, hP_prob, X, D, K, p, κD, hκD, rfl,
    hnz, hK, hp_meas, hp_nonneg, hp_bdd, hp_supp, measurable_fst.aemeasurable,
    measurable_snd.aemeasurable, hLaw, hCondIndep,
    thm_finiteMI_analytic (c.analyticOnNhd_realize analyticOnNhd_tanh) hK hp_meas hp_nonneg
      hp_bdd hp_supp measurable_fst.aemeasurable measurable_snd.aemeasurable hLaw κD hCondIndep
      M C hMemLp hSecMom hEntNeBot hEntBound⟩

end Witness

end Papers.arxiv_2606_21593
