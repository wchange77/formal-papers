module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifeng Zhang, Ning Kang, Tom Ryder,
   Zhenguo Li, "iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a
   Uniform Coder", arXiv:2111.00965 (v1), https://arxiv.org/abs/2111.00965. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00965.BitsBackCompression

/-!
# Variational Extensions of iFlow: Algorithm 7, ELBO, VFlow, and Categorical Normalizing Flows

This module formalizes the general variational lossless compression framework (Algorithm 7), its
exact reduction to bits-back dequantization (Algorithm 4), the discrete Evidence Lower Bound (ELBO)
and expected codelength lower bounds (Eqs. (6)–(7)), Variational Data Augmentation Flows (VFlow),
and Categorical Normalizing Flows (CNF) from *iFlow: Numerically Invertible Flows for Efficient
Lossless Compression via a Uniform Coder* (`arXiv:2111.00965v1`), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2111_00965.generalIFlowEncode`, `generalIFlowDecode`,
  `generalIFlowDecode_generalIFlowEncode`, `generalIFlowDecode_generalIFlowEncode_equiv`,
  `generalIFlow_reduces_to_bitsBack`: Algorithm 7 general variational iFlow coding and its exact
  zero-conditional-bit ($C = \mathrm{Unit}$) reduction to `bitsBackEncode` and `bitsBackDecode`.
* `Papers.arxiv_2111_00965.generalIFlowELBO`, `generalIFlowExpectedCodelength`,
  `generalIFlowRawExpectedCodelength`, `generalIFlowExpectedCodelength_eq_neg_elbo`,
  `generalIFlowRawExpectedCodelength_eq`, `generalIFlow_elbo_le_logb_marginal`,
  `generalIFlowExpectedCodelength_ge_neg_logb_marginal`, `bitsBackExpectedCodelength_ge_neg_logb`:
  Gibbs/Jensen proof of the discrete ELBO and expected net codelength lower bounds for Algorithm 7
  and bits-back dequantization.
* `Papers.arxiv_2111_00965.quantizedVecAppendEquiv`, `vflowDequantizeEquiv`, `vflowEncode`,
  `vflowDecode`, `vflowDecode_vflowEncode`, `vflowVariationalDensity`,
  `vflow_logb_variational_factorization`: VFlow latent augmentation, lossless round-trip, and
  variational log-density factorization on `QuantizedVec k (d + dr)`.
* `Papers.arxiv_2111_00965.cnfTokenPosterior`, `cnfSeqVariational`, `cnfSeqPosterior`,
  `cnfTokenPosterior_pos`, `sum_cnfTokenPosterior_eq_one`, `sum_cnfSeqPosterior_eq_one`,
  `logb_cnfSeqVariational`, `logb_cnfSeqPosterior`, `cnfGeneralIFlow_roundtrip`: Categorical
  Normalizing Flow token/sequence Bayes posteriors, normalization, additive log-likelihood
  decompositions, and Algorithm 7 round-trip instantiation.

## Source correspondence

* Section 2.5 (Eq. (6) dequantization lower bound, lines 417–423):
  `bitsBackExpectedCodelength_ge_neg_logb`.
* Section 2.6 (`\label{sec:iflow_extension}`, Eq. (7), VFlow, Categorical Normalizing Flow, lines
  425–438): `generalIFlowELBO` through `cnfGeneralIFlow_roundtrip`.
* Appendix C (Algorithm 7 `\label{alg:general_iflow}`, lines 961–991): `generalIFlowEncode`,
  `generalIFlowDecode`, `generalIFlowDecode_generalIFlowEncode`,
  `generalIFlow_reduces_to_bitsBack`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00965

/-! ### 1. General Variational iFlow Compression (Algorithm 7) and Reduction to Algorithm 4 -/

/-- General variational iFlow encoder (Algorithm 7): decodes $\bar{\mathbf{v}} \in
\mathrm{QuantizedVec}\, k\, d_v$ from $(\mathbf{x}^\circ, \bar{\bm{\epsilon}})$, transforms
$\bar{\mathbf{z}} = \bar{f}(\bar{\mathbf{v}})$, and produces the conditional code
$c = P_{\mathrm{enc}}(\bar{\mathbf{v}}, \mathbf{x}^\circ)$. -/
def generalIFlowEncode {k dv : ℕ} {X E C : Type*}
    (f : QuantizedVec k dv ≃ QuantizedVec k dv)
    (qSample : X → E → QuantizedVec k dv)
    (condEncode : QuantizedVec k dv → X → C)
    (x0 : X) (epsBar : E) : QuantizedVec k dv × C :=
  let vBar := qSample x0 epsBar
  (f vBar, condEncode vBar x0)

/-- General variational iFlow decoder (Algorithm 7): inverts $\bar{\mathbf{v}} =
\bar{f}^{-1}(\bar{\mathbf{z}})$, decodes $\mathbf{x}^\circ = P_{\mathrm{dec}}(\bar{\mathbf{v}}, c)$,
and re-encodes $\bar{\bm{\epsilon}} = q_{\mathrm{inv}}(\mathbf{x}^\circ, \bar{\mathbf{v}})$. -/
def generalIFlowDecode {k dv : ℕ} {X E C : Type*}
    (f : QuantizedVec k dv ≃ QuantizedVec k dv)
    (qInv : X → QuantizedVec k dv → E)
    (condDecode : QuantizedVec k dv → C → X)
    (zc : QuantizedVec k dv × C) : X × E :=
  let vBar := f.symm zc.1
  let x0 := condDecode vBar zc.2
  (x0, qInv x0 vBar)

/-- Exact round-trip recovery for Algorithm 7 (`generalIFlowDecode` $\circ$
`generalIFlowEncode`). -/
theorem generalIFlowDecode_generalIFlowEncode {k dv : ℕ} {X E C : Type*}
    (f : QuantizedVec k dv ≃ QuantizedVec k dv)
    (qSample : X → E → QuantizedVec k dv) (qInv : X → QuantizedVec k dv → E)
    (condEncode : QuantizedVec k dv → X → C) (condDecode : QuantizedVec k dv → C → X)
    (x0 : X) (epsBar : E)
    (hCond : condDecode (qSample x0 epsBar) (condEncode (qSample x0 epsBar) x0) = x0)
    (hQ : qInv x0 (qSample x0 epsBar) = epsBar) :
    generalIFlowDecode f qInv condDecode
      (generalIFlowEncode f qSample condEncode x0 epsBar) = (x0, epsBar) := by
  dsimp only [generalIFlowDecode, generalIFlowEncode]
  rw [Equiv.symm_apply_apply, hCond, hQ]

/-- Equivalence-specialized round-trip for Algorithm 7 when $q(\cdot \mid \mathbf{x}^\circ)$ and
$P(\cdot \mid \bar{\mathbf{v}})$ are total bijections. -/
@[simp]
theorem generalIFlowDecode_generalIFlowEncode_equiv {k dv : ℕ} {X E C : Type*}
    (f : QuantizedVec k dv ≃ QuantizedVec k dv)
    (qEquiv : X → E ≃ QuantizedVec k dv) (condEquiv : QuantizedVec k dv → X ≃ C)
    (x0 : X) (epsBar : E) :
    generalIFlowDecode f (fun x v => (qEquiv x).symm v) (fun v c => (condEquiv v).symm c)
      (generalIFlowEncode f (fun x e => qEquiv x e) (fun v x => condEquiv v x) x0 epsBar) =
      (x0, epsBar) :=
  generalIFlowDecode_generalIFlowEncode f _ _ _ _ x0 epsBar
    (Equiv.symm_apply_apply _ x0) (Equiv.symm_apply_apply _ epsBar)

/-- Reduction of Algorithm 7 to Algorithm 4 (Appendix C): when $\bar{\mathbf{v}} =
\mathbf{x}^\circ + \bar{\mathbf{u}}$ with $\bar{\mathbf{u}} \in \mathrm{QuantizedUnitCube}\, k\, d$,
the conditional code carries zero bits ($C = \mathrm{Unit}$, $P(\mathbf{x}^\circ \mid
\bar{\mathbf{v}}) = 1$ via $\mathbf{x}^\circ = \lfloor \bar{\mathbf{v}} \rfloor$), and both
`generalIFlowEncode` and `generalIFlowDecode` coincide identically with `bitsBackEncode` and
`bitsBackDecode`. -/
theorem generalIFlow_reduces_to_bitsBack {k d : ℕ}
    (f : QuantizedVec k d ≃ QuantizedVec k d)
    (g : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (x0 : Fin d → ℤ) (epsBar : QuantizedUnitCube k d) (zBar : QuantizedVec k d) :
    let qS : (Fin d → ℤ) → QuantizedUnitCube k d → QuantizedVec k d :=
      fun x e => bitsBackDequantize x (g x e)
    let qI : (Fin d → ℤ) → QuantizedVec k d → QuantizedUnitCube k d :=
      fun x v => (g x).symm (bitsBackRecoverNoise v)
    let cE : QuantizedVec k d → (Fin d → ℤ) → Unit := fun _ _ => ()
    let cD : QuantizedVec k d → Unit → (Fin d → ℤ) := fun v _ => bitsBackRecoverInt v
    generalIFlowEncode f qS cE x0 epsBar = (bitsBackEncode f g x0 epsBar, ()) ∧
      generalIFlowDecode f qI cD (zBar, ()) = bitsBackDecode f g zBar ∧
      generalIFlowDecode f qI cD (generalIFlowEncode f qS cE x0 epsBar) = (x0, epsBar) := by
  refine ⟨by rw [bitsBackEncode_def]; rfl, by rw [bitsBackDecode_def]; rfl,
    generalIFlowDecode_generalIFlowEncode f _ _ _ _ x0 epsBar ?_ ?_⟩
  · exact bitsBackRecoverInt_bitsBackDequantize x0 (g x0 epsBar)
  · rw [bitsBackRecoverNoise_bitsBackDequantize, Equiv.symm_apply_apply]

/-! ### 2. Discrete Evidence Lower Bound (ELBO) and Expected Codelength Bounds -/

/-- Discrete Evidence Lower Bound (ELBO) on `S : Finset (QuantizedVec k dv)` with bin volume
$\delta = 2^{-k d_v}$: $\sum_{\bar{\mathbf{v}} \in S} q(\bar{\mathbf{v}}\mid\mathbf{x}^\circ)\delta
[\log_2 P(\mathbf{x}^\circ\mid\bar{\mathbf{v}}) + \log_2 p(\bar{\mathbf{v}}) -
\log_2 q(\bar{\mathbf{v}}\mid\mathbf{x}^\circ)]$. -/
noncomputable def generalIFlowELBO (k dv : ℕ) (S : Finset (QuantizedVec k dv))
    (q pV Pcond : QuantizedVec k dv → ℝ) : ℝ :=
  ∑ v ∈ S, quantProbMass k dv (q v) *
    (Real.logb 2 (Pcond v) + Real.logb 2 (pV v) - Real.logb 2 (q v))

/-- Expected net codelength $L(\mathbf{x}^\circ)$ (Eq. (7)) on `S : Finset (QuantizedVec k dv)`. -/
noncomputable def generalIFlowExpectedCodelength (k dv : ℕ) (S : Finset (QuantizedVec k dv))
    (q pV Pcond : QuantizedVec k dv → ℝ) : ℝ :=
  ∑ v ∈ S, quantProbMass k dv (q v) *
    (Real.logb 2 (q v) - Real.logb 2 (Pcond v) - Real.logb 2 (pV v))

/-- Unsimplified expected codelength of Algorithm 7 prior to $\delta = 2^{-k d_v}$ cancellation. -/
noncomputable def generalIFlowRawExpectedCodelength (k dv : ℕ) (S : Finset (QuantizedVec k dv))
    (q pV Pcond : QuantizedVec k dv → ℝ) : ℝ :=
  ∑ v ∈ S, quantProbMass k dv (q v) *
    (Real.logb 2 (quantProbMass k dv (q v)) - Real.logb 2 (Pcond v) -
      Real.logb 2 (quantProbMass k dv (pV v)))

/-- The expected net codelength of Algorithm 7 equals the negation of `generalIFlowELBO`. -/
theorem generalIFlowExpectedCodelength_eq_neg_elbo (k dv : ℕ) (S : Finset (QuantizedVec k dv))
    (q pV Pcond : QuantizedVec k dv → ℝ) :
    generalIFlowExpectedCodelength k dv S q pV Pcond = -generalIFlowELBO k dv S q pV Pcond := by
  unfold generalIFlowExpectedCodelength generalIFlowELBO
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact $\delta = 2^{-k d_v}$ cancellation in Algorithm 7 yielding Eq. (7). -/
theorem generalIFlowRawExpectedCodelength_eq (k dv : ℕ) (S : Finset (QuantizedVec k dv))
    {q pV : QuantizedVec k dv → ℝ} (Pcond : QuantizedVec k dv → ℝ)
    (hq : ∀ v ∈ S, 0 < q v) (hpV : ∀ v ∈ S, 0 < pV v) :
    generalIFlowRawExpectedCodelength k dv S q pV Pcond =
      generalIFlowExpectedCodelength k dv S q pV Pcond := by
  unfold generalIFlowRawExpectedCodelength generalIFlowExpectedCodelength
  have hδ := ne_of_gt (quantBinVolume_pos k dv)
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [quantProbMass_def k dv (q v), quantProbMass_def k dv (pV v),
    Real.logb_mul (ne_of_gt (hq v hv)) hδ, Real.logb_mul (ne_of_gt (hpV v hv)) hδ]
  ring

/-- Variational Lower Bound (ELBO) inequality $\mathrm{ELBO} \le \log_2 p(\mathbf{x}^\circ)$ via
Gibbs' inequality $\ln t \le t - 1$. -/
theorem generalIFlow_elbo_le_logb_marginal (k dv : ℕ) (S : Finset (QuantizedVec k dv))
    {pX : ℝ} (q pV Pcond : QuantizedVec k dv → ℝ)
    (hq : ∀ v ∈ S, 0 < q v) (hpV : ∀ v ∈ S, 0 < pV v) (hP : ∀ v ∈ S, 0 < Pcond v)
    (hq_sum : ∑ v ∈ S, quantProbMass k dv (q v) = 1)
    (hpX_eq : pX = ∑ v ∈ S, Pcond v * quantProbMass k dv (pV v)) :
    generalIFlowELBO k dv S q pV Pcond ≤ Real.logb 2 pX := by
  have hS_ne : S.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hq_sum
    norm_num at hq_sum
  have hpX_pos : 0 < pX := by
    rw [hpX_eq]
    exact Finset.sum_pos (fun v hv => mul_pos (hP v hv) (quantProbMass_pos k dv (hpV v hv))) hS_ne
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ v ∈ S, quantProbMass k dv (q v) *
      (Real.logb 2 (Pcond v) + Real.logb 2 (pV v) - Real.logb 2 (q v) - Real.logb 2 pX) ≤
      (Pcond v * quantProbMass k dv (pV v) / pX - quantProbMass k dv (q v)) / Real.log 2 := by
    intro v hv
    have hqv := hq v hv; have hpVv := hpV v hv; have hPv := hP v hv
    have hcomb : Real.logb 2 (Pcond v) + Real.logb 2 (pV v) - Real.logb 2 (q v) - Real.logb 2 pX =
        Real.log ((Pcond v * pV v) / (q v * pX)) / Real.log 2 := by
      unfold Real.logb
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (ne_of_gt hPv) (ne_of_gt hpVv),
        Real.log_mul (ne_of_gt hqv) (ne_of_gt hpX_pos)]; ring
    rw [hcomb]
    have hln := Real.log_le_sub_one_of_pos (by positivity : 0 < (Pcond v * pV v) / (q v * pX))
    have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hln (le_of_lt hlog2))
      (le_of_lt (quantProbMass_pos k dv hqv))
    have halg : quantProbMass k dv (q v) * (((Pcond v * pV v) / (q v * pX) - 1) / Real.log 2) =
        (Pcond v * quantProbMass k dv (pV v) / pX - quantProbMass k dv (q v)) / Real.log 2 := by
      rw [quantProbMass_def, quantProbMass_def]
      have : q v ≠ 0 := ne_of_gt hqv; have : pX ≠ 0 := ne_of_gt hpX_pos; field_simp
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  have hsum_pX : (∑ v ∈ S, Pcond v * quantProbMass k dv (pV v) / pX) = 1 := by
    simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, ← hpX_eq, mul_inv_cancel₀ (ne_of_gt hpX_pos)]
  have hrhs : (∑ v ∈ S, (Pcond v * quantProbMass k dv (pV v) / pX - quantProbMass k dv (q v)) /
      Real.log 2) = 0 := by
    simp only [div_eq_mul_inv (b := Real.log 2), ← Finset.sum_mul, Finset.sum_sub_distrib,
      hsum_pX, hq_sum, sub_self, zero_mul]
  have hlhs : (∑ v ∈ S, quantProbMass k dv (q v) *
      (Real.logb 2 (Pcond v) + Real.logb 2 (pV v) - Real.logb 2 (q v) - Real.logb 2 pX)) =
      generalIFlowELBO k dv S q pV Pcond - Real.logb 2 pX := by
    unfold generalIFlowELBO
    have h1 : (∑ v ∈ S, quantProbMass k dv (q v) *
        (Real.logb 2 (Pcond v) + Real.logb 2 (pV v) - Real.logb 2 (q v) - Real.logb 2 pX)) =
        (∑ v ∈ S, quantProbMass k dv (q v) *
          (Real.logb 2 (Pcond v) + Real.logb 2 (pV v) - Real.logb 2 (q v))) -
        (∑ v ∈ S, quantProbMass k dv (q v)) * Real.logb 2 pX := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hq_sum, one_mul]
  linarith

/-- Expected net codelength Shannon lower bound $L(\mathbf{x}^\circ) \ge
-\log_2 p(\mathbf{x}^\circ)$ for general variational iFlow compression. -/
theorem generalIFlowExpectedCodelength_ge_neg_logb_marginal (k dv : ℕ)
    (S : Finset (QuantizedVec k dv)) {pX : ℝ} (q pV Pcond : QuantizedVec k dv → ℝ)
    (hq : ∀ v ∈ S, 0 < q v) (hpV : ∀ v ∈ S, 0 < pV v) (hP : ∀ v ∈ S, 0 < Pcond v)
    (hq_sum : ∑ v ∈ S, quantProbMass k dv (q v) = 1)
    (hpX_eq : pX = ∑ v ∈ S, Pcond v * quantProbMass k dv (pV v)) :
    -Real.logb 2 pX ≤ generalIFlowExpectedCodelength k dv S q pV Pcond := by
  rw [generalIFlowExpectedCodelength_eq_neg_elbo]
  exact neg_le_neg
    (generalIFlow_elbo_le_logb_marginal k dv S q pV Pcond hq hpV hP hq_sum hpX_eq)

/-- Dequantization lower bound for Algorithm 4 (Eq. (6)): whenever $\sum_{\bar{\mathbf{u}}}
q(\bar{\mathbf{u}}\mid\mathbf{x}^\circ)\delta = 1$, the bits-back expected codelength is bounded
below by $-\log_2(\sum_{\bar{\mathbf{u}}} p(\mathbf{x}^\circ + \bar{\mathbf{u}})\delta)$. -/
theorem bitsBackExpectedCodelength_ge_neg_logb (k d : ℕ) (x0 : Fin d → ℤ)
    {q : QuantizedUnitCube k d → ℝ} {p : QuantizedVec k d → ℝ}
    (hq : ∀ u, 0 < q u) (hp : ∀ u, 0 < p (bitsBackDequantize x0 u))
    (hq_sum : ∑ u : QuantizedUnitCube k d, quantProbMass k d (q u) = 1) :
    -Real.logb 2 (∑ u : QuantizedUnitCube k d, quantProbMass k d (p (bitsBackDequantize x0 u))) ≤
      bitsBackExpectedCodelength k d x0 q p := by
  let emb : QuantizedUnitCube k d ↪ QuantizedVec k d :=
    ⟨bitsBackDequantize x0,
      Function.LeftInverse.injective (bitsBackRecoverNoise_bitsBackDequantize x0)⟩
  let S : Finset (QuantizedVec k d) := Finset.univ.map emb
  let qV : QuantizedVec k d → ℝ := fun v => q (bitsBackRecoverNoise v)
  have hbound := generalIFlowExpectedCodelength_ge_neg_logb_marginal k d S qV p (fun _ => 1)
    (fun v hv => by rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact hq _)
    (fun v hv => by rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩; exact hp u)
    (fun _ _ => zero_lt_one)
    (by rw [Finset.sum_map]; simpa [emb, qV] using hq_sum)
    rfl
  have hS_p : (∑ v ∈ S, 1 * quantProbMass k d (p v)) =
      ∑ u : QuantizedUnitCube k d, quantProbMass k d (p (bitsBackDequantize x0 u)) := by
    rw [Finset.sum_map]; simp [emb]
  have hS_L : generalIFlowExpectedCodelength k d S qV p (fun _ => 1) =
      bitsBackExpectedCodelength k d x0 q p := by
    unfold generalIFlowExpectedCodelength; rw [bitsBackExpectedCodelength_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [emb, qV]
  rwa [hS_p, hS_L] at hbound

/-! ### 3. VFlow and Categorical Normalizing Flows -/

/-- Canonical concatenation equivalence `QuantizedVec k d × QuantizedVec k dr ≃
QuantizedVec k (d + dr)` used by VFlow latent augmentation $\bar{\mathbf{v}} =
[\bar{\mathbf{x}}, \bar{\mathbf{r}}]$. -/
def quantizedVecAppendEquiv (k d dr : ℕ) :
    QuantizedVec k d × QuantizedVec k dr ≃ QuantizedVec k (d + dr) :=
  (Equiv.sumArrowEquivProdArrow (Fin d) (Fin dr) (QuantizedReal k)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (QuantizedReal k)))

/-- Unconditional VFlow dequantization and augmentation bijection between
`(Fin d → ℤ) × QuantizedUnitCube k d × QuantizedVec k dr` and `QuantizedVec k (d + dr)`. -/
noncomputable def vflowDequantizeEquiv (k d dr : ℕ) :
    ((Fin d → ℤ) × QuantizedUnitCube k d) × QuantizedVec k dr ≃ QuantizedVec k (d + dr) :=
  (Equiv.prodCongr (bitsBackDequantizeEquiv k d) (Equiv.refl (QuantizedVec k dr))).trans
    (quantizedVecAppendEquiv k d dr)

/-- VFlow lossless encoder on concrete $k$-quantized carriers: maps
$(\mathbf{x}^\circ, \bar{\bm{\epsilon}}_u, \bar{\bm{\epsilon}}_r)$ to
$\bar{\mathbf{z}} = \bar{f}([\mathbf{x}^\circ + \bar{g}_u(\bar{\bm{\epsilon}}_u; \mathbf{x}^\circ),
\bar{g}_r(\bar{\bm{\epsilon}}_r; \mathbf{x}^\circ + \bar{\mathbf{u}})]) \in
\mathrm{QuantizedVec}\, k\, (d + d_r)$. -/
def vflowEncode {k d dr : ℕ}
    (f : QuantizedVec k (d + dr) ≃ QuantizedVec k (d + dr))
    (gu : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (gr : QuantizedVec k d → QuantizedVec k dr ≃ QuantizedVec k dr)
    (x0 : Fin d → ℤ) (epsU : QuantizedUnitCube k d) (epsR : QuantizedVec k dr) :
    QuantizedVec k (d + dr) :=
  let uBar := gu x0 epsU
  let xBar := bitsBackDequantize x0 uBar
  f (quantizedVecAppendEquiv k d dr (xBar, gr xBar epsR))

/-- VFlow lossless decoder recovering $(\mathbf{x}^\circ, \bar{\bm{\epsilon}}_u,
\bar{\bm{\epsilon}}_r)$ unconditionally from $\bar{\mathbf{z}} \in
\mathrm{QuantizedVec}\, k\, (d + d_r)$. -/
noncomputable def vflowDecode {k d dr : ℕ}
    (f : QuantizedVec k (d + dr) ≃ QuantizedVec k (d + dr))
    (gu : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (gr : QuantizedVec k d → QuantizedVec k dr ≃ QuantizedVec k dr)
    (zBar : QuantizedVec k (d + dr)) :
    (Fin d → ℤ) × QuantizedUnitCube k d × QuantizedVec k dr :=
  let (xBar, rBar) := (quantizedVecAppendEquiv k d dr).symm (f.symm zBar)
  let x0 := bitsBackRecoverInt xBar
  (x0, (gu x0).symm (bitsBackRecoverNoise xBar), (gr xBar).symm rBar)

/-- Exact unconditional round-trip recovery for VFlow (`vflowDecode` $\circ$ `vflowEncode`). -/
@[simp, grind =]
theorem vflowDecode_vflowEncode {k d dr : ℕ}
    (f : QuantizedVec k (d + dr) ≃ QuantizedVec k (d + dr))
    (gu : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (gr : QuantizedVec k d → QuantizedVec k dr ≃ QuantizedVec k dr)
    (x0 : Fin d → ℤ) (epsU : QuantizedUnitCube k d) (epsR : QuantizedVec k dr) :
    vflowDecode f gu gr (vflowEncode f gu gr x0 epsU epsR) = (x0, epsU, epsR) := by
  simp [vflowDecode, vflowEncode]

/-- Joint VFlow variational density $q(\bar{\mathbf{v}} \mid \mathbf{x}^\circ) =
q_u(\bar{\mathbf{u}} \mid \mathbf{x}^\circ) \, q_r(\bar{\mathbf{r}} \mid \mathbf{x}^\circ +
\bar{\mathbf{u}})$ on `QuantizedUnitCube k d` and `QuantizedVec k dr`. -/
def vflowVariationalDensity {k d dr : ℕ}
    (qu : (Fin d → ℤ) → QuantizedUnitCube k d → ℝ)
    (qr : QuantizedVec k d → QuantizedVec k dr → ℝ)
    (x0 : Fin d → ℤ) (uBar : QuantizedUnitCube k d) (rBar : QuantizedVec k dr) : ℝ :=
  qu x0 uBar * qr (bitsBackDequantize x0 uBar) rBar

/-- VFlow variational log-density factorization:
$\log_2 q(\bar{\mathbf{v}}\mid\mathbf{x}^\circ) - \log_2 P(\mathbf{x}^\circ\mid\bar{\mathbf{v}}) =
\log_2 q_u(\bar{\mathbf{u}}\mid\mathbf{x}^\circ) + \log_2 q_r(\bar{\mathbf{r}}\mid\mathbf{x}^\circ +
\bar{\mathbf{u}})$ with $P(\mathbf{x}^\circ\mid\bar{\mathbf{v}}) = 1$. -/
theorem vflow_logb_variational_factorization {k d dr : ℕ}
    {qu : (Fin d → ℤ) → QuantizedUnitCube k d → ℝ}
    {qr : QuantizedVec k d → QuantizedVec k dr → ℝ}
    (x0 : Fin d → ℤ) (uBar : QuantizedUnitCube k d) (rBar : QuantizedVec k dr)
    (hqu : 0 < qu x0 uBar) (hqr : 0 < qr (bitsBackDequantize x0 uBar) rBar) :
    Real.logb 2 (vflowVariationalDensity qu qr x0 uBar rBar) - Real.logb 2 1 =
      Real.logb 2 (qu x0 uBar) + Real.logb 2 (qr (bitsBackDequantize x0 uBar) rBar) := by
  unfold vflowVariationalDensity
  rw [Real.logb_mul (ne_of_gt hqu) (ne_of_gt hqr), Real.logb_one, sub_zero]

/-- Single-token Bayes categorical posterior $P(x_i \mid \bar{\mathbf{v}}_i) =
\frac{\tilde{p}(x_i) q(\bar{\mathbf{v}}_i \mid x_i)}{\sum_{c=1}^C \tilde{p}(c)
q(\bar{\mathbf{v}}_i \mid c)}$ on concrete $k$-quantized token embeddings
`QuantizedVec k de`. -/
noncomputable def cnfTokenPosterior {C k de : ℕ}
    (pPrior : Fin C → ℝ) (qEmbed : Fin C → QuantizedVec k de → ℝ)
    (v : QuantizedVec k de) (x : Fin C) : ℝ :=
  (pPrior x * qEmbed x v) / ∑ c : Fin C, pPrior c * qEmbed c v

/-- Sequence-level factorized variational embedding density $q(\bar{\mathbf{v}} \mid
\mathbf{x}^\circ) = \prod_{i=1}^n q(\bar{\mathbf{v}}_i \mid x_i)$ in a Categorical Normalizing
Flow. -/
def cnfSeqVariational {C n k de : ℕ}
    (qEmbed : Fin C → QuantizedVec k de → ℝ)
    (x0 : Fin n → Fin C) (v : Fin n → QuantizedVec k de) : ℝ :=
  ∏ i : Fin n, qEmbed (x0 i) (v i)

/-- Sequence-level factorized categorical posterior $P(\mathbf{x}^\circ \mid \bar{\mathbf{v}}) =
\prod_{i=1}^n P(x_i \mid \bar{\mathbf{v}}_i)$ in a Categorical Normalizing Flow. -/
noncomputable def cnfSeqPosterior {C n k de : ℕ}
    (pPrior : Fin C → ℝ) (qEmbed : Fin C → QuantizedVec k de → ℝ)
    (v : Fin n → QuantizedVec k de) (x0 : Fin n → Fin C) : ℝ :=
  ∏ i : Fin n, cnfTokenPosterior pPrior qEmbed (v i) (x0 i)

/-- Strict positivity of `cnfTokenPosterior`. -/
theorem cnfTokenPosterior_pos {C k de : ℕ} [NeZero C]
    {pPrior : Fin C → ℝ} {qEmbed : Fin C → QuantizedVec k de → ℝ}
    (v : QuantizedVec k de) (x : Fin C)
    (hp : ∀ c : Fin C, 0 < pPrior c) (hq : ∀ c : Fin C, 0 < qEmbed c v) :
    0 < cnfTokenPosterior pPrior qEmbed v x :=
  div_pos (mul_pos (hp x) (hq x))
    (Finset.sum_pos (fun c _ => mul_pos (hp c) (hq c)) Finset.univ_nonempty)

/-- Single-token categorical normalization $\sum_{x=1}^C P(x \mid \bar{\mathbf{v}}_i) = 1$. -/
theorem sum_cnfTokenPosterior_eq_one {C k de : ℕ} [NeZero C]
    {pPrior : Fin C → ℝ} {qEmbed : Fin C → QuantizedVec k de → ℝ} (v : QuantizedVec k de)
    (hp : ∀ c : Fin C, 0 < pPrior c) (hq : ∀ c : Fin C, 0 < qEmbed c v) :
    ∑ x : Fin C, cnfTokenPosterior pPrior qEmbed v x = 1 := by
  unfold cnfTokenPosterior
  have hden : 0 < ∑ c : Fin C, pPrior c * qEmbed c v :=
    Finset.sum_pos (fun c _ => mul_pos (hp c) (hq c)) Finset.univ_nonempty
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt hden)

/-- Sequence-level categorical normalization
$\sum_{\mathbf{x}^\circ \in \{1, \dots, C\}^n} P(\mathbf{x}^\circ \mid \bar{\mathbf{v}}) = 1$. -/
theorem sum_cnfSeqPosterior_eq_one {C n k de : ℕ} [NeZero C]
    {pPrior : Fin C → ℝ} {qEmbed : Fin C → QuantizedVec k de → ℝ}
    (v : Fin n → QuantizedVec k de)
    (hp : ∀ c : Fin C, 0 < pPrior c)
    (hq : ∀ (i : Fin n) (c : Fin C), 0 < qEmbed c (v i)) :
    ∑ x0 : Fin n → Fin C, cnfSeqPosterior pPrior qEmbed v x0 = 1 := by
  unfold cnfSeqPosterior; rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => sum_cnfTokenPosterior_eq_one (v i) hp (hq i)

private theorem logb_two_fin_prod {n : ℕ} (g : Fin n → ℝ) (hg : ∀ i : Fin n, 0 < g i) :
    Real.logb 2 (∏ i : Fin n, g i) = ∑ i : Fin n, Real.logb 2 (g i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ,
      Real.logb_mul (ne_of_gt (hg 0))
        (ne_of_gt (Finset.prod_pos fun j _ => hg j.succ)),
      ih (fun j => g j.succ) (fun j => hg j.succ)]

/-- Additive tokenwise log-density decomposition of `cnfSeqVariational`. -/
theorem logb_cnfSeqVariational {C n k de : ℕ}
    {qEmbed : Fin C → QuantizedVec k de → ℝ}
    (x0 : Fin n → Fin C) (v : Fin n → QuantizedVec k de)
    (hq : ∀ i : Fin n, 0 < qEmbed (x0 i) (v i)) :
    Real.logb 2 (cnfSeqVariational qEmbed x0 v) =
      ∑ i : Fin n, Real.logb 2 (qEmbed (x0 i) (v i)) :=
  logb_two_fin_prod (fun i => qEmbed (x0 i) (v i)) hq

/-- Additive tokenwise log-likelihood decomposition of `cnfSeqPosterior`. -/
theorem logb_cnfSeqPosterior {C n k de : ℕ} [NeZero C]
    {pPrior : Fin C → ℝ} {qEmbed : Fin C → QuantizedVec k de → ℝ}
    (v : Fin n → QuantizedVec k de) (x0 : Fin n → Fin C)
    (hp : ∀ c : Fin C, 0 < pPrior c)
    (hq : ∀ (i : Fin n) (c : Fin C), 0 < qEmbed c (v i)) :
    Real.logb 2 (cnfSeqPosterior pPrior qEmbed v x0) =
      ∑ i : Fin n, Real.logb 2 (cnfTokenPosterior pPrior qEmbed (v i) (x0 i)) :=
  logb_two_fin_prod (fun i => cnfTokenPosterior pPrior qEmbed (v i) (x0 i))
    fun i => cnfTokenPosterior_pos (v i) (x0 i) hp (hq i)

/-- Instantiation of Algorithm 7 (`generalIFlowDecode_generalIFlowEncode_equiv`) on Categorical
Normalizing Flows with sequence flattening `Fin n → QuantizedVec k de ≃ QuantizedVec k (n * de)`. -/
theorem cnfGeneralIFlow_roundtrip {C n k de : ℕ}
    (f : QuantizedVec k (n * de) ≃ QuantizedVec k (n * de))
    (qTok : Fin C → QuantizedVec k de ≃ QuantizedVec k de)
    (condCode : QuantizedVec k (n * de) → (Fin n → Fin C) ≃ Fin (C ^ n))
    (x0 : Fin n → Fin C) (epsBar : Fin n → QuantizedVec k de) :
    let flat : (Fin n → QuantizedVec k de) ≃ QuantizedVec k (n * de) :=
      (Equiv.curry (Fin n) (Fin de) (QuantizedReal k)).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (QuantizedReal k)))
    let qSeq : (Fin n → Fin C) → (Fin n → QuantizedVec k de) ≃ QuantizedVec k (n * de) :=
      fun x => (Equiv.piCongrRight fun i => qTok (x i)).trans flat
    generalIFlowDecode f (fun x v => (qSeq x).symm v) (fun v c => (condCode v).symm c)
      (generalIFlowEncode f (fun x e => qSeq x e) (fun v x => condCode v x) x0 epsBar) =
      (x0, epsBar) :=
  generalIFlowDecode_generalIFlowEncode_equiv f _ condCode x0 epsBar

end Papers.arxiv_2111_00965
