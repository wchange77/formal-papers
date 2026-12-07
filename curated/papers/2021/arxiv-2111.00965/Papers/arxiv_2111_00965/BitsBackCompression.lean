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

public import Papers.arxiv_2111_00965.UniformIntervalLookup
public import Papers.arxiv_2111_00965.FlowLayers

/-!
# Multi-Layer iFlow Composition and Bits-Back Dequantization

This module formalizes multi-layer numerically invertible flow composition, auxiliary bit splitting,
lossless compression via bits-back dequantization, and an end-to-end two-layer UBCS non-vacuity
benchmark from *iFlow: Numerically Invertible Flows for Efficient Lossless Compression via a Uniform
Coder* (`arXiv:2111.00965v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00965.composeIFlow`, `composeIFlowUbcs`, `multiLayerLipError`,
  `iFlowMultiLayer_norm_error_bound_lip`, `iFlowMultiLayer_norm_error_bound_unitLip`,
  `iFlowMultiLayer_error_bound_uniform`, `iFlowMultiLayer_codelength_approx`,
  `iflowAuxBitsPerDim`, `lbbAuxBitsPerDim`, `iflowAuxBitsPerDim_lt_unsplit`,
  `iflowAuxBitsPerDim_default`, `iflowAuxBitsPerDim_lt_lbb`: multi-layer discrete bijections via
  `Analysis.composeEquivList`, Lipschitz and unit-Lipschitz telescoping error bounds, log-Jacobian
  codelength bounds, and $b$-split auxiliary bit analysis.
* `Papers.arxiv_2111_00965.directFlowCodelength`, `directFlowCodelength_eq`,
  `bitsBackDequantize`, `bitsBackRecoverInt`, `bitsBackRecoverNoise`, `bitsBackDequantizeEquiv`,
  `bitsBackEncode`, `bitsBackDecode`, `bitsBackUbcsEncode`, `bitsBackUbcsDecode`,
  `bitsBackUbcsForward`, `bitsBackUbcsInverse`, `bitsBackRawExpectedCodelength`,
  `bitsBackExpectedCodelength`, `bitsBackRawExpectedCodelength_eq`: direct flow codelength waste
  $+\,kd$, unconditional bits-back dequantization equivalence on `QuantizedVec k d`, Algorithm 4
  lossless round-trips, and $\delta = 2^{-kd}$ cancellation.
* `Papers.arxiv_2111_00965.endToEnd_twoLayer_bitsBack_ubcs_nonvacuous`: end-to-end 2-layer
  ($d = 2$, $k = 28$, $M = 4$, $K = 32$, $S = 2^{16}$) lossless bits-back + UBCS round-trip
  instantiating a data-dependent coupling MST layer and a $1 \times 1$ convolutional
  $\mathbf{P}\mathbf{L}\mathbf{\Lambda}\mathbf{U}$ MST layer on non-zero integer image pixels.

## Source correspondence

* Section 2.4 (`\label{sec:inv_model}`, lines 374–381) & Sections 4.1–4.2 (lines 557, 623):
  `composeIFlow` through `iflowAuxBitsPerDim_lt_lbb`.
* Section 2.5 (`\label{sec:inv_deq}`, Eq. (5), Algorithm 4 `\label{alg:compression}`, Eq. (6),
  lines 382–424): `directFlowCodelength` through `bitsBackRawExpectedCodelength_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00965

open scoped Matrix
open PaperLib

/-! ### 1. Multi-Layer Numerically Invertible Flows and Auxiliary Bit Splitting -/

/-- Underlying real vector in $\mathbb{R}^d$ associated with a $k$-quantized vector
$\bar{\mathbf{x}} \in (2^{-k}\mathbb{Z})^d$. -/
def quantizedVecToReal {k d : ℕ} (xBar : QuantizedVec k d) : Fin d → ℝ := fun i => (xBar i).1

@[simp, grind =]
theorem quantizedVecToReal_apply {k d : ℕ} (xBar : QuantizedVec k d) (i : Fin d) :
    quantizedVecToReal xBar i = (xBar i).1 := by rfl

theorem isQuantized_quantizedVecToReal {k d : ℕ} (xBar : QuantizedVec k d) (i : Fin d) :
    IsQuantized k (quantizedVecToReal xBar i) := (xBar i).2

/-- Multi-layer discrete iFlow $\bar{f} = \bar{f}_L \circ \dots \circ \bar{f}_1$ on
`QuantizedVec k d`, constructed via canonical `Analysis.composeEquivList`. -/
def composeIFlow (k d : ℕ) (layers : List (QuantizedVec k d ≃ QuantizedVec k d)) :
    QuantizedVec k d ≃ QuantizedVec k d :=
  Analysis.composeEquivList layers

/-- Multi-layer UBCS-stateful discrete iFlow on `QuantizedVec k d × UBCSState`, constructed via
canonical `Analysis.composeEquivList`. -/
def composeIFlowUbcs (k d : ℕ)
    (layers : List ((QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState))) :
    (QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState) :=
  Analysis.composeEquivList layers

theorem composeIFlow_def (k d : ℕ) (layers : List (QuantizedVec k d ≃ QuantizedVec k d)) :
    composeIFlow k d layers = Analysis.composeEquivList layers := by rfl

theorem composeIFlowUbcs_def (k d : ℕ)
    (layers : List ((QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState))) :
    composeIFlowUbcs k d layers = Analysis.composeEquivList layers := by rfl

/-- Reverse-order layerwise inverse decomposition $\bar{f}^{-1} = \bar{f}_1^{-1} \circ \dots \circ
\bar{f}_L^{-1}$ for `composeIFlow`. -/
theorem composeIFlow_symm_eq (k d : ℕ) (layers : List (QuantizedVec k d ≃ QuantizedVec k d)) :
    (composeIFlow k d layers).symm = composeIFlow k d (layers.reverse.map Equiv.symm) := by
  rw [composeIFlow_def, composeIFlow_def, Analysis.composeEquivList_symm_eq]

/-- Reverse-order layerwise inverse decomposition for `composeIFlowUbcs`. -/
theorem composeIFlowUbcs_symm_eq (k d : ℕ)
    (layers : List ((QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState))) :
    (composeIFlowUbcs k d layers).symm = composeIFlowUbcs k d (layers.reverse.map Equiv.symm) := by
  rw [composeIFlowUbcs_def, composeIFlowUbcs_def, Analysis.composeEquivList_symm_eq]

/-- Exact multi-layer round-trip $\bar{f}^{-1}(\bar{f}(\bar{\mathbf{x}})) = \bar{\mathbf{x}}$ for
`composeIFlow`. -/
theorem composeIFlow_symm_apply (k d : ℕ) (layers : List (QuantizedVec k d ≃ QuantizedVec k d))
    (xBar : QuantizedVec k d) :
    (composeIFlow k d layers).symm (composeIFlow k d layers xBar) = xBar :=
  Equiv.symm_apply_apply _ xBar

/-- Dual multi-layer round-trip $\bar{f}(\bar{f}^{-1}(\bar{\mathbf{z}})) = \bar{\mathbf{z}}$ for
`composeIFlow`. -/
theorem composeIFlow_apply_symm (k d : ℕ) (layers : List (QuantizedVec k d ≃ QuantizedVec k d))
    (zBar : QuantizedVec k d) :
    composeIFlow k d layers ((composeIFlow k d layers).symm zBar) = zBar :=
  Equiv.apply_symm_apply _ zBar

/-- Exact multi-layer round-trip for `composeIFlowUbcs`. -/
theorem composeIFlowUbcs_symm_apply (k d : ℕ)
    (layers : List ((QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState)))
    (p : QuantizedVec k d × UBCSState) :
    (composeIFlowUbcs k d layers).symm (composeIFlowUbcs k d layers p) = p :=
  Equiv.symm_apply_apply _ p

/-- Dual multi-layer round-trip for `composeIFlowUbcs`. -/
theorem composeIFlowUbcs_apply_symm (k d : ℕ)
    (layers : List ((QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState)))
    (q : QuantizedVec k d × UBCSState) :
    composeIFlowUbcs k d layers ((composeIFlowUbcs k d layers).symm q) = q :=
  Equiv.apply_symm_apply _ q

/-- Compatibility between `composeIFlow` and `composeFlowLayers` on underlying forward maps. -/
theorem composeIFlow_eq_composeFlowLayers (k d : ℕ)
    (layers : List (QuantizedVec k d ≃ QuantizedVec k d)) (xBar : QuantizedVec k d) :
    composeIFlow k d layers xBar = composeFlowLayers (layers.map Equiv.toFun) xBar := by
  rw [composeIFlow_def, composeFlowLayers_map_equiv]

/-- Accumulated discretization error $\sum_{l=1}^L \varepsilon_l \prod_{m=l+1}^L K_m$ across $L$
layers with single-layer error bounds `ε` and Lipschitz constants `Klip`. -/
def multiLayerLipError : List ℝ → List ℝ → ℝ
  | e :: es, _ :: ks => e * ks.prod + multiLayerLipError es ks
  | _, _ => 0

@[simp]
theorem multiLayerLipError_nil_left (ks : List ℝ) : multiLayerLipError [] ks = 0 := by rfl

@[simp]
theorem multiLayerLipError_cons (e : ℝ) (es : List ℝ) (k : ℝ) (ks : List ℝ) :
    multiLayerLipError (e :: es) (k :: ks) = e * ks.prod + multiLayerLipError es ks := by rfl

private theorem multiLayerLipError_replicate_one :
    ∀ ε : List ℝ, multiLayerLipError ε (List.replicate ε.length (1 : ℝ)) = ε.sum
  | [] => by simp
  | e :: es => by
    simp [List.replicate_succ, List.prod_replicate, multiLayerLipError_replicate_one es]

private theorem composeFlowLayers_lip {E : Type*} [SeminormedAddCommGroup E] :
    ∀ (gs : List (E → E)) (ks : List ℝ) (_hlen : gs.length = ks.length),
      (∀ i : ℕ, (hi : i < ks.length) → 0 ≤ ks[i]'hi) →
      (∀ i : ℕ, (hi : i < gs.length) → ∀ u v : E,
        ‖(gs[i]'hi) u - (gs[i]'hi) v‖ ≤ (ks[i]'(by omega)) * ‖u - v‖) →
      ∀ u v : E, ‖composeFlowLayers gs u - composeFlowLayers gs v‖ ≤ ks.prod * ‖u - v‖
  | [], [], _, _, _, u, v => by simp
  | g :: gs, k :: ks, hlen, hnn, hlip, u, v => by
    have hlen' : gs.length = ks.length := Nat.succ.inj hlen
    have hnn_tail : ∀ i : ℕ, (hi : i < ks.length) → 0 ≤ ks[i]'hi :=
      fun i hi => hnn (i + 1) (Nat.succ_lt_succ hi)
    have hlip_tail : ∀ i : ℕ, (hi : i < gs.length) → ∀ a b : E,
        ‖(gs[i]'hi) a - (gs[i]'hi) b‖ ≤ (ks[i]'(by omega)) * ‖a - b‖ :=
      fun i hi a b => hlip (i + 1) (Nat.succ_lt_succ hi) a b
    have hprod_nn : 0 ≤ ks.prod := List.prod_nonneg fun x hx => by
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩; exact hnn_tail i hi
    simp only [composeFlowLayers_cons, List.prod_cons]
    calc
      ‖composeFlowLayers gs (g u) - composeFlowLayers gs (g v)‖
        ≤ ks.prod * ‖g u - g v‖ :=
          composeFlowLayers_lip gs ks hlen' hnn_tail hlip_tail (g u) (g v)
      _ ≤ ks.prod * (k * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (hlip 0 (Nat.zero_lt_succ _) u v) hprod_nn
      _ = k * ks.prod * ‖u - v‖ := by ring
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h

/-- General Lipschitz multi-layer telescoping discretization error bound on any seminormed space
(including $\mathbb{R}^d$ under the $\ell_\infty$ norm and $\mathbb{R}$): if layer $l$ has
discretization error at most $\varepsilon_l$ and continuous Lipschitz constant $K_l \ge 0$, then
$\|\bar{f}(\bar{\mathbf{x}}) - f(\bar{\mathbf{x}})\| \le \sum_{l=1}^L \varepsilon_l \prod_{m>l}
K_m$. -/
theorem iFlowMultiLayer_norm_error_bound_lip {E : Type*} [SeminormedAddCommGroup E] :
    ∀ (fBar f : List (E → E)) (ε Klip : List ℝ) (x : E)
      (_h1 : fBar.length = f.length) (_h2 : f.length = ε.length) (_h3 : f.length = Klip.length),
      (∀ i : ℕ, (hi : i < Klip.length) → 0 ≤ Klip[i]'hi) →
      (∀ i : ℕ, (hi : i < f.length) → ∀ y : E,
        ‖(fBar[i]'(by omega)) y - (f[i]'hi) y‖ ≤ ε[i]'(by omega)) →
      (∀ i : ℕ, (hi : i < f.length) → ∀ u v : E,
        ‖(f[i]'hi) u - (f[i]'hi) v‖ ≤ (Klip[i]'(by omega)) * ‖u - v‖) →
      ‖composeFlowLayers fBar x - composeFlowLayers f x‖ ≤ multiLayerLipError ε Klip
  | [], [], [], [], _, _, _, _, _, _, _ => by simp
  | fb :: fbs, fc :: fcs, e :: es, k :: ks, x, h1, h2, h3, hnn, herr, hlip => by
    have h1' : fbs.length = fcs.length := Nat.succ.inj h1
    have h2' : fcs.length = es.length := Nat.succ.inj h2
    have h3' : fcs.length = ks.length := Nat.succ.inj h3
    have hnn_t : ∀ i : ℕ, (hi : i < ks.length) → 0 ≤ ks[i]'hi :=
      fun i hi => hnn (i + 1) (Nat.succ_lt_succ hi)
    have herr_t : ∀ i : ℕ, (hi : i < fcs.length) → ∀ y : E,
        ‖(fbs[i]'(by omega)) y - (fcs[i]'hi) y‖ ≤ es[i]'(by omega) :=
      fun i hi y => herr (i + 1) (Nat.succ_lt_succ hi) y
    have hlip_t : ∀ i : ℕ, (hi : i < fcs.length) → ∀ u v : E,
        ‖(fcs[i]'hi) u - (fcs[i]'hi) v‖ ≤ (ks[i]'(by omega)) * ‖u - v‖ :=
      fun i hi u v => hlip (i + 1) (Nat.succ_lt_succ hi) u v
    have ih := iFlowMultiLayer_norm_error_bound_lip fbs fcs es ks (fb x)
      h1' h2' h3' hnn_t herr_t hlip_t
    have hprod_nn : 0 ≤ ks.prod := List.prod_nonneg fun z hz => by
      rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩; exact hnn_t i hi
    have hstep := le_trans (composeFlowLayers_lip fcs ks h3' hnn_t hlip_t (fb x) (fc x))
      (mul_le_mul_of_nonneg_left (herr 0 (Nat.zero_lt_succ _) x) hprod_nn)
    simp only [composeFlowLayers_cons, multiLayerLipError_cons]
    calc
      ‖composeFlowLayers fbs (fb x) - composeFlowLayers fcs (fc x)‖
        = ‖(composeFlowLayers fbs (fb x) - composeFlowLayers fcs (fb x)) +
            (composeFlowLayers fcs (fb x) - composeFlowLayers fcs (fc x))‖ := by abel_nf
      _ ≤ ‖composeFlowLayers fbs (fb x) - composeFlowLayers fcs (fb x)‖ +
            ‖composeFlowLayers fcs (fb x) - composeFlowLayers fcs (fc x)‖ := norm_add_le _ _
      _ ≤ multiLayerLipError es ks + ks.prod * e := add_le_add ih hstep
      _ = e * ks.prod + multiLayerLipError es ks := by ring
  | [], _ :: _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _, _, _, _ => by simp at h
  | _, _ :: _, [], _, _, _, h, _, _, _, _ => by simp at h
  | _, [], _ :: _, _, _, _, h, _, _, _, _ => by simp at h
  | _, _ :: _, _, [], _, _, _, h, _, _, _ => by simp at h
  | _, [], _, _ :: _, _, _, _, h, _, _, _ => by simp at h

/-- Unit-Lipschitz multi-layer telescoping error bound
$\|\bar{f}(\bar{\mathbf{x}}) - f(\bar{\mathbf{x}})\| \le \sum_{l=1}^L \varepsilon_l$. -/
theorem iFlowMultiLayer_norm_error_bound_unitLip {E : Type*} [SeminormedAddCommGroup E]
    (fBar f : List (E → E)) (ε : List ℝ) (x : E)
    (hlen1 : fBar.length = f.length) (hlen2 : f.length = ε.length)
    (herr : ∀ i : ℕ, (hi : i < f.length) → ∀ y : E,
      ‖(fBar[i]'(by omega)) y - (f[i]'hi) y‖ ≤ ε[i]'(by omega))
    (hlip : ∀ i : ℕ, (hi : i < f.length) → ∀ u v : E,
      ‖(f[i]'hi) u - (f[i]'hi) v‖ ≤ ‖u - v‖) :
    ‖composeFlowLayers fBar x - composeFlowLayers f x‖ ≤ ε.sum := by
  have h := iFlowMultiLayer_norm_error_bound_lip fBar f ε (List.replicate ε.length 1) x
    hlen1 hlen2 (by simp [hlen2]) (fun i hi => by simp [List.getElem_replicate])
    herr (fun i hi u v => by simpa [List.getElem_replicate] using hlip i hi u v)
  rwa [multiLayerLipError_replicate_one] at h

/-- Multi-layer $O(L S^{-1}, L 2^{-k}, L 2^{-2h})$ discretization error bound on $\mathbb{R}^d$,
giving both $\ell_\infty$-norm and coordinatewise bounds. -/
theorem iFlowMultiLayer_error_bound_uniform {d : ℕ} (k h S : ℕ) (C1 C2 C3 : ℝ)
    (fBar f : List ((Fin d → ℝ) → (Fin d → ℝ))) (x : Fin d → ℝ) (hlen : fBar.length = f.length)
    (herr : ∀ i : ℕ, (hi : i < f.length) → ∀ y : Fin d → ℝ,
      ‖(fBar[i]'(by omega)) y - (f[i]'hi) y‖ ≤
        C1 / (S : ℝ) + C2 / (2 : ℝ) ^ k + C3 / (2 : ℝ) ^ (2 * h))
    (hlip : ∀ i : ℕ, (hi : i < f.length) → ∀ u v : Fin d → ℝ,
      ‖(f[i]'hi) u - (f[i]'hi) v‖ ≤ ‖u - v‖) :
    let B := C1 / (S : ℝ) + C2 / (2 : ℝ) ^ k + C3 / (2 : ℝ) ^ (2 * h)
    ‖composeFlowLayers fBar x - composeFlowLayers f x‖ ≤ (f.length : ℝ) * B ∧
      ∀ j : Fin d, |composeFlowLayers fBar x j - composeFlowLayers f x j| ≤
        (f.length : ℝ) * B := by
  intro B
  have hnorm : ‖composeFlowLayers fBar x - composeFlowLayers f x‖ ≤ (f.length : ℝ) * B := by
    have hb := iFlowMultiLayer_norm_error_bound_unitLip fBar f (List.replicate f.length B) x
      hlen (List.length_replicate).symm
      (fun i hi y => by simpa [List.getElem_replicate] using herr i hi y) hlip
    simpa [List.sum_replicate, nsmul_eq_mul] using hb
  refine ⟨hnorm, fun j => ?_⟩
  have hj : |composeFlowLayers fBar x j - composeFlowLayers f x j| ≤
      ‖composeFlowLayers fBar x - composeFlowLayers f x‖ := by
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (composeFlowLayers fBar x - composeFlowLayers f x) j
  exact le_trans hj hnorm

/-- Multi-layer codelength approximation bound: if each layer's codelength $L_{f_l}$ approximates
$-\log_2 |\det J_{f_l}(\bar{\mathbf{y}}_{l-1})|$ within $\delta_l$, then $\sum_{l=1}^L L_{f_l}$
approximates $-\sum_{l=1}^L \log_2 |\det J_{f_l}(\bar{\mathbf{y}}_{l-1})|$ within
$\sum_{l=1}^L \delta_l$. -/
theorem iFlowMultiLayer_codelength_approx {L : ℕ} (layerCodelength logAbsDetJ δ : Fin L → ℝ)
    (hApprox : ∀ l : Fin L, |layerCodelength l - (-logAbsDetJ l)| ≤ δ l) :
    |(∑ l : Fin L, layerCodelength l) - (-∑ l : Fin L, logAbsDetJ l)| ≤ ∑ l : Fin L, δ l := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ => hApprox l)

/-- Auxiliary bits per dimension $k + \frac{1}{b} \log_2 S$ required by iFlow when $d$-dimensional
data is partitioned into $b$ sequential splits for MST. -/
noncomputable def iflowAuxBitsPerDim (k b S : ℕ) : ℝ :=
  (k : ℝ) + (1 / (b : ℝ)) * Real.logb 2 (S : ℝ)

/-- Auxiliary bits per dimension $2k + \log_2 \sigma$ required by Local Bits-Back (LBB). -/
noncomputable def lbbAuxBitsPerDim (k : ℕ) (σ : ℝ) : ℝ :=
  2 * (k : ℝ) + Real.logb 2 σ

theorem iflowAuxBitsPerDim_def (k b S : ℕ) :
    iflowAuxBitsPerDim k b S = (k : ℝ) + (1 / (b : ℝ)) * Real.logb 2 (S : ℝ) := by rfl

theorem lbbAuxBitsPerDim_def (k : ℕ) (σ : ℝ) :
    lbbAuxBitsPerDim k σ = 2 * (k : ℝ) + Real.logb 2 σ := by rfl

/-- Partitioning into $b > 1$ splits strictly reduces MST auxiliary bits per dimension for
$S > 1$. -/
theorem iflowAuxBitsPerDim_lt_unsplit (k : ℕ) {b S : ℕ} (hb : 1 < b) (hS : 1 < S) :
    iflowAuxBitsPerDim k b S < iflowAuxBitsPerDim k 1 S := by
  rw [iflowAuxBitsPerDim_def, iflowAuxBitsPerDim_def]
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlog : 0 < Real.logb 2 (S : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hS)
  linarith [mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt zero_lt_one hbR) hlog]

/-- Under default hyperparameters $k = 28$, $b = 4$, $S = 2^{16}$, `iflowAuxBitsPerDim` equals $32$
bits per dimension. -/
theorem iflowAuxBitsPerDim_default : iflowAuxBitsPerDim defaultK 4 defaultS = 32 := by
  rw [iflowAuxBitsPerDim_def, defaultK_def, defaultS_def]
  have hS : ((2 ^ 16 : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
  rw [hS, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num

/-- Auxiliary bit savings of iFlow over LBB whenever $\frac{1}{b}\log_2 S < k + \log_2 \sigma$. -/
theorem iflowAuxBitsPerDim_lt_lbb {k b S : ℕ} {σ : ℝ}
    (h : (1 / (b : ℝ)) * Real.logb 2 (S : ℝ) < (k : ℝ) + Real.logb 2 σ) :
    iflowAuxBitsPerDim k b S < lbbAuxBitsPerDim k σ := by
  rw [iflowAuxBitsPerDim_def, lbbAuxBitsPerDim_def]; linarith

/-! ### 2. Lossless Compression with Flows via Bits-Back Dequantization -/

/-- Direct flow codelength $-\log_2(p_Z(\bar{\mathbf{z}})\delta) -
\sum_{l=1}^L \log_2 |\det J_{f_l}(\bar{\mathbf{y}}_{l-1})|$ without bits-back dequantization. -/
noncomputable def directFlowCodelength (k d : ℕ) (pZ : ℝ) (logAbsDetJ : List ℝ) : ℝ :=
  -Real.logb 2 (quantProbMass k d pZ) - logAbsDetJ.sum

theorem directFlowCodelength_def (k d : ℕ) (pZ : ℝ) (logAbsDetJ : List ℝ) :
    directFlowCodelength k d pZ logAbsDetJ =
      -Real.logb 2 (quantProbMass k d pZ) - logAbsDetJ.sum := by rfl

/-- Direct flow codelength identity (Eq. (5)): when $\log_2 p_X(\bar{\mathbf{x}}) =
\mathrm{flowLogDensity}\, p_Z\, \mathrm{logAbsDetJ}$, the direct codelength equals
$-\log_2(p_X(\bar{\mathbf{x}})\delta) = -\log_2 p_X(\bar{\mathbf{x}}) + kd$. -/
theorem directFlowCodelength_eq (k d : ℕ) {pX pZ : ℝ} (hpX : 0 < pX) (hpZ : 0 < pZ)
    (logAbsDetJ : List ℝ) (hFlow : Real.logb 2 pX = flowLogDensity pZ logAbsDetJ) :
    directFlowCodelength k d pZ logAbsDetJ = quantTheoreticalCodelength k d pX ∧
      directFlowCodelength k d pZ logAbsDetJ = -Real.logb 2 pX + (k * d : ℝ) := by
  have h1 : directFlowCodelength k d pZ logAbsDetJ = -Real.logb 2 pX + (k * d : ℝ) := by
    rw [directFlowCodelength_def, ← quantTheoreticalCodelength_def,
      quantTheoreticalCodelength_eq k d hpZ, hFlow, flowLogDensity_def]; ring
  rw [h1, quantTheoreticalCodelength_eq k d hpX]; exact ⟨rfl, rfl⟩

/-- Bits-back dequantization map $\bar{\mathbf{x}} = \mathbf{x}^\circ + \bar{\mathbf{u}}$ on the
concrete $k$-quantized carriers `(Fin d → ℤ)` and `QuantizedUnitCube k d`. -/
def bitsBackDequantize {k d : ℕ} (x0 : Fin d → ℤ) (uBar : QuantizedUnitCube k d) :
    QuantizedVec k d :=
  fun i => ⟨(x0 i : ℝ) + (uBar i).1, isQuantized_add (isQuantized_intCast k (x0 i)) (uBar i).2.1⟩

/-- Coordinatewise floor recovery $\mathbf{x}^\circ = \lfloor \bar{\mathbf{x}} \rfloor$ from a
$k$-quantized vector `QuantizedVec k d`. -/
noncomputable def bitsBackRecoverInt {k d : ℕ} (xBar : QuantizedVec k d) : Fin d → ℤ :=
  fun i => ⌊(xBar i).1⌋

/-- Coordinatewise fractional-part recovery $\bar{\mathbf{u}} = \bar{\mathbf{x}} -
\lfloor \bar{\mathbf{x}} \rfloor \in ([0, 1) \cap 2^{-k}\mathbb{Z})^d$. -/
noncomputable def bitsBackRecoverNoise {k d : ℕ} (xBar : QuantizedVec k d) :
    QuantizedUnitCube k d :=
  fun i =>
    ⟨(xBar i).1 - (⌊(xBar i).1⌋ : ℝ),
      isQuantized_sub (xBar i).2 (isQuantized_intCast k ⌊(xBar i).1⌋),
      sub_nonneg.mpr (Int.floor_le (xBar i).1),
      sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (xBar i).1)⟩

@[simp, grind =]
theorem bitsBackDequantize_coe {k d : ℕ} (x0 : Fin d → ℤ) (uBar : QuantizedUnitCube k d)
    (i : Fin d) : (bitsBackDequantize x0 uBar i).1 = (x0 i : ℝ) + (uBar i).1 := by rfl

/-- Taking the coordinatewise floor of $\mathbf{x}^\circ + \bar{\mathbf{u}}$ recovers
$\mathbf{x}^\circ \in \mathbb{Z}^d$ unconditionally for all $\bar{\mathbf{u}} \in
\mathrm{QuantizedUnitCube}\, k\, d$. -/
@[simp, grind =]
theorem bitsBackRecoverInt_bitsBackDequantize {k d : ℕ} (x0 : Fin d → ℤ)
    (uBar : QuantizedUnitCube k d) :
    bitsBackRecoverInt (bitsBackDequantize x0 uBar) = x0 := by
  ext i; simp only [bitsBackRecoverInt, bitsBackDequantize_coe]; rw [Int.floor_eq_iff]
  exact ⟨by linarith [(uBar i).2.2.1], by linarith [(uBar i).2.2.2]⟩

/-- Taking the fractional part of $\mathbf{x}^\circ + \bar{\mathbf{u}}$ recovers
$\bar{\mathbf{u}} \in \mathrm{QuantizedUnitCube}\, k\, d$ unconditionally. -/
@[simp, grind =]
theorem bitsBackRecoverNoise_bitsBackDequantize {k d : ℕ} (x0 : Fin d → ℤ)
    (uBar : QuantizedUnitCube k d) :
    bitsBackRecoverNoise (bitsBackDequantize x0 uBar) = uBar := by
  have hInt := congrFun (bitsBackRecoverInt_bitsBackDequantize x0 uBar)
  ext i; change (x0 i : ℝ) + (uBar i).1 - (bitsBackRecoverInt (bitsBackDequantize x0 uBar) i : ℝ) =
    (uBar i).1
  rw [hInt i]; ring

/-- Re-adding `bitsBackRecoverInt` and `bitsBackRecoverNoise` reconstructs any `xBar :
QuantizedVec k d`. -/
@[simp, grind =]
theorem bitsBackDequantize_recover {k d : ℕ} (xBar : QuantizedVec k d) :
    bitsBackDequantize (bitsBackRecoverInt xBar) (bitsBackRecoverNoise xBar) = xBar := by
  ext i; change (⌊(xBar i).1⌋ : ℝ) + ((xBar i).1 - (⌊(xBar i).1⌋ : ℝ)) = (xBar i).1; ring

/-- Canonical unconditional bijection between integer data plus $k$-quantized unit-cube noise
`(Fin d → ℤ) × QuantizedUnitCube k d` and $k$-quantized real vectors `QuantizedVec k d`. -/
noncomputable def bitsBackDequantizeEquiv (k d : ℕ) :
    (Fin d → ℤ) × QuantizedUnitCube k d ≃ QuantizedVec k d where
  toFun p := bitsBackDequantize p.1 p.2
  invFun xBar := (bitsBackRecoverInt xBar, bitsBackRecoverNoise xBar)
  left_inv p := Prod.ext (bitsBackRecoverInt_bitsBackDequantize p.1 p.2)
    (bitsBackRecoverNoise_bitsBackDequantize p.1 p.2)
  right_inv xBar := bitsBackDequantize_recover xBar

@[simp, grind =]
theorem bitsBackDequantizeEquiv_apply (k d : ℕ) (x0 : Fin d → ℤ) (uBar : QuantizedUnitCube k d) :
    bitsBackDequantizeEquiv k d (x0, uBar) = bitsBackDequantize x0 uBar := by rfl

@[simp, grind =]
theorem bitsBackDequantizeEquiv_symm_apply (k d : ℕ) (xBar : QuantizedVec k d) :
    (bitsBackDequantizeEquiv k d).symm xBar =
      (bitsBackRecoverInt xBar, bitsBackRecoverNoise xBar) := by rfl

/-- Algorithm 4 encoder on `QuantizedVec k d` and `QuantizedUnitCube k d`: maps integer data
$\mathbf{x}^\circ$ and decoded prior noise
$\bar{\bm{\epsilon}} \in ([0, 1) \cap 2^{-k}\mathbb{Z})^d$ to
$\bar{\mathbf{z}} = \bar{f}(\mathbf{x}^\circ + \bar{g}(\bar{\bm{\epsilon}}; \mathbf{x}^\circ))$. -/
def bitsBackEncode {k d : ℕ} (f : QuantizedVec k d ≃ QuantizedVec k d)
    (g : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (x0 : Fin d → ℤ) (epsBar : QuantizedUnitCube k d) : QuantizedVec k d :=
  f (bitsBackDequantize x0 (g x0 epsBar))

/-- Algorithm 4 decoder on `QuantizedVec k d` and `QuantizedUnitCube k d`: applies $\bar{f}^{-1}$,
splits $\bar{\mathbf{x}}$ into $\mathbf{x}^\circ = \lfloor \bar{\mathbf{x}} \rfloor$ and
$\bar{\mathbf{u}} = \bar{\mathbf{x}} - \mathbf{x}^\circ$, and applies
$\bar{g}^{-1}(\bar{\mathbf{u}}; \mathbf{x}^\circ)$. -/
noncomputable def bitsBackDecode {k d : ℕ} (f : QuantizedVec k d ≃ QuantizedVec k d)
    (g : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (zBar : QuantizedVec k d) : (Fin d → ℤ) × QuantizedUnitCube k d :=
  let xBar := f.symm zBar
  let x0 := bitsBackRecoverInt xBar
  (x0, (g x0).symm (bitsBackRecoverNoise xBar))

theorem bitsBackEncode_def {k d : ℕ} (f : QuantizedVec k d ≃ QuantizedVec k d)
    (g : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (x0 : Fin d → ℤ) (epsBar : QuantizedUnitCube k d) :
    bitsBackEncode f g x0 epsBar = f (bitsBackDequantize x0 (g x0 epsBar)) := by rfl

theorem bitsBackDecode_def {k d : ℕ} (f : QuantizedVec k d ≃ QuantizedVec k d)
    (g : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (zBar : QuantizedVec k d) :
    bitsBackDecode f g zBar =
      let xBar := f.symm zBar
      let x0 := bitsBackRecoverInt xBar
      (x0, (g x0).symm (bitsBackRecoverNoise xBar)) := by rfl

/-- Exact unconditional lossless round-trip for Algorithm 4 (`bitsBackDecode` $\circ$
`bitsBackEncode`). -/
@[simp, grind =]
theorem bitsBackDecode_bitsBackEncode {k d : ℕ} (f : QuantizedVec k d ≃ QuantizedVec k d)
    (g : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (x0 : Fin d → ℤ) (epsBar : QuantizedUnitCube k d) :
    bitsBackDecode f g (bitsBackEncode f g x0 epsBar) = (x0, epsBar) := by
  simp [bitsBackDecode, bitsBackEncode]

/-- Dual surjectivity round-trip for Algorithm 4 (`bitsBackEncode` $\circ$ `bitsBackDecode`). -/
@[simp, grind =]
theorem bitsBackEncode_bitsBackDecode {k d : ℕ} (f : QuantizedVec k d ≃ QuantizedVec k d)
    (g : (Fin d → ℤ) → QuantizedUnitCube k d ≃ QuantizedUnitCube k d)
    (zBar : QuantizedVec k d) :
    bitsBackEncode f g (bitsBackDecode f g zBar).1 (bitsBackDecode f g zBar).2 = zBar := by
  simp [bitsBackDecode, bitsBackEncode]

/-- UBCS-stateful Algorithm 4 encoder threading `UBCSState` across the conditional dequantizer
`gUbcs` and main multi-layer flow `fUbcs`. -/
def bitsBackUbcsEncode {k d : ℕ}
    (fUbcs : (QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState))
    (gUbcs : (Fin d → ℤ) →
      (QuantizedUnitCube k d × UBCSState) ≃ (QuantizedUnitCube k d × UBCSState))
    (x0 : Fin d → ℤ) (epsBar : QuantizedUnitCube k d) (st0 : UBCSState) :
    QuantizedVec k d × UBCSState :=
  let (uBar, st1) := gUbcs x0 (epsBar, st0)
  fUbcs (bitsBackDequantize x0 uBar, st1)

/-- UBCS-stateful Algorithm 4 decoder recovering `(x0, epsBar, st0)` from `(zBar, stFinal)`. -/
noncomputable def bitsBackUbcsDecode {k d : ℕ}
    (fUbcs : (QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState))
    (gUbcs : (Fin d → ℤ) →
      (QuantizedUnitCube k d × UBCSState) ≃ (QuantizedUnitCube k d × UBCSState))
    (zst : QuantizedVec k d × UBCSState) :
    (Fin d → ℤ) × QuantizedUnitCube k d × UBCSState :=
  let (xBar, st1) := fUbcs.symm zst
  let x0 := bitsBackRecoverInt xBar
  let (epsBar, st0) := (gUbcs x0).symm (bitsBackRecoverNoise xBar, st1)
  (x0, epsBar, st0)

/-- Exact round-trip recovery for `bitsBackUbcsDecode` $\circ$ `bitsBackUbcsEncode`. -/
@[simp, grind =]
theorem bitsBackUbcsDecode_bitsBackUbcsEncode {k d : ℕ}
    (fUbcs : (QuantizedVec k d × UBCSState) ≃ (QuantizedVec k d × UBCSState))
    (gUbcs : (Fin d → ℤ) →
      (QuantizedUnitCube k d × UBCSState) ≃ (QuantizedUnitCube k d × UBCSState))
    (x0 : Fin d → ℤ) (epsBar : QuantizedUnitCube k d) (st0 : UBCSState) :
    bitsBackUbcsDecode fUbcs gUbcs (bitsBackUbcsEncode fUbcs gUbcs x0 epsBar st0) =
      (x0, epsBar, st0) := by
  simp [bitsBackUbcsDecode, bitsBackUbcsEncode]

/-- Concrete UBCS-coupled bits-back forward pipeline acting directly on `(Fin d → ℝ) × UBCSState`
flow layers (whose invertibility holds on well-formed `UBCSState`s with non-empty bitstreams). -/
def bitsBackUbcsForward {k d : ℕ}
    (fFwd : (Fin d → ℝ) → UBCSState → (Fin d → ℝ) × UBCSState)
    (gFwd : (Fin d → ℤ) → QuantizedUnitCube k d → UBCSState → QuantizedUnitCube k d × UBCSState)
    (x0 : Fin d → ℤ) (epsBar : QuantizedUnitCube k d) (st0 : UBCSState) :
    (Fin d → ℝ) × UBCSState :=
  let (uBar, st1) := gFwd x0 epsBar st0
  fFwd (quantizedVecToReal (bitsBackDequantize x0 uBar)) st1

/-- Concrete UBCS-coupled bits-back inverse pipeline recovering `(x0, epsBar, st0)` via floor and
fractional-part splitting on $k$-quantized outputs. -/
noncomputable def bitsBackUbcsInverse {k d : ℕ}
    (fInv : (Fin d → ℝ) → UBCSState → (Fin d → ℝ) × UBCSState)
    (gInv : (Fin d → ℤ) → QuantizedUnitCube k d → UBCSState → QuantizedUnitCube k d × UBCSState)
    (zBar : Fin d → ℝ) (stF : UBCSState) :
    (Fin d → ℤ) × QuantizedUnitCube k d × UBCSState :=
  let (xRaw, st1) := fInv zBar stF
  let xQ : QuantizedVec k d := fun i => ⟨quantize k (xRaw i), isQuantized_quantize k (xRaw i)⟩
  let x0 := bitsBackRecoverInt xQ
  let (epsBar, st0) := gInv x0 (bitsBackRecoverNoise xQ) st1
  (x0, epsBar, st0)

/-- Exact round-trip theorem for `bitsBackUbcsForward` and `bitsBackUbcsInverse` on well-formed
UBCS states. -/
theorem bitsBackUbcsInverse_bitsBackUbcsForward {k d : ℕ}
    (fFwd fInv : (Fin d → ℝ) → UBCSState → (Fin d → ℝ) × UBCSState)
    (gFwd gInv : (Fin d → ℤ) → QuantizedUnitCube k d → UBCSState →
      QuantizedUnitCube k d × UBCSState)
    (x0 : Fin d → ℤ) (epsBar : QuantizedUnitCube k d) (st0 : UBCSState)
    (hf : let (uBar, st1) := gFwd x0 epsBar st0
          let xVec := quantizedVecToReal (bitsBackDequantize x0 uBar)
          fInv (fFwd xVec st1).1 (fFwd xVec st1).2 = (xVec, st1))
    (hg : let (uBar, st1) := gFwd x0 epsBar st0; gInv x0 uBar st1 = (epsBar, st0)) :
    bitsBackUbcsInverse fInv gInv (bitsBackUbcsForward fFwd gFwd x0 epsBar st0).1
      (bitsBackUbcsForward fFwd gFwd x0 epsBar st0).2 = (x0, epsBar, st0) := by
  dsimp only [bitsBackUbcsForward, bitsBackUbcsInverse] at hf hg ⊢
  rw [hf]; dsimp only
  have hq : (fun i => (⟨quantize k (quantizedVecToReal
      (bitsBackDequantize x0 (gFwd x0 epsBar st0).1) i),
      isQuantized_quantize k _⟩ : QuantizedReal k)) =
      bitsBackDequantize x0 (gFwd x0 epsBar st0).1 := by
    ext i; exact quantize_eq_self_of_isQuantized (bitsBackDequantize x0 (gFwd x0 epsBar st0).1 i).2
  rw [hq, bitsBackRecoverInt_bitsBackDequantize, bitsBackRecoverNoise_bitsBackDequantize, hg]

private theorem bitsBackPointwiseCodelength_delta_cancel {q p δ : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hδ : 0 < δ) :
    Real.logb 2 (q * δ) - Real.logb 2 (p * δ) = Real.logb 2 q - Real.logb 2 p := by
  rw [Real.logb_mul (ne_of_gt hq) (ne_of_gt hδ), Real.logb_mul (ne_of_gt hp) (ne_of_gt hδ)]; ring

/-- Unsimplified expected codelength (first line of Eq. (6)) summing over the concrete finite type
`QuantizedUnitCube k d` with bin volume $\delta = 2^{-kd}$. -/
noncomputable def bitsBackRawExpectedCodelength (k d : ℕ) (x0 : Fin d → ℤ)
    (q : QuantizedUnitCube k d → ℝ) (p : QuantizedVec k d → ℝ) : ℝ :=
  ∑ u : QuantizedUnitCube k d, quantProbMass k d (q u) *
    (Real.logb 2 (quantProbMass k d (q u)) -
      Real.logb 2 (quantProbMass k d (p (bitsBackDequantize x0 u))))

/-- Expected net codelength $\mathbb{E}_{q(\bar{\mathbf{u}}\mid\mathbf{x}^\circ)}[\log_2
q(\bar{\mathbf{u}}\mid\mathbf{x}^\circ) - \log_2 p(\mathbf{x}^\circ + \bar{\mathbf{u}})]$ (second
line of Eq. (6)) over `QuantizedUnitCube k d`. -/
noncomputable def bitsBackExpectedCodelength (k d : ℕ) (x0 : Fin d → ℤ)
    (q : QuantizedUnitCube k d → ℝ) (p : QuantizedVec k d → ℝ) : ℝ :=
  ∑ u : QuantizedUnitCube k d, quantProbMass k d (q u) *
    (Real.logb 2 (q u) - Real.logb 2 (p (bitsBackDequantize x0 u)))

theorem bitsBackExpectedCodelength_def (k d : ℕ) (x0 : Fin d → ℤ)
    (q : QuantizedUnitCube k d → ℝ) (p : QuantizedVec k d → ℝ) :
    bitsBackExpectedCodelength k d x0 q p =
      ∑ u : QuantizedUnitCube k d, quantProbMass k d (q u) *
        (Real.logb 2 (q u) - Real.logb 2 (p (bitsBackDequantize x0 u))) := by rfl

/-- Exact $\delta = 2^{-kd}$ cancellation in bits-back dequantization (Eq. (6)):
`bitsBackRawExpectedCodelength` equals `bitsBackExpectedCodelength` without any $+kd$ overhead. -/
theorem bitsBackRawExpectedCodelength_eq (k d : ℕ) (x0 : Fin d → ℤ)
    {q : QuantizedUnitCube k d → ℝ} {p : QuantizedVec k d → ℝ}
    (hq : ∀ u, 0 < q u) (hp : ∀ u, 0 < p (bitsBackDequantize x0 u)) :
    bitsBackRawExpectedCodelength k d x0 q p = bitsBackExpectedCodelength k d x0 q p := by
  unfold bitsBackRawExpectedCodelength bitsBackExpectedCodelength
  refine Finset.sum_congr rfl fun u _ => congrArg (quantProbMass k d (q u) * ·) ?_
  rw [quantProbMass_def, quantProbMass_def]
  exact bitsBackPointwiseCodelength_delta_cancel (hq u) (hp u) (quantBinVolume_pos k d)

/-! ### 3. End-to-End Two-Layer Intended-Domain Non-Vacuity Theorem -/

/-- Data-dependent scale numerator $R_i(\bar{\mathbf{x}})$ for the 2-channel coupling MST benchmark
layer ($R_0 = 2^{16}$, $R_1(\bar{\mathbf{x}}) = 98304$ if $\bar{x}_0 \ge 100$ else $81920$). -/
noncomputable def benchmarkArR : Fin 2 → (Fin 2 → ℝ) → ℕ
  | ⟨0, _⟩, _ => 65536
  | ⟨1, _⟩, x => if 100 ≤ x 0 then 98304 else 81920

/-- Constant scale denominator $S_i = 2^{16} = 65536$ for the 2-channel coupling MST benchmark. -/
def benchmarkArS : Fin 2 → (Fin 2 → ℝ) → ℕ := fun _ _ => 65536

/-- Prefix-masking proof `Analysis.DependsOnlyOnPrefix i.1 (benchmarkArR i)`. -/
theorem benchmarkArR_prefix (i : Fin 2) : Analysis.DependsOnlyOnPrefix i.1 (benchmarkArR i) := by
  fin_cases i
  · exact Analysis.dependsOnlyOnPrefix_const 0 65536
  · rw [Analysis.dependsOnlyOnPrefix_iff]
    intro x y h; dsimp [benchmarkArR]; rw [h 0 (by decide)]

/-- Prefix-masking proof `Analysis.DependsOnlyOnPrefix i.1 (benchmarkArS i)`. -/
theorem benchmarkArS_prefix (i : Fin 2) : Analysis.DependsOnlyOnPrefix i.1 (benchmarkArS i) :=
  Analysis.dependsOnlyOnPrefix_const i.1 65536

/-- Non-trivial $2 \times 2$ unit lower-triangular factor $\mathbf{L}$ in the benchmark $1 \times 1$
convolution. -/
noncomputable def benchmarkConvL : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; (1 / 2 : ℝ), 1]

/-- Non-trivial $2 \times 2$ unit upper-triangular factor $\mathbf{U}$ in the benchmark $1 \times 1$
convolution. -/
noncomputable def benchmarkConvU : Matrix (Fin 2) (Fin 2) ℝ := !![1, (-1 / 4 : ℝ); 0, 1]

/-- End-to-end 2-layer intended-domain non-vacuity theorem at default iFlow hyperparameters
$(k, M, K, S) = (28, 4, 32, 2^{16})$ on $2$-channel pixel data $\mathbf{x}^\circ = [120, 45]$,
non-zero $28$-bit dequantization noise $\bar{\mathbf{u}} = [1/4, 5/8]$, and an explicit UBCS state:
composing (1) bits-back dequantization $\bar{\mathbf{x}} = \mathbf{x}^\circ + \bar{\mathbf{u}}$,
(2) a data-dependent coupling MST+UBCS layer `arMstUbcsLayer`, and (3) a non-trivial $1 \times 1$
convolutional $\mathbf{P}\mathbf{L}\mathbf{\Lambda}\mathbf{U}$ MST+UBCS layer `conv1x1UbcsForward`
preserves the $28$-precision grid across all layers and recovers $(\mathbf{x}^\circ,
\bar{\mathbf{u}}, \mathrm{st}_0)$ identically under `bitsBackUbcsInverse`. -/
theorem endToEnd_twoLayer_bitsBack_ubcs_nonvacuous :
    let x0 : Fin 2 → ℤ := ![120, 45]
    let uBar : QuantizedUnitCube 28 2 := fun i =>
      if i = 0 then
        ⟨dequantizeInt 28 (2 ^ 26 : ℤ), isQuantized_dequantizeInt 28 _,
          by rw [dequantizeInt_def]; positivity,
          by rw [dequantizeInt_def, div_lt_one (by positivity)]; norm_num⟩
      else
        ⟨dequantizeInt 28 (5 * 2 ^ 25 : ℤ), isQuantized_dequantizeInt 28 _,
          by rw [dequantizeInt_def]; positivity,
          by rw [dequantizeInt_def, div_lt_one (by positivity)]; norm_num⟩
    let st0 : UBCSState := ⟨2 ^ 4 + 7, [12345, 67890, 24680, 13579]⟩
    let layer1 := arMstUbcsLayer 4 32 28 benchmarkArR benchmarkArS
      benchmarkArR_prefix benchmarkArS_prefix
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let Rconv : Fin 2 → ℕ := ![81920, 98304]
    let Sconv : Fin 2 → ℕ := ![65536, 65536]
    let fFwd : (Fin 2 → ℝ) → UBCSState → (Fin 2 → ℝ) × UBCSState := fun x st =>
      let (y, st1) := arFlowUbcsForward layer1 x st
      conv1x1UbcsForward 4 32 28 σ benchmarkConvL benchmarkConvU Rconv Sconv y st1
    let fInv : (Fin 2 → ℝ) → UBCSState → (Fin 2 → ℝ) × UBCSState := fun z st =>
      let (y, st1) := conv1x1UbcsInverse 4 32 28 σ benchmarkConvL benchmarkConvU Rconv Sconv z st
      arFlowUbcsInverse layer1 y st1
    let gId : (Fin 2 → ℤ) → QuantizedUnitCube 28 2 → UBCSState →
        QuantizedUnitCube 28 2 × UBCSState := fun _ e st => (e, st)
    x0 0 ≠ 0 ∧ (uBar 0).1 ≠ 0 ∧ σ ≠ 1 ∧
      benchmarkConvL.IsUnitLowerTriangular ∧ benchmarkConvU.IsUpperUnitriangular ∧
      (∀ i : Fin 2, IsQuantized 28 ((bitsBackUbcsForward fFwd gId x0 uBar st0).1 i)) ∧
      bitsBackUbcsInverse fInv gId (bitsBackUbcsForward fFwd gId x0 uBar st0).1
        (bitsBackUbcsForward fFwd gId x0 uBar st0).2 = (x0, uBar, st0) := by
  intro x0 uBar st0 layer1 σ Rconv Sconv fFwd fInv gId
  have hL : benchmarkConvL.IsUnitLowerTriangular :=
    ⟨fun i j hij => by
       rw [OrderDual.toDual_lt_toDual] at hij
       fin_cases i <;> fin_cases j <;> simp [benchmarkConvL] at hij ⊢,
     fun i => by fin_cases i <;> rfl⟩
  have hU : benchmarkConvU.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def _).mpr
    ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp [benchmarkConvU] at hij ⊢,
     fun i => by fin_cases i <;> rfl⟩
  have hx0_ne : x0 0 ≠ 0 := by decide
  have hu0_ne : (uBar 0).1 ≠ 0 := by
    change dequantizeInt 28 (2 ^ 26 : ℤ) ≠ 0; rw [dequantizeInt_def]; positivity
  have hσ_ne : σ ≠ 1 := by
    intro h; have := Equiv.Perm.ext_iff.mp h 0; revert this; decide
  let xVec := quantizedVecToReal (bitsBackDequantize x0 uBar)
  have hxQ : ∀ i : Fin 2, IsQuantized 28 (xVec i) := isQuantized_quantizedVecToReal _
  have hArR_lo : ∀ i : Fin 2, 1 ≤ benchmarkArR i xVec := by
    intro i; fin_cases i
    · decide
    · dsimp [benchmarkArR]; split_ifs <;> omega
  have hArR_hi : ∀ i : Fin 2, benchmarkArR i xVec < 2 ^ 32 := by
    intro i; fin_cases i
    · decide
    · dsimp [benchmarkArR]; split_ifs <;> omega
  have hArS_lo : ∀ i : Fin 2, 1 ≤ benchmarkArS i xVec := fun _ => by dsimp [benchmarkArS]; omega
  have hArS_hi : ∀ i : Fin 2, benchmarkArS i xVec < 2 ^ 32 :=
    fun _ => by dsimp [benchmarkArS]; omega
  have hc_lo : 2 ^ 4 ≤ st0.c := by decide
  have hc_hi : st0.c < 2 ^ (4 + 32) := by decide
  have hbs_w : ∀ w ∈ st0.bs, w < 2 ^ 32 := by intro w hw; simp [st0] at hw; omega
  have hbs_len : 4 ≤ st0.bs.length := by decide
  have hst1 := arMstUbcsLayer_forward_state_inv 4 32 28 benchmarkArR benchmarkArS
    benchmarkArR_prefix benchmarkArS_prefix xVec st0
    hArR_lo hArR_hi hArS_lo hArS_hi hc_lo hc_hi hbs_w (by omega)
  have hyQ : ∀ i : Fin 2, IsQuantized 28 ((arFlowUbcsForward layer1 xVec st0).1 i) :=
    isQuantized_arMstUbcsLayer_forward 4 32 28 benchmarkArR benchmarkArS
      benchmarkArR_prefix benchmarkArS_prefix xVec st0
  have hRc_lo : ∀ i : Fin 2, 1 ≤ Rconv i := fun i => by fin_cases i <;> decide
  have hRc_hi : ∀ i : Fin 2, Rconv i < 2 ^ 32 := fun i => by fin_cases i <;> decide
  have hSc_lo : ∀ i : Fin 2, 1 ≤ Sconv i := fun i => by fin_cases i <;> decide
  have hSc_hi : ∀ i : Fin 2, Sconv i < 2 ^ 32 := fun i => by fin_cases i <;> decide
  have hlen1 : 2 ≤ (arFlowUbcsForward layer1 xVec st0).2.bs.length := by
    dsimp only [layer1] at *; have := hst1.2.2.2; omega
  have hconv_rt := conv1x1UbcsInverse_conv1x1UbcsForward 4 32 28 σ benchmarkConvL benchmarkConvU
    Rconv Sconv (arFlowUbcsForward layer1 xVec st0).1 (arFlowUbcsForward layer1 xVec st0).2
    hyQ hRc_lo hRc_hi hSc_lo hSc_hi hst1.1 hst1.2.1 hst1.2.2.1 hlen1
  have har_rt := arFlowUbcsInverse_arFlowUbcsForward_arMstUbcsLayer 4 32 28
    benchmarkArR benchmarkArS benchmarkArR_prefix benchmarkArS_prefix xVec st0
    hxQ hArR_lo hArR_hi hArS_lo hArS_hi hc_lo hc_hi hbs_w (by omega)
  refine ⟨hx0_ne, hu0_ne, hσ_ne, hL, hU, fun i => ?_, ?_⟩
  · exact isQuantized_conv1x1UbcsForward 4 32 28 σ benchmarkConvL benchmarkConvU Rconv Sconv _ _ i
  · refine bitsBackUbcsInverse_bitsBackUbcsForward fFwd fInv gId gId x0 uBar st0 ?_ rfl
    dsimp only [fFwd, fInv, gId]
    rw [hconv_rt, har_rt]

end Papers.arxiv_2111_00965
