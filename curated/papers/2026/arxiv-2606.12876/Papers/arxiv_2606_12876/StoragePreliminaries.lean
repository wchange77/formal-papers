module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Model Storage Footprint and Average Bits per Parameter

Storage bit counts for codebooks, discrete codes, per-output scales, the multi-codebook average
bits per parameter formula (Appendix C, Equation (2) `eq:avg_bits`), and the Llama-2-70B
`mlp.gate_proj` benchmark from *Multi-Bitwidth Quantization for LLMs Using Additive Codebooks*
(`arXiv:2606.12876v2`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_12876

/-! ### 5. Model Storage Size, Average Bits per Parameter, and Llama-2-70B Benchmark -/

section ModelStorageSize

/-- Storage cost in bits of `M` codebooks of group size `g` and `2 ^ B` codewords stored in 16-bit
floating point: $g \cdot M \cdot 2^B \cdot 16$. -/
@[expose]
def codebookBits (g M B : ℕ) : ℝ := (g : ℝ) * (M : ℝ) * (2 ^ B : ℝ) * 16
/-- Discrete code storage cost in bits for `M` additive codebooks of `B`-bit indices across
$d_{\mathrm{out}} \cdot (d_{\mathrm{in}} / g)$ groups:
$d_{\mathrm{out}} \cdot (d_{\mathrm{in}} / g) \cdot M \cdot B$. -/
@[expose]
def codeBitsMultiCodebook (d_out d_in g M B : ℕ) : ℝ :=
  (d_out : ℝ) * ((d_in : ℝ) / (g : ℝ)) * (M : ℝ) * (B : ℝ)
/-- Storage cost in bits of per-output-channel 16-bit scale factors: $16 d_{\mathrm{out}}$. -/
@[expose]
def scaleBits (d_out : ℕ) : ℝ := (d_out : ℝ) * 16

/-- Average bits per parameter $\bar{b}$ for an $M$-codebook AQLM / Drop-by-Drop layer:
$(16 g M 2^B + d_{\mathrm{out}} (d_{\mathrm{in}} / g) M B + 16 d_{\mathrm{out}}) /
(d_{\mathrm{out}} d_{\mathrm{in}})$. -/
@[expose]
def avgBitsPerParam (d_out d_in g M B : ℕ) : ℝ :=
  (16 * (g : ℝ) * (M : ℝ) * (2 ^ B : ℝ) +
    (d_out : ℝ) * ((d_in : ℝ) / (g : ℝ)) * (M : ℝ) * (B : ℝ) +
    16 * (d_out : ℝ)) / ((d_out : ℝ) * (d_in : ℝ))
/-- The average bits per parameter equals the sum of `codebookBits`,
`codeBitsMultiCodebook`, and `scaleBits` divided by $d_{\mathrm{out}} d_{\mathrm{in}}$. -/
theorem avgBitsPerParam_eq_total_div (d_out d_in g M B : ℕ) :
    avgBitsPerParam d_out d_in g M B =
      (codebookBits g M B + codeBitsMultiCodebook d_out d_in g M B + scaleBits d_out) /
        ((d_out : ℝ) * (d_in : ℝ)) := by
  unfold avgBitsPerParam codebookBits codeBitsMultiCodebook scaleBits; ring

/-- Rate-plus-overhead decomposition of `avgBitsPerParam`: for nonzero dimensions $d_{\mathrm{out}},
d_{\mathrm{in}}, g \ne 0$, the average bits per parameter decomposes into the dominant code rate
$M B / g$ plus the codebook and scale memory overhead
$(16 g M 2^B + 16 d_{\mathrm{out}}) / (d_{\mathrm{out}} d_{\mathrm{in}})$. -/
theorem avgBitsPerParam_eq_rate_add_overhead {d_out d_in g : ℕ} (M B : ℕ)
    (hd_out : d_out ≠ 0) (hd_in : d_in ≠ 0) (hg : g ≠ 0) :
    avgBitsPerParam d_out d_in g M B = ((M : ℝ) * (B : ℝ)) / (g : ℝ) +
      (16 * (g : ℝ) * (M : ℝ) * (2 ^ B : ℝ) + 16 * (d_out : ℝ)) /
        ((d_out : ℝ) * (d_in : ℝ)) := by
  have hd_out' : (d_out : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_out
  have hd_in' : (d_in : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_in
  have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  unfold avgBitsPerParam; field_simp; ring
/-- When the codebook index bitwidth equals the group size ($B = g \ne 0$), the dominant code rate
in `avgBitsPerParam` is exactly $M$ bits per parameter. -/
theorem avgBitsPerParam_eq_numCodebooks_add_overhead {d_out d_in g : ℕ} (M : ℕ)
    (hd_out : d_out ≠ 0) (hd_in : d_in ≠ 0) (hg : g ≠ 0) :
    avgBitsPerParam d_out d_in g M g = (M : ℝ) +
      (16 * (g : ℝ) * (M : ℝ) * (2 ^ g : ℝ) + 16 * (d_out : ℝ)) /
        ((d_out : ℝ) * (d_in : ℝ)) := by
  have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  rw [avgBitsPerParam_eq_rate_add_overhead M g hd_out hd_in hg, mul_div_cancel_right₀ _ hg']

/-- Exact evaluation of `avgBitsPerParam` on the Llama-2-70B `mlp.gate_proj` benchmark
($d_{\mathrm{out}} = 28672$, $d_{\mathrm{in}} = 8192$, $g = 8$, $M = 2$, $B = 8$): it evaluates to
$897 / 448 \approx 2.00223$. -/
theorem avgBitsPerParam_llama2_70b :
    avgBitsPerParam 28672 8192 8 2 8 = 897 / 448 := by
  unfold avgBitsPerParam; norm_num
/-- On the Llama-2-70B `mlp.gate_proj` benchmark, `avgBitsPerParam` rounds to $2.002$ within
$3 \times 10^{-4} < 10^{-3}$. -/
theorem abs_avgBitsPerParam_llama2_70b_sub_two_point_002 :
    |avgBitsPerParam 28672 8192 8 2 8 - (2002 / 1000 : ℝ)| < 1 / 1000 := by
  rw [avgBitsPerParam_llama2_70b]; norm_num

end ModelStorageSize

end Papers.arxiv_2606_12876
