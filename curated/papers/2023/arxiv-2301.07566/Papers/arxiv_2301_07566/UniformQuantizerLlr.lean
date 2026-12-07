module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, Evgeny Belyaev, Peter
   Trifonov, "Distributed Video Coding Based on Polar Codes", arXiv:2301.07566 (v1),
   https://arxiv.org/abs/2301.07566v1, DOI: https://doi.org/10.1109/LCOMM.2023.3237285. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07566.IntegerDctLlr

/-!
# Uniform Scalar Quantizer LLRs for Integer DCT Bands

This module formalizes the $2^\mu$-level uniform scalar quantizer for the $(0, 0)$ integer discrete
cosine transform (DCT) band, packages it as a canonical `Quantizer ℤ μ`, and establishes the exact
closed-form piecewise-linear integer formulas for the sub-bin minimum distance difference
$R(b_0^{l-1} \mid s_i)$ and proposed max-log LLR $L(b_0^{l-1} \mid s_i)$, together with the
separated-interval distance difference theorem for AC DCT bands. All results use standard Lean
axioms and canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2301_07566.uniformBinaryLabel`,
  `Papers.arxiv_2301_07566.sum_uniformBinaryLabel_mul_two_pow`, and
  `Papers.arxiv_2301_07566.prefixBinaryValue`: big-endian $\mu$-bit binary label
  $\mathcal{L}^{(j)} : \mathrm{Fin}\,\mu \to \mathbb{F}_2$ and binary value reconstruction.
* `Papers.arxiv_2301_07566.dcQuantizerIndex`,
  `Papers.arxiv_2301_07566.dcUniformQuantizer`, and
  `Papers.arxiv_2301_07566.dcUniformQuantizerObj`: $2^\mu$-level uniform scalar quantizer for
  the $(0, 0)$ DCT band packaged as `Quantizer ℤ μ`.
* `Papers.arxiv_2301_07566.dcBandRange`, `Papers.arxiv_2301_07566.prefixScaleGamma`,
  `Papers.arxiv_2301_07566.prefixOffsetA`,
  `Papers.arxiv_2301_07566.discretePrefixCell_dcUniformQuantizer_zero`, and
  `Papers.arxiv_2301_07566.discretePrefixCell_dcUniformQuantizer_one`: integer range
  $[0, 2^\beta)$, scale $\gamma = \beta - l - 1$, prefix offset
  $a = 2^\gamma \sum_{j=0}^{l-1} b_j 2^{l - j}$, and exact sub-bin interval characterizations.
* `Papers.arxiv_2301_07566.intervalMinDistInt`,
  `Papers.arxiv_2301_07566.setMinDist_Ico_int`, and
  `Papers.arxiv_2301_07566.setMinDist_sub_setMinDist_Ico_eq`: integer minimum $L^1$ distance
  to finite integer intervals and separated-interval difference formula for AC DCT bands.
* `Papers.arxiv_2301_07566.closedFormDistDiff`,
  `Papers.arxiv_2301_07566.subbinDistDiff_dcUniformQuantizer_eq_closedFormDistDiff`, and
  `Papers.arxiv_2301_07566.proposedLlr_dcUniformQuantizer_eq_mul_closedFormDistDiff`:
  closed-form piecewise-linear integer evaluation of $R(b_0^{l-1} \mid s_i)$ and
  $L(b_0^{l-1} \mid s_i)$ on the $(0, 0)$ DCT band.

## Source correspondence

* Section III-B uniform scalar quantizer and closed-form integer evaluation
  (`polardvc.tex:53-64`, Eq. (6)): `uniformBinaryLabel`,
  `sum_uniformBinaryLabel_mul_two_pow`, `dcUniformQuantizer`, `dcUniformQuantizerObj`,
  `dcBandRange`, `prefixScaleGamma`, `prefixOffsetA`,
  `discretePrefixCell_dcUniformQuantizer_zero`, `discretePrefixCell_dcUniformQuantizer_one`,
  `closedFormDistDiff`, `subbinDistDiff_dcUniformQuantizer_eq_closedFormDistDiff`,
  `proposedLlr_dcUniformQuantizer_eq_mul_closedFormDistDiff`, `setMinDist_sub_setMinDist_Ico_eq`.
-/

public section

namespace Papers.arxiv_2301_07566

/-! ### Big-Endian Binary Labels and Prefix Values -/

/-- The big-endian $\mu$-bit binary label
$\mathcal{L}^{(j)} : \mathrm{Fin}\,\mu \to \mathbb{F}_2$ of quantization level $j$, whose $k$-th
bit has positional weight $2^{\mu - k - 1}$. -/
def uniformBinaryLabel (μ j : ℕ) (k : Fin μ) : ZMod 2 :=
  ((j / 2 ^ (μ - k.val - 1)) % 2 : ℕ)

/-- Definitional expansion of `uniformBinaryLabel`. -/
theorem uniformBinaryLabel_def (μ j : ℕ) (k : Fin μ) :
    uniformBinaryLabel μ j k = ((j / 2 ^ (μ - k.val - 1)) % 2 : ℕ) := by rfl

/-- Evaluating the underlying natural number bit `(uniformBinaryLabel μ j k).val`. -/
@[simp, grind =]
theorem val_uniformBinaryLabel (μ j : ℕ) (k : Fin μ) :
    (uniformBinaryLabel μ j k).val = (j / 2 ^ (μ - k.val - 1)) % 2 := by
  rw [uniformBinaryLabel_def]
  exact ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))

/-- On cast-successor bit positions of a $(\mu + 1)$-bit label, `uniformBinaryLabel (μ + 1) j`
coincides with `uniformBinaryLabel μ (j / 2)`. -/
@[simp, grind =]
theorem uniformBinaryLabel_succ_castSucc (μ j : ℕ) (k : Fin μ) :
    uniformBinaryLabel (μ + 1) j k.castSucc = uniformBinaryLabel μ (j / 2) k := by
  apply ZMod.val_injective 2
  simp only [val_uniformBinaryLabel, Fin.val_castSucc]
  have hpow : 2 ^ (μ + 1 - k.val - 1) = 2 * 2 ^ (μ - k.val - 1) := by
    have hk : μ + 1 - k.val - 1 = (μ - k.val - 1) + 1 := by omega
    rw [hk, pow_succ']
  rw [hpow, Nat.div_div_eq_div_mul]

/-- The final bit of `uniformBinaryLabel (μ + 1) j` is the least significant bit $j \bmod 2$. -/
theorem val_uniformBinaryLabel_succ_last (μ j : ℕ) :
    (uniformBinaryLabel (μ + 1) j (Fin.last μ)).val = j % 2 := by simp [val_uniformBinaryLabel]

/-- Binary expansion identity $\sum_{k=0}^{\mu-1} \mathcal{L}^{(j)}_k 2^{\mu - k - 1} = j$ for every
quantization index $j < 2^\mu$. -/
theorem sum_uniformBinaryLabel_mul_two_pow (μ : ℕ) {j : ℕ} (hj : j < 2 ^ μ) :
    (∑ k : Fin μ, (uniformBinaryLabel μ j k).val * 2 ^ (μ - k.val - 1)) = j := by
  induction μ generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    simp [hj0]
  | succ μ ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum :
        (∑ k : Fin μ,
          (uniformBinaryLabel (μ + 1) j k.castSucc).val * 2 ^ (μ + 1 - k.castSucc.val - 1)) =
        (∑ k : Fin μ,
          (uniformBinaryLabel μ (j / 2) k).val * 2 ^ (μ - k.val - 1)) * 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [uniformBinaryLabel_succ_castSucc, Fin.val_castSucc]
      have hk : μ + 1 - k.val - 1 = (μ - k.val - 1) + 1 := by omega
      rw [hk, pow_succ, mul_assoc]
    rw [hsum, ih (Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by simpa [pow_succ] using hj)),
      val_uniformBinaryLabel_succ_last]
    have hlast : μ + 1 - (Fin.last μ).val - 1 = 0 := by simp
    rw [hlast, pow_zero, mul_one]; omega

/-- The big-endian natural number value $\sum_{k=0}^{l-1} b_k 2^{l - k - 1}$ of an $l$-bit prefix
$b : \mathrm{Fin}\,l \to \mathbb{F}_2$. -/
def prefixBinaryValue {l : ℕ} (b : Fin l → ZMod 2) : ℕ :=
  ∑ k : Fin l, (b k).val * 2 ^ (l - k.val - 1)

/-- Definitional expansion of `prefixBinaryValue`. -/
theorem prefixBinaryValue_def {l : ℕ} (b : Fin l → ZMod 2) :
    prefixBinaryValue b = ∑ k : Fin l, (b k).val * 2 ^ (l - k.val - 1) := by rfl

/-- At length $l = 0$, the binary value of the empty prefix is $0$. -/
@[simp, grind =]
theorem prefixBinaryValue_zero (b : Fin 0 → ZMod 2) : prefixBinaryValue b = 0 := by
  simp [prefixBinaryValue]

/-- Appending a bit via `extendPrefix` doubles the prefix binary value and adds the new bit. -/
@[simp, grind =]
theorem prefixBinaryValue_extendPrefix {l : ℕ} (b : Fin l → ZMod 2) (bit : ZMod 2) :
    prefixBinaryValue (extendPrefix b bit) = 2 * prefixBinaryValue b + bit.val := by
  rw [prefixBinaryValue_def, prefixBinaryValue_def, Fin.sum_univ_castSucc, mul_comm 2,
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [extendPrefix_castSucc, Fin.val_castSucc]
    have hk : l + 1 - k.val - 1 = (l - k.val - 1) + 1 := by omega
    rw [hk, pow_succ, mul_assoc]
  · simp

/-- The binary value of any $l$-bit vector is strictly less than $2^l$. -/
theorem prefixBinaryValue_lt_two_pow {l : ℕ} (b : Fin l → ZMod 2) :
    prefixBinaryValue b < 2 ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hb : b = extendPrefix (fun k : Fin l ↦ b k.castSucc) (b (Fin.last l)) := by
      ext k; cases k using Fin.lastCases <;> simp
    rw [hb, prefixBinaryValue_extendPrefix, pow_succ']
    have h1 := ih (fun k : Fin l ↦ b k.castSucc)
    have h2 : (b (Fin.last l)).val < 2 := ZMod.val_lt _
    omega

/-- Reconstructing the big-endian label of `prefixBinaryValue b` recovers $b$ at every position. -/
@[simp, grind =]
theorem uniformBinaryLabel_prefixBinaryValue {l : ℕ} (b : Fin l → ZMod 2) (k : Fin l) :
    uniformBinaryLabel l (prefixBinaryValue b) k = b k := by
  induction l with
  | zero => exact Fin.elim0 k
  | succ l ih =>
    have hb : b = extendPrefix (fun i : Fin l ↦ b i.castSucc) (b (Fin.last l)) := by
      ext i; cases i using Fin.lastCases <;> simp
    have hdiv : prefixBinaryValue b / 2 = prefixBinaryValue (fun i : Fin l ↦ b i.castSucc) := by
      conv_lhs => rw [hb, prefixBinaryValue_extendPrefix]
      have hlt : (b (Fin.last l)).val < 2 := ZMod.val_lt _
      omega
    have hmod : prefixBinaryValue b % 2 = (b (Fin.last l)).val := by
      conv_lhs => rw [hb, prefixBinaryValue_extendPrefix]
      have hlt : (b (Fin.last l)).val < 2 := ZMod.val_lt _
      omega
    cases k using Fin.lastCases with
    | last => apply ZMod.val_injective 2; rw [val_uniformBinaryLabel_succ_last, hmod]
    | cast i => rw [uniformBinaryLabel_succ_castSucc, hdiv, ih (fun m : Fin l ↦ b m.castSucc) i]

/-- For $l \le \mu$, the first $l$ bits of `uniformBinaryLabel μ j` coincide with
`uniformBinaryLabel l (j / 2 ^ (μ - l))`. -/
theorem uniformBinaryLabel_prefix_eq {μ l : ℕ} (hl : l ≤ μ) (j : ℕ) (k : Fin l) :
    uniformBinaryLabel μ j ⟨k.val, by omega⟩ =
      uniformBinaryLabel l (j / 2 ^ (μ - l)) k := by
  apply ZMod.val_injective 2
  simp only [val_uniformBinaryLabel]
  have hpow : 2 ^ (μ - k.val - 1) = 2 ^ (μ - l) * 2 ^ (l - k.val - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, Nat.div_div_eq_div_mul]

/-- For $j < 2^\mu$ and $l \le \mu$, the first $l$ bits of `uniformBinaryLabel μ j` agree with $b$
if and only if $j / 2^{\mu - l} = \mathrm{prefixBinaryValue}(b)$. -/
theorem forall_uniformBinaryLabel_eq_iff {μ l : ℕ} (hl : l ≤ μ) {j : ℕ} (hj : j < 2 ^ μ)
    (b : Fin l → ZMod 2) :
    (∀ k : Fin l, uniformBinaryLabel μ j ⟨k.val, by omega⟩ = b k) ↔
      j / 2 ^ (μ - l) = prefixBinaryValue b := by
  have hjdiv : j / 2 ^ (μ - l) < 2 ^ l := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    have hpow : 2 ^ l * 2 ^ (μ - l) = 2 ^ μ := by rw [← pow_add]; congr 1; omega
    rwa [hpow]
  constructor
  · intro h
    rw [← sum_uniformBinaryLabel_mul_two_pow l hjdiv, prefixBinaryValue_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← uniformBinaryLabel_prefix_eq hl j k, h k]
  · intro h k
    rw [uniformBinaryLabel_prefix_eq hl j k, h, uniformBinaryLabel_prefixBinaryValue]

/-- The starting quantization index $\sum_{k=0}^{l-1} b_k 2^{\mu - k - 1} =
\mathrm{prefixBinaryValue}(b) \cdot 2^{\mu - l}$ of the contiguous index block matching an
$l$-bit prefix $b$ in a $2^\mu$-level uniform quantizer. -/
def prefixIndexStart (μ : ℕ) {l : ℕ} (b : Fin l → ZMod 2) : ℕ :=
  prefixBinaryValue b * 2 ^ (μ - l)

/-- Definitional expansion of `prefixIndexStart`. -/
@[simp, grind =]
theorem prefixIndexStart_def (μ : ℕ) {l : ℕ} (b : Fin l → ZMod 2) :
    prefixIndexStart μ b = prefixBinaryValue b * 2 ^ (μ - l) := by rfl

/-- For $l + 1 \le \mu$, index $j < 2^\mu$, prefix $b : \mathrm{Fin}\,l \to \mathbb{F}_2$,
and bit $c : \mathbb{F}_2$, the first $l + 1$ bits of `uniformBinaryLabel μ j` match
`extendPrefix b c` if and only if $j$ lies in the contiguous index interval
$[\mathrm{prefixIndexStart}(\mu, b) + c \cdot 2^{\mu - l - 1},
\mathrm{prefixIndexStart}(\mu, b) + (c + 1) \cdot 2^{\mu - l - 1})$. -/
theorem forall_uniformBinaryLabel_extendPrefix_iff {μ l : ℕ} (hl : l + 1 ≤ μ) {j : ℕ}
    (hj : j < 2 ^ μ) (b : Fin l → ZMod 2) (c : ZMod 2) :
    (∀ k : Fin (l + 1), uniformBinaryLabel μ j ⟨k.val, by omega⟩ = extendPrefix b c k) ↔
      prefixIndexStart μ b + c.val * 2 ^ (μ - l - 1) ≤ j ∧
        j < prefixIndexStart μ b + (c.val + 1) * 2 ^ (μ - l - 1) := by
  rw [forall_uniformBinaryLabel_eq_iff hl hj (extendPrefix b c), prefixBinaryValue_extendPrefix]
  have hsub : μ - (l + 1) = μ - l - 1 := by omega
  have hpow : 2 ^ (μ - l) = 2 * 2 ^ (μ - l - 1) := by
    have h1 : μ - l = (μ - l - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  rw [hsub, prefixIndexStart_def, hpow]
  have hpos : 0 < 2 ^ (μ - l - 1) := Nat.pow_pos (by decide)
  constructor
  · intro hq
    have hlo : (2 * prefixBinaryValue b + c.val) * 2 ^ (μ - l - 1) ≤ j :=
      (Nat.le_div_iff_mul_le hpos).mp hq.symm.le
    have hhi : j < (2 * prefixBinaryValue b + c.val + 1) * 2 ^ (μ - l - 1) :=
      (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by nlinarith))
    · exact (Nat.le_div_iff_mul_le hpos).mpr (by nlinarith)

/-! ### Uniform Scalar Quantizer for the $(0, 0)$ DCT Band -/

/-- The $2^\mu$-level uniform scalar quantizer bin index for the $(0, 0)$ DCT band with step size
$2^{\beta - \mu}$ and thresholds $A_j = (j + 1) 2^{\beta - \mu}$ for $j \in [2^\mu]$. -/
def dcQuantizerIndex (β μ : ℕ) (x : ℤ) : ℕ :=
  min (x.toNat / 2 ^ (β - μ)) (2 ^ μ - 1)

/-- Definitional expansion of `dcQuantizerIndex`. -/
theorem dcQuantizerIndex_def (β μ : ℕ) (x : ℤ) :
    dcQuantizerIndex β μ x = min (x.toNat / 2 ^ (β - μ)) (2 ^ μ - 1) := by rfl

/-- The quantization bin index `dcQuantizerIndex β μ x` is always strictly less than $2^\mu$. -/
theorem dcQuantizerIndex_lt_two_pow (β μ : ℕ) (x : ℤ) : dcQuantizerIndex β μ x < 2 ^ μ := by
  rw [dcQuantizerIndex_def]
  have hpos : 0 < 2 ^ μ := Nat.pow_pos (by decide)
  omega

/-- On the $(0, 0)$ DCT band range $0 \le x < 2^\beta$ (with $\mu \le \beta$), `dcQuantizerIndex`
is given by integer division $x.\mathrm{toNat} / 2^{\beta - \mu}$. -/
@[simp, grind =]
theorem dcQuantizerIndex_of_mem_Ico {β μ : ℕ} (hμβ : μ ≤ β) {x : ℤ} (hx0 : 0 ≤ x)
    (hx1 : x < (2 : ℤ) ^ β) : dcQuantizerIndex β μ x = x.toNat / 2 ^ (β - μ) := by
  rw [dcQuantizerIndex_def]
  have hlt : x.toNat < 2 ^ β := by
    have : (x.toNat : ℤ) < ((2 ^ β : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hx0]; simpa using hx1
    exact Int.ofNat_lt.mp this
  have hdiv : x.toNat / 2 ^ (β - μ) < 2 ^ μ := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    have hpow : 2 ^ μ * 2 ^ (β - μ) = 2 ^ β := by rw [← pow_add]; congr 1; omega
    rwa [hpow]
  omega

/-- The $2^\mu$-level uniform scalar quantizer
$Q : \mathbb{Z} \to (\mathrm{Fin}\,\mu \to \mathbb{F}_2)$ for the $(0, 0)$ DCT band, mapping each
integer $x$ to $\mathcal{L}^{(\mathrm{dcQuantizerIndex}(\beta, \mu, x))}$. -/
def dcUniformQuantizer (β μ : ℕ) (x : ℤ) : Fin μ → ZMod 2 :=
  uniformBinaryLabel μ (dcQuantizerIndex β μ x)

/-- Definitional expansion of `dcUniformQuantizer`. -/
@[simp, grind =]
theorem dcUniformQuantizer_def (β μ : ℕ) (x : ℤ) :
    dcUniformQuantizer β μ x = uniformBinaryLabel μ (dcQuantizerIndex β μ x) := by rfl

/-- The $2^\mu$-level uniform scalar quantizer for the $(0, 0)$ DCT band packaged as a
`Quantizer ℤ μ`. -/
def dcUniformQuantizerObj (β μ : ℕ) : Quantizer ℤ μ where
  levels := 2 ^ μ
  quantize := dcUniformQuantizer β μ
  levels_le_two_pow := le_rfl
  ncard_range_le_levels := by
    calc
      (Set.range (dcUniformQuantizer β μ)).ncard
        ≤ (Set.univ : Set (Fin μ → ZMod 2)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Nat.card (Fin μ → ZMod 2) := Set.ncard_univ _
      _ = 2 ^ μ := by rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_fin]

/-- The level count of `dcUniformQuantizerObj β μ` is $2^\mu$. -/
@[simp, grind =]
theorem dcUniformQuantizerObj_levels (β μ : ℕ) : (dcUniformQuantizerObj β μ).levels = 2 ^ μ := by
  rfl

/-- The underlying quantization map of `dcUniformQuantizerObj β μ` is `dcUniformQuantizer β μ`. -/
@[simp, grind =]
theorem dcUniformQuantizerObj_quantize (β μ : ℕ) :
    (dcUniformQuantizerObj β μ).quantize = dcUniformQuantizer β μ := by rfl

/-- Below the first threshold $A_0 = 2^{\beta - \mu}$, `dcUniformQuantizer` gives
$\mathcal{L}^{(0)}$. -/
theorem dcUniformQuantizer_of_lt_first_threshold (β μ : ℕ) {x : ℤ}
    (hx : x < (2 : ℤ) ^ (β - μ)) : dcUniformQuantizer β μ x = uniformBinaryLabel μ 0 := by
  rw [dcUniformQuantizer_def, dcQuantizerIndex_def]
  have hdiv : x.toNat / 2 ^ (β - μ) = 0 := by
    apply Nat.div_eq_of_lt
    by_cases h0 : x < 0
    · rw [Int.toNat_of_nonpos h0.le]; exact Nat.pow_pos (by decide)
    · push Not at h0
      have : (x.toNat : ℤ) < ((2 ^ (β - μ) : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0]; simpa using hx
      exact Int.ofNat_lt.mp this
  simp [hdiv]

/-- For any bin $j < 2^\mu$ and $j \cdot 2^{\beta - \mu} \le x < (j + 1) 2^{\beta - \mu}$,
`dcUniformQuantizer` assigns label $\mathcal{L}^{(j)}$. -/
theorem dcUniformQuantizer_of_mem_bin (β μ : ℕ) {j : ℕ} (hj : j < 2 ^ μ) {x : ℤ}
    (hlo : (j : ℤ) * (2 : ℤ) ^ (β - μ) ≤ x)
    (hhi : x < ((j : ℤ) + 1) * (2 : ℤ) ^ (β - μ)) :
    dcUniformQuantizer β μ x = uniformBinaryLabel μ j := by
  rw [dcUniformQuantizer_def, dcQuantizerIndex_def]
  have hx0 : 0 ≤ x := le_trans (mul_nonneg (Nat.cast_nonneg j) (by positivity)) hlo
  have hloNat : j * 2 ^ (β - μ) ≤ x.toNat := by
    have : ((j * 2 ^ (β - μ) : ℕ) : ℤ) ≤ (x.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hx0]; simpa using hlo
    exact Int.ofNat_le.mp this
  have hhiNat : x.toNat < (j + 1) * 2 ^ (β - μ) := by
    have : (x.toNat : ℤ) < (((j + 1) * 2 ^ (β - μ) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hx0]; simpa using hhi
    exact Int.ofNat_lt.mp this
  have hdiv : x.toNat / 2 ^ (β - μ) = j := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hhiNat)
    · exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr hloNat
  have hmin : min j (2 ^ μ - 1) = j := by omega
  rw [hdiv, hmin]

/-- Above the final finite threshold $A_{2^\mu - 2} = (2^\mu - 1) 2^{\beta - \mu}$,
`dcUniformQuantizer` assigns the maximum label $\mathcal{L}^{(2^\mu - 1)}$. -/
theorem dcUniformQuantizer_of_ge_last_threshold (β μ : ℕ) {x : ℤ}
    (hx : ((2 ^ μ - 1 : ℕ) : ℤ) * (2 : ℤ) ^ (β - μ) ≤ x) :
    dcUniformQuantizer β μ x = uniformBinaryLabel μ (2 ^ μ - 1) := by
  rw [dcUniformQuantizer_def, dcQuantizerIndex_def]
  have hx0 : 0 ≤ x := le_trans (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hx
  have hloNat : (2 ^ μ - 1) * 2 ^ (β - μ) ≤ x.toNat := by
    have : (((2 ^ μ - 1) * 2 ^ (β - μ) : ℕ) : ℤ) ≤ (x.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hx0]; simpa using hx
    exact Int.ofNat_le.mp this
  have hdiv : 2 ^ μ - 1 ≤ x.toNat / 2 ^ (β - μ) :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr hloNat
  rw [Nat.min_eq_right hdiv]

/-! ### Prefix Cell Intervals and Closed-Form Piecewise-Linear LLR Evaluation -/

/-- The integer range $\mathcal{I} = [0, 2^\beta) \cap \mathbb{Z}$ of the $(0, 0)$ DCT band. -/
def dcBandRange (β : ℕ) : Finset ℤ := Finset.Ico 0 ((2 : ℤ) ^ β)

/-- Definitional expansion of `dcBandRange`. -/
theorem dcBandRange_def (β : ℕ) : dcBandRange β = Finset.Ico 0 ((2 : ℤ) ^ β) := by rfl

/-- Membership in `dcBandRange β` holds if and only if $0 \le x < 2^\beta$. -/
@[simp, grind =]
theorem mem_dcBandRange_iff (β : ℕ) (x : ℤ) :
    x ∈ dcBandRange β ↔ 0 ≤ x ∧ x < (2 : ℤ) ^ β :=
  Finset.mem_Ico

/-- The $(0, 0)$ DCT band range `dcBandRange β` is nonempty for every $\beta$. -/
theorem dcBandRange_nonempty (β : ℕ) : (dcBandRange β).Nonempty :=
  ⟨0, (mem_dcBandRange_iff β 0).mpr ⟨le_rfl, by positivity⟩⟩

/-- The exponent scale parameter $\gamma = \beta - l - 1$ at bitplane decoding level $l$. -/
def prefixScaleGamma (β l : ℕ) : ℕ := β - l - 1

/-- Definitional expansion of `prefixScaleGamma`. -/
@[simp, grind =]
theorem prefixScaleGamma_def (β l : ℕ) : prefixScaleGamma β l = β - l - 1 := by rfl

/-- The integer prefix interval offset $a = 2^\gamma \cdot \sum_{j=0}^{l-1} b_j \cdot 2^{l - j}$
for an $l$-bit prefix $b_0^{l-1}$ at bitplane level $l$ with $\gamma = \beta - l - 1$. -/
def prefixOffsetA (β : ℕ) {l : ℕ} (b : Fin l → ZMod 2) : ℤ :=
  (2 : ℤ) ^ prefixScaleGamma β l *
    ∑ j : Fin l, ((b j).val : ℤ) * (2 : ℤ) ^ (l - j.val)

/-- Definitional expansion of `prefixOffsetA`. -/
theorem prefixOffsetA_def (β : ℕ) {l : ℕ} (b : Fin l → ZMod 2) :
    prefixOffsetA β b =
      (2 : ℤ) ^ prefixScaleGamma β l *
        ∑ j : Fin l, ((b j).val : ℤ) * (2 : ℤ) ^ (l - j.val) := by rfl

/-- The prefix offset $a$ equals $2^\gamma \cdot (2 \cdot \mathrm{prefixBinaryValue}(b))$. -/
theorem prefixOffsetA_eq_mul_prefixBinaryValue (β : ℕ) {l : ℕ} (b : Fin l → ZMod 2) :
    prefixOffsetA β b =
      (2 : ℤ) ^ prefixScaleGamma β l * (2 * (prefixBinaryValue b : ℤ)) := by
  rw [prefixOffsetA_def, prefixBinaryValue_def]
  congr 1
  have hsum :
      (∑ j : Fin l, ((b j).val : ℤ) * (2 : ℤ) ^ (l - j.val)) =
        ∑ j : Fin l, 2 * (((b j).val : ℤ) * (2 : ℤ) ^ (l - j.val - 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : l - j.val = (l - j.val - 1) + 1 := by omega
    conv_lhs => rw [hj, pow_succ']
    ring
  rw [hsum, ← Finset.mul_sum]
  push_cast
  rfl

/-- The prefix offset $a$ is nonnegative and satisfies $a + 2^{\gamma + 1} \le 2^\beta$ whenever
$l + 1 \le \beta$. -/
theorem prefixOffsetA_bounds {β l : ℕ} (hlβ : l + 1 ≤ β) (b : Fin l → ZMod 2) :
    0 ≤ prefixOffsetA β b ∧
      prefixOffsetA β b + (2 : ℤ) ^ (prefixScaleGamma β l + 1) ≤ (2 : ℤ) ^ β := by
  rw [prefixOffsetA_eq_mul_prefixBinaryValue]
  constructor
  · positivity
  · have hlt : (prefixBinaryValue b : ℤ) + 1 ≤ (2 : ℤ) ^ l := by
      exact_mod_cast prefixBinaryValue_lt_two_pow b
    have hpow : (2 : ℤ) ^ (prefixScaleGamma β l + 1) * (2 : ℤ) ^ l = (2 : ℤ) ^ β := by
      rw [← pow_add]; congr 1; rw [prefixScaleGamma_def]; omega
    calc
      (2 : ℤ) ^ prefixScaleGamma β l * (2 * (prefixBinaryValue b : ℤ)) +
          (2 : ℤ) ^ (prefixScaleGamma β l + 1)
        = (2 : ℤ) ^ (prefixScaleGamma β l + 1) * ((prefixBinaryValue b : ℤ) + 1) := by
          rw [pow_succ]; ring
      _ ≤ (2 : ℤ) ^ (prefixScaleGamma β l + 1) * (2 : ℤ) ^ l := by gcongr
      _ = (2 : ℤ) ^ β := hpow

/-- For $l + 1 \le \mu \le \beta$ and any bit $c \in \mathbb{F}_2$, the sub-bin
$\mathcal{B}(b_0^{l-1} . c, [0, 2^\beta))$ under `dcUniformQuantizer` is the exact contiguous
integer interval $[a + c \cdot 2^\gamma, a + (c + 1) \cdot 2^\gamma)$. -/
theorem discretePrefixCell_dcUniformQuantizer_extendPrefix {β μ l : ℕ} (hl : l + 1 ≤ μ)
    (hμβ : μ ≤ β) (b : Fin l → ZMod 2) (c : ZMod 2) :
    discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b c) (dcBandRange β) =
      Finset.Ico
        (prefixOffsetA β b + (c.val : ℤ) * (2 : ℤ) ^ prefixScaleGamma β l)
        (prefixOffsetA β b + ((c.val : ℤ) + 1) * (2 : ℤ) ^ prefixScaleGamma β l) := by
  ext x
  rw [mem_discretePrefixCell_iff, mem_dcBandRange_iff, Finset.mem_Ico]
  have hγ : (μ - (l + 1)) + (β - μ) = prefixScaleGamma β l := by rw [prefixScaleGamma_def]; omega
  have hbounds := prefixOffsetA_bounds (by omega : l + 1 ≤ β) b
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hbits⟩
    have hidx : dcQuantizerIndex β μ x < 2 ^ μ := dcQuantizerIndex_lt_two_pow β μ x
    have hq := (forall_uniformBinaryLabel_eq_iff hl hidx (extendPrefix b c)).mp hbits
    rw [dcQuantizerIndex_of_mem_Ico hμβ hx0 hx1, Nat.div_div_eq_div_mul, ← pow_add,
      add_comm (β - μ), hγ, prefixBinaryValue_extendPrefix] at hq
    have hloNat : (2 * prefixBinaryValue b + c.val) * 2 ^ prefixScaleGamma β l ≤ x.toNat :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mp hq.symm.le
    have hhiNat : x.toNat < (2 * prefixBinaryValue b + c.val + 1) * 2 ^ prefixScaleGamma β l :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
    have hloInt :
        (((2 * prefixBinaryValue b + c.val) * 2 ^ prefixScaleGamma β l : ℕ) : ℤ) ≤ x := by
      simpa [Int.toNat_of_nonneg hx0] using Int.ofNat_le.mpr hloNat
    have hhiInt :
        x < (((2 * prefixBinaryValue b + c.val + 1) * 2 ^ prefixScaleGamma β l : ℕ) : ℤ) := by
      simpa [Int.toNat_of_nonneg hx0] using Int.ofNat_lt.mpr hhiNat
    rw [prefixOffsetA_eq_mul_prefixBinaryValue]
    push_cast at hloInt hhiInt
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have hx0 : 0 ≤ x := by
      have : 0 ≤ prefixOffsetA β b + (c.val : ℤ) * (2 : ℤ) ^ prefixScaleGamma β l :=
        add_nonneg hbounds.1 (by positivity)
      linarith
    have hx1 : x < (2 : ℤ) ^ β := by
      have hc1 : (c.val : ℤ) + 1 ≤ 2 := by have := ZMod.val_lt c; omega
      have hle :
          prefixOffsetA β b + ((c.val : ℤ) + 1) * (2 : ℤ) ^ prefixScaleGamma β l ≤
            prefixOffsetA β b + (2 : ℤ) ^ (prefixScaleGamma β l + 1) := by
        rw [pow_succ']
        nlinarith [show (0 : ℤ) ≤ (2 : ℤ) ^ prefixScaleGamma β l by positivity]
      linarith
    refine ⟨⟨hx0, hx1⟩, ?_⟩
    have hidx : dcQuantizerIndex β μ x < 2 ^ μ := dcQuantizerIndex_lt_two_pow β μ x
    change ∀ k : Fin (l + 1),
      uniformBinaryLabel μ (dcQuantizerIndex β μ x) ⟨k.val, by omega⟩ = extendPrefix b c k
    rw [forall_uniformBinaryLabel_eq_iff hl hidx (extendPrefix b c),
      dcQuantizerIndex_of_mem_Ico hμβ hx0 hx1, Nat.div_div_eq_div_mul, ← pow_add,
      add_comm (β - μ), hγ, prefixBinaryValue_extendPrefix]
    rw [prefixOffsetA_eq_mul_prefixBinaryValue] at hlo hhi
    have hloNat : (2 * prefixBinaryValue b + c.val) * 2 ^ prefixScaleGamma β l ≤ x.toNat := by
      apply Int.ofNat_le.mp
      rw [Int.toNat_of_nonneg hx0]; push_cast; linarith
    have hhiNat : x.toNat < (2 * prefixBinaryValue b + c.val + 1) * 2 ^ prefixScaleGamma β l := by
      apply Int.ofNat_lt.mp
      rw [Int.toNat_of_nonneg hx0]; push_cast; linarith
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hhiNat)
    · exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr hloNat

/-- For $l + 1 \le \mu \le \beta$, the $0$-extended sub-bin
$\mathcal{B}(b_0^{l-1} . 0, [0, 2^\beta))$ under `dcUniformQuantizer` is $[a, a + 2^\gamma)$. -/
@[simp, grind =]
theorem discretePrefixCell_dcUniformQuantizer_zero {β μ l : ℕ} (hl : l + 1 ≤ μ) (hμβ : μ ≤ β)
    (b : Fin l → ZMod 2) :
    discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b 0) (dcBandRange β) =
      Finset.Ico (prefixOffsetA β b)
        (prefixOffsetA β b + (2 : ℤ) ^ prefixScaleGamma β l) := by
  simpa using discretePrefixCell_dcUniformQuantizer_extendPrefix hl hμβ b 0

/-- For $l + 1 \le \mu \le \beta$, the $1$-extended sub-bin
$\mathcal{B}(b_0^{l-1} . 1, [0, 2^\beta))$ under `dcUniformQuantizer` is
$[a + 2^\gamma, a + 2^{\gamma + 1})$. -/
@[simp, grind =]
theorem discretePrefixCell_dcUniformQuantizer_one {β μ l : ℕ} (hl : l + 1 ≤ μ) (hμβ : μ ≤ β)
    (b : Fin l → ZMod 2) :
    discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b 1) (dcBandRange β) =
      Finset.Ico (prefixOffsetA β b + (2 : ℤ) ^ prefixScaleGamma β l)
        (prefixOffsetA β b + (2 : ℤ) ^ (prefixScaleGamma β l + 1)) := by
  rw [discretePrefixCell_dcUniformQuantizer_extendPrefix hl hμβ b 1]
  have h1 : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  rw [h1, one_mul, pow_succ']
  congr 1

/-- Both the $0$-extended and $1$-extended sub-bins of `dcUniformQuantizer` on `dcBandRange β` are
nonempty whenever $l + 1 \le \mu \le \beta$. -/
theorem discretePrefixCell_dcUniformQuantizer_nonempty {β μ l : ℕ} (hl : l + 1 ≤ μ)
    (hμβ : μ ≤ β) (b : Fin l → ZMod 2) (c : ZMod 2) :
    (discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b c)
      (dcBandRange β)).Nonempty := by
  rw [discretePrefixCell_dcUniformQuantizer_extendPrefix hl hμβ b c, Finset.nonempty_Ico]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ prefixScaleGamma β l := by positivity
  linarith

/-- Minimum $L^1$ distance from an integer $s \in \mathbb{Z}$ to a nonempty integer interval
$[u, v) \cap \mathbb{Z}$. -/
def intervalMinDistInt (u v s : ℤ) : ℤ :=
  if s < u then u - s else if s < v then 0 else s - v + 1

/-- Definitional expansion of `intervalMinDistInt`. -/
theorem intervalMinDistInt_def (u v s : ℤ) :
    intervalMinDistInt u v s =
      if s < u then u - s else if s < v then 0 else s - v + 1 := by rfl

/-- For any nonempty integer interval $\mathrm{Ico}\,u\,v$ ($u < v$) and integer side-information
sample $s \in \mathbb{Z}$, `setMinDist (Finset.Ico u v) h (s : ℝ)` equals
`(intervalMinDistInt u v s : ℝ)`. -/
@[simp, grind =]
theorem setMinDist_Ico_int (u v : ℤ) (h : (Finset.Ico u v).Nonempty) (s : ℤ) :
    setMinDist (Finset.Ico u v) h (s : ℝ) = (intervalMinDistInt u v s : ℝ) := by
  have huv : u < v := Finset.nonempty_Ico.mp h
  rw [setMinDist_eq_iff, intervalMinDistInt_def]
  split_ifs with h1 h2
  · constructor
    · refine ⟨u, Finset.mem_Ico.mpr ⟨le_rfl, huv⟩, ?_⟩
      have : (0 : ℝ) ≤ (u : ℝ) - (s : ℝ) := by exact_mod_cast (sub_pos.mpr h1).le
      rw [abs_of_nonneg this]; push_cast; ring
    · intro x hx
      have hux : u ≤ x := (Finset.mem_Ico.mp hx).1
      have : (u : ℝ) - (s : ℝ) ≤ (x : ℝ) - (s : ℝ) := by exact_mod_cast sub_le_sub_right hux s
      calc
        ((u - s : ℤ) : ℝ) = (u : ℝ) - (s : ℝ) := by push_cast; ring
        _ ≤ (x : ℝ) - (s : ℝ) := this
        _ ≤ |(x : ℝ) - (s : ℝ)| := le_abs_self _
  · push Not at h1
    constructor
    · refine ⟨s, Finset.mem_Ico.mpr ⟨h1, h2⟩, ?_⟩; simp
    · intro x _; simp
  · push Not at h1 h2
    constructor
    · refine ⟨v - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have : (v - 1 : ℝ) - (s : ℝ) ≤ 0 := by
        have hv : v - 1 ≤ s := by omega
        exact_mod_cast sub_nonpos.mpr hv
      rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
    · intro x hx
      have hxv : x ≤ v - 1 := by have := (Finset.mem_Ico.mp hx).2; omega
      have : (s : ℝ) - ((v : ℝ) - 1) ≤ (s : ℝ) - (x : ℝ) := by
        have hxR : (x : ℝ) ≤ (v : ℝ) - 1 := by exact_mod_cast hxv
        linarith
      calc
        ((s - v + 1 : ℤ) : ℝ) = (s : ℝ) - ((v : ℝ) - 1) := by push_cast; ring
        _ ≤ (s : ℝ) - (x : ℝ) := this
        _ = -((x : ℝ) - (s : ℝ)) := by ring
        _ ≤ |(x : ℝ) - (s : ℝ)| := neg_le_abs _

/-- Closed-form integer distance difference between two separated or contiguous integer intervals
$[a_0, b_0)$ and $[a_1, b_1)$ ($a_0 < b_0 \le a_1 < b_1$), covering both standard uniform scalar
quantizers ($b_0 = a_1$) and AC-band quantizers with a doubled zero interval. -/
theorem setMinDist_sub_setMinDist_Ico_eq (a₀ b₀ a₁ b₁ : ℤ)
    (h₀ : (Finset.Ico a₀ b₀).Nonempty) (h₁ : (Finset.Ico a₁ b₁).Nonempty) (s : ℤ) :
    setMinDist (Finset.Ico a₁ b₁) h₁ (s : ℝ) - setMinDist (Finset.Ico a₀ b₀) h₀ (s : ℝ) =
      ((intervalMinDistInt a₁ b₁ s - intervalMinDistInt a₀ b₀ s : ℤ) : ℝ) := by
  rw [setMinDist_Ico_int, setMinDist_Ico_int, Int.cast_sub]

/-- The closed-form piecewise-linear integer function
$R(b_0^{l-1} \mid s_i)$ equal to $2^\gamma$ for $s_i < a$, $-2^\gamma$ for
$s_i \ge a + 2^{\gamma + 1}$, and $2^\gamma - (s_i - a) - \lfloor (s_i - a) / 2^\gamma \rfloor$
otherwise, for the $(0, 0)$ DCT band uniform scalar quantizer. -/
def closedFormDistDiff (γ : ℕ) (a s : ℤ) : ℤ :=
  if s < a then (2 : ℤ) ^ γ
  else if a + (2 : ℤ) ^ (γ + 1) ≤ s then -((2 : ℤ) ^ γ)
  else (2 : ℤ) ^ γ - (s - a) - (s - a) / (2 : ℤ) ^ γ

/-- Definitional expansion of `closedFormDistDiff`. -/
theorem closedFormDistDiff_def (γ : ℕ) (a s : ℤ) :
    closedFormDistDiff γ a s =
      if s < a then (2 : ℤ) ^ γ
      else if a + (2 : ℤ) ^ (γ + 1) ≤ s then -((2 : ℤ) ^ γ)
      else (2 : ℤ) ^ γ - (s - a) - (s - a) / (2 : ℤ) ^ γ := by rfl

/-- Below the prefix interval offset ($s < a$), `closedFormDistDiff` evaluates to $2^\gamma$. -/
@[simp, grind =]
theorem closedFormDistDiff_of_lt (γ : ℕ) {a s : ℤ} (h : s < a) :
    closedFormDistDiff γ a s = (2 : ℤ) ^ γ := by simp [closedFormDistDiff, h]

/-- At or above $a + 2^{\gamma + 1}$, `closedFormDistDiff` evaluates to $-2^\gamma$. -/
@[simp, grind =]
theorem closedFormDistDiff_of_ge (γ : ℕ) {a s : ℤ} (h : a + (2 : ℤ) ^ (γ + 1) ≤ s) :
    closedFormDistDiff γ a s = -((2 : ℤ) ^ γ) := by
  have hnot : ¬s < a := by
    have : (0 : ℤ) < (2 : ℤ) ^ (γ + 1) := by positivity
    linarith
  simp [closedFormDistDiff, hnot, h]

/-- Inside $a \le s < a + 2^{\gamma + 1}$, `closedFormDistDiff` evaluates to
$2^\gamma - (s - a) - (s - a) / 2^\gamma$. -/
@[simp, grind =]
theorem closedFormDistDiff_of_mem_Ico (γ : ℕ) {a s : ℤ} (hlo : a ≤ s)
    (hhi : s < a + (2 : ℤ) ^ (γ + 1)) :
    closedFormDistDiff γ a s = (2 : ℤ) ^ γ - (s - a) - (s - a) / (2 : ℤ) ^ γ := by
  simp [closedFormDistDiff, not_lt.mpr hlo, not_le.mpr hhi]

/-- For integer $s$ and $a$, the real floor $\lfloor (s - a) / 2^\gamma \rfloor$ coincides with
Euclidean integer division $(s - a) / 2^\gamma$. -/
theorem floor_sub_div_two_pow_eq_ediv (γ : ℕ) (a s : ℤ) :
    ⌊((s : ℝ) - (a : ℝ)) / (2 : ℝ) ^ γ⌋ = (s - a) / (2 : ℤ) ^ γ := by
  rw [Int.floor_eq_iff]
  set n : ℤ := s - a
  set d : ℤ := (2 : ℤ) ^ γ
  have hd : 0 < d := by positivity
  have hdR : (0 : ℝ) < (2 : ℝ) ^ γ := by positivity
  have hdiv : d * (n / d) + n % d = n := Int.mul_ediv_add_emod n d
  have hmod0 : 0 ≤ n % d := Int.emod_nonneg n hd.ne'
  have hmod1 : n % d < d := Int.emod_lt_of_pos n hd
  have hloInt : (n / d) * d ≤ n := by linarith
  have hhiInt : n < (n / d + 1) * d := by linarith
  constructor
  · rw [le_div_iff₀ hdR]; exact_mod_cast hloInt
  · rw [div_lt_iff₀ hdR]; exact_mod_cast hhiInt

/-- Algebraic equivalence between the difference of `intervalMinDistInt` on the adjacent intervals
$[a + 2^\gamma, a + 2^{\gamma + 1})$ and $[a, a + 2^\gamma)$ and `closedFormDistDiff γ a s`. -/
theorem intervalMinDistInt_sub_eq_closedFormDistDiff (γ : ℕ) (a s : ℤ) :
    intervalMinDistInt (a + (2 : ℤ) ^ γ) (a + (2 : ℤ) ^ (γ + 1)) s -
        intervalMinDistInt a (a + (2 : ℤ) ^ γ) s =
      closedFormDistDiff γ a s := by
  rw [intervalMinDistInt_def, intervalMinDistInt_def, closedFormDistDiff_def]
  have hpow : (0 : ℤ) < (2 : ℤ) ^ γ := by positivity
  have hpow2 : (2 : ℤ) ^ (γ + 1) = 2 * (2 : ℤ) ^ γ := by rw [pow_succ']
  by_cases h1 : s < a
  · have h2 : s < a + (2 : ℤ) ^ γ := by linarith
    simp [h1, h2]
  · push Not at h1
    by_cases h2 : a + (2 : ℤ) ^ (γ + 1) ≤ s
    · have h3 : ¬s < a := not_lt.mpr h1
      have h4 : ¬s < a + (2 : ℤ) ^ γ := by linarith
      have h5 : ¬s < a + (2 : ℤ) ^ (γ + 1) := not_lt.mpr h2
      simp only [h3, h4, h5, h2, ↓reduceIte]; linarith
    · push Not at h2
      have h3 : ¬s < a := not_lt.mpr h1
      have h5 : ¬(a + (2 : ℤ) ^ (γ + 1) ≤ s) := not_le.mpr h2
      by_cases h4 : s < a + (2 : ℤ) ^ γ
      · have hdiv0 : (s - a) / (2 : ℤ) ^ γ = 0 :=
          Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
        simp only [h3, h4, h5, ↓reduceIte, hdiv0]; linarith
      · push Not at h4
        have hdiv1 : (s - a) / (2 : ℤ) ^ γ = 1 := by
          have hdecomp : s - a = (s - a - (2 : ℤ) ^ γ) + 1 * (2 : ℤ) ^ γ := by ring
          rw [hdecomp, Int.add_mul_ediv_right _ _ hpow.ne',
            Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
        simp only [h3, not_lt.mpr h4, h2, h5, ↓reduceIte, hdiv1]; linarith

/-- Closed-form integer theorem for $R(b_0^{l-1} \mid s_i)$ on the $(0, 0)$ DCT band: for any
$l + 1 \le \mu \le \beta$, prefix $b_0^{l-1}$, and integer side-information sample
$s \in \mathbb{Z}$, `subbinDistDiff` equals
`closedFormDistDiff (prefixScaleGamma β l) (prefixOffsetA β b) s`. -/
theorem subbinDistDiff_dcUniformQuantizer_eq_closedFormDistDiff {β μ l : ℕ} (hl : l + 1 ≤ μ)
    (hμβ : μ ≤ β) (b : Fin l → ZMod 2)
    (hB₀ : (discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b 0)
      (dcBandRange β)).Nonempty)
    (hB₁ : (discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b 1)
      (dcBandRange β)).Nonempty)
    (s : ℤ) :
    subbinDistDiff (dcUniformQuantizer β μ) hl b (dcBandRange β) hB₀ hB₁ (s : ℝ) =
      (closedFormDistDiff (prefixScaleGamma β l) (prefixOffsetA β b) s : ℝ) := by
  rw [subbinDistDiff_def, subbinMinDist_def, subbinMinDist_def]
  have hB₀' : (Finset.Ico (prefixOffsetA β b)
      (prefixOffsetA β b + (2 : ℤ) ^ prefixScaleGamma β l)).Nonempty := by
    rwa [← discretePrefixCell_dcUniformQuantizer_zero hl hμβ b]
  have hB₁' : (Finset.Ico (prefixOffsetA β b + (2 : ℤ) ^ prefixScaleGamma β l)
      (prefixOffsetA β b + (2 : ℤ) ^ (prefixScaleGamma β l + 1))).Nonempty := by
    rwa [← discretePrefixCell_dcUniformQuantizer_one hl hμβ b]
  have h0 :
      setMinDist (discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b 0)
        (dcBandRange β)) hB₀ (s : ℝ) =
      setMinDist (Finset.Ico (prefixOffsetA β b)
        (prefixOffsetA β b + (2 : ℤ) ^ prefixScaleGamma β l)) hB₀' (s : ℝ) := by
    congr 1; exact discretePrefixCell_dcUniformQuantizer_zero hl hμβ b
  have h1 :
      setMinDist (discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b 1)
        (dcBandRange β)) hB₁ (s : ℝ) =
      setMinDist (Finset.Ico (prefixOffsetA β b + (2 : ℤ) ^ prefixScaleGamma β l)
        (prefixOffsetA β b + (2 : ℤ) ^ (prefixScaleGamma β l + 1))) hB₁' (s : ℝ) := by
    congr 1; exact discretePrefixCell_dcUniformQuantizer_one hl hμβ b
  rw [h0, h1, setMinDist_Ico_int, setMinDist_Ico_int, ← Int.cast_sub,
    intervalMinDistInt_sub_eq_closedFormDistDiff]

/-- Closed-form integer LLR theorem for the $(0, 0)$ DCT band: for $\alpha > 0$,
$l + 1 \le \mu \le \beta$, prefix $b_0^{l-1}$, and integer side-information sample
$s \in \mathbb{Z}$, the proposed LLR $L(b_0^{l-1} \mid s)$ equals
$\alpha \cdot \mathrm{closedFormDistDiff}(\gamma, a, s)$. -/
theorem proposedLlr_dcUniformQuantizer_eq_mul_closedFormDistDiff {β μ l : ℕ} (hl : l + 1 ≤ μ)
    (hμβ : μ ≤ β) (b : Fin l → ZMod 2)
    (hB₀ : (discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b 0)
      (dcBandRange β)).Nonempty)
    (hB₁ : (discretePrefixCell (dcUniformQuantizer β μ) hl (extendPrefix b 1)
      (dcBandRange β)).Nonempty)
    {α : ℝ} (hα : 0 < α) (s : ℤ) :
    proposedLlr (dcUniformQuantizer β μ) hl b (dcBandRange β) hB₀ hB₁ α (s : ℝ) =
      α * (closedFormDistDiff (prefixScaleGamma β l) (prefixOffsetA β b) s : ℝ) := by
  rw [proposedLlr_eq_mul_subbinDistDiff _ hl b _ hB₀ hB₁ hα (s : ℝ),
    subbinDistDiff_dcUniformQuantizer_eq_closedFormDistDiff hl hμβ b hB₀ hB₁ s]

end Papers.arxiv_2301_07566
