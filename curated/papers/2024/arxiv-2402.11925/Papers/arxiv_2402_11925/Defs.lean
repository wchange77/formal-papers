module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujin Kook, Won-Yong Shin, Seong-Lyun Kim,
   Seung-Woo Ko, "Energy-Efficient Edge Learning via Joint Data Deepening-and-Prefetching",
   arXiv:2402.11925 (v1), https://arxiv.org/abs/2402.11925. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Core Definitions for Joint Data Deepening-and-Prefetching

This module formalizes the foundational mathematical carriers, operations, and structural
identities for joint data deepening-and-prefetching (`arXiv:2402.11925v1`):

1. **Feature prefix projection and zero-padded reconstruction**: coordinate restriction
   `featurePrefix` from `EuclideanSpace ℝ (Fin F)` to the leading `k` principal features
   `EuclideanSpace ℝ (Fin k)` (`featurePrefixCLM`) and zero-padded embedding `zeroPadFeatures`
   into `EuclideanSpace ℝ (Fin D)`.
2. **Monomial wireless offloading power and energy**: transmission power `offloadPower` and
   round energy `offloadEnergy` with payload monotonicity, duration antitonicity, and strict
   energy reduction from prefetching duration extension.
3. **Data depth, deepening filtration, hierarchical inference, and deepening ratio**: sample
   depth `HasDataDepth`, single-step ambiguous/clearly classified partitions `acsNext` and
   `ccsStep`, 1-indexed multi-round deepening filtration `acsSet` and `ccsRound`, sequential
   hierarchical edge-inference stopping depth `hierarchicalDepth`, and normalized communication
   load `deepeningRatio`.

## Main declarations

- `Papers.«arxiv-2402.11925».featurePrefix`, `Papers.«arxiv-2402.11925».featurePrefixCLM`,
  `Papers.«arxiv-2402.11925».zeroPadFeatures`
- `Papers.«arxiv-2402.11925».offloadPower`, `Papers.«arxiv-2402.11925».offloadEnergy`
- `Papers.«arxiv-2402.11925».HasDataDepth`, `Papers.«arxiv-2402.11925».acsNext`,
  `Papers.«arxiv-2402.11925».ccsStep`, `Papers.«arxiv-2402.11925».acsSet`,
  `Papers.«arxiv-2402.11925».ccsRound`
- `Papers.«arxiv-2402.11925».hierarchicalDepth`, `Papers.«arxiv-2402.11925».deepeningRatio`

## Source correspondence

- `arXiv:2402.11925v1`, `section:system model`, `subsection:data_embedding` (`Eq:Data_Embedding`),
  `subsection:offloading_model` (`EQ : E`)
- `arXiv:2402.11925v1`, `Section:overview`, `Defintion:DataDepth`, `eq : ACI set`,
  `algorithm:deepening`, hierarchical edge inference, and `subsec:tradeoff-deepening`
-/

public section

namespace Papers.arxiv_2402_11925

open Finset

/-! ### 1. Feature Prefix Projection and Zero-Padded Reconstruction -/

/-- Projection of an `F`-dimensional embedded feature vector `x` onto its first `k` coordinates
(`k ≤ F`) in Euclidean `L²` space. -/
noncomputable def featurePrefix {F : ℕ} (k : ℕ) (hk : k ≤ F)
    (x : EuclideanSpace ℝ (Fin F)) : EuclideanSpace ℝ (Fin k) :=
  (WithLp.equiv 2 (Fin k → ℝ)).symm (fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)

theorem featurePrefix_def {F : ℕ} (k : ℕ) (hk : k ≤ F) (x : EuclideanSpace ℝ (Fin F)) :
    featurePrefix k hk x =
      (WithLp.equiv 2 (Fin k → ℝ)).symm (fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by rfl

@[simp, grind =] theorem featurePrefix_apply {F : ℕ} (k : ℕ) (hk : k ≤ F)
    (x : EuclideanSpace ℝ (Fin F)) (i : Fin k) :
    featurePrefix k hk x i = x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by rfl

@[simp] theorem featurePrefix_self {F : ℕ} (hF : F ≤ F) (x : EuclideanSpace ℝ (Fin F)) :
    featurePrefix F hF x = x := by ext i; simp

/-- Iterated prefix projection onto `k₁ ≤ k₂ ≤ F` coordinates agrees with direct projection onto
the first `k₁` coordinates. -/
@[simp] theorem featurePrefix_prefix {F k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ F)
    (x : EuclideanSpace ℝ (Fin F)) :
    featurePrefix k₁ hk₁₂ (featurePrefix k₂ hk₂ x) = featurePrefix k₁ (hk₁₂.trans hk₂) x := by
  ext i; simp

@[simp] theorem featurePrefix_zero {F : ℕ} (k : ℕ) (hk : k ≤ F) :
    featurePrefix k hk (0 : EuclideanSpace ℝ (Fin F)) = 0 := by ext i; simp

@[simp] theorem featurePrefix_add {F : ℕ} (k : ℕ) (hk : k ≤ F) (x y : EuclideanSpace ℝ (Fin F)) :
    featurePrefix k hk (x + y) = featurePrefix k hk x + featurePrefix k hk y := by ext i; simp

@[simp] theorem featurePrefix_sub {F : ℕ} (k : ℕ) (hk : k ≤ F) (x y : EuclideanSpace ℝ (Fin F)) :
    featurePrefix k hk (x - y) = featurePrefix k hk x - featurePrefix k hk y := by ext i; simp

@[simp] theorem featurePrefix_smul {F : ℕ} (k : ℕ) (hk : k ≤ F) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin F)) :
    featurePrefix k hk (r • x) = r • featurePrefix k hk x := by ext i; simp

/-- Truncating a vector in `EuclideanSpace ℝ (Fin F)` to its first `k` coordinates does not
increase its Euclidean norm. -/
theorem norm_featurePrefix_le {F : ℕ} (k : ℕ) (hk : k ≤ F) (x : EuclideanSpace ℝ (Fin F)) :
    ‖featurePrefix k hk x‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; apply Real.sqrt_le_sqrt
  let emb : Fin k ↪ Fin F := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  calc ∑ i : Fin k, ‖featurePrefix k hk x i‖ ^ 2
      = ∑ i : Fin k, ‖x (emb i)‖ ^ 2 := by rfl
    _ = ∑ j ∈ Finset.univ.map emb, ‖x j‖ ^ 2 :=
          (Finset.sum_map Finset.univ emb (fun j ↦ ‖x j‖ ^ 2)).symm
    _ ≤ ∑ j : Fin F, ‖x j‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg (fun j ↦ sq_nonneg ‖x j‖)

/-- Euclidean norms of feature prefixes are monotone in the prefix dimension `k`. -/
theorem norm_featurePrefix_mono {F k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ F)
    (x : EuclideanSpace ℝ (Fin F)) :
    ‖featurePrefix k₁ (hk₁₂.trans hk₂) x‖ ≤ ‖featurePrefix k₂ hk₂ x‖ := by
  rw [← featurePrefix_prefix hk₁₂ hk₂ x]; exact norm_featurePrefix_le k₁ hk₁₂ _

/-- Continuous linear map packaging of the `k`-coordinate prefix projection on Euclidean space. -/
noncomputable def featurePrefixCLM {F : ℕ} (k : ℕ) (hk : k ≤ F) :
    EuclideanSpace ℝ (Fin F) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.mkContinuous
    { toFun := featurePrefix k hk, map_add' := featurePrefix_add k hk,
      map_smul' := featurePrefix_smul k hk }
    1 (fun x ↦ by rw [one_mul]; exact norm_featurePrefix_le k hk x)

theorem featurePrefixCLM_def {F : ℕ} (k : ℕ) (hk : k ≤ F) :
    (featurePrefixCLM k hk : EuclideanSpace ℝ (Fin F) → EuclideanSpace ℝ (Fin k)) =
      featurePrefix k hk := by rfl

@[simp, grind =] theorem featurePrefixCLM_apply {F : ℕ} (k : ℕ) (hk : k ≤ F)
    (x : EuclideanSpace ℝ (Fin F)) : featurePrefixCLM k hk x = featurePrefix k hk x := by rfl

/-- Zero-padded embedding of a `k`-dimensional feature vector `y` into `D`-dimensional Euclidean
space (`k ≤ D`), extending `y` by zero outside `Fin.castLE hk`. -/
noncomputable def zeroPadFeatures {k D : ℕ} (hk : k ≤ D)
    (y : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin D) :=
  (WithLp.equiv 2 (Fin D → ℝ)).symm (Function.extend (Fin.castLE hk) (fun i ↦ y i) 0)

theorem zeroPadFeatures_def {k D : ℕ} (hk : k ≤ D) (y : EuclideanSpace ℝ (Fin k)) :
    zeroPadFeatures hk y =
      (WithLp.equiv 2 (Fin D → ℝ)).symm (Function.extend (Fin.castLE hk) (fun i ↦ y i) 0) := by rfl

theorem zeroPadFeatures_apply_castLE {k D : ℕ} (hk : k ≤ D) (y : EuclideanSpace ℝ (Fin k))
    (i : Fin k) : zeroPadFeatures hk y (Fin.castLE hk i) = y i := by
  change Function.extend (Fin.castLE hk) (fun r ↦ y r) 0 (Fin.castLE hk i) = y i
  exact (Fin.castLE_injective hk).extend_apply (fun r ↦ y r) 0 i

@[simp] theorem zeroPadFeatures_apply_lt {k D : ℕ} (hk : k ≤ D) (y : EuclideanSpace ℝ (Fin k))
    {j : Fin D} (hj : j.val < k) : zeroPadFeatures hk y j = y ⟨j.val, hj⟩ :=
  zeroPadFeatures_apply_castLE hk y ⟨j.val, hj⟩

@[simp] theorem zeroPadFeatures_apply_ge {k D : ℕ} (hk : k ≤ D) (y : EuclideanSpace ℝ (Fin k))
    {j : Fin D} (hj : k ≤ j.val) : zeroPadFeatures hk y j = 0 := by
  change Function.extend (Fin.castLE hk) (fun i ↦ y i) 0 j = 0
  refine Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ ?_
  subst hi; exact absurd i.isLt (not_lt.mpr hj)

@[simp] theorem featurePrefix_zeroPadFeatures {k D : ℕ} (hk : k ≤ D)
    (y : EuclideanSpace ℝ (Fin k)) : featurePrefix k hk (zeroPadFeatures hk y) = y := by
  ext i; exact zeroPadFeatures_apply_lt hk y i.isLt

@[simp] theorem zeroPadFeatures_zero {k D : ℕ} (hk : k ≤ D) :
    zeroPadFeatures hk (0 : EuclideanSpace ℝ (Fin k)) = 0 := by
  ext j; by_cases hj : j.val < k <;> simp [hj, not_lt.mp]

/-- Zero-padding a `k`-dimensional Euclidean vector into dimension `D ≥ k` preserves its
Euclidean `L²` norm. -/
@[simp] theorem norm_zeroPadFeatures {k D : ℕ} (hk : k ≤ D) (y : EuclideanSpace ℝ (Fin k)) :
    ‖zeroPadFeatures hk y‖ = ‖y‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
  let emb : Fin k ↪ Fin D := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  calc ∑ j : Fin D, ‖zeroPadFeatures hk y j‖ ^ 2
      = ∑ j ∈ Finset.univ.map emb, ‖zeroPadFeatures hk y j‖ ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjNot ↦ ?_
          have hge : k ≤ j.val := by
            by_contra hlt; push Not at hlt
            exact hjNot (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
          simp [hge]
    _ = ∑ i : Fin k, ‖zeroPadFeatures hk y (emb i)‖ ^ 2 :=
          Finset.sum_map Finset.univ emb (fun j ↦ ‖zeroPadFeatures hk y j‖ ^ 2)
    _ = ∑ i : Fin k, ‖y i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          change ‖zeroPadFeatures hk y (Fin.castLE hk i)‖ ^ 2 = ‖y i‖ ^ 2
          rw [zeroPadFeatures_apply_castLE]

/-! ### 2. Monomial Offloading Power and Energy Model -/

/-- Monomial wireless transmission power `λ (b / t)^ℓ / h` required to offload `b` bits within
duration `t` over channel gain `h` with energy coefficient `lam` and monomial order `ℓ`. -/
noncomputable def offloadPower (lam b t h ℓ : ℝ) : ℝ := lam * (b / t) ^ ℓ / h

/-- Monomial wireless offloading energy `λ b^ℓ / (h t^{ℓ - 1})` consumed to transmit `b` bits
over duration `t` across channel gain `h` with energy coefficient `lam` and monomial order `ℓ`. -/
noncomputable def offloadEnergy (lam b t h ℓ : ℝ) : ℝ := lam * b ^ ℓ / (h * t ^ (ℓ - 1))

theorem offloadPower_def (lam b t h ℓ : ℝ) :
    offloadPower lam b t h ℓ = lam * (b / t) ^ ℓ / h := by rfl

theorem offloadEnergy_def (lam b t h ℓ : ℝ) :
    offloadEnergy lam b t h ℓ = lam * b ^ ℓ / (h * t ^ (ℓ - 1)) := by rfl

@[simp] theorem offloadPower_zero_bits {lam t h ℓ : ℝ} (hℓ : 0 < ℓ) :
    offloadPower lam 0 t h ℓ = 0 := by simp [offloadPower_def, Real.zero_rpow hℓ.ne']

@[simp] theorem offloadEnergy_zero_bits {lam t h ℓ : ℝ} (hℓ : 0 < ℓ) :
    offloadEnergy lam 0 t h ℓ = 0 := by simp [offloadEnergy_def, Real.zero_rpow hℓ.ne']

/-- For integer monomial order `ℓ ≥ 1`, real-power offloading energy agrees with natural-power
monomial arithmetic `λ b^ℓ / (h t^{ℓ - 1})`. -/
theorem offloadEnergy_natCast (lam b t h : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    offloadEnergy lam b t h (ℓ : ℝ) = lam * b ^ ℓ / (h * t ^ (ℓ - 1)) := by
  have hsub : ((ℓ : ℝ) - 1) = ((ℓ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  rw [offloadEnergy_def, Real.rpow_natCast, hsub, Real.rpow_natCast]

/-- Factoring `offloadEnergy` as a bit-independent channel-duration coefficient times `b^ℓ`. -/
theorem offloadEnergy_eq_mul_rpow (lam b t h ℓ : ℝ) :
    offloadEnergy lam b t h ℓ = (lam / (h * t ^ (ℓ - 1))) * b ^ ℓ := by
  rw [offloadEnergy_def, div_mul_eq_mul_div]

/-- Scaling the transmitted payload `α p` factors `α^ℓ` out of `offloadEnergy` for `0 ≤ α` and
`0 ≤ p`. -/
theorem offloadEnergy_mul_bits (lam : ℝ) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p) (t h ℓ : ℝ) :
    offloadEnergy lam (α * p) t h ℓ = (lam * α ^ ℓ / (h * t ^ (ℓ - 1))) * p ^ ℓ := by
  rw [offloadEnergy_def, Real.mul_rpow hα hp]; ring

/-- Offloading energy equals transmission power multiplied by transmission duration for `0 ≤ b`
and `0 < t`. -/
theorem offloadEnergy_eq_offloadPower_mul_time {lam b t h ℓ : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    offloadEnergy lam b t h ℓ = offloadPower lam b t h ℓ * t := by
  rw [offloadEnergy_def, offloadPower_def, Real.div_rpow hb ht.le]
  have htℓ : t ^ ℓ = t ^ (ℓ - 1) * t := by
    calc t ^ ℓ = t ^ (ℓ - 1 + 1) := by ring_nf
      _ = t ^ (ℓ - 1) * t ^ (1 : ℝ) := Real.rpow_add ht (ℓ - 1) 1
      _ = t ^ (ℓ - 1) * t := by rw [Real.rpow_one]
  rw [htℓ]; by_cases hh : h = 0
  · simp [hh]
  · have htpow : t ^ (ℓ - 1) ≠ 0 := (Real.rpow_pos_of_pos ht (ℓ - 1)).ne'
    field_simp [hh, ht.ne', htpow]

/-- Offloading energy is nonnegative under nonnegative coefficient and payload and positive
duration and channel gain. -/
theorem offloadEnergy_nonneg {lam b t h ℓ : ℝ} (hlam : 0 ≤ lam) (hb : 0 ≤ b) (ht : 0 < t)
    (hh : 0 < h) : 0 ≤ offloadEnergy lam b t h ℓ := by
  rw [offloadEnergy_def]
  exact div_nonneg (mul_nonneg hlam (Real.rpow_nonneg hb ℓ))
    (mul_nonneg hh.le (Real.rpow_nonneg ht.le (ℓ - 1)))

/-- Offloading energy is strictly positive when energy coefficient, payload, duration, and channel
gain are strictly positive. -/
theorem offloadEnergy_pos {lam b t h ℓ : ℝ} (hlam : 0 < lam) (hb : 0 < b) (ht : 0 < t)
    (hh : 0 < h) : 0 < offloadEnergy lam b t h ℓ := by
  rw [offloadEnergy_def]
  exact div_pos (mul_pos hlam (Real.rpow_pos_of_pos hb ℓ))
    (mul_pos hh (Real.rpow_pos_of_pos ht (ℓ - 1)))

/-- Offloading energy is strictly increasing in the offloaded bit size `b` on `[0, ∞)` for `ℓ > 0`.
-/
theorem offloadEnergy_strictMono_bits {lam t h ℓ : ℝ} (hlam : 0 < lam) (ht : 0 < t) (hh : 0 < h)
    (hℓ : 0 < ℓ) : StrictMonoOn (fun b ↦ offloadEnergy lam b t h ℓ) (Set.Ici 0) := by
  intro b₁ hb₁ b₂ _ hb₁₂; dsimp only; rw [offloadEnergy_eq_mul_rpow, offloadEnergy_eq_mul_rpow]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hb₁ hb₁₂ hℓ)
    (div_pos hlam (mul_pos hh (Real.rpow_pos_of_pos ht (ℓ - 1))))

/-- Offloading energy is strictly decreasing in the transmission duration `t` on `(0, ∞)` for
monomial order `ℓ > 1` and positive payload `b > 0`. -/
theorem offloadEnergy_strictAnti_time {lam b h ℓ : ℝ} (hlam : 0 < lam) (hb : 0 < b) (hh : 0 < h)
    (hℓ : 1 < ℓ) : StrictAntiOn (fun t ↦ offloadEnergy lam b t h ℓ) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂; dsimp only; rw [offloadEnergy_def, offloadEnergy_def]
  exact div_lt_div_of_pos_left (mul_pos hlam (Real.rpow_pos_of_pos hb ℓ))
    (mul_pos hh (Real.rpow_pos_of_pos ht₁ (ℓ - 1)))
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht₁.le ht₁₂ (sub_pos.mpr hℓ)) hh)

/-- Extending the allowable transmission duration from `t₀ - τ` to `t₀` (`0 < τ < t₀`) via
prefetching strictly decreases offloading energy for `ℓ > 1` and `b > 0`. -/
theorem offloadEnergy_prefetch_time_gain {lam b t₀ τ h ℓ : ℝ} (hlam : 0 < lam) (hb : 0 < b)
    (hτ0 : 0 < τ) (hτt : τ < t₀) (hh : 0 < h) (hℓ : 1 < ℓ) :
    offloadEnergy lam b t₀ h ℓ < offloadEnergy lam b (t₀ - τ) h ℓ :=
  offloadEnergy_strictAnti_time hlam hb hh hℓ (sub_pos.mpr hτt) (lt_trans hτ0 hτt)
    (sub_lt_self t₀ hτ0)

/-! ### 3. Data Depth, Deepening Filtration, Hierarchical Inference, and Deepening Ratio -/

/-- Embedded sample `m` has data depth `k` with respect to a `k`-feature predictor `pred` and
ground-truth labels `c` if `pred` applied to the `k`-feature prefix of `x m` recovers `c m`. -/
def HasDataDepth {F M C : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin F)) (c : Fin M → Fin C)
    (k : ℕ) (hk : k ≤ F) (pred : EuclideanSpace ℝ (Fin k) → Fin C) (m : Fin M) : Prop :=
  pred (featurePrefix k hk (x m)) = c m

theorem hasDataDepth_def {F M C : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin F)) (c : Fin M → Fin C)
    (k : ℕ) (hk : k ≤ F) (pred : EuclideanSpace ℝ (Fin k) → Fin C) (m : Fin M) :
    HasDataDepth x c k hk pred m = (pred (featurePrefix k hk (x m)) = c m) := by rfl

@[simp, grind =] theorem hasDataDepth_iff {F M C : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin F))
    (c : Fin M → Fin C) (k : ℕ) (hk : k ≤ F) (pred : EuclideanSpace ℝ (Fin k) → Fin C)
    (m : Fin M) : HasDataDepth x c k hk pred m ↔ pred (featurePrefix k hk (x m)) = c m := by rfl

/-- Single-round ambiguous classified sample (ACS) transition: samples in `S` whose clarity metric
`β m` does not exceed `βBar`. -/
noncomputable def acsNext {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    Finset (Fin M) := S.filter (fun m ↦ β m ≤ βBar)

/-- Single-round clearly classified sample (CCS) set: samples in `S` whose clarity metric strictly
exceeds `βBar`. -/
noncomputable def ccsStep {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    Finset (Fin M) := S \ acsNext S β βBar

theorem acsNext_def {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    acsNext S β βBar = S.filter (fun m ↦ β m ≤ βBar) := by rfl

theorem ccsStep_def {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    ccsStep S β βBar = S \ acsNext S β βBar := by rfl

@[simp, grind =] theorem mem_acsNext {M : ℕ} {S : Finset (Fin M)} {β : Fin M → ℝ} {βBar : ℝ}
    {m : Fin M} : m ∈ acsNext S β βBar ↔ m ∈ S ∧ β m ≤ βBar := by simp [acsNext_def]

@[simp, grind =] theorem mem_ccsStep {M : ℕ} {S : Finset (Fin M)} {β : Fin M → ℝ} {βBar : ℝ}
    {m : Fin M} : m ∈ ccsStep S β βBar ↔ m ∈ S ∧ βBar < β m := by
  rw [ccsStep_def, Finset.mem_sdiff, mem_acsNext, not_and_or, not_le]
  exact ⟨fun ⟨hm, h⟩ ↦ ⟨hm, h.resolve_left (not_not.mpr hm)⟩, fun ⟨hm, hlt⟩ ↦ ⟨hm, Or.inr hlt⟩⟩

theorem acsNext_subset {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    acsNext S β βBar ⊆ S := by rw [acsNext_def]; exact Finset.filter_subset _ S

theorem ccsStep_subset {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    ccsStep S β βBar ⊆ S := by rw [ccsStep_def]; exact Finset.sdiff_subset

theorem disjoint_acsNext_ccsStep {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    Disjoint (acsNext S β βBar) (ccsStep S β βBar) := by
  rw [ccsStep_def]; exact disjoint_sdiff_self_right

@[simp] theorem acsNext_union_ccsStep {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    acsNext S β βBar ∪ ccsStep S β βBar = S := by
  rw [ccsStep_def]; exact Finset.union_sdiff_of_subset (acsNext_subset S β βBar)

theorem card_acsNext_add_card_ccsStep {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) (βBar : ℝ) :
    #(acsNext S β βBar) + #(ccsStep S β βBar) = #S := by
  rw [← Finset.card_union_of_disjoint (disjoint_acsNext_ccsStep S β βBar), acsNext_union_ccsStep]

/-- Raising the clarity threshold `βBar` monotonically enlarges `acsNext`. -/
theorem acsNext_mono_threshold {M : ℕ} (S : Finset (Fin M)) (β : Fin M → ℝ) {βBar₁ βBar₂ : ℝ}
    (hβ : βBar₁ ≤ βBar₂) : acsNext S β βBar₁ ⊆ acsNext S β βBar₂ := by
  intro m hm; rw [mem_acsNext] at hm ⊢; exact ⟨hm.1, hm.2.trans hβ⟩

/-- Multi-round 1-indexed ambiguous classified sample filtration `𝕊^{(k)}`, initialized to all `M`
samples at round `1` (and `0` for totalization) and updated via `acsNext` at each round `k ≥ 1`. -/
noncomputable def acsSet (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) : ℕ → Finset (Fin M)
  | 0 => Finset.univ
  | 1 => Finset.univ
  | k + 2 => acsNext (acsSet M β βBar (k + 1)) (β (k + 1)) (βBar (k + 1))

/-- Samples resolved as clearly classified at round `k`: `𝕊^{(k)} \ 𝕊^{(k + 1)}`. -/
noncomputable def ccsRound (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) (k : ℕ) :
    Finset (Fin M) := acsSet M β βBar k \ acsSet M β βBar (k + 1)

theorem ccsRound_def (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) (k : ℕ) :
    ccsRound M β βBar k = acsSet M β βBar k \ acsSet M β βBar (k + 1) := by rfl

@[simp] theorem acsSet_zero (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) :
    acsSet M β βBar 0 = Finset.univ := by rfl

@[simp] theorem acsSet_one (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) :
    acsSet M β βBar 1 = Finset.univ := by rfl

@[simp] theorem acsSet_succ (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    acsSet M β βBar (k + 1) = acsNext (acsSet M β βBar k) (β k) (βBar k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

theorem ccsRound_eq_ccsStep (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ccsRound M β βBar k = ccsStep (acsSet M β βBar k) (β k) (βBar k) := by
  rw [ccsRound_def, acsSet_succ M β βBar hk, ccsStep_def]

@[simp, grind =] theorem mem_ccsRound {M : ℕ} {β : ℕ → Fin M → ℝ} {βBar : ℕ → ℝ} {k : ℕ}
    (hk : 1 ≤ k) {m : Fin M} :
    m ∈ ccsRound M β βBar k ↔ m ∈ acsSet M β βBar k ∧ βBar k < β k m := by
  rw [ccsRound_eq_ccsStep M β βBar hk, mem_ccsStep]

/-- Candidate ambiguous sets shrink across rounds: `𝕊^{(k + 1)} ⊆ 𝕊^{(k)}`. -/
theorem acsSet_subset_succ (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) (k : ℕ) :
    acsSet M β βBar (k + 1) ⊆ acsSet M β βBar k := by
  cases k with
  | zero => simp
  | succ n => rw [acsSet_succ M β βBar (Nat.succ_pos n)]; exact acsNext_subset _ _ _

/-- The multi-round candidate filtration `k ↦ 𝕊^{(k)}` is antitone with respect to inclusion. -/
theorem acsSet_antitone (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) :
    Antitone (acsSet M β βBar) := antitone_nat_of_succ_le (acsSet_subset_succ M β βBar)

/-- Every candidate set `𝕊^{(k)}` has cardinality at most the dataset size `M`. -/
theorem card_acsSet_le (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) (k : ℕ) :
    #(acsSet M β βBar k) ≤ M :=
  (Finset.card_le_univ (acsSet M β βBar k)).trans_eq (Fintype.card_fin M)

/-- A sample belongs to `𝕊^{(k)}` (`k ≥ 1`) if and only if its clarity remained at or below the
threshold in every preceding round `1 ≤ j < k`. -/
theorem mem_acsSet_iff {M : ℕ} {β : ℕ → Fin M → ℝ} {βBar : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {m : Fin M} : m ∈ acsSet M β βBar k ↔ ∀ j, 1 ≤ j → j < k → β j m ≤ βBar j := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hk with h1 | hgt
    · have hn0 : n = 0 := by omega
      subst hn0; simp; omega
    · have hn1 : 1 ≤ n := by omega
      rw [acsSet_succ M β βBar hn1, mem_acsNext, ih hn1]
      refine ⟨fun ⟨hp, hl⟩ j hj1 hjn1 ↦ ?_, fun hall ↦
        ⟨fun j hj1 hjlt ↦ hall j hj1 (Nat.lt_succ_of_lt hjlt), hall n hn1 (Nat.lt_succ_self n)⟩⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjn1) with hjlt | rfl
      · exact hp j hj1 hjlt
      · exact hl

/-- Clearly classified sample sets from distinct rounds `j < k` are pairwise disjoint. -/
theorem disjoint_ccsRound (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) {j k : ℕ} (hjk : j < k) :
    Disjoint (ccsRound M β βBar j) (ccsRound M β βBar k) := by
  rw [Finset.disjoint_left]; intro m hmj hmk; rw [ccsRound_def, Finset.mem_sdiff] at hmj hmk
  exact hmj.2 (acsSet_antitone M β βBar (Nat.succ_le_of_lt hjk) hmk.1)

/-- Across rounds `1` through `K`, the clearly classified sets `ccsRound` together with the
residual ambiguous set `𝕊^{(K + 1)}` cover `Fin M`. -/
theorem biUnion_ccsRound_union_acsSet (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) (K : ℕ) :
    (Finset.Icc 1 K).biUnion (ccsRound M β βBar) ∪ acsSet M β βBar (K + 1) = Finset.univ := by
  induction K with
  | zero => simp
  | succ n ih =>
    ext m
    have hmUniv : m ∈ (Finset.Icc 1 n).biUnion (ccsRound M β βBar) ∪ acsSet M β βBar (n + 1) := by
      rw [ih]; exact Finset.mem_univ m
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, iff_true]
      at hmUniv ⊢
    rcases hmUniv with ⟨k, ⟨hk1, hkn⟩, hmk⟩ | hmSucc
    · exact Or.inl ⟨k, ⟨hk1, Nat.le_succ_of_le hkn⟩, hmk⟩
    · by_cases hmNext : m ∈ acsSet M β βBar (n + 2)
      · exact Or.inr hmNext
      · exact Or.inl ⟨n + 1, ⟨by omega, le_rfl⟩,
          by rw [ccsRound_def]; exact Finset.mem_sdiff.mpr ⟨hmSucc, hmNext⟩⟩

/-- Partition conservation identity: the cardinalities of `ccsRound` over rounds `1 ≤ k ≤ K` plus
the residual ambiguous set `𝕊^{(K + 1)}` sum to `M`. -/
theorem sum_card_ccsRound_add_card_acsSet (M : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, #(ccsRound M β βBar k)) + #(acsSet M β βBar (K + 1)) = M := by
  have hpw : ((Finset.Icc 1 K : Set ℕ)).PairwiseDisjoint (ccsRound M β βBar) := fun j _ k _ hne ↦
    (lt_or_gt_of_ne hne).elim (disjoint_ccsRound M β βBar)
      fun h ↦ (disjoint_ccsRound M β βBar h).symm
  have hdisj : Disjoint ((Finset.Icc 1 K).biUnion (ccsRound M β βBar))
      (acsSet M β βBar (K + 1)) := by
    rw [Finset.disjoint_left]; intro m hm hlast
    obtain ⟨k, hkIcc, hmk⟩ := Finset.mem_biUnion.mp hm
    rw [ccsRound_def, Finset.mem_sdiff] at hmk
    exact hmk.2 (acsSet_antitone M β βBar (Nat.add_le_add_right (Finset.mem_Icc.mp hkIcc).2 1)
      hlast)
  rw [← Finset.card_biUnion hpw, ← Finset.card_union_of_disjoint hdisj,
    biUnion_ccsRound_union_acsSet, Finset.card_univ, Fintype.card_fin]

/-- Sequential hierarchical edge-inference stopping depth across rounds `1` through `K`: the
earliest round `k ∈ {1, ..., K}` at which `βBar k < βSample k`, or `K` otherwise. -/
noncomputable def hierarchicalDepth (K : ℕ) (βSample : ℕ → ℝ) (βBar : ℕ → ℝ) : ℕ :=
  if h : ((Finset.Icc 1 K).filter (fun k ↦ βBar k < βSample k)).Nonempty then
    ((Finset.Icc 1 K).filter (fun k ↦ βBar k < βSample k)).min' h
  else K

theorem hierarchicalDepth_def (K : ℕ) (βSample : ℕ → ℝ) (βBar : ℕ → ℝ) :
    hierarchicalDepth K βSample βBar =
      if h : ((Finset.Icc 1 K).filter (fun k ↦ βBar k < βSample k)).Nonempty then
        ((Finset.Icc 1 K).filter (fun k ↦ βBar k < βSample k)).min' h
      else K := by rfl

/-- For `K ≥ 1`, the hierarchical inference depth lies in `{1, ..., K}`. -/
theorem hierarchicalDepth_mem_Icc {K : ℕ} (hK : 1 ≤ K) (βSample : ℕ → ℝ) (βBar : ℕ → ℝ) :
    hierarchicalDepth K βSample βBar ∈ Finset.Icc 1 K := by
  rw [hierarchicalDepth_def]; split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact Finset.mem_Icc.mpr ⟨hK, le_rfl⟩

/-- Every round `1 ≤ j` strictly prior to `hierarchicalDepth K βSample βBar` satisfies
`βSample j ≤ βBar j`. -/
theorem le_βBar_of_lt_hierarchicalDepth {K : ℕ} {βSample βBar : ℕ → ℝ} {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j < hierarchicalDepth K βSample βBar) : βSample j ≤ βBar j := by
  rw [hierarchicalDepth_def] at hj; split_ifs at hj with h
  · have hminIcc := (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
    have hjK : j ≤ K := hj.le.trans (Finset.mem_Icc.mp hminIcc).2
    by_contra hgt; push Not at hgt
    exact not_le_of_gt hj
      (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjK⟩, hgt⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    by_contra hgt; push Not at hgt
    have hjMem : j ∈ (Finset.Icc 1 K).filter (fun k ↦ βBar k < βSample k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj.le⟩, hgt⟩
    rw [h] at hjMem; exact Finset.notMem_empty j hjMem

/-- Any sample resolved as clearly classified at round `1 ≤ k ≤ K` receives hierarchical inference
depth `k`. -/
theorem hierarchicalDepth_eq_of_mem_ccsRound {M K k : ℕ} {β : ℕ → Fin M → ℝ} {βBar : ℕ → ℝ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) {m : Fin M} (hm : m ∈ ccsRound M β βBar k) :
    hierarchicalDepth K (fun j ↦ β j m) βBar = k := by
  obtain ⟨hprev, hgt⟩ := (mem_acsSet_iff hk1).mp ((mem_ccsRound hk1).mp hm).1,
    ((mem_ccsRound hk1).mp hm).2
  have hkMem : k ∈ (Finset.Icc 1 K).filter (fun r ↦ βBar r < β r m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩, hgt⟩
  have hne : ((Finset.Icc 1 K).filter (fun r ↦ βBar r < β r m)).Nonempty := ⟨k, hkMem⟩
  rw [hierarchicalDepth_def]; simp only [hne, ↓reduceDIte]
  apply le_antisymm (Finset.min'_le _ k hkMem)
  by_contra hlt; push Not at hlt
  have hminMem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  exact not_lt_of_ge (hprev _ (Finset.mem_Icc.mp hminMem.1).1 hlt) hminMem.2

/-- For any non-terminal round `1 ≤ k < K`, sample `m` exits as clearly classified at round `k`
if and only if its hierarchical inference depth equals `k`. -/
theorem mem_ccsRound_iff_hierarchicalDepth_eq {M K k : ℕ} {β : ℕ → Fin M → ℝ} {βBar : ℕ → ℝ}
    (hk1 : 1 ≤ k) (hkK : k < K) (m : Fin M) :
    m ∈ ccsRound M β βBar k ↔ hierarchicalDepth K (fun j ↦ β j m) βBar = k := by
  refine ⟨hierarchicalDepth_eq_of_mem_ccsRound hk1 hkK.le, fun hdepth ↦ ?_⟩
  rw [mem_ccsRound hk1, mem_acsSet_iff hk1]
  refine ⟨fun j hj1 hjlt ↦ le_βBar_of_lt_hierarchicalDepth hj1 (hdepth ▸ hjlt), ?_⟩
  have hltK : hierarchicalDepth K (fun j ↦ β j m) βBar < K := hdepth.symm ▸ hkK
  rw [hierarchicalDepth_def] at hltK hdepth; split_ifs at hltK hdepth with hne
  · subst hdepth; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · exact absurd hltK (lt_irrefl K)

/-- At the terminal round `K ≥ 1`, sample `m` reaches depth `K` under hierarchical inference if
and only if `m ∈ 𝕊^{(K)}`. -/
theorem mem_acsSet_last_iff_hierarchicalDepth_eq {M K : ℕ} {β : ℕ → Fin M → ℝ} {βBar : ℕ → ℝ}
    (hK : 1 ≤ K) (m : Fin M) :
    m ∈ acsSet M β βBar K ↔ hierarchicalDepth K (fun j ↦ β j m) βBar = K := by
  rw [mem_acsSet_iff hK]
  refine ⟨fun hprev ↦ ?_,
    fun hdepth j hj1 hjlt ↦ le_βBar_of_lt_hierarchicalDepth hj1 (hdepth ▸ hjlt)⟩
  apply le_antisymm (Finset.mem_Icc.mp (hierarchicalDepth_mem_Icc hK _ _)).2
  rw [hierarchicalDepth_def]; split_ifs with hne
  · by_contra hlt; push Not at hlt
    have hminMem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    exact not_lt_of_ge (hprev _ (Finset.mem_Icc.mp hminMem.1).1 hlt) hminMem.2
  · exact le_rfl

/-- Normalized data deepening ratio `(∑_{k = 1}^K |𝕊^{(k)}|) / (K M)` comparing total training
feature-samples processed under data deepening against one-shot offloading of `K M` features. -/
noncomputable def deepeningRatio (M K : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 K, (#(acsSet M β βBar k) : ℝ)) / ((K : ℝ) * (M : ℝ))

theorem deepeningRatio_def (M K : ℕ) (β : ℕ → Fin M → ℝ) (βBar : ℕ → ℝ) :
    deepeningRatio M K β βBar =
      (∑ k ∈ Finset.Icc 1 K, (#(acsSet M β βBar k) : ℝ)) / ((K : ℝ) * (M : ℝ)) := by rfl

/-- Because `𝕊^{(1)} = univ` has size `M`, the deepening ratio is at least `1 / K` whenever
`M ≥ 1` and `K ≥ 1`. -/
theorem inv_le_deepeningRatio {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (β : ℕ → Fin M → ℝ)
    (βBar : ℕ → ℝ) : (K : ℝ)⁻¹ ≤ deepeningRatio M K β βBar := by
  rw [deepeningRatio_def]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  let f : ℕ → ℝ := fun k ↦ (#(acsSet M β βBar k) : ℝ)
  have hsum : (M : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, f k :=
    (by simp [f] : (M : ℝ) = f 1).trans_le
      (Finset.single_le_sum (f := f) (fun k _ ↦ Nat.cast_nonneg _)
        (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩))
  calc (K : ℝ)⁻¹ = (M : ℝ) / ((K : ℝ) * (M : ℝ)) := by field_simp [hKpos.ne', hMpos.ne']
    _ ≤ (∑ k ∈ Finset.Icc 1 K, f k) / ((K : ℝ) * (M : ℝ)) :=
        div_le_div_of_nonneg_right hsum (mul_pos hKpos hMpos).le

/-- The deepening ratio is strictly positive for `M ≥ 1` and `K ≥ 1`. -/
theorem deepeningRatio_pos {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (β : ℕ → Fin M → ℝ)
    (βBar : ℕ → ℝ) : 0 < deepeningRatio M K β βBar :=
  lt_of_lt_of_le (inv_pos.mpr (by exact_mod_cast hK)) (inv_le_deepeningRatio hM hK β βBar)

/-- The deepening ratio never exceeds `1` for `M ≥ 1` and `K ≥ 1`. -/
theorem deepeningRatio_le_one {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (β : ℕ → Fin M → ℝ)
    (βBar : ℕ → ℝ) : deepeningRatio M K β βBar ≤ 1 := by
  rw [deepeningRatio_def,
    div_le_one (mul_pos (by exact_mod_cast hK : (0 : ℝ) < K) (by exact_mod_cast hM))]
  calc ∑ k ∈ Finset.Icc 1 K, (#(acsSet M β βBar k) : ℝ)
      ≤ ∑ _k ∈ Finset.Icc 1 K, (M : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ by exact_mod_cast card_acsSet_le M β βBar k
    _ = (K : ℝ) * (M : ℝ) := by simp [Nat.card_Icc]

/-- For `M ≥ 1` and `K ≥ 2`, `deepeningRatio M K β βBar < 1` holds if and only if at least one
sample is resolved as clearly classified during rounds `1` through `K - 1`. -/
theorem deepeningRatio_lt_one_iff {M K : ℕ} (hM : 1 ≤ M) (hK : 2 ≤ K) (β : ℕ → Fin M → ℝ)
    (βBar : ℕ → ℝ) :
    deepeningRatio M K β βBar < 1 ↔
      ∃ k ∈ Finset.Icc 1 (K - 1), (ccsRound M β βBar k).Nonempty := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [deepeningRatio_def, div_lt_one (mul_pos hKpos hMpos)]
  have hsumConst : (∑ _k ∈ Finset.Icc 1 K, M) = K * M := by simp [Nat.card_Icc]
  have hKMcast : (∑ k ∈ Finset.Icc 1 K, (#(acsSet M β βBar k) : ℝ)) < (K : ℝ) * (M : ℝ) ↔
      (∑ k ∈ Finset.Icc 1 K, #(acsSet M β βBar k)) < K * M := by norm_cast
  rw [hKMcast]; constructor
  · intro hlt; rw [← hsumConst] at hlt
    obtain ⟨j, hjIcc, hjlt⟩ := Finset.exists_lt_of_sum_lt hlt
    have hKcard : #(acsSet M β βBar K) < M :=
      lt_of_le_of_lt (Finset.card_le_card (acsSet_antitone M β βBar (Finset.mem_Icc.mp hjIcc).2))
        hjlt
    obtain ⟨m, -, hmNotK⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simpa using hKcard : #(acsSet M β βBar K) < #(Finset.univ : Finset (Fin M)))
    have hpart := biUnion_ccsRound_union_acsSet M β βBar (K - 1)
    rw [show K - 1 + 1 = K by omega] at hpart
    have hmU : m ∈ (Finset.Icc 1 (K - 1)).biUnion (ccsRound M β βBar) ∪ acsSet M β βBar K := by
      rw [hpart]; exact Finset.mem_univ m
    rcases Finset.mem_union.mp hmU with hmBi | hmK
    · obtain ⟨k, hkIcc, hmk⟩ := Finset.mem_biUnion.mp hmBi; exact ⟨k, hkIcc, ⟨m, hmk⟩⟩
    · exact absurd hmK hmNotK
  · rintro ⟨k, hkIcc, ⟨m, hmk⟩⟩
    have hksub : k + 1 ≤ K := by have := (Finset.mem_Icc.mp hkIcc).2; omega
    rw [ccsRound_def, Finset.mem_sdiff] at hmk
    have hmNotK : m ∉ acsSet M β βBar K := fun hmK ↦ hmk.2 (acsSet_antitone M β βBar hksub hmK)
    have hssub : acsSet M β βBar K ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun hsub ↦ hmNotK (hsub (Finset.mem_univ m))⟩
    rw [← hsumConst]
    exact Finset.sum_lt_sum (fun j _ ↦ card_acsSet_le M β βBar j)
      ⟨K, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using Finset.card_lt_card hssub⟩

end Papers.arxiv_2402_11925
