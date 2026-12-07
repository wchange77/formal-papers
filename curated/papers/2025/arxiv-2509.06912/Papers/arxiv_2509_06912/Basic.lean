module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Li, Wenjie Ma, Zhifang Zhang,
   "Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures",
   arXiv:2509.06912 (v1), https://arxiv.org/abs/2509.06912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StreamingCode.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Problem Setup: Convolutional Streaming Codes, Delay Profiles, and Three-Node Relay Networks

This module formalizes Section I and Section II of Zhipeng Li, Wenjie Ma, and Zhifang Zhang,
*Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures*
(`arXiv:2509.06912v1`):

1. **Three-node rate upper bound (\S I, eq. (1))**:
   `threeNodeRateBound b₁ b₂ T = min ((T - b₁) / (T - b₁ + b₂)) ((T - b₂) / (T - b₂ + b₁))`,
   its equivalence `threeNodeRateBound_eq_min_streamingOptRate` with `streamingOptRate`, and its
   simplifications for `b₁ ≤ b₂` and `b₂ ≤ b₁` when `b₁ + b₂ ≤ T`.
2. **Block matrices and 1-based remainder convention (\S II-A)**:
   `modOneBased m n` ranging in `[1, n]` and block matrix constructors `blockMatrix` and
   `flatBlockMatrix`.
3. **Point-to-point convolutional streaming code model (\S II-B, eqs. (2)–(5), Definition 1)**:
   - Generator matrices `convGenMatrix P τ i` with `G₀ = (I_k | P₀)` and `G_i = (0 | P_i)` for
     `i > 0`.
   - Parity packet stream `convParityStream P τ S t` (eq. (3)) and systematic encoded stream
     `convEncoder P τ S t = (S[t], P[t])`, with finite-horizon upper-triangular block Toeplitz
     encoding equation `convEncoder_eq_sum_convGenMatrix` (eq. (2)), causality
     `isCausalPacketEncoder_convEncoder`, and systematicity
     `isSystematicPacketEncoder_convEncoder`.
   - Worst-case burst recovery matrix `recoveryMatrix P b τ` (eq. (5)) and reduced parity packet
     linear system `reducedParityPacket_eq_mul_recoveryMatrix` (eq. (4)).
   - Sliding-window burst-erasure channel pattern `IsDCSWChannelPattern 0 b τ E` (exact
     characterization `isDCSWChannelPattern_zero_iff` and equivalence
     `isDCSWChannelPattern_one_iff_zero` for `0 < b`), coordinatewise delay profile
     `HasDelayProfile` (Definition 1), matrix-level delay profile criterion
     `HasBurstMatrixDelayProfile`, and the general strong-induction bridge theorem
     `hasDelayProfile_convEncoder_of_hasBurstMatrixDelayProfile`.
4. **Three-node burst-erasure correcting streaming code (TBSC) model (\S II-C)**:
   Three-phase relay network transmission (SR encoding, causal relay map `Y[0], ..., Y[t] ↦ R[t]`
   on `observeStream`, and RD encoding), end-to-end delay-`T` recoverability `IsValidTBSC` over all
   sliding-window `(b₁, T)` and `(b₂, T)` burst-erasure patterns, the proved converse rate upper
   bound `IsValidTBSC.rate_le_threeNodeRateBound`, and rate-optimality `IsRateOptimalTBSC`.
-/

@[expose] public section

namespace Papers.arxiv_2509_06912

open PaperLib.InformationTheory Matrix BigOperators

/-! ### Section I: Three-Node Relay Network Rate Upper Bound (Equation (1)) -/

/-- The Singhvi et al. rate upper bound (eq. (1)) for a `(b₁, b₂, T)` three-node relay network
with burst erasures:
`R ≤ min { (T - b₁) / (T - b₁ + b₂), (T - b₂) / (T - b₂ + b₁) }`. -/
def threeNodeRateBound (b₁ b₂ T : ℕ) : ℚ :=
  min (((T - b₁ : ℕ) : ℚ) / ((T - b₁ + b₂ : ℕ) : ℚ))
    (((T - b₂ : ℕ) : ℚ) / ((T - b₂ + b₁ : ℕ) : ℚ))

/-- Explicit unfolding equation for `threeNodeRateBound`. -/
theorem threeNodeRateBound_def (b₁ b₂ T : ℕ) :
    threeNodeRateBound b₁ b₂ T =
      min (((T - b₁ : ℕ) : ℚ) / ((T - b₁ + b₂ : ℕ) : ℚ))
        (((T - b₂ : ℕ) : ℚ) / ((T - b₂ + b₁ : ℕ) : ℚ)) :=
  rfl

/-- `threeNodeRateBound` equals the minimum of the point-to-point streaming code optimal rates
`streamingOptRate 1 b₂ (T - b₁)` and `streamingOptRate 1 b₁ (T - b₂)`. -/
theorem threeNodeRateBound_eq_min_streamingOptRate (b₁ b₂ T : ℕ) :
    threeNodeRateBound b₁ b₂ T =
      min (streamingOptRate 1 b₂ (T - b₁)) (streamingOptRate 1 b₁ (T - b₂)) := by
  simp [threeNodeRateBound_def, streamingOptRate_def]

/-- Symmetry of `threeNodeRateBound` in `b₁` and `b₂`. -/
theorem threeNodeRateBound_symm (b₁ b₂ T : ℕ) :
    threeNodeRateBound b₁ b₂ T = threeNodeRateBound b₂ b₁ T :=
  min_comm _ _

/-- Cross-multiplied inequality `(T - b₁) * (T - b₂ + b₁) ≤ (T - b₂) * (T - b₁ + b₂)`
when `b₁ ≤ b₂` and `b₁ + b₂ ≤ T`. -/
theorem mul_rate_bound_le_of_le {b₁ b₂ T : ℕ} (hb : b₁ ≤ b₂) (hT : b₁ + b₂ ≤ T) :
    (T - b₁) * (T - b₂ + b₁) ≤ (T - b₂) * (T - b₁ + b₂) := by
  obtain ⟨d, rfl⟩ : ∃ d, b₂ = b₁ + d := ⟨b₂ - b₁, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, T = (b₁ + d) + a := ⟨T - (b₁ + d), by omega⟩
  have h1 : b₁ + d + a - b₁ = d + a := by omega
  have h2 : b₁ + d + a - (b₁ + d) = a := by omega
  have hb₁a : b₁ ≤ a := by omega
  rw [h1, h2]
  calc
    (d + a) * (a + b₁) = a * a + a * b₁ + d * a + d * b₁ := by ring
    _ ≤ a * a + a * b₁ + d * a + d * a :=
      Nat.add_le_add_left (Nat.mul_le_mul_left d hb₁a) _
    _ = a * (d + a + (b₁ + d)) := by ring

/-- When `0 < b₁`, `b₁ ≤ b₂`, and `b₁ + b₂ ≤ T`, the rate upper bound (eq. (1)) simplifies to
`(T - b₁) / (T - b₁ + b₂)`. -/
theorem threeNodeRateBound_eq_left {b₁ b₂ T : ℕ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hT : b₁ + b₂ ≤ T) :
    threeNodeRateBound b₁ b₂ T = ((T - b₁ : ℕ) : ℚ) / ((T - b₁ + b₂ : ℕ) : ℚ) := by
  rw [threeNodeRateBound_def, min_eq_left_iff]
  have hpos₁ : (0 : ℚ) < ((T - b₁ + b₂ : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < T - b₁ + b₂ by omega)
  have hpos₂ : (0 : ℚ) < ((T - b₂ + b₁ : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < T - b₂ + b₁ by omega)
  rw [div_le_div_iff₀ hpos₁ hpos₂]
  exact_mod_cast mul_rate_bound_le_of_le hb hT

/-- When `0 < b₂`, `b₂ ≤ b₁`, and `b₁ + b₂ ≤ T`, the rate upper bound (eq. (1)) simplifies to
`(T - b₂) / (T - b₂ + b₁)`. -/
theorem threeNodeRateBound_eq_right {b₁ b₂ T : ℕ} (hb₂ : 0 < b₂) (hb : b₂ ≤ b₁)
    (hT : b₁ + b₂ ≤ T) :
    threeNodeRateBound b₁ b₂ T = ((T - b₂ : ℕ) : ℚ) / ((T - b₂ + b₁ : ℕ) : ℚ) := by
  rw [threeNodeRateBound_symm, threeNodeRateBound_eq_left hb₂ hb (by omega)]

/-! ### Section II-A: Notations, 1-Based Remainder, and Block Matrices -/

/-- The paper's 1-based remainder convention `m mod n ∈ [n] = {1, ..., n}` for `m, n ∈ ℕ₊`
(\S II-A, line 121). -/
def modOneBased (m n : ℕ) : ℕ :=
  (m - 1) % n + 1

theorem modOneBased_def (m n : ℕ) : modOneBased m n = (m - 1) % n + 1 :=
  rfl

/-- For `0 < n`, `modOneBased m n` lies in `[1, n]`. -/
theorem modOneBased_mem_Icc (m : ℕ) {n : ℕ} (hn : 0 < n) :
    modOneBased m n ∈ Set.Icc 1 n := by
  refine ⟨Nat.le_add_left 1 _, ?_⟩
  have hlt : (m - 1) % n < n := Nat.mod_lt _ hn
  dsimp only [modOneBased]
  omega

/-- Subtracting `1` converts `modOneBased m n` to the 0-based index `(m - 1) % n < n`. -/
@[simp]
theorem modOneBased_sub_one (m n : ℕ) : modOneBased m n - 1 = (m - 1) % n :=
  Nat.add_sub_cancel _ 1

/-- Block matrix `P = (P_{h(i, j)})_{i ∈ [a], j ∈ [b]}` from a family of `s × t` matrices
`{P_idx}` and an index map `h : Fin a → Fin b → S` (\S II-A, line 121). -/
def blockMatrix {R S : Type*} {a b s t : ℕ} (P : S → Matrix (Fin s) (Fin t) R)
    (h : Fin a → Fin b → S) : Matrix (Fin a × Fin s) (Fin b × Fin t) R :=
  fun i j ↦ P (h i.1 j.1) i.2 j.2

@[simp]
theorem blockMatrix_apply {R S : Type*} {a b s t : ℕ} (P : S → Matrix (Fin s) (Fin t) R)
    (h : Fin a → Fin b → S) (i : Fin a × Fin s) (j : Fin b × Fin t) :
    blockMatrix P h i j = P (h i.1 j.1) i.2 j.2 :=
  rfl

/-- Flattened `a * s × b * t` matrix representation of `blockMatrix P h` via `finProdFinEquiv`. -/
def flatBlockMatrix {R S : Type*} {a b s t : ℕ} (P : S → Matrix (Fin s) (Fin t) R)
    (h : Fin a → Fin b → S) : Matrix (Fin (a * s)) (Fin (b * t)) R :=
  (blockMatrix P h).reindex finProdFinEquiv finProdFinEquiv

/-! ### Section II-B: Point-to-Point Convolutional Streaming Code Framework -/

section ConvolutionalSC

variable {R : Type*} [CommRing R] {k m : ℕ}

/-- Systematic generator matrix `G_i ∈ R^{k × (k + m)}` (\S II-B, line 141):
`G_0 = (I_k | P_0)` and `G_i = (0_{k × k} | P_i)` for `1 ≤ i ≤ τ` (and `0` for `i > τ`). -/
def convGenMatrix (P : ℕ → Matrix (Fin k) (Fin m) R) (τ i : ℕ) :
    Matrix (Fin k) (Fin (k + m)) R :=
  fun r c ↦
    Fin.addCases
      (fun c₁ : Fin k ↦ if i = 0 then (1 : Matrix (Fin k) (Fin k) R) r c₁ else 0)
      (fun c₂ : Fin m ↦ if i ≤ τ then P i r c₂ else 0)
      c

@[simp]
theorem convGenMatrix_castAdd (P : ℕ → Matrix (Fin k) (Fin m) R) (τ i : ℕ)
    (r c₁ : Fin k) :
    convGenMatrix P τ i r (Fin.castAdd m c₁) =
      if i = 0 then (1 : Matrix (Fin k) (Fin k) R) r c₁ else 0 := by
  simp [convGenMatrix]

@[simp]
theorem convGenMatrix_natAdd (P : ℕ → Matrix (Fin k) (Fin m) R) (τ i : ℕ)
    (r : Fin k) (c₂ : Fin m) :
    convGenMatrix P τ i r (Fin.natAdd k c₂) =
      if i ≤ τ then P i r c₂ else 0 := by
  simp [convGenMatrix]

/-- Parity packet `P[t] = ∑_{i=0}^{min(t, τ)} S[t - i] P_i` at time `t ∈ ℕ` (\S II-B, eq. (3)),
with standard causal convention `S[t - i] = 0` for `i > t`. -/
def convParityStream (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ)
    (S : ℕ → Fin k → R) (t : ℕ) : Fin m → R :=
  ∑ i ∈ Finset.Iic (min t τ), (S (t - i) ᵥ* P i)

theorem convParityStream_apply (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ)
    (S : ℕ → Fin k → R) (t : ℕ) (c : Fin m) :
    convParityStream P τ S t c =
      ∑ i ∈ Finset.Iic (min t τ), (S (t - i) ᵥ* P i) c := by
  simp [convParityStream, Finset.sum_apply]

/-- Systematic encoded packet stream `X[t] = (S[t], P[t]) ∈ R^{k + m}` (\S II-B, line 130). -/
def convEncoder (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ)
    (S : ℕ → Fin k → R) (t : ℕ) : Fin (k + m) → R :=
  Fin.append (S t) (convParityStream P τ S t)

@[simp]
theorem convEncoder_castAdd (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ)
    (S : ℕ → Fin k → R) (t : ℕ) (r : Fin k) :
    convEncoder P τ S t (Fin.castAdd m r) = S t r := by
  simp [convEncoder, Fin.append_left]

@[simp]
theorem convEncoder_castLE (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ)
    (S : ℕ → Fin k → R) (t : ℕ) (r : Fin k) :
    convEncoder P τ S t (Fin.castLE (Nat.le_add_right k m) r) = S t r :=
  convEncoder_castAdd P τ S t r

@[simp]
theorem convEncoder_natAdd (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ)
    (S : ℕ → Fin k → R) (t : ℕ) (c : Fin m) :
    convEncoder P τ S t (Fin.natAdd k c) = convParityStream P τ S t c := by
  simp [convEncoder, Fin.append_right]

/-- `R`-linear packet-stream encoder bundling `convEncoder P τ`. -/
def convLinearEncoder (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ) :
    (ℕ → Fin k → R) →ₗ[R] (ℕ → Fin (k + m) → R) where
  toFun := convEncoder P τ
  map_add' S₁ S₂ := by
    ext t c
    refine Fin.addCases (fun r ↦ ?_) (fun c₂ ↦ ?_) c
    · simp
    · simp only [convEncoder_natAdd, Pi.add_apply, convParityStream_apply,
        Matrix.add_vecMul, ← Finset.sum_add_distrib]
  map_smul' a S := by
    ext t c
    refine Fin.addCases (fun r ↦ ?_) (fun c₂ ↦ ?_) c
    · simp
    · simp only [convEncoder_natAdd, Pi.smul_apply, RingHom.id_apply, convParityStream_apply,
        Matrix.smul_vecMul, Finset.smul_sum]

@[simp]
theorem convLinearEncoder_apply (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ)
    (S : ℕ → Fin k → R) :
    convLinearEncoder P τ S = convEncoder P τ S :=
  rfl

/-- Finite-horizon upper-triangular block Toeplitz generator identity (\S II-B, eq. (2)):
`X[t] = ∑_{s=0}^t S[s] G_{t - s}`. -/
theorem convEncoder_eq_sum_convGenMatrix (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ)
    (S : ℕ → Fin k → R) (t : ℕ) :
    convEncoder P τ S t = ∑ s ∈ Finset.Iic t, (S s ᵥ* convGenMatrix P τ (t - s)) := by
  ext c
  refine Fin.addCases (fun r ↦ ?_) (fun c₂ ↦ ?_) c
  · rw [convEncoder_castAdd, Finset.sum_apply]
    have hsum :
        (∑ s ∈ Finset.Iic t, (S s ᵥ* convGenMatrix P τ (t - s)) (Fin.castAdd m r)) =
          ∑ s ∈ Finset.Iic t, if t - s = 0 then S s r else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Matrix.vecMul, dotProduct, convGenMatrix_castAdd]
      by_cases hts : t - s = 0
      · simp [hts, Matrix.one_apply]
      · simp [hts]
    rw [hsum]
    have hsingle :
        (∑ s ∈ Finset.Iic t, if t - s = 0 then S s r else 0) = S t r := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro s hs hne
        rw [Finset.mem_Iic] at hs
        have hpos : t - s ≠ 0 := by omega
        simp [hpos]
      · intro ht
        exact (ht (Finset.mem_Iic.mpr le_rfl)).elim
    exact hsingle.symm
  · rw [convEncoder_natAdd, convParityStream_apply, Finset.sum_apply]
    have hL :
        (∑ i ∈ Finset.Iic (min t τ), (S (t - i) ᵥ* P i) c₂) =
          ∑ i ∈ Finset.Iic t, if i ≤ τ then (S (t - i) ᵥ* P i) c₂ else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_Iic, le_min_iff, Finset.mem_filter]
    rw [hL]
    refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Iic] at hi ⊢
      exact Nat.sub_le t i
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Iic] at hi₁ hi₂
      omega
    · intro s hs
      rw [Finset.mem_Iic] at hs
      exact ⟨t - s, Finset.mem_Iic.mpr (Nat.sub_le t s), by omega⟩
    · intro i hi
      rw [Finset.mem_Iic] at hi
      have hti : t - (t - i) = i := by omega
      rw [hti]
      simp only [Matrix.vecMul, dotProduct, convGenMatrix_natAdd]
      by_cases hiτ : i ≤ τ
      · simp [hiτ]
      · simp [hiτ]

/-- Causality of `convEncoder P τ`. -/
theorem isCausalPacketEncoder_convEncoder (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ) :
    IsCausalPacketEncoder (convEncoder P τ) := by
  intro t S₁ S₂ hS
  ext c
  refine Fin.addCases (fun r ↦ ?_) (fun c₂ ↦ ?_) c
  · simp [hS t le_rfl]
  · simp only [convEncoder_natAdd, convParityStream_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hS (t - i) (Nat.sub_le t i)]

/-- Systematicity of `convEncoder P τ` on the first `k` coordinates. -/
theorem isSystematicPacketEncoder_convEncoder (P : ℕ → Matrix (Fin k) (Fin m) R) (τ : ℕ) :
    IsSystematicPacketEncoder (Nat.le_add_right k m) (convEncoder P τ) := by
  intro t S r
  exact convEncoder_castLE P τ S t r

/-! ### Worst-Case Burst Recovery Matrix `P` (Equations (4) and (5)) -/

/-- The `(u, v)` block of the burst recovery matrix `P` (eq. (5)) for burst length `b` and delay
window `τ`: row block `u ∈ Fin b` (for `S[t + u]`) and column block `v ∈ Fin τ` (for
`P̄[t + b + v]`) has lag `(t + b + v) - (t + u) = b + v - u`, giving `P_{b + v - u}` when
`b + v - u ≤ τ` and `0` otherwise. -/
def recoveryBlock (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ)
    (u : Fin b) (v : Fin τ) : Matrix (Fin k) (Fin m) R :=
  if b + v.1 - u.1 ≤ τ then P (b + v.1 - u.1) else 0

theorem recoveryBlock_def (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ)
    (u : Fin b) (v : Fin τ) :
    recoveryBlock P b τ u v = if b + v.1 - u.1 ≤ τ then P (b + v.1 - u.1) else 0 :=
  rfl

theorem recoveryBlock_apply (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ)
    (u : Fin b) (v : Fin τ) (r : Fin k) (c : Fin m) :
    recoveryBlock P b τ u v r c =
      if b + v.1 - u.1 ≤ τ then P (b + v.1 - u.1) r c else 0 := by
  dsimp only [recoveryBlock]
  split_ifs <;> rfl

/-- The full `b k × τ m` recovery block matrix `P` in eq. (5) (\S II-B, line 164). -/
def recoveryMatrix (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ) :
    Matrix (Fin b × Fin k) (Fin τ × Fin m) R :=
  fun ur vc ↦ recoveryBlock P b τ ur.1 vc.1 ur.2 vc.2

@[simp]
theorem recoveryMatrix_apply (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ)
    (u : Fin b) (r : Fin k) (v : Fin τ) (c : Fin m) :
    recoveryMatrix P b τ (u, r) (v, c) = recoveryBlock P b τ u v r c :=
  rfl

/-- Flattened `(b * k) × (τ * m)` recovery matrix via `finProdFinEquiv`. -/
def flatRecoveryMatrix (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ) :
    Matrix (Fin (b * k)) (Fin (τ * m)) R :=
  (recoveryMatrix P b τ).reindex finProdFinEquiv finProdFinEquiv

/-- Stacked message vector `(S[t], S[t + 1], ..., S[t + b - 1]) ∈ R^{b × k}` for an erasure burst
starting at time `t`. -/
def burstMsgVec (S : ℕ → Fin k → R) (t b : ℕ) : Fin b × Fin k → R :=
  fun ur ↦ S (t + ur.1.1) ur.2

/-- Reduced parity packet `P̄[t + b + v]` (eq. (4), line 174) obtained by subtracting from
`P[t + b + v]` the contributions of all packets outside the erased burst `[t, t + b)`. -/
def reducedParityPacket (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ)
    (S : ℕ → Fin k → R) (t : ℕ) (v : Fin τ) : Fin m → R :=
  convParityStream P τ S (t + b + v.1) -
    ∑ i ∈ (Finset.Iic (min (t + b + v.1) τ)).filter
      (fun i ↦ ¬ (t ≤ t + b + v.1 - i ∧ t + b + v.1 - i < t + b)),
      (S (t + b + v.1 - i) ᵥ* P i)

/-- **Linear system of the erased packets (Equation (4))**: the reduced parity packet
`P̄[t + b + v]` equals the `v`-th block of `(S[t], ..., S[t + b - 1]) P`. -/
theorem reducedParityPacket_eq_mul_recoveryMatrix (P : ℕ → Matrix (Fin k) (Fin m) R)
    (b τ : ℕ) (S : ℕ → Fin k → R) (t : ℕ) (v : Fin τ) (c : Fin m) :
    reducedParityPacket P b τ S t v c =
      (burstMsgVec S t b ᵥ* recoveryMatrix P b τ) (v, c) := by
  classical
  let pred : ℕ → Prop := fun i ↦ t ≤ t + b + v.1 - i ∧ t + b + v.1 - i < t + b
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.Iic (min (t + b + v.1) τ)) pred
    (fun i ↦ (S (t + b + v.1 - i) ᵥ* P i) c)
  have hred : reducedParityPacket P b τ S t v c =
      ∑ i ∈ (Finset.Iic (min (t + b + v.1) τ)).filter pred,
        (S (t + b + v.1 - i) ᵥ* P i) c := by
    dsimp only [reducedParityPacket, pred]
    rw [Pi.sub_apply, convParityStream_apply, ← hsplit, Finset.sum_apply, add_sub_cancel_right]
  rw [hred]
  have hR : (burstMsgVec S t b ᵥ* recoveryMatrix P b τ) (v, c) =
      ∑ u : Fin b, (S (t + u.1) ᵥ* recoveryBlock P b τ u v) c := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Fintype.sum_prod_type]
    rfl
  rw [hR]
  have hR2 : (∑ u : Fin b, (S (t + u.1) ᵥ* recoveryBlock P b τ u v) c) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin b ↦ b + v.1 - u.1 ≤ τ),
        (S (t + u.1) ᵥ* P (b + v.1 - u.1)) c := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [recoveryBlock]
    split_ifs with hle
    · rfl
    · simp
  rw [hR2]
  refine Finset.sum_bij (fun i hi ↦ ⟨t + b + v.1 - i - t, ?_⟩) ?_ ?_ ?_ ?_
  · rw [Finset.mem_filter, Finset.mem_Iic, le_min_iff] at hi
    dsimp only [pred] at hi
    omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Iic, le_min_iff] at hi
    dsimp only [pred] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_filter, Finset.mem_Iic, le_min_iff] at hi₁ hi₂
    dsimp only [pred] at hi₁ hi₂
    have hval := congr_arg Fin.val heq
    dsimp only at hval
    omega
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨b + v.1 - u.1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Iic, le_min_iff]
      have hu2 : u.1 < b := u.2
      dsimp only [pred]
      exact ⟨⟨by omega, hu.2⟩, ⟨by omega, by omega⟩⟩
    · ext
      have hu2 : u.1 < b := u.2
      dsimp only
      omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Iic, le_min_iff] at hi
    dsimp only [pred] at hi
    have h1 : t + (t + b + v.1 - i - t) = t + b + v.1 - i := by omega
    have h2 : b + v.1 - (t + b + v.1 - i - t) = i := by omega
    rw [h1, h2]

/-! ### Sliding-Window Burst-Erasure Patterns and Delay Profiles (Definition 1) -/

/-- Exact sliding-window characterization of `IsDCSWChannelPattern 0 b τ E` (\S II-B, line 127):
in every sliding window `[s, s + τ]` of `τ + 1` consecutive packets, all erased indices lie in a
contiguous burst `[s₀, s₀ + b)` of length at most `b`. -/
theorem isDCSWChannelPattern_zero_iff (b τ : ℕ) (E : Set ℕ) :
    IsDCSWChannelPattern 0 b τ E ↔
      ∀ s : ℕ, ∃ s₀ : ℕ, E ∩ Set.Icc s (s + τ) ⊆ Set.Ico s₀ (s₀ + b) := by
  rw [isDCSWChannelPattern_def]
  refine forall_congr' fun s ↦ ?_
  rw [isDCSWWindowPattern_def]
  constructor
  · rintro (h | hcard)
    · exact h
    · have hfin : (E ∩ Set.Icc s (s + τ)).Finite :=
        (Set.finite_Icc s (s + τ)).subset Set.inter_subset_right
      have hempty : E ∩ Set.Icc s (s + τ) = ∅ :=
        (Set.ncard_eq_zero hfin).mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨0, by rw [hempty]; exact Set.empty_subset _⟩
  · exact Or.inl

/-- For positive burst length `0 < b`, pure burst erasures `IsDCSWChannelPattern 0 b τ E` coincide
with `IsDCSWChannelPattern 1 b τ E` (since any single erasure is a burst of length `1 ≤ b`). -/
theorem isDCSWChannelPattern_one_iff_zero {b : ℕ} (hb : 0 < b) (τ : ℕ) (E : Set ℕ) :
    IsDCSWChannelPattern 1 b τ E ↔ IsDCSWChannelPattern 0 b τ E := by
  constructor
  · intro h
    rw [isDCSWChannelPattern_zero_iff]
    intro s
    have hs := h s
    rw [isDCSWWindowPattern_def] at hs
    rcases hs with hburst | hcard
    · exact hburst
    · have hfin : (E ∩ Set.Icc s (s + τ)).Finite :=
        (Set.finite_Icc s (s + τ)).subset Set.inter_subset_right
      by_cases hne : (E ∩ Set.Icc s (s + τ)).Nonempty
      · obtain ⟨x, hx⟩ := hne
        refine ⟨x, fun y hy ↦ ?_⟩
        have hxy : y = x := by
          by_contra hne_xy
          have htwo : 2 ≤ (E ∩ Set.Icc s (s + τ)).ncard := by
            have hsub : ({x, y} : Set ℕ) ⊆ E ∩ Set.Icc s (s + τ) := by
              intro z hz
              rcases hz with rfl | rfl
              · exact hx
              · exact hy
            have hcard2 : ({x, y} : Set ℕ).ncard = 2 := Set.ncard_pair (Ne.symm hne_xy)
            rw [← hcard2]
            exact Set.ncard_le_ncard hsub hfin
          omega
        subst hxy
        exact ⟨le_rfl, by omega⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, by rw [hne]; exact Set.empty_subset _⟩
  · intro h
    exact h.mono_a (Nat.zero_le 1)

/-- **Definition 1**: Coordinatewise delay profile `(t₁, ..., t_k) ∈ ℕ^k` of a
`(b, τ)` streaming code `enc`:
1. `d r ≤ τ` for all `r ∈ Fin k`;
2. Against every sliding-window `(b, τ)` burst-erasure pattern `E` (`IsDCSWChannelPattern 0 b τ E`,
   i.e., burst length at most `b` in every `τ + 1` consecutive packets), for any time `t ∈ ℕ` and
   coordinate `r ∈ Fin k`, the symbol `S_r[t]` is uniquely determined by the non-erased packets
   received no later than time `t + d r`. -/
def HasDelayProfile {A X : Type*} {k : ℕ} (b τ : ℕ)
    (enc : (ℕ → Fin k → A) → (ℕ → X)) (d : Fin k → ℕ) : Prop :=
  (∀ r : Fin k, d r ≤ τ) ∧
    ∀ E : Set ℕ, IsDCSWChannelPattern 0 b τ E →
      ∀ (t : ℕ) (r : Fin k) (S₁ S₂ : ℕ → Fin k → A),
        (∀ s ≤ t + d r, s ∉ E → enc S₁ s = enc S₂ s) → S₁ t r = S₂ t r

/-- Coordinate delay upper bound projection of `HasDelayProfile`. -/
theorem HasDelayProfile.le_delay {A X : Type*} {k b τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → X)} {d : Fin k → ℕ}
    (h : HasDelayProfile b τ enc d) (r : Fin k) : d r ≤ τ :=
  h.1 r

/-- Delay-`τ` full-packet recoverability of any code with a delay profile `d`. -/
theorem HasDelayProfile.isDelayRecoverable {A X : Type*} {k b τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → X)} {d : Fin k → ℕ}
    (h : HasDelayProfile b τ enc d) {E : Set ℕ} (hE : IsDCSWChannelPattern 0 b τ E) :
    IsDelayRecoverable τ E enc := by
  intro t S₁ S₂ hobs
  ext r
  exact h.2 E hE t r S₁ S₂ fun s hs hsE ↦
    hobs s (hs.trans (Nat.add_le_add_left (h.1 r) t)) hsE

/-- Any causal packet encoder satisfying `HasDelayProfile b τ enc d` is a canonical
`IsStreamingCode 0 b τ enc` in `PaperLib.InformationTheory.StreamingCode.Basic`. -/
theorem HasDelayProfile.isStreamingCode_zero {A X : Type*} {k b τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → X)} {d : Fin k → ℕ}
    (hcausal : IsCausalPacketEncoder enc) (h : HasDelayProfile b τ enc d) :
    IsStreamingCode 0 b τ enc := by
  rw [isStreamingCode_def]
  exact ⟨hcausal, fun _ hE ↦ h.isDelayRecoverable hE⟩

/-- For `0 < b`, any causal packet encoder satisfying `HasDelayProfile b τ enc d` is a canonical
`IsStreamingCode 1 b τ enc` in `PaperLib.InformationTheory.StreamingCode.Basic`. -/
theorem HasDelayProfile.isStreamingCode_one {A X : Type*} {k b τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → X)} {d : Fin k → ℕ}
    (hb : 0 < b) (hcausal : IsCausalPacketEncoder enc) (h : HasDelayProfile b τ enc d) :
    IsStreamingCode 1 b τ enc := by
  rw [isStreamingCode_def]
  exact ⟨hcausal, fun _ hE ↦
    h.isDelayRecoverable ((isDCSWChannelPattern_one_iff_zero hb τ _).mp hE)⟩

/-- Matrix-level burst recovery delay profile criterion for the recovery matrix `P` in eq. (5):
for each burst offset `u ∈ Fin b` and symbol coordinate `r ∈ Fin k`, `d r ≤ τ` and `w (u, r) = 0`
whenever `w : Fin b × Fin k → R` annihilates all columns `(v, c)` of `recoveryMatrix P b τ`
received by time `(t + u) + d r` (i.e., with `b + v ≤ u + d r`). -/
def HasBurstMatrixDelayProfile (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ)
    (d : Fin k → ℕ) : Prop :=
  (∀ r : Fin k, d r ≤ τ) ∧
    ∀ (u : Fin b) (r : Fin k) (w : Fin b × Fin k → R),
      (∀ (v : Fin τ) (c : Fin m), b + v.1 ≤ u.1 + d r →
        (w ᵥ* recoveryMatrix P b τ) (v, c) = 0) →
      w (u, r) = 0

/-- **Bridge theorem (\S II-B, eq. (4) to Definition 1)**: If a convolutional streaming code with
parity matrices `P` satisfies the linear-system criterion `HasBurstMatrixDelayProfile P b τ d`,
then `convEncoder P τ` satisfies `HasDelayProfile b τ (convEncoder P τ) d` against every
sliding-window `(b, τ)` burst-erasure pattern `IsDCSWChannelPattern 0 b τ E`.

The proof proceeds by strong induction on `t`: all erasures strictly prior to the sliding window
`[t + d r - τ, t + d r]` have already been recovered by time `t + d r`, while all erasures inside
`[t + d r - τ, t + d r]` lie in a single contiguous burst `[t₀, t₀ + b)` containing `t`. -/
theorem hasDelayProfile_convEncoder_of_hasBurstMatrixDelayProfile
    (P : ℕ → Matrix (Fin k) (Fin m) R) (b τ : ℕ) (d : Fin k → ℕ)
    (hmat : HasBurstMatrixDelayProfile P b τ d) :
    HasDelayProfile b τ (convEncoder P τ) d := by
  refine ⟨hmat.1, fun E hE t r S₁ S₂ hobs ↦ ?_⟩
  let S : ℕ → Fin k → R := S₁ - S₂
  suffices hzero : ∀ t : ℕ, ∀ r : Fin k,
      (∀ s ≤ t + d r, s ∉ E → convEncoder P τ S s = 0) → S t r = 0 by
    have hobs0 : ∀ s ≤ t + d r, s ∉ E → convEncoder P τ S s = 0 := by
      intro s hs hsE
      have heq := hobs s hs hsE
      have hlin : convEncoder P τ S s = convEncoder P τ S₁ s - convEncoder P τ S₂ s := by
        change (convLinearEncoder P τ (S₁ - S₂)) s = _
        rw [map_sub]
        rfl
      rw [hlin, heq, sub_self]
    exact sub_eq_zero.mp (hzero t r hobs0)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro r hobs0
    by_cases htE : t ∈ E
    · have hdr : d r ≤ τ := hmat.1 r
      let w₀ : ℕ := t + d r - τ
      have hw₀_le_t : w₀ ≤ t := by omega
      have htdr_le : t + d r ≤ w₀ + τ := by omega
      obtain ⟨t₀, hburst⟩ := (isDCSWChannelPattern_zero_iff b τ E).mp hE w₀
      have ht_in : t ∈ Set.Ico t₀ (t₀ + b) :=
        hburst ⟨htE, hw₀_le_t, by omega⟩
      let u : Fin b := ⟨t - t₀, by
        rw [Set.mem_Ico] at ht_in
        omega⟩
      have htu : t₀ + u.1 = t := by
        rw [Set.mem_Ico] at ht_in
        dsimp only [u]
        omega
      rw [← htu]
      change burstMsgVec S t₀ b (u, r) = 0
      refine hmat.2 u r (burstMsgVec S t₀ b) fun v c hbv ↦ ?_
      rw [← reducedParityPacket_eq_mul_recoveryMatrix]
      have hspar_le : t₀ + b + v.1 ≤ t + d r := by omega
      have hspar_notE : t₀ + b + v.1 ∉ E := by
        intro hmem
        have h1 : t₀ + b + v.1 ∈ E ∩ Set.Icc w₀ (w₀ + τ) :=
          ⟨hmem, by omega, by omega⟩
        have h2 := hburst h1
        rw [Set.mem_Ico] at h2
        omega
      have hpar0 : convParityStream P τ S (t₀ + b + v.1) c = 0 := by
        have h := congr_fun (hobs0 (t₀ + b + v.1) hspar_le hspar_notE) (Fin.natAdd k c)
        simpa using h
      dsimp only [reducedParityPacket]
      rw [Pi.sub_apply, hpar0, zero_sub, neg_eq_zero, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Iic, le_min_iff] at hi
      rcases hi with ⟨⟨hi₁, hi₂⟩, hnot_burst⟩
      let s := t₀ + b + v.1 - i
      have hs_le : s ≤ t + d r := by omega
      have hSs0 : S s = 0 := by
        by_cases hsE : s ∈ E
        · have hs_lt_w₀ : s < w₀ := by
            by_contra hnot_lt
            have hs_in := hburst ⟨hsE, by omega, by omega⟩
            exact hnot_burst ⟨hs_in.1, hs_in.2⟩
          have hs_lt_t : s < t := lt_of_lt_of_le hs_lt_w₀ hw₀_le_t
          ext r'
          have hdr' : d r' ≤ τ := hmat.1 r'
          exact ih s hs_lt_t r' fun x hx hxE ↦ hobs0 x (by omega) hxE
        · ext r'
          have h := congr_fun (hobs0 s hs_le hsE) (Fin.castAdd m r')
          simpa using h
      change (S s ᵥ* P i) c = 0
      simp [hSs0]
    · have h := congr_fun (hobs0 t (Nat.le_add_right t (d r)) htE) (Fin.castAdd m r)
      simpa using h

end ConvolutionalSC

/-! ### Section II-C: Three-Node Burst-Erasure Correcting Streaming Codes (TBSC) Model -/

/-- Received channel stream with erasures (\S II-C, line 194): `Y[t] = none` (`⊥`) if `X[t]` is
erased (`t ∈ E`), and `some (X[t])` otherwise. -/
noncomputable def observeStream {α : Type*} (E : Set ℕ) (X : ℕ → α) (t : ℕ) : Option α := by
  classical
  exact if t ∈ E then none else some (X t)

@[simp]
theorem observeStream_of_mem {α : Type*} {E : Set ℕ} {X : ℕ → α} {t : ℕ} (ht : t ∈ E) :
    observeStream E X t = none := by
  classical
  simp [observeStream, ht]

@[simp]
theorem observeStream_of_notMem {α : Type*} {E : Set ℕ} {X : ℕ → α} {t : ℕ} (ht : t ∉ E) :
    observeStream E X t = some (X t) := by
  classical
  simp [observeStream, ht]

/-- Two streams `X₁, X₂` agree on all non-erased times `s ≤ N` iff their erasure-channel
observations `observeStream E X₁` and `observeStream E X₂` agree on all times `s ≤ N`. -/
theorem forall_eq_of_notMem_iff_observeStream_eq {α : Type*} (E : Set ℕ) (X₁ X₂ : ℕ → α)
    (N : ℕ) :
    (∀ s ≤ N, s ∉ E → X₁ s = X₂ s) ↔
      (∀ s ≤ N, observeStream E X₁ s = observeStream E X₂ s) := by
  constructor
  · intro h s hs
    by_cases hsE : s ∈ E
    · simp [hsE]
    · simp [hsE, h s hs hsE]
  · intro h s hs hsE
    have hobs := h s hs
    simp only [observeStream_of_notMem hsE, Option.some.injEq] at hobs
    exact hobs

/-- A three-node relay network streaming code architecture (\S II-C, lines 188–202) with
source/relay message dimension `k` and coded packet dimension `n` over alphabet `A`:
- `srEnc`: SR packet-stream encoder mapping `{S[t]}` to `{X[t]}`,
- `relay`: causal relay map producing `{R[t]}` solely from the received SR observation stream
  `{Y[t]}` (without access to the future erasure schedule `E₁`),
- `rdEnc`: RD packet-stream encoder mapping `{R[t]}` to `{Z[t]}`. -/
structure ThreeNodeStreamingCode (A : Type*) (k n : ℕ) where
  /-- Source-to-relay (SR) packet-stream encoder `{S[t]} ↦ {X[t]}`. -/
  srEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)
  /-- Relay map mapping the received SR observation stream `{Y[t]}` to `{R[t]}`. -/
  relay : (ℕ → Option (Fin n → A)) → (ℕ → Fin k → A)
  /-- Relay-to-destination (RD) packet-stream encoder `{R[t]} ↦ {Z[t]}`. -/
  rdEnc : (ℕ → Fin k → A) → (ℕ → Fin n → A)

/-- End-to-end destination stream `{Z[t]}` produced by a `ThreeNodeStreamingCode` on source message
stream `S` under SR erasure pattern `E₁`. -/
noncomputable def ThreeNodeStreamingCode.destStream {A : Type*} {k n : ℕ}
    (C : ThreeNodeStreamingCode A k n) (E₁ : Set ℕ) (S : ℕ → Fin k → A) : ℕ → Fin n → A :=
  C.rdEnc (C.relay (observeStream E₁ (C.srEnc S)))

/-- Rate `k / n` (in `ℚ`) of a `ThreeNodeStreamingCode A k n` (\S II-C, line 202). -/
def ThreeNodeStreamingCode.rate {A : Type*} {k n : ℕ}
    (_ : ThreeNodeStreamingCode A k n) : ℚ :=
  (k : ℚ) / (n : ℚ)

/-- Validity of a `(b₁, b₂, T)` three-node burst-erasure correcting streaming code (TBSC)
(\S II-C, lines 185–201):
1. `b₁ + b₂ ≤ T`;
2. `srEnc` is a causal `(b₁, T - b₂)` streaming code (`HasDelayProfile b₁ (T - b₂)`);
3. `relay` is causal in the received packets `Y[0], ..., Y[t]`;
4. `rdEnc` is a causal `(b₂, T - b₁)` streaming code (`HasDelayProfile b₂ (T - b₁)`);
5. For every `(b₁, T)` SR sliding-window burst-erasure pattern `E₁` and every `(b₂, T)` RD
   sliding-window burst-erasure pattern `E₂` (burst length at most `b₁` resp. `b₂` in every
   `T + 1` consecutive packets), each source message packet `S[t]` is recoverable at the
   destination from `{Z[s] | s ≤ t + T ∧ s ∉ E₂}` by time `t + T`. -/
structure IsValidTBSC {A : Type*} {k n : ℕ} (b₁ b₂ T : ℕ)
    (C : ThreeNodeStreamingCode A k n) : Prop where
  /-- Delay constraint `T ≥ b₁ + b₂`. -/
  add_le_delay : b₁ + b₂ ≤ T
  /-- Causality of the SR encoder. -/
  sr_causal : IsCausalPacketEncoder C.srEnc
  /-- The SR encoder corrects `(b₁, T - b₂)` sliding-window burst erasures with some delay
  profile `d_SR`. -/
  sr_recoverable : ∃ d₁ : Fin k → ℕ, HasDelayProfile b₁ (T - b₂) C.srEnc d₁
  /-- Causality of the relay map `Y[0], ..., Y[t] ↦ R[t]`. -/
  relay_causal : IsCausalPacketEncoder C.relay
  /-- Causality of the RD encoder. -/
  rd_causal : IsCausalPacketEncoder C.rdEnc
  /-- The RD encoder corrects `(b₂, T - b₁)` sliding-window burst erasures with some delay
  profile `d_RD`. -/
  rd_recoverable : ∃ d₂ : Fin k → ℕ, HasDelayProfile b₂ (T - b₁) C.rdEnc d₂
  /-- Source-to-destination delay-`T` recoverability against all admissible `(b₁, T)` SR and
  `(b₂, T)` RD sliding-window burst-erasure patterns, without observing the SR erasure pattern at
  the destination: if two admissible SR patterns `E₁, E₁'` and message streams `S₁, S₂` produce
  identical non-erased destination packets through time `t + T` under an admissible RD pattern
  `E₂`, then `S₁ t = S₂ t`. -/
  dest_recoverable :
    ∀ (E₁ E₁' E₂ : Set ℕ),
      IsDCSWChannelPattern 0 b₁ T E₁ →
      IsDCSWChannelPattern 0 b₁ T E₁' →
      IsDCSWChannelPattern 0 b₂ T E₂ →
      ∀ (t : ℕ) (S₁ S₂ : ℕ → Fin k → A),
        (∀ s ≤ t + T, s ∉ E₂ → C.destStream E₁ S₁ s = C.destStream E₁' S₂ s) →
        S₁ t = S₂ t

/-- **Converse rate upper bound (\S I, eq. (1))**: any valid `(b₁, b₂, T)`
TBSC over a finite nontrivial alphabet `A` with `0 < b₁`, `0 < b₂`, and `0 < n` satisfies
`C.rate ≤ threeNodeRateBound b₁ b₂ T`, derived directly from the point-to-point streaming code
converse in `PaperLib.InformationTheory.StreamingCode.Basic`. -/
theorem IsValidTBSC.rate_le_threeNodeRateBound {A : Type*} [Finite A] [Nontrivial A]
    {k n b₁ b₂ T : ℕ} {C : ThreeNodeStreamingCode A k n}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hn : 0 < n) (h : IsValidTBSC b₁ b₂ T C) :
    C.rate ≤ threeNodeRateBound b₁ b₂ T := by
  rw [threeNodeRateBound_eq_min_streamingOptRate]
  obtain ⟨d₁, hd₁⟩ := h.sr_recoverable
  obtain ⟨d₂, hd₂⟩ := h.rd_recoverable
  have hsr_sc : IsStreamingCode 1 b₁ (T - b₂) C.srEnc :=
    hd₁.isStreamingCode_one hb₁ h.sr_causal
  have hrd_sc : IsStreamingCode 1 b₂ (T - b₁) C.rdEnc :=
    hd₂.isStreamingCode_one hb₂ h.rd_causal
  exact le_min
    (hrd_sc.rate_le_streamingOptRate hb₂ hn)
    (hsr_sc.rate_le_streamingOptRate hb₁ hn)

/-- A `(b₁, b₂, T)` TBSC is rate-optimal (\S II-C, line 202) if `0 < n`, `C` is a valid
`(b₁, b₂, T)` TBSC, and its rate `k / n` achieves the upper bound `threeNodeRateBound b₁ b₂ T`
in eq. (1). -/
def IsRateOptimalTBSC {A : Type*} {k n : ℕ} (b₁ b₂ T : ℕ)
    (C : ThreeNodeStreamingCode A k n) : Prop :=
  0 < n ∧ IsValidTBSC b₁ b₂ T C ∧ C.rate = threeNodeRateBound b₁ b₂ T

end Papers.arxiv_2509_06912
