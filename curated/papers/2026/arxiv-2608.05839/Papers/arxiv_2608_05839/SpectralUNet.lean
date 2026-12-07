module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_05839.SpectralConvolution

/-!
# Spectral U-Net Architecture and Trigonometric-Interpolation Resizing

Formalization of Definition `\label{aa_def:spectralunet}` and the trigonometric-interpolation
resizing variant from Subsection 3.1.3 (`main.tex` lines 422–461) of Auras, Burger, Kabri,
Moeller, and Schopf-Kuester (`arXiv:2608.05839v1`):

1. **Spectral U-Net parameters and building blocks**:
   `SpectralUNetParams` (`0 < m 0 ≤ ⋯ ≤ m d ≤ mIn`), `spectralUNetInBlock` (`B_{\mathrm{in}}`),
   `spectralUNetContractBlock` (`B_{-\ell}`), `spectralUNetCenterBlock` (`B_0`),
   `spectralUNetExpandBlock` (`B_{r+1}`), and `spectralUNetOutBlock` (`B_{\mathrm{out}}`).
2. **Recursive U-Net evaluation and zero-kernel residual identity**: `spectralUNetContract`
   (`U^-_\ell`), `spectralUNetExpand` (`U^+_\ell`), `spectralUNetEval`, and residual identity
   preservation when `P.kappaDown = 0`, `P.kappaUp = 0`, and `σ 0 = 0`.
3. **Trigonometric-interpolation resizing variant (`line 461`)**: `trigResize`,
   `trigResizeChannels`, `spectralUNetResizingContract`, `spectralUNetResizingExpand`,
   `spectralUNetResizingEval`, and exact linear-layer invariance
   `spectralUNetResizingEval_id_trigPoly2D` for band-limited inputs of degree `M ≤ min n (m 0)`.
4. **Non-degenerate witness (`d = 1, cIn = 1, c = 1, n = 4`)**: `sampleSpectralUNetParams`,
   `sampleSpectralUNetInput`, `spectralUNetResizingEval_sample_eq`, and
   `spectralUNetEval_sample_zero`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_05839

/-! ### 1. Spectral U-Net Parameters and Blocks -/

section SpectralUNet

/-- Parameters of a Spectral U-Net (`\label{aa_def:spectralunet}`, lines 422–446) with `cIn`
input/output channels, `c` hidden channels, depth `d`, input spectral kernel size `mIn`, and
monotone kernel sizes `0 < m 0 ≤ m 1 ≤ ⋯ ≤ m d ≤ mIn`. -/
structure SpectralUNetParams (cIn c d mIn : ℕ) (m : Fin (d + 1) → ℕ) where
  /-- Positivity of the coarsest kernel size `m 0`. -/
  hm0 : 0 < m 0
  /-- Monotonicity of kernel sizes across U-Net levels. -/
  hmMono : Monotone m
  /-- Compatibility of the finest U-Net kernel size `m d` with the input kernel size `mIn`. -/
  hmIn : m (Fin.last d) ≤ mIn
  /-- Spectral kernel `\hat{\kappa}_{\mathrm{in}}` of the input block `B_{\mathrm{in}}`. -/
  kappaIn : Fin c → Fin cIn → (ℤ × ℤ) → ℂ
  /-- Spectral kernels `\hat{\kappa}_{-\ell}` of the central and contracting blocks. -/
  kappaDown : Fin (d + 1) → Fin c → Fin c → (ℤ × ℤ) → ℂ
  /-- Spectral kernels `\hat{\kappa}_{r+1}` of the expanding blocks. -/
  kappaUp : Fin d → Fin c → Fin c → (ℤ × ℤ) → ℂ
  /-- Spatial `1 × 1` kernel `\kappa_{\mathrm{out}}` of the output block `B_{\mathrm{out}}`. -/
  kappaOut : Fin cIn → Fin c → (ℤ × ℤ) → ℂ

/-- Input block
`B_{\mathrm{in}}(u_{\mathrm{in}}) = S_{\hat{\kappa}_{\mathrm{in}}}(u_{\mathrm{in}})`
(lines 426–429). -/
noncomputable def spectralUNetInBlock {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    (uIn : Fin cIn → (ℤ × ℤ) → ℂ) : Fin c → (ℤ × ℤ) → ℂ :=
  spectralConvBlock mIn n σ P.kappaIn uIn

theorem spectralUNetInBlock_def {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (uIn : Fin cIn → (ℤ × ℤ) → ℂ) :
    spectralUNetInBlock n σ P uIn = spectralConvBlock mIn n σ P.kappaIn uIn := by rfl

@[simp, grind =] theorem spectralUNetInBlock_apply {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    (uIn : Fin cIn → (ℤ × ℤ) → ℂ) (ch : Fin c) (j : ℤ × ℤ) :
    spectralUNetInBlock n σ P uIn ch j = spectralConvBlock mIn n σ P.kappaIn uIn ch j := by rfl

/-- Contracting-path residual block `B_{-\ell}(v) = S_{\hat{\kappa}_{-\ell}}(v) + v` at level
`ℓ : Fin (d + 1)` with kernel size `m ℓ` (lines 430–437; `ℓ = 0` is the central block `B_0`). -/
noncomputable def spectralUNetContractBlock {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (ℓ : Fin (d + 1))
    (v : Fin c → (ℤ × ℤ) → ℂ) : Fin c → (ℤ × ℤ) → ℂ :=
  spectralConvBlock (m ℓ) n σ (P.kappaDown ℓ) v + v

theorem spectralUNetContractBlock_def {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (ℓ : Fin (d + 1))
    (v : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetContractBlock n σ P ℓ v =
      spectralConvBlock (m ℓ) n σ (P.kappaDown ℓ) v + v := by rfl

@[simp, grind =] theorem spectralUNetContractBlock_apply {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (ℓ : Fin (d + 1))
    (v : Fin c → (ℤ × ℤ) → ℂ) (ch : Fin c) (j : ℤ × ℤ) :
    spectralUNetContractBlock n σ P ℓ v ch j =
      spectralConvBlock (m ℓ) n σ (P.kappaDown ℓ) v ch j + v ch j := by rfl

/-- Central residual block `B_0(u_{-1}) = S_{\hat{\kappa}_0}(u_{-1}) + u_{-1}` (lines 434–437). -/
noncomputable def spectralUNetCenterBlock {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    (v : Fin c → (ℤ × ℤ) → ℂ) : Fin c → (ℤ × ℤ) → ℂ :=
  spectralUNetContractBlock n σ P 0 v

theorem spectralUNetCenterBlock_def {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (v : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetCenterBlock n σ P v = spectralUNetContractBlock n σ P 0 v := by rfl

@[simp, grind =] theorem spectralUNetCenterBlock_apply {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    (v : Fin c → (ℤ × ℤ) → ℂ) (ch : Fin c) (j : ℤ × ℤ) :
    spectralUNetCenterBlock n σ P v ch j =
      spectralConvBlock (m 0) n σ (P.kappaDown 0) v ch j + v ch j := by rfl

/-- Expanding-path residual block with skip connection
`B_{r+1}(u_{-(r+1)}, u_r) = S_{\hat{\kappa}_{r+1}}(u_{-(r+1)} + u_r) + u_r` (lines 438–441). -/
noncomputable def spectralUNetExpandBlock {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (r : Fin d)
    (vSkip vUp : Fin c → (ℤ × ℤ) → ℂ) : Fin c → (ℤ × ℤ) → ℂ :=
  spectralConvBlock (m r.succ) n σ (P.kappaUp r) (vSkip + vUp) + vUp

theorem spectralUNetExpandBlock_def {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (r : Fin d)
    (vSkip vUp : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetExpandBlock n σ P r vSkip vUp =
      spectralConvBlock (m r.succ) n σ (P.kappaUp r) (vSkip + vUp) + vUp := by rfl

@[simp, grind =] theorem spectralUNetExpandBlock_apply {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (r : Fin d)
    (vSkip vUp : Fin c → (ℤ × ℤ) → ℂ) (ch : Fin c) (j : ℤ × ℤ) :
    spectralUNetExpandBlock n σ P r vSkip vUp ch j =
      spectralConvBlock (m r.succ) n σ (P.kappaUp r) (vSkip + vUp) ch j + vUp ch j := by rfl

/-- Output `1 × 1` spatial convolutional block
`B_{\mathrm{out}}(u_d) = \kappa_{\mathrm{out}} * u_d` (lines 442–445). -/
noncomputable def spectralUNetOutBlock {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] (P : SpectralUNetParams cIn c d mIn m)
    (v : Fin c → (ℤ × ℤ) → ℂ) : Fin cIn → (ℤ × ℤ) → ℂ :=
  multiChannelConvCirc 1 n P.kappaOut v

theorem spectralUNetOutBlock_def {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] (P : SpectralUNetParams cIn c d mIn m) (v : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetOutBlock n P v = multiChannelConvCirc 1 n P.kappaOut v := by rfl

@[simp, grind =] theorem spectralUNetOutBlock_apply {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] (P : SpectralUNetParams cIn c d mIn m)
    (v : Fin c → (ℤ × ℤ) → ℂ) (chOut : Fin cIn) (j : ℤ × ℤ) :
    spectralUNetOutBlock n P v chOut j =
      multiChannelConvCirc 1 n P.kappaOut v chOut j := by rfl

/-- Simplified `1 × 1` output evaluation summing only over the origin `(0, 0) ∈ [1]^2`. -/
theorem spectralUNetOutBlock_eq_sum_zero {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] (P : SpectralUNetParams cIn c d mIn m)
    (v : Fin c → (ℤ × ℤ) → ℂ) (chOut : Fin cIn) (j : ℤ × ℤ) :
    spectralUNetOutBlock n P v chOut j =
      ∑ ch : Fin c, P.kappaOut chOut ch (0, 0) * circPadGrid n (v ch) j := by
  have hbox1 : centeredBoxFinset 1 = {((0 : ℤ), (0 : ℤ))} := by
    ext i; rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset,
      Finset.mem_singleton, Prod.ext_iff]; omega
  rw [spectralUNetOutBlock_apply, multiChannelConvCirc_apply]
  refine Finset.sum_congr rfl fun ch _ ↦ ?_
  rw [discConvCirc_apply, hbox1, Finset.sum_singleton]; simp

/-! ### 2. Recursive Contracting/Expanding Composition & Zero-Kernel Identity -/

/-- Recursive contracting composition `U^-_\ell = B_{-\ell} \circ B_{-\ell+1} \circ \cdots \circ
B_{-d}` for `ℓ ≤ d` (line 458). -/
noncomputable def spectralUNetContract {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) :
    (ℓ : ℕ) → ℓ ≤ d → (Fin c → (ℤ × ℤ) → ℂ) → Fin c → (ℤ × ℤ) → ℂ
  | ℓ, hℓ, u =>
    if h : ℓ = d then spectralUNetContractBlock n σ P (Fin.last d) u
    else spectralUNetContractBlock n σ P ⟨ℓ, Nat.lt_succ_of_le hℓ⟩
      (spectralUNetContract n σ P (ℓ + 1) (by omega) u)
termination_by ℓ => d - ℓ

theorem spectralUNetContract_self {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetContract n σ P d (le_refl d) u =
      spectralUNetContractBlock n σ P (Fin.last d) u := by rw [spectralUNetContract]; simp

theorem spectralUNetContract_of_lt {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    {ℓ : ℕ} (hℓ : ℓ < d) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetContract n σ P ℓ (le_of_lt hℓ) u =
      spectralUNetContractBlock n σ P ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩
        (spectralUNetContract n σ P (ℓ + 1) (Nat.succ_le_of_lt hℓ) u) := by
  rw [spectralUNetContract]; simp [Nat.ne_of_lt hℓ]

/-- Recursive expanding composition `U^+_\ell` for `ℓ ≤ d` (lines 453–456). -/
noncomputable def spectralUNetExpand {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) :
    (ℓ : ℕ) → ℓ ≤ d → (Fin c → (ℤ × ℤ) → ℂ) → Fin c → (ℤ × ℤ) → ℂ
  | 0, _, u => spectralUNetContract n σ P 0 (Nat.zero_le d) u
  | r + 1, hr, u =>
    spectralUNetExpandBlock n σ P ⟨r, Nat.lt_of_succ_le hr⟩
      (spectralUNetContract n σ P (r + 1) hr u)
      (spectralUNetExpand n σ P r (Nat.le_of_succ_le hr) u)

@[simp] theorem spectralUNetExpand_zero {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetExpand n σ P 0 (Nat.zero_le d) u =
      spectralUNetContract n σ P 0 (Nat.zero_le d) u := by rw [spectralUNetExpand]

theorem spectralUNetExpand_succ {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    {r : ℕ} (hr : r + 1 ≤ d) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetExpand n σ P (r + 1) hr u =
      spectralUNetExpandBlock n σ P ⟨r, Nat.lt_of_succ_le hr⟩
        (spectralUNetContract n σ P (r + 1) hr u)
        (spectralUNetExpand n σ P r (Nat.le_of_succ_le hr) u) := by rw [spectralUNetExpand]

/-- Full Spectral U-Net operator `B_{\mathrm{out}} \circ U^+_d \circ B_{\mathrm{in}}`
(`\label{aa_def:spectralunet}`, line 449). -/
noncomputable def spectralUNetEval {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    (uIn : Fin cIn → (ℤ × ℤ) → ℂ) : Fin cIn → (ℤ × ℤ) → ℂ :=
  spectralUNetOutBlock n P
    (spectralUNetExpand n σ P d (le_refl d) (spectralUNetInBlock n σ P uIn))

theorem spectralUNetEval_def {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    (uIn : Fin cIn → (ℤ × ℤ) → ℂ) :
    spectralUNetEval n σ P uIn =
      spectralUNetOutBlock n P
        (spectralUNetExpand n σ P d (le_refl d) (spectralUNetInBlock n σ P uIn)) := by rfl

/-- Zero-kernel residual identity preservation in the contracting path: when `P.kappaDown = 0`
and `σ 0 = 0`, every contracting block `B_{-\ell}` acts as the identity (lines 420–437). -/
theorem spectralUNetContractBlock_zero_kernel {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) {σ : ℂ → ℂ} (hσ : σ 0 = 0) (P : SpectralUNetParams cIn c d mIn m)
    (hdown : P.kappaDown = 0) (ℓ : Fin (d + 1)) (v : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetContractBlock n σ P ℓ v = v := by
  ext ch j; simp [spectralUNetContractBlock_apply, hdown, hσ]

/-- Zero-kernel residual identity preservation for `U^-_\ell`. -/
theorem spectralUNetContract_zero_kernel {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) {σ : ℂ → ℂ} (hσ : σ 0 = 0) (P : SpectralUNetParams cIn c d mIn m)
    (hdown : P.kappaDown = 0) (ℓ : ℕ) (hℓ : ℓ ≤ d) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetContract n σ P ℓ hℓ u = u := by
  suffices hgen : ∀ (k ℓ : ℕ) (hℓ : ℓ ≤ d), d - ℓ = k →
      spectralUNetContract n σ P ℓ hℓ u = u from hgen (d - ℓ) ℓ hℓ rfl
  intro k
  induction k with
  | zero =>
    intro ℓ hℓ hdiff; have heq : ℓ = d := by omega
    cases heq
    rw [spectralUNetContract_self, spectralUNetContractBlock_zero_kernel n hσ P hdown]
  | succ k ih =>
    intro ℓ hℓ hdiff; have hlt : ℓ < d := by omega
    rw [spectralUNetContract_of_lt n σ P hlt, ih (ℓ + 1) (Nat.succ_le_of_lt hlt) (by omega),
      spectralUNetContractBlock_zero_kernel n hσ P hdown]

/-- Zero-kernel residual identity preservation in the expanding path: when `P.kappaUp = 0` and
`σ 0 = 0`, `B_{r+1}(vSkip, vUp) = vUp`. -/
theorem spectralUNetExpandBlock_zero_kernel {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) {σ : ℂ → ℂ} (hσ : σ 0 = 0) (P : SpectralUNetParams cIn c d mIn m)
    (hup : P.kappaUp = 0) (r : Fin d) (vSkip vUp : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetExpandBlock n σ P r vSkip vUp = vUp := by
  ext ch j; simp [spectralUNetExpandBlock_apply, hup, hσ]

/-- Zero-kernel residual identity preservation for `U^+_\ell` and full `spectralUNetEval`. -/
theorem spectralUNetExpand_zero_kernel {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) {σ : ℂ → ℂ} (hσ : σ 0 = 0) (P : SpectralUNetParams cIn c d mIn m)
    (hdown : P.kappaDown = 0) (hup : P.kappaUp = 0)
    (ℓ : ℕ) (hℓ : ℓ ≤ d) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetExpand n σ P ℓ hℓ u = u := by
  induction ℓ with
  | zero => rw [spectralUNetExpand_zero, spectralUNetContract_zero_kernel n hσ P hdown]
  | succ r ih =>
    rw [spectralUNetExpand_succ, ih (Nat.le_of_succ_le hℓ),
      spectralUNetExpandBlock_zero_kernel n hσ P hup]

theorem spectralUNetEval_zero_kernel {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] {σ : ℂ → ℂ} (hσ : σ 0 = 0) (P : SpectralUNetParams cIn c d mIn m)
    (hdown : P.kappaDown = 0) (hup : P.kappaUp = 0) (uIn : Fin cIn → (ℤ × ℤ) → ℂ) :
    spectralUNetEval n σ P uIn = spectralUNetOutBlock n P (spectralUNetInBlock n σ P uIn) := by
  rw [spectralUNetEval_def, spectralUNetExpand_zero_kernel n hσ P hdown hup]

/-! ### 3. Trigonometric-Interpolation Resizing Variant (Line 461) -/

/-- Trigonometric-interpolation grid resizing from resolution `nSrc` to resolution `nDst`
(line 461): interpolates `v` on `[nSrc]^2` via `trigInterp nSrc` and samples on `[nDst]^2`. -/
noncomputable def trigResize (nSrc nDst : ℕ) (v : (ℤ × ℤ) → ℂ) : (ℤ × ℤ) → ℂ :=
  sampleTorusGrid (trigInterp nSrc v) nDst

theorem trigResize_def (nSrc nDst : ℕ) (v : (ℤ × ℤ) → ℂ) :
    trigResize nSrc nDst v = sampleTorusGrid (trigInterp nSrc v) nDst := by rfl

@[simp, grind =] theorem trigResize_apply (nSrc nDst : ℕ) (v : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) :
    trigResize nSrc nDst v j = trigInterp nSrc v (gridTorusPoint nDst j) := by
  rw [trigResize_def, sampleTorusGrid_apply]

@[simp] theorem trigResize_self (n : ℕ) [NeZero n] (v : (ℤ × ℤ) → ℂ) :
    trigResize n n v = circPadGrid n v := by
  ext j; rw [trigResize_apply, trigInterp_gridTorusPoint_eq_circPadGrid]

/-- `trigResize` preserves sampled trigonometric polynomials of degree `M ≤ nSrc`. -/
theorem trigResize_trigPoly2D {M nSrc nDst : ℕ} (hM : M ≤ nSrc) (hnSrc : 0 < nSrc)
    (uHat : (ℤ × ℤ) → ℂ) :
    trigResize nSrc nDst (sampleTorusGrid (trigPoly2D M uHat) nSrc) =
      sampleTorusGrid (trigPoly2D M uHat) nDst := by
  ext j; rw [trigResize_apply, trigInterp_trigPoly2D_eq hM hnSrc, sampleTorusGrid_apply]

/-- Channelwise trigonometric-interpolation resizing. -/
noncomputable def trigResizeChannels {cCh : ℕ} (nSrc nDst : ℕ)
    (v : Fin cCh → (ℤ × ℤ) → ℂ) : Fin cCh → (ℤ × ℤ) → ℂ :=
  fun ch ↦ trigResize nSrc nDst (v ch)

theorem trigResizeChannels_def {cCh : ℕ} (nSrc nDst : ℕ) (v : Fin cCh → (ℤ × ℤ) → ℂ) :
    trigResizeChannels nSrc nDst v = fun ch ↦ trigResize nSrc nDst (v ch) := by rfl

@[simp, grind =] theorem trigResizeChannels_apply {cCh : ℕ} (nSrc nDst : ℕ)
    (v : Fin cCh → (ℤ × ℤ) → ℂ) (ch : Fin cCh) :
    trigResizeChannels nSrc nDst v ch = trigResize nSrc nDst (v ch) := by rfl

/-- Recursive contracting composition with trigonometric-interpolation downsampling to
`min n (m ℓ)` at each level `ℓ` (line 461). -/
noncomputable def spectralUNetResizingContract {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) :
    (ℓ : ℕ) → ℓ ≤ d → (Fin c → (ℤ × ℤ) → ℂ) → Fin c → (ℤ × ℤ) → ℂ
  | ℓ, hℓ, u =>
    let idx : Fin (d + 1) := ⟨ℓ, Nat.lt_succ_of_le hℓ⟩
    if h : ℓ = d then
      spectralUNetContractBlock (min n (m (Fin.last d))) σ P (Fin.last d)
        (trigResizeChannels n (min n (m (Fin.last d))) u)
    else
      let idxNext : Fin (d + 1) := ⟨ℓ + 1, by omega⟩
      spectralUNetContractBlock (min n (m idx)) σ P idx
        (trigResizeChannels (min n (m idxNext)) (min n (m idx))
          (spectralUNetResizingContract n σ P (ℓ + 1) (by omega) u))
termination_by ℓ => d - ℓ

theorem spectralUNetResizingContract_self {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetResizingContract n σ P d (le_refl d) u =
      spectralUNetContractBlock (min n (m (Fin.last d))) σ P (Fin.last d)
        (trigResizeChannels n (min n (m (Fin.last d))) u) := by
  rw [spectralUNetResizingContract]; simp

theorem spectralUNetResizingContract_of_lt {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    {ℓ : ℕ} (hℓ : ℓ < d) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetResizingContract n σ P ℓ (le_of_lt hℓ) u =
      spectralUNetContractBlock (min n (m ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩)) σ P
        ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩
        (trigResizeChannels (min n (m ⟨ℓ + 1, by omega⟩))
          (min n (m ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩))
          (spectralUNetResizingContract n σ P (ℓ + 1) (Nat.succ_le_of_lt hℓ) u)) := by
  rw [spectralUNetResizingContract]; simp [Nat.ne_of_lt hℓ]

/-- Recursive expanding composition with trigonometric-interpolation upsampling from
`min n (m r)` to `min n (m r.succ)` at each level `r + 1` (line 461). -/
noncomputable def spectralUNetResizingExpand {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) :
    (ℓ : ℕ) → ℓ ≤ d → (Fin c → (ℤ × ℤ) → ℂ) → Fin c → (ℤ × ℤ) → ℂ
  | 0, _, u => spectralUNetResizingContract n σ P 0 (Nat.zero_le d) u
  | r + 1, hr, u =>
    let rFin : Fin d := ⟨r, Nat.lt_of_succ_le hr⟩
    spectralUNetExpandBlock (min n (m rFin.succ)) σ P rFin
      (spectralUNetResizingContract n σ P (r + 1) hr u)
      (trigResizeChannels (min n (m rFin.castSucc)) (min n (m rFin.succ))
        (spectralUNetResizingExpand n σ P r (Nat.le_of_succ_le hr) u))

@[simp] theorem spectralUNetResizingExpand_zero {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetResizingExpand n σ P 0 (Nat.zero_le d) u =
      spectralUNetResizingContract n σ P 0 (Nat.zero_le d) u := by
  rw [spectralUNetResizingExpand]

theorem spectralUNetResizingExpand_succ {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    {r : ℕ} (hr : r + 1 ≤ d) (u : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetResizingExpand n σ P (r + 1) hr u =
      spectralUNetExpandBlock (min n (m (⟨r, Nat.lt_of_succ_le hr⟩ : Fin d).succ)) σ P
        ⟨r, Nat.lt_of_succ_le hr⟩
        (spectralUNetResizingContract n σ P (r + 1) hr u)
        (trigResizeChannels
          (min n (m (⟨r, Nat.lt_of_succ_le hr⟩ : Fin d).castSucc))
          (min n (m (⟨r, Nat.lt_of_succ_le hr⟩ : Fin d).succ))
          (spectralUNetResizingExpand n σ P r (Nat.le_of_succ_le hr) u)) := by
  rw [spectralUNetResizingExpand]

/-- Full Spectral U-Net with trigonometric-interpolation downsampling and upsampling
(line 461). -/
noncomputable def spectralUNetResizingEval {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    (uIn : Fin cIn → (ℤ × ℤ) → ℂ) : Fin cIn → (ℤ × ℤ) → ℂ :=
  spectralUNetOutBlock n P
    (trigResizeChannels (min n (m (Fin.last d))) n
      (spectralUNetResizingExpand n σ P d (le_refl d) (spectralUNetInBlock n σ P uIn)))

theorem spectralUNetResizingEval_def {cIn c d mIn : ℕ} {m : Fin (d + 1) → ℕ}
    (n : ℕ) [NeZero n] (σ : ℂ → ℂ) (P : SpectralUNetParams cIn c d mIn m)
    (uIn : Fin cIn → (ℤ × ℤ) → ℂ) :
    spectralUNetResizingEval n σ P uIn =
      spectralUNetOutBlock n P
        (trigResizeChannels (min n (m (Fin.last d))) n
          (spectralUNetResizingExpand n σ P d (le_refl d)
            (spectralUNetInBlock n σ P uIn))) := by rfl

private lemma trigPoly2D_zeroPadGrid_of_le {M L : ℕ} (hML : M ≤ L) (uHat : (ℤ × ℤ) → ℂ) :
    trigPoly2D L (zeroPadGrid M uHat) = trigPoly2D M uHat := by
  ext x; rw [trigPoly2D_apply, trigPoly2D_apply,
    ← Finset.sum_subset (centeredBoxFinset_mono hML)]
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [zeroPadGrid_of_mem M uHat hk]
  · intro k _ hkM; rw [zeroPadGrid_of_notMem M uHat hkM, zero_mul]

private lemma spectralConv_sampleTorusGrid_trigPoly2D_of_le {M m' n : ℕ}
    (hMm : M ≤ m') (hMn : M ≤ n) (hn : 0 < n) (κHat uHat : (ℤ × ℤ) → ℂ) (j : ℤ × ℤ) :
    spectralConv m' n κHat (sampleTorusGrid (trigPoly2D M uHat) n) j =
      trigPoly2D M (fun k ↦ κHat k * uHat k) (gridTorusPoint n j) := by
  have hM_min : M ≤ min m' n := le_min hMm hMn
  have hu_eq : trigPoly2D M uHat = trigPoly2D (min m' n) (zeroPadGrid M uHat) :=
    (trigPoly2D_zeroPadGrid_of_le hM_min uHat).symm
  have hfn : (fun k ↦ κHat k * zeroPadGrid M uHat k) =
      zeroPadGrid M (fun k ↦ κHat k * uHat k) := by
    ext k; by_cases hk : k ∈ centeredBoxFinset M <;> simp [hk]
  rw [spectralConv_eq_spectralConv_min, hu_eq,
    spectralConv_sampleTorusGrid_trigPoly2D (Nat.min_le_right m' n) hn, hfn,
    trigPoly2D_zeroPadGrid_of_le hM_min]

private lemma multiChannelSpectralConv_trigPoly2D_of_le {cOut cIn M m' n : ℕ}
    (hMm : M ≤ m') (hMn : M ≤ n) (hn : 0 < n)
    (κHat : Fin cOut → Fin cIn → (ℤ × ℤ) → ℂ) (uHat : Fin cIn → (ℤ × ℤ) → ℂ) (ch : Fin cOut) :
    multiChannelSpectralConv m' n κHat (fun d ↦ sampleTorusGrid (trigPoly2D M (uHat d)) n) ch =
      sampleTorusGrid (trigPoly2D M (fun k ↦ ∑ d : Fin cIn, κHat ch d k * uHat d k)) n := by
  ext j; rw [multiChannelSpectralConv_apply, sampleTorusGrid_apply, trigPoly2D_gridTorusPoint]
  simp_rw [spectralConv_sampleTorusGrid_trigPoly2D_of_le hMm hMn hn, trigPoly2D_gridTorusPoint,
    Finset.sum_mul]; rw [Finset.sum_comm]

private lemma add_sampleTorusGrid_trigPoly2D {M n : ℕ} (aHat bHat : (ℤ × ℤ) → ℂ) :
    sampleTorusGrid (trigPoly2D M aHat) n + sampleTorusGrid (trigPoly2D M bHat) n =
      sampleTorusGrid (trigPoly2D M (aHat + bHat)) n := by
  ext j; simp only [Pi.add_apply, sampleTorusGrid_apply, trigPoly2D_apply, add_mul,
    Finset.sum_add_distrib]

private lemma trigResizeChannels_trigPoly2D {cCh M nSrc nDst : ℕ}
    (hM : M ≤ nSrc) (hnSrc : 0 < nSrc) (vHat : Fin cCh → (ℤ × ℤ) → ℂ) :
    trigResizeChannels nSrc nDst (fun ch ↦ sampleTorusGrid (trigPoly2D M (vHat ch)) nSrc) =
      fun ch ↦ sampleTorusGrid (trigPoly2D M (vHat ch)) nDst := by
  ext ch j; exact congrFun (trigResize_trigPoly2D hM hnSrc (vHat ch)) j

private lemma contractBlock_id_trigPoly2D {cIn c d mIn M nRes : ℕ} {m : Fin (d + 1) → ℕ}
    (P : SpectralUNetParams cIn c d mIn m) (idx : Fin (d + 1)) (hMm : M ≤ m idx)
    (hMn : M ≤ nRes) (hn : 0 < nRes) (vHat : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetContractBlock nRes id P idx
      (fun ch ↦ sampleTorusGrid (trigPoly2D M (vHat ch)) nRes) =
      fun ch ↦ sampleTorusGrid (trigPoly2D M
        ((fun k ↦ ∑ ch' : Fin c, P.kappaDown idx ch ch' k * vHat ch' k) + vHat ch)) nRes := by
  ext ch j; rw [spectralUNetContractBlock_apply, spectralConvBlock_id,
    multiChannelSpectralConv_trigPoly2D_of_le hMm hMn hn (P.kappaDown idx) vHat ch,
    ← Pi.add_apply, add_sampleTorusGrid_trigPoly2D]

private lemma expandBlock_id_trigPoly2D {cIn c d mIn M nRes : ℕ} {m : Fin (d + 1) → ℕ}
    (P : SpectralUNetParams cIn c d mIn m) (rFin : Fin d) (hMm : M ≤ m rFin.succ)
    (hMn : M ≤ nRes) (hn : 0 < nRes) (sHat uHat : Fin c → (ℤ × ℤ) → ℂ) :
    spectralUNetExpandBlock nRes id P rFin
      (fun ch ↦ sampleTorusGrid (trigPoly2D M (sHat ch)) nRes)
      (fun ch ↦ sampleTorusGrid (trigPoly2D M (uHat ch)) nRes) =
      fun ch ↦ sampleTorusGrid (trigPoly2D M
        ((fun k ↦ ∑ ch' : Fin c, P.kappaUp rFin ch ch' k * (sHat ch' + uHat ch') k) +
          uHat ch)) nRes := by
  have hsum : (fun ch ↦ sampleTorusGrid (trigPoly2D M (sHat ch)) nRes) +
      (fun ch ↦ sampleTorusGrid (trigPoly2D M (uHat ch)) nRes) =
      fun ch ↦ sampleTorusGrid (trigPoly2D M (sHat ch + uHat ch)) nRes := by
    ext ch j; exact congrFun (add_sampleTorusGrid_trigPoly2D (sHat ch) (uHat ch)) j
  ext ch j; rw [spectralUNetExpandBlock_apply, spectralConvBlock_id, hsum,
    multiChannelSpectralConv_trigPoly2D_of_le hMm hMn hn (P.kappaUp rFin)
      (fun ch' ↦ sHat ch' + uHat ch') ch, ← Pi.add_apply, add_sampleTorusGrid_trigPoly2D]

/-- Exact invariance of linear spectral layers (`σ = id`) under trigonometric-interpolation
resizing (line 461): for any band-limited input of degree `M ≤ min n (m 0)`, the resizing
Spectral U-Net produces the exact same output as the unresized Spectral U-Net. -/
theorem spectralUNetResizingEval_id_trigPoly2D {cIn c d mIn M n : ℕ} [NeZero n]
    {m : Fin (d + 1) → ℕ} (P : SpectralUNetParams cIn c d mIn m) (hMm0 : M ≤ m 0)
    (hMn : M ≤ n) (uHat : Fin cIn → (ℤ × ℤ) → ℂ) :
    spectralUNetResizingEval n id P (fun ch ↦ sampleTorusGrid (trigPoly2D M (uHat ch)) n) =
      spectralUNetEval n id P (fun ch ↦ sampleTorusGrid (trigPoly2D M (uHat ch)) n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hM_all : ∀ idx : Fin (d + 1), M ≤ m idx := fun idx ↦
    hMm0.trans (P.hmMono (Fin.zero_le idx))
  have hM_min : ∀ idx : Fin (d + 1), M ≤ min n (m idx) := fun idx ↦ le_min hMn (hM_all idx)
  have hpos_min : ∀ idx : Fin (d + 1), 0 < min n (m idx) := fun idx ↦
    lt_min hn (lt_of_lt_of_le P.hm0 (P.hmMono (Fin.zero_le idx)))
  have hM_in : M ≤ mIn := (hM_all (Fin.last d)).trans P.hmIn
  let uIn : Fin cIn → (ℤ × ℤ) → ℂ := fun ch ↦ sampleTorusGrid (trigPoly2D M (uHat ch)) n
  let h0Hat : Fin c → (ℤ × ℤ) → ℂ :=
    fun ch k ↦ ∑ chIn : Fin cIn, P.kappaIn ch chIn k * uHat chIn k
  have hin_eq : spectralUNetInBlock n id P uIn =
      fun ch ↦ sampleTorusGrid (trigPoly2D M (h0Hat ch)) n := by
    ext ch j; rw [spectralUNetInBlock_apply, spectralConvBlock_id]
    exact congrFun (multiChannelSpectralConv_trigPoly2D_of_le hM_in hMn hn P.kappaIn uHat ch) j
  have hdown_spec : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ d),
      ∃ cHat : Fin c → (ℤ × ℤ) → ℂ,
        spectralUNetResizingContract n id P ℓ hℓ (spectralUNetInBlock n id P uIn) =
          (fun ch ↦ sampleTorusGrid (trigPoly2D M (cHat ch))
            (min n (m ⟨ℓ, Nat.lt_succ_of_le hℓ⟩))) ∧
        spectralUNetContract n id P ℓ hℓ (spectralUNetInBlock n id P uIn) =
          (fun ch ↦ sampleTorusGrid (trigPoly2D M (cHat ch)) n) := by
    suffices hgen : ∀ (k ℓ : ℕ) (hℓ : ℓ ≤ d), d - ℓ = k →
        ∃ cHat : Fin c → (ℤ × ℤ) → ℂ,
          spectralUNetResizingContract n id P ℓ hℓ (spectralUNetInBlock n id P uIn) =
            (fun ch ↦ sampleTorusGrid (trigPoly2D M (cHat ch))
              (min n (m ⟨ℓ, Nat.lt_succ_of_le hℓ⟩))) ∧
          spectralUNetContract n id P ℓ hℓ (spectralUNetInBlock n id P uIn) =
            (fun ch ↦ sampleTorusGrid (trigPoly2D M (cHat ch)) n) from
      fun ℓ hℓ ↦ hgen (d - ℓ) ℓ hℓ rfl
    intro k
    induction k with
    | zero =>
      intro ℓ hℓ hdiff; have heq : ℓ = d := by omega
      subst heq
      refine ⟨fun ch ↦
        (fun k ↦ ∑ ch' : Fin c, P.kappaDown (Fin.last ℓ) ch ch' k * h0Hat ch' k) +
          h0Hat ch, ?_, ?_⟩
      · have hlast : (⟨ℓ, Nat.lt_succ_of_le hℓ⟩ : Fin (ℓ + 1)) = Fin.last ℓ := rfl
        rw [hlast, spectralUNetResizingContract_self, hin_eq,
          trigResizeChannels_trigPoly2D hMn hn]
        exact contractBlock_id_trigPoly2D P (Fin.last ℓ) (hM_all (Fin.last ℓ))
          (hM_min (Fin.last ℓ)) (hpos_min (Fin.last ℓ)) h0Hat
      · rw [spectralUNetContract_self, hin_eq]
        exact contractBlock_id_trigPoly2D P (Fin.last ℓ) (hM_all (Fin.last ℓ)) hMn hn h0Hat
    | succ k ih =>
      intro ℓ hℓ hdiff; have hlt : ℓ < d := by omega
      obtain ⟨cNext, hresNext, hunresNext⟩ := ih (ℓ + 1) (Nat.succ_le_of_lt hlt) (by omega)
      refine ⟨fun ch ↦ (fun k ↦ ∑ ch' : Fin c,
          P.kappaDown ⟨ℓ, Nat.lt_succ_of_lt hlt⟩ ch ch' k * cNext ch' k) + cNext ch, ?_, ?_⟩
      · rw [spectralUNetResizingContract_of_lt n id P hlt, hresNext,
          trigResizeChannels_trigPoly2D (hM_min ⟨ℓ + 1, by omega⟩) (hpos_min ⟨ℓ + 1, by omega⟩)]
        exact contractBlock_id_trigPoly2D P ⟨ℓ, Nat.lt_succ_of_lt hlt⟩
          (hM_all ⟨ℓ, Nat.lt_succ_of_lt hlt⟩) (hM_min ⟨ℓ, Nat.lt_succ_of_lt hlt⟩)
          (hpos_min ⟨ℓ, Nat.lt_succ_of_lt hlt⟩) cNext
      · rw [spectralUNetContract_of_lt n id P hlt, hunresNext]
        exact contractBlock_id_trigPoly2D P ⟨ℓ, Nat.lt_succ_of_lt hlt⟩
          (hM_all ⟨ℓ, Nat.lt_succ_of_lt hlt⟩) hMn hn cNext
  have hup_spec : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ d),
      ∃ uUpHat : Fin c → (ℤ × ℤ) → ℂ,
        spectralUNetResizingExpand n id P ℓ hℓ (spectralUNetInBlock n id P uIn) =
          (fun ch ↦ sampleTorusGrid (trigPoly2D M (uUpHat ch))
            (min n (m ⟨ℓ, Nat.lt_succ_of_le hℓ⟩))) ∧
        spectralUNetExpand n id P ℓ hℓ (spectralUNetInBlock n id P uIn) =
          (fun ch ↦ sampleTorusGrid (trigPoly2D M (uUpHat ch)) n) := by
    intro ℓ hℓ
    induction ℓ with
    | zero =>
      obtain ⟨c0, hres0, hunres0⟩ := hdown_spec 0 (Nat.zero_le d)
      exact ⟨c0, by rw [spectralUNetResizingExpand_zero]; exact hres0,
        by rw [spectralUNetExpand_zero]; exact hunres0⟩
    | succ r ih =>
      obtain ⟨uPrev, hresPrev, hunresPrev⟩ := ih (Nat.le_of_succ_le hℓ)
      obtain ⟨cSkip, hresSkip, hunresSkip⟩ := hdown_spec (r + 1) hℓ
      have hcast : (⟨r, by omega⟩ : Fin d).castSucc = ⟨r, by omega⟩ := rfl
      have hsucc : (⟨r, by omega⟩ : Fin d).succ = ⟨r + 1, by omega⟩ := rfl
      refine ⟨fun ch ↦ (fun k ↦ ∑ ch' : Fin c,
          P.kappaUp ⟨r, by omega⟩ ch ch' k * (cSkip ch' + uPrev ch') k) + uPrev ch, ?_, ?_⟩
      · rw [spectralUNetResizingExpand_succ n id P hℓ, hresSkip, hresPrev, hcast, hsucc,
          trigResizeChannels_trigPoly2D (hM_min ⟨r, by omega⟩) (hpos_min ⟨r, by omega⟩)]
        simpa [hsucc] using expandBlock_id_trigPoly2D P ⟨r, by omega⟩
          (hM_all ⟨r + 1, by omega⟩) (hM_min ⟨r + 1, by omega⟩)
          (hpos_min ⟨r + 1, by omega⟩) cSkip uPrev
      · rw [spectralUNetExpand_succ n id P hℓ, hunresSkip, hunresPrev]
        simpa [hsucc] using expandBlock_id_trigPoly2D P ⟨r, by omega⟩
          (hM_all ⟨r + 1, by omega⟩) hMn hn cSkip uPrev
  obtain ⟨uTopHat, hresTop, hunresTop⟩ := hup_spec d (le_refl d)
  have hlast : Fin.last d = ⟨d, Nat.lt_succ_self d⟩ := rfl
  rw [spectralUNetResizingEval_def, spectralUNetEval_def, hresTop, hunresTop, ← hlast,
    trigResizeChannels_trigPoly2D (hM_min (Fin.last d)) (hpos_min (Fin.last d))]

/-! ### 4. Non-Degenerate Concrete Witness (`d = 1, cIn = 1, c = 1, n = 4`) -/

/-- Non-degenerate depth-`1` Spectral U-Net parameters
(`cIn = 1, c = 1, m = ![2, 3], mIn = 3`). -/
def sampleSpectralUNetParams : SpectralUNetParams 1 1 1 3 ![2, 3] where
  hm0 := by decide
  hmMono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  hmIn := by decide
  kappaIn := fun _ _ _ ↦ 2
  kappaDown := fun ℓ _ _ _ ↦ if ℓ = 0 then 3 else 1
  kappaUp := fun _ _ _ _ ↦ 4
  kappaOut := fun _ _ _ ↦ 5

/-- Non-degenerate constant-mode input (`M = 1`) at resolution `n = 4`. -/
noncomputable def sampleSpectralUNetInput : Fin 1 → (ℤ × ℤ) → ℂ :=
  fun _ ↦ sampleTorusGrid (trigPoly2D 1 (fun _ ↦ 1)) 4

/-- On `sampleSpectralUNetInput`, the linear resizing and unresized depth-`1` Spectral U-Nets
agree identically at `n = 4`. -/
theorem spectralUNetResizingEval_sample_eq :
    spectralUNetResizingEval 4 id sampleSpectralUNetParams sampleSpectralUNetInput =
      spectralUNetEval 4 id sampleSpectralUNetParams sampleSpectralUNetInput :=
  spectralUNetResizingEval_id_trigPoly2D (M := 1) (n := 4) sampleSpectralUNetParams
    (by decide) (by decide) (fun _ _ ↦ 1)

/-- Exact evaluation of the non-degenerate depth-`1` Spectral U-Net at `(0, 0)` on `n = 4`. -/
theorem spectralUNetEval_sample_zero :
    spectralUNetEval 4 id sampleSpectralUNetParams sampleSpectralUNetInput 0 (0, 0) = 480 := by
  have hbox1 : centeredBoxFinset 1 = {((0 : ℤ), (0 : ℤ))} := by
    ext j; rw [mem_centeredBoxFinset, mem_centeredIndexFinset, mem_centeredIndexFinset,
      Finset.mem_singleton, Prod.ext_iff]; omega
  have htp1 : ∀ a : ℂ, sampleTorusGrid (trigPoly2D 1 (fun _ ↦ a)) 4 = fun _ ↦ a := by
    intro a; ext j; rw [sampleTorusGrid_apply, trigPoly2D_apply, hbox1, Finset.sum_singleton,
      mFourier_torusMode_gridTorusPoint]; simp
  have hspec_const : ∀ (m' : ℕ) (hm' : 1 ≤ m') (kVal a : ℂ),
      spectralConv m' 4 (fun _ ↦ kVal) (fun _ ↦ a) = fun _ ↦ kVal * a := by
    intro m' hm' kVal a; rw [← htp1 a, ← htp1 (kVal * a)]; ext j
    rw [spectralConv_sampleTorusGrid_trigPoly2D_of_le hm' (by norm_num) (by norm_num),
      sampleTorusGrid_apply]
  have hIn : spectralUNetInBlock 4 id sampleSpectralUNetParams sampleSpectralUNetInput =
      fun _ _ ↦ 2 := by
    ext ch j; rw [spectralUNetInBlock_apply, spectralConvBlock_id, multiChannelSpectralConv_apply,
      Fin.sum_univ_one]
    dsimp only [sampleSpectralUNetParams]
    have h0 : sampleSpectralUNetInput 0 = fun _ ↦ 1 := htp1 1
    rw [h0, hspec_const 3 (by norm_num) 2 1]; norm_num
  have hDown1 : spectralUNetContract 4 id sampleSpectralUNetParams 1 (le_refl 1)
      (spectralUNetInBlock 4 id sampleSpectralUNetParams sampleSpectralUNetInput) =
      fun _ _ ↦ 4 := by
    rw [spectralUNetContract_self, hIn]; ext ch j
    rw [spectralUNetContractBlock_apply, spectralConvBlock_id, multiChannelSpectralConv_apply,
      Fin.sum_univ_one]; dsimp only [sampleSpectralUNetParams]
    have hm1 : (![2, 3] : Fin 2 → ℕ) (Fin.last 1) = 3 := rfl
    rw [hm1, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : Fin.last 1 ≠ (0 : Fin 2))),
      hspec_const 3 (by norm_num) 1 2]; norm_num
  have hDown0 : spectralUNetContract 4 id sampleSpectralUNetParams 0 (Nat.zero_le 1)
      (spectralUNetInBlock 4 id sampleSpectralUNetParams sampleSpectralUNetInput) =
      fun _ _ ↦ 16 := by
    rw [spectralUNetContract_of_lt 4 id sampleSpectralUNetParams (by norm_num : 0 < 1), hDown1]
    ext ch j; rw [spectralUNetContractBlock_apply, spectralConvBlock_id,
      multiChannelSpectralConv_apply, Fin.sum_univ_one]; dsimp only [sampleSpectralUNetParams]
    have hm0 : (![2, 3] : Fin 2 → ℕ) ⟨0, by norm_num⟩ = 2 := rfl
    have hzero : (⟨0, by norm_num⟩ : Fin 2) = 0 := rfl
    rw [hm0, hzero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hspec_const 2 (by norm_num) 3 4]
    norm_num
  have hUp1 : spectralUNetExpand 4 id sampleSpectralUNetParams 1 (le_refl 1)
      (spectralUNetInBlock 4 id sampleSpectralUNetParams sampleSpectralUNetInput) =
      fun _ _ ↦ 96 := by
    rw [spectralUNetExpand_succ 4 id sampleSpectralUNetParams (le_refl 1),
      spectralUNetExpand_zero, hDown1, hDown0]
    ext ch j; rw [spectralUNetExpandBlock_apply, spectralConvBlock_id,
      multiChannelSpectralConv_apply, Fin.sum_univ_one]; dsimp only [sampleSpectralUNetParams]
    have hm1 : (![2, 3] : Fin 2 → ℕ) (⟨0, by norm_num⟩ : Fin 1).succ = 3 := rfl
    have hadd : ((fun (_ : Fin 1) (_ : ℤ × ℤ) ↦ (4 : ℂ)) +
        fun (_ : Fin 1) (_ : ℤ × ℤ) ↦ (16 : ℂ)) 0 = fun _ ↦ 20 := by
      ext i; simp; norm_num
    rw [hm1, hadd, hspec_const 3 (by norm_num) 4 20]; norm_num
  rw [spectralUNetEval_def, hUp1, spectralUNetOutBlock_eq_sum_zero, Fin.sum_univ_one]
  dsimp only [sampleSpectralUNetParams]; simp [circPadGrid_apply]; norm_num

end SpectralUNet

end Papers.arxiv_2608_05839
