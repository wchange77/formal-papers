module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Marc Gauger, Felix
   Krieg, Jannis Clausius, Stephan ten Brink, "Phase-Equivariant Polar Coded Modulation",
   arXiv:2305.01972 (v1), https://arxiv.org/abs/2305.01972. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01972.BlindPhaseEstimation
public import Papers.arxiv_2305_01972.Constellations
public import Papers.arxiv_2305_01972.PolarCodes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotational Symmetry of Phase-Equivariant Polar Coded Modulation

This module formalizes the codeword-level and signal-set rotational symmetry results of
Geiselhart, Gauger, Krieg, Clausius, and ten Brink (*Phase-Equivariant Polar Coded
Modulation*):

1. Rotation-discriminating index sets $\mathcal{R}_{\mathrm{QPSK}} = \{N-2, N-1\}$,
   $\mathcal{R}_{\mathrm{16-QAM}} = \{N-4, N-3\}$ for $N = 2^{n+2} \ge 4$, and
   $\mathcal{R}_{\mathrm{BPSK}} = \{N-1\}$ for $N = 2^{n+1} \ge 2$, together with their
   cardinalities and 2-cyclic invariance properties.
2. **Theorem 1 (Rotational Symmetry)**: For any 2-cyclic polar code $\mathcal{C}(N, \mathcal{I})$
   with $N = 2^{n+2} \ge 4$, if $\mathcal{R}_{\mathrm{QPSK}} \subseteq \mathcal{I}$ (resp.
   $\mathcal{R}_{\mathrm{16-QAM}} \subseteq \mathcal{I}$), then multiplying any modulated
   codeword $\mathbf{x} \in \mathcal{X}$ by $e^{-j\pi/2}$ produces another modulated codeword
   in $\mathcal{X}$, realized explicitly via the 2-cyclic permutation $\tau$ and addition of row
   $N - 2$ (resp. row $N - 4$) of $G_N$.
3. **BPSK $\pi$-Rotational Symmetry Remark**: If $N - 1 \in \mathcal{I}$ for $N = 2^{n+1}$,
   multiplying any BPSK-modulated codeword by $e^{j\pi} = -1$ yields another BPSK-modulated
   codeword via addition of the all-ones last row of $G_N$.
4. **Constellation $\pi/2$-Invariance Bridge**: Counterclockwise $\pi/2$-rotational closure of
   the QPSK and 16-QAM constellations and $\pi/2$-periodicity of their Maximum Likelihood blind
   phase log-likelihood functions.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2305_01972

open scoped BigOperators

public section

/-! ### Rotation-Discriminating Index Sets $\mathcal{R}$ -/

/-- The rotation-discriminating index set $\mathcal{R}_{\mathrm{QPSK}} = \{N - 2, N - 1\}$ in
$\mathrm{Fin}(2^{n+2})$ for $N = 2^{n+2} \ge 4$. -/
def qpskPhaseIndices (n : ℕ) : Finset (Fin (2 ^ (n + 2))) :=
  {⟨2 ^ (n + 2) - 2, by have := Nat.two_pow_pos (n + 2); omega⟩,
   ⟨2 ^ (n + 2) - 1, by have := Nat.two_pow_pos (n + 2); omega⟩}

theorem qpskPhaseIndices_def (n : ℕ) :
    qpskPhaseIndices n =
      {⟨2 ^ (n + 2) - 2, by have := Nat.two_pow_pos (n + 2); omega⟩,
       ⟨2 ^ (n + 2) - 1, by have := Nat.two_pow_pos (n + 2); omega⟩} := by
  unfold qpskPhaseIndices
  rfl

@[simp]
theorem mem_qpskPhaseIndices_iff (n : ℕ) (i : Fin (2 ^ (n + 2))) :
    i ∈ qpskPhaseIndices n ↔
      i = ⟨2 ^ (n + 2) - 2, by have := Nat.two_pow_pos (n + 2); omega⟩ ∨
      i = ⟨2 ^ (n + 2) - 1, by have := Nat.two_pow_pos (n + 2); omega⟩ := by
  simp [qpskPhaseIndices_def]

@[simp]
theorem qpskPhaseIndices_card (n : ℕ) : (qpskPhaseIndices n).card = 2 := by
  rw [qpskPhaseIndices_def, Finset.card_pair]
  intro h
  have hval := congrArg Fin.val h
  dsimp only at hval
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hpos := Nat.two_pow_pos n
  omega

/-- The QPSK phase-index pair $\{N - 2, N - 1\}$ is invariant under the 2-cyclic permutation
$\tau$ on $\mathrm{Fin}(2^{n+2})$. -/
theorem twoCyclicPerm_mem_qpskPhaseIndices (n : ℕ) :
    ∀ i ∈ qpskPhaseIndices n, twoCyclicPerm (n + 1) i ∈ qpskPhaseIndices n := by
  intro i hi
  rw [mem_qpskPhaseIndices_iff] at hi ⊢
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hpos := Nat.two_pow_pos n
  rcases hi with rfl | rfl
  · right
    ext
    dsimp only
    rw [twoCyclicPerm_val]
    dsimp only
    have hmod : (2 ^ (n + 2) - 2) % 2 = 0 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
    omega
  · left
    ext
    dsimp only
    rw [twoCyclicPerm_val]
    dsimp only
    have hmod : ¬ (2 ^ (n + 2) - 1) % 2 = 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod)]
    omega

/-- In a 2-cyclic information set $\mathcal{I} \subseteq \mathrm{Fin}(2^{n+2})$,
containing $N - 2$ is equivalent to containing both indices of $\mathcal{R}_{\mathrm{QPSK}}$. -/
theorem mem_sub_two_iff_qpskPhaseIndices_subset {n : ℕ}
    {I : Finset (Fin (2 ^ (n + 2)))} (hI : IsTwoCyclicInfoSet (n + 1) I) :
    (⟨2 ^ (n + 2) - 2, by have := Nat.two_pow_pos (n + 2); omega⟩ : Fin (2 ^ (n + 2))) ∈ I ↔
      qpskPhaseIndices n ⊆ I := by
  constructor
  · intro h2 i hi
    rw [mem_qpskPhaseIndices_iff] at hi
    rcases hi with rfl | rfl
    · exact h2
    · have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
      have hpos := Nat.two_pow_pos n
      have hmod : (2 ^ (n + 2) - 2) % 2 = 0 := by omega
      have htau := hI.twoCyclicPerm_of_even hmod h2
      convert htau using 1
      ext
      dsimp only
      rw [twoCyclicPerm_val]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
      omega
  · intro hsub
    exact hsub (by simp)

/-- The rotation-discriminating index set $\mathcal{R}_{\mathrm{16-QAM}} = \{N - 4, N - 3\}$ in
$\mathrm{Fin}(2^{n+2})$ for $N = 2^{n+2} \ge 4$. -/
def qam16PhaseIndices (n : ℕ) : Finset (Fin (2 ^ (n + 2))) :=
  {⟨2 ^ (n + 2) - 4, by have := Nat.two_pow_pos (n + 2); omega⟩,
   ⟨2 ^ (n + 2) - 3, by have := Nat.two_pow_pos (n + 2); omega⟩}

theorem qam16PhaseIndices_def (n : ℕ) :
    qam16PhaseIndices n =
      {⟨2 ^ (n + 2) - 4, by have := Nat.two_pow_pos (n + 2); omega⟩,
       ⟨2 ^ (n + 2) - 3, by have := Nat.two_pow_pos (n + 2); omega⟩} := by
  unfold qam16PhaseIndices
  rfl

@[simp]
theorem mem_qam16PhaseIndices_iff (n : ℕ) (i : Fin (2 ^ (n + 2))) :
    i ∈ qam16PhaseIndices n ↔
      i = ⟨2 ^ (n + 2) - 4, by have := Nat.two_pow_pos (n + 2); omega⟩ ∨
      i = ⟨2 ^ (n + 2) - 3, by have := Nat.two_pow_pos (n + 2); omega⟩ := by
  simp [qam16PhaseIndices_def]

@[simp]
theorem qam16PhaseIndices_card (n : ℕ) : (qam16PhaseIndices n).card = 2 := by
  rw [qam16PhaseIndices_def, Finset.card_pair]
  intro h
  have hval := congrArg Fin.val h
  dsimp only at hval
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hpos := Nat.two_pow_pos n
  omega

/-- The 16-QAM phase-index pair $\{N - 4, N - 3\}$ is invariant under the 2-cyclic permutation
$\tau$ on $\mathrm{Fin}(2^{n+2})$. -/
theorem twoCyclicPerm_mem_qam16PhaseIndices (n : ℕ) :
    ∀ i ∈ qam16PhaseIndices n, twoCyclicPerm (n + 1) i ∈ qam16PhaseIndices n := by
  intro i hi
  rw [mem_qam16PhaseIndices_iff] at hi ⊢
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hpos := Nat.two_pow_pos n
  rcases hi with rfl | rfl
  · right
    ext
    dsimp only
    rw [twoCyclicPerm_val]
    dsimp only
    have hmod : (2 ^ (n + 2) - 4) % 2 = 0 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
    omega
  · left
    ext
    dsimp only
    rw [twoCyclicPerm_val]
    dsimp only
    have hmod : ¬ (2 ^ (n + 2) - 3) % 2 = 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod)]
    omega

/-- In a 2-cyclic information set $\mathcal{I} \subseteq \mathrm{Fin}(2^{n+2})$,
containing $N - 4$ is equivalent to containing both indices of $\mathcal{R}_{\mathrm{16-QAM}}$. -/
theorem mem_sub_four_iff_qam16PhaseIndices_subset {n : ℕ}
    {I : Finset (Fin (2 ^ (n + 2)))} (hI : IsTwoCyclicInfoSet (n + 1) I) :
    (⟨2 ^ (n + 2) - 4, by have := Nat.two_pow_pos (n + 2); omega⟩ : Fin (2 ^ (n + 2))) ∈ I ↔
      qam16PhaseIndices n ⊆ I := by
  constructor
  · intro h4 i hi
    rw [mem_qam16PhaseIndices_iff] at hi
    rcases hi with rfl | rfl
    · exact h4
    · have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
      have hpos := Nat.two_pow_pos n
      have hmod : (2 ^ (n + 2) - 4) % 2 = 0 := by omega
      have htau := hI.twoCyclicPerm_of_even hmod h4
      convert htau using 1
      ext
      dsimp only
      rw [twoCyclicPerm_val]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
      omega
  · intro hsub
    exact hsub (by simp)

/-- The rotation-discriminating index set $\mathcal{R}_{\mathrm{BPSK}} = \{N - 1\}$ in
$\mathrm{Fin}(2^{n+1})$ for $N = 2^{n+1} \ge 2$. -/
def bpskPhaseIndices (n : ℕ) : Finset (Fin (2 ^ (n + 1))) :=
  {⟨2 ^ (n + 1) - 1, by have := Nat.two_pow_pos (n + 1); omega⟩}

theorem bpskPhaseIndices_def (n : ℕ) :
    bpskPhaseIndices n =
      {⟨2 ^ (n + 1) - 1, by have := Nat.two_pow_pos (n + 1); omega⟩} := by
  unfold bpskPhaseIndices
  rfl

@[simp]
theorem mem_bpskPhaseIndices_iff (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    i ∈ bpskPhaseIndices n ↔
      i = ⟨2 ^ (n + 1) - 1, by have := Nat.two_pow_pos (n + 1); omega⟩ := by
  simp [bpskPhaseIndices_def]

@[simp]
theorem bpskPhaseIndices_card (n : ℕ) : (bpskPhaseIndices n).card = 1 := by
  rw [bpskPhaseIndices_def, Finset.card_singleton]

/-- Containing $N - 1$ is equivalent to containing $\mathcal{R}_{\mathrm{BPSK}}$. -/
theorem mem_sub_one_iff_bpskPhaseIndices_subset {n : ℕ}
    {I : Finset (Fin (2 ^ (n + 1)))} :
    (⟨2 ^ (n + 1) - 1, by have := Nat.two_pow_pos (n + 1); omega⟩ : Fin (2 ^ (n + 1))) ∈ I ↔
      bpskPhaseIndices n ⊆ I := by
  simp [bpskPhaseIndices_def]

/-! ### Modulated Polar Codeword Sets $\mathcal{X}$ and BPSK Mapping -/

/-- The set $\mathcal{X}_{\mathrm{QPSK}} = \{\mathrm{map}_{\mathrm{QPSK}}(\mathbf{c}) \mid
\mathbf{c} \in \mathcal{C}(2^{n+2}, \mathcal{I})\}$ of complex QPSK transmit signals. -/
def qpskPolarSignals (n : ℕ) (I : Finset (Fin (2 ^ (n + 2)))) : Set (Fin (2 ^ (n + 1)) → ℂ) :=
  {x | ∃ c ∈ polarCode (n + 2) I,
    x = qpskMap (c ∘ Fin.cast (by ring : 2 * 2 ^ (n + 1) = 2 ^ (n + 2)))}

theorem qpskPolarSignals_def (n : ℕ) (I : Finset (Fin (2 ^ (n + 2)))) :
    qpskPolarSignals n I =
      {x | ∃ c ∈ polarCode (n + 2) I,
        x = qpskMap (c ∘ Fin.cast (by ring : 2 * 2 ^ (n + 1) = 2 ^ (n + 2)))} := by
  unfold qpskPolarSignals
  rfl

@[simp]
theorem mem_qpskPolarSignals_iff (n : ℕ) (I : Finset (Fin (2 ^ (n + 2))))
    (x : Fin (2 ^ (n + 1)) → ℂ) :
    x ∈ qpskPolarSignals n I ↔
      ∃ c ∈ polarCode (n + 2) I,
        x = qpskMap (c ∘ Fin.cast (by ring : 2 * 2 ^ (n + 1) = 2 ^ (n + 2))) := by
  rw [qpskPolarSignals_def]
  rfl

/-- The set $\mathcal{X}_{\mathrm{16-QAM}} = \{\mathrm{map}_{\mathrm{16-QAM}}(\mathbf{c}) \mid
\mathbf{c} \in \mathcal{C}(2^{n+2}, \mathcal{I})\}$ of complex 16-QAM transmit signals. -/
def qam16PolarSignals (n : ℕ) (I : Finset (Fin (2 ^ (n + 2)))) : Set (Fin (2 ^ n) → ℂ) :=
  {x | ∃ c ∈ polarCode (n + 2) I,
    x = qam16Map (c ∘ Fin.cast (by ring : 4 * 2 ^ n = 2 ^ (n + 2)))}

theorem qam16PolarSignals_def (n : ℕ) (I : Finset (Fin (2 ^ (n + 2)))) :
    qam16PolarSignals n I =
      {x | ∃ c ∈ polarCode (n + 2) I,
        x = qam16Map (c ∘ Fin.cast (by ring : 4 * 2 ^ n = 2 ^ (n + 2)))} := by
  unfold qam16PolarSignals
  rfl

@[simp]
theorem mem_qam16PolarSignals_iff (n : ℕ) (I : Finset (Fin (2 ^ (n + 2))))
    (x : Fin (2 ^ n) → ℂ) :
    x ∈ qam16PolarSignals n I ↔
      ∃ c ∈ polarCode (n + 2) I,
        x = qam16Map (c ∘ Fin.cast (by ring : 4 * 2 ^ n = 2 ^ (n + 2))) := by
  rw [qam16PolarSignals_def]
  rfl

/-- BPSK constellation mapper sending $b \in \mathbb{F}_2$ to $2b - 1 \in \{-1, +1\} \subset
\mathbb{C}$. -/
def bpskSymbol (b : ZMod 2) : ℂ :=
  ((2 * b.val - 1 : ℝ) : ℂ)

theorem bpskSymbol_def :
    bpskSymbol = fun b : ZMod 2 ↦ ((2 * b.val - 1 : ℝ) : ℂ) := by
  unfold bpskSymbol
  rfl

@[simp]
theorem bpskSymbol_apply (b : ZMod 2) :
    bpskSymbol b = ((2 * b.val - 1 : ℝ) : ℂ) := by
  unfold bpskSymbol
  rfl

private lemma zmod2_cases_local (u : ZMod 2) : u = 0 ∨ u = 1 := by
  rcases u with ⟨n, hu⟩
  rcases n with _ | _ | n
  · left; rfl
  · right; rfl
  · simp at hu

private lemma zmod2_val_zero_real_local : ((0 : ZMod 2).val : ℝ) = 0 := by simp

private lemma zmod2_val_one_real_local : ((1 : ZMod 2).val : ℝ) = 1 := by
  have h : (1 : ZMod 2).val = 1 := rfl
  rw [h]
  norm_num

/-- Multiplying a BPSK symbol by $e^{j\pi} = -1$ complements its label bit $b \mapsto b + 1$. -/
theorem bpskSymbol_mul_exp_pi (b : ZMod 2) :
    bpskSymbol b * Complex.exp (Complex.I * Real.pi) = bpskSymbol (b + 1) := by
  have hexp : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [hexp, bpskSymbol_apply, bpskSymbol_apply]
  rcases zmod2_cases_local b with rfl | rfl
  · have h1 : ((0 : ZMod 2) + 1) = 1 := rfl
    rw [h1, zmod2_val_zero_real_local, zmod2_val_one_real_local]
    norm_num
  · have h2 : ((1 : ZMod 2) + 1) = 0 := rfl
    rw [h2, zmod2_val_zero_real_local, zmod2_val_one_real_local]
    norm_num

/-- Word-level BPSK mapper sending a binary codeword of length $m$ to $m$ BPSK symbols. -/
def bpskMap {m : ℕ} (c : Fin m → ZMod 2) (i : Fin m) : ℂ :=
  bpskSymbol (c i)

theorem bpskMap_def {m : ℕ} :
    (bpskMap : (Fin m → ZMod 2) → Fin m → ℂ) = fun c i ↦ bpskSymbol (c i) := by
  unfold bpskMap
  rfl

@[simp]
theorem bpskMap_apply {m : ℕ} (c : Fin m → ZMod 2) (i : Fin m) :
    bpskMap c i = bpskSymbol (c i) := by
  unfold bpskMap
  rfl

/-- Rotating a BPSK-mapped codeword by $e^{j\pi}$ complements every codeword bit. -/
theorem bpskMap_mul_exp_pi {m : ℕ} (c : Fin m → ZMod 2) (i : Fin m) :
    bpskMap c i * Complex.exp (Complex.I * Real.pi) = bpskMap (fun j ↦ c j + 1) i := by
  rw [bpskMap_apply, bpskSymbol_mul_exp_pi, bpskMap_apply]

/-- The set $\mathcal{X}_{\mathrm{BPSK}} = \{\mathrm{map}_{\mathrm{BPSK}}(\mathbf{c}) \mid
\mathbf{c} \in \mathcal{C}(2^{n+1}, \mathcal{I})\}$ of complex BPSK transmit signals. -/
def bpskPolarSignals (n : ℕ) (I : Finset (Fin (2 ^ (n + 1)))) : Set (Fin (2 ^ (n + 1)) → ℂ) :=
  {x | ∃ c ∈ polarCode (n + 1) I, x = bpskMap c}

theorem bpskPolarSignals_def (n : ℕ) (I : Finset (Fin (2 ^ (n + 1)))) :
    bpskPolarSignals n I = {x | ∃ c ∈ polarCode (n + 1) I, x = bpskMap c} := by
  unfold bpskPolarSignals
  rfl

@[simp]
theorem mem_bpskPolarSignals_iff (n : ℕ) (I : Finset (Fin (2 ^ (n + 1))))
    (x : Fin (2 ^ (n + 1)) → ℂ) :
    x ∈ bpskPolarSignals n I ↔ ∃ c ∈ polarCode (n + 1) I, x = bpskMap c := by
  rw [bpskPolarSignals_def]
  rfl

/-! ### Theorem 1: Rotational Symmetry for QPSK and 16-QAM Polar Codes -/

private lemma row_mem_polarCode_of_mem {m : ℕ} {I : Finset (Fin (2 ^ m))}
    {r : Fin (2 ^ m)} (hr : r ∈ I) :
    (polarMatrix m).row r ∈ polarCode m I := by
  classical
  rw [mem_polarCode_iff]
  refine ⟨Pi.single ⟨r, hr⟩ 1, ?_⟩
  ext j
  simp only [Matrix.vecMul, dotProduct, polarGeneratorMatrix_apply, Matrix.row_apply]
  rw [Finset.sum_eq_single ⟨r, hr⟩]
  · simp
  · intro s _ hs
    simp [hs]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma qpskRotCodeword_eq_perm_add_row (n : ℕ) (c : Fin (2 ^ (n + 2)) → ZMod 2) :
    qpskRotCodeword (c ∘ Fin.cast (by ring : 2 * 2 ^ (n + 1) = 2 ^ (n + 2))) =
      ((c ∘ twoCyclicPerm (n + 1)) +
        (polarMatrix (n + 2)).row
          ⟨2 ^ (n + 2) - 2, by have := Nat.two_pow_pos (n + 2); omega⟩) ∘
        Fin.cast (by ring : 2 * 2 ^ (n + 1) = 2 ^ (n + 2)) := by
  ext k
  have hcast : 2 * 2 ^ (n + 1) = 2 ^ (n + 2) := by ring
  simp only [qpskRotCodeword_apply, Function.comp_apply, Pi.add_apply, Matrix.row_apply,
    polarMatrix_sub_two_row, Fin.val_cast]
  split_ifs with hmod
  · have htau : twoCyclicPerm (n + 1) (Fin.cast hcast k) =
        Fin.cast hcast ⟨k.val + 1, by omega⟩ := by
      ext
      simp only [Fin.val_cast]
      rw [twoCyclicPerm_val, Fin.val_cast, ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
    rw [htau, add_comm]
  · have htau : twoCyclicPerm (n + 1) (Fin.cast hcast k) =
        Fin.cast hcast ⟨k.val - 1, by omega⟩ := by
      ext
      simp only [Fin.val_cast]
      rw [twoCyclicPerm_val, Fin.val_cast, ite_eq_right_iff.mpr (fun h ↦ absurd h hmod)]
    rw [htau]
    exact (congrArg c (Fin.ext rfl)).trans (add_zero _).symm

/-- For any 2-cyclic polar code $\mathcal{C}(2^{n+2}, \mathcal{I})$ with
$\mathcal{R}_{\mathrm{QPSK}} \subseteq \mathcal{I}$ and any codeword
$\mathbf{c} \in \mathcal{C}(2^{n+2}, \mathcal{I})$, the codeword
$\mathbf{c}' = \mathbf{c} \circ \tau + \mathbf{g}_{N-2}$ lies in
$\mathcal{C}(2^{n+2}, \mathcal{I})$ and satisfies
$\mathrm{map}_{\mathrm{QPSK}}(\mathbf{c}) e^{-j\pi/2} =
\mathrm{map}_{\mathrm{QPSK}}(\mathbf{c}')$. -/
theorem theorem1_qpsk_codeword {n : ℕ} {I : Finset (Fin (2 ^ (n + 2)))}
    (hI : IsTwoCyclicInfoSet (n + 1) I) (hR : qpskPhaseIndices n ⊆ I)
    {c : Fin (2 ^ (n + 2)) → ZMod 2} (hc : c ∈ polarCode (n + 2) I) :
    let c' : Fin (2 ^ (n + 2)) → ZMod 2 :=
      (c ∘ twoCyclicPerm (n + 1)) +
        (polarMatrix (n + 2)).row
          ⟨2 ^ (n + 2) - 2, by have := Nat.two_pow_pos (n + 2); omega⟩
    c' ∈ polarCode (n + 2) I ∧
      ∀ i : Fin (2 ^ (n + 1)),
        qpskMap (c ∘ Fin.cast (by ring : 2 * 2 ^ (n + 1) = 2 ^ (n + 2))) i *
            Complex.exp (-Complex.I * (Real.pi / 2)) =
          qpskMap (c' ∘ Fin.cast (by ring : 2 * 2 ^ (n + 1) = 2 ^ (n + 2))) i := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have htau : c ∘ twoCyclicPerm (n + 1) ∈ polarCode (n + 2) I :=
      lemma1_twoCyclic_automorphism hI hc
    have hr :
        (⟨2 ^ (n + 2) - 2, by have := Nat.two_pow_pos (n + 2); omega⟩ :
          Fin (2 ^ (n + 2))) ∈ I :=
      hR (by simp)
    exact Submodule.add_mem _ htau (row_mem_polarCode_of_mem hr)
  · intro i
    rw [qpskMap_mul_exp_neg_pi_div_two, qpskRotCodeword_eq_perm_add_row]

/-- If $\mathcal{C}(2^{n+2}, \mathcal{I})$ is 2-cyclic and
$\mathcal{R}_{\mathrm{QPSK}} \subseteq \mathcal{I}$, then
$\mathbf{x} e^{-j\pi/2} \in \mathcal{X}_{\mathrm{QPSK}}$ for all
$\mathbf{x} \in \mathcal{X}_{\mathrm{QPSK}}$. -/
theorem theorem1_qpsk_rotational_symmetry {n : ℕ} {I : Finset (Fin (2 ^ (n + 2)))}
    (hI : IsTwoCyclicInfoSet (n + 1) I) (hR : qpskPhaseIndices n ⊆ I)
    {x : Fin (2 ^ (n + 1)) → ℂ} (hx : x ∈ qpskPolarSignals n I) :
    (fun i ↦ x i * Complex.exp (-Complex.I * (Real.pi / 2))) ∈ qpskPolarSignals n I := by
  rcases hx with ⟨c, hc, rfl⟩
  obtain ⟨hc', hmap⟩ := theorem1_qpsk_codeword hI hR hc
  exact ⟨_, hc', funext hmap⟩

/-- Iterated quarter-turn symmetry for QPSK polar signals under $e^{-j m \pi / 2}$ for all
$m \in \mathbb{N}$. -/
theorem theorem1_qpsk_rotational_symmetry_pow {n : ℕ} {I : Finset (Fin (2 ^ (n + 2)))}
    (hI : IsTwoCyclicInfoSet (n + 1) I) (hR : qpskPhaseIndices n ⊆ I)
    {x : Fin (2 ^ (n + 1)) → ℂ} (hx : x ∈ qpskPolarSignals n I) (m : ℕ) :
    (fun i ↦ x i * Complex.exp (-Complex.I * ((m : ℝ) * (Real.pi / 2)))) ∈
      qpskPolarSignals n I := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    have hfun :
        (fun i ↦ x i *
          Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℝ) * (Real.pi / 2)))) =
        (fun i ↦ (x i *
          Complex.exp (-Complex.I * ((m : ℝ) * (Real.pi / 2)))) *
          Complex.exp (-Complex.I * (Real.pi / 2))) := by
      funext i
      push_cast
      have harg :
          -Complex.I * (((m : ℂ) + 1) * ((Real.pi : ℂ) / 2)) =
            -Complex.I * ((m : ℂ) * ((Real.pi : ℂ) / 2)) +
              -Complex.I * ((Real.pi : ℂ) / 2) := by
        ring
      rw [harg, Complex.exp_add, mul_assoc]
    rw [hfun]
    exact theorem1_qpsk_rotational_symmetry hI hR ih

private lemma qam16RotCodeword_eq_perm_add_row (n : ℕ) (c : Fin (2 ^ (n + 2)) → ZMod 2) :
    qam16RotCodeword (c ∘ Fin.cast (by ring : 4 * 2 ^ n = 2 ^ (n + 2))) =
      ((c ∘ twoCyclicPerm (n + 1)) +
        (polarMatrix (n + 2)).row
          ⟨2 ^ (n + 2) - 4, by have := Nat.two_pow_pos (n + 2); omega⟩) ∘
        Fin.cast (by ring : 4 * 2 ^ n = 2 ^ (n + 2)) := by
  ext k
  have hcast : 4 * 2 ^ n = 2 ^ (n + 2) := by ring
  simp only [qam16RotCodeword_apply, Function.comp_apply, Pi.add_apply, Matrix.row_apply,
    polarMatrix_sub_four_row, Fin.val_cast]
  split_ifs with h0 h1 h2
  · have hmod2 : k.val % 2 = 0 := by omega
    have htau : twoCyclicPerm (n + 1) (Fin.cast hcast k) =
        Fin.cast hcast ⟨k.val + 1, by omega⟩ := by
      ext
      simp only [Fin.val_cast]
      rw [twoCyclicPerm_val, Fin.val_cast, ite_eq_left_iff.mpr (fun h ↦ absurd hmod2 h)]
    rw [htau, add_comm]
  · have hmod2 : ¬ k.val % 2 = 0 := by omega
    have htau : twoCyclicPerm (n + 1) (Fin.cast hcast k) =
        Fin.cast hcast ⟨k.val - 1, by omega⟩ := by
      ext
      simp only [Fin.val_cast]
      rw [twoCyclicPerm_val, Fin.val_cast, ite_eq_right_iff.mpr (fun h ↦ absurd h hmod2)]
    rw [htau]
    exact (congrArg c (Fin.ext rfl)).trans (add_zero _).symm
  · have hmod2 : k.val % 2 = 0 := by omega
    have htau : twoCyclicPerm (n + 1) (Fin.cast hcast k) =
        Fin.cast hcast ⟨k.val + 1, by omega⟩ := by
      ext
      simp only [Fin.val_cast]
      rw [twoCyclicPerm_val, Fin.val_cast, ite_eq_left_iff.mpr (fun h ↦ absurd hmod2 h)]
    rw [htau]
    exact (congrArg c (Fin.ext rfl)).trans (add_zero _).symm
  · have hmod2 : ¬ k.val % 2 = 0 := by omega
    have htau : twoCyclicPerm (n + 1) (Fin.cast hcast k) =
        Fin.cast hcast ⟨k.val - 1, by omega⟩ := by
      ext
      simp only [Fin.val_cast]
      rw [twoCyclicPerm_val, Fin.val_cast, ite_eq_right_iff.mpr (fun h ↦ absurd h hmod2)]
    rw [htau]
    exact (congrArg c (Fin.ext rfl)).trans (add_zero _).symm

/-- For any 2-cyclic polar code $\mathcal{C}(2^{n+2}, \mathcal{I})$ with
$\mathcal{R}_{\mathrm{16-QAM}} \subseteq \mathcal{I}$ and any codeword
$\mathbf{c} \in \mathcal{C}(2^{n+2}, \mathcal{I})$, the codeword
$\mathbf{c}' = \mathbf{c} \circ \tau + \mathbf{g}_{N-4}$ lies in
$\mathcal{C}(2^{n+2}, \mathcal{I})$ and satisfies
$\mathrm{map}_{\mathrm{16-QAM}}(\mathbf{c}) e^{-j\pi/2} =
\mathrm{map}_{\mathrm{16-QAM}}(\mathbf{c}')$. -/
theorem theorem1_qam16_codeword {n : ℕ} {I : Finset (Fin (2 ^ (n + 2)))}
    (hI : IsTwoCyclicInfoSet (n + 1) I) (hR : qam16PhaseIndices n ⊆ I)
    {c : Fin (2 ^ (n + 2)) → ZMod 2} (hc : c ∈ polarCode (n + 2) I) :
    let c' : Fin (2 ^ (n + 2)) → ZMod 2 :=
      (c ∘ twoCyclicPerm (n + 1)) +
        (polarMatrix (n + 2)).row
          ⟨2 ^ (n + 2) - 4, by have := Nat.two_pow_pos (n + 2); omega⟩
    c' ∈ polarCode (n + 2) I ∧
      ∀ i : Fin (2 ^ n),
        qam16Map (c ∘ Fin.cast (by ring : 4 * 2 ^ n = 2 ^ (n + 2))) i *
            Complex.exp (-Complex.I * (Real.pi / 2)) =
          qam16Map (c' ∘ Fin.cast (by ring : 4 * 2 ^ n = 2 ^ (n + 2))) i := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have htau : c ∘ twoCyclicPerm (n + 1) ∈ polarCode (n + 2) I :=
      lemma1_twoCyclic_automorphism hI hc
    have hr :
        (⟨2 ^ (n + 2) - 4, by have := Nat.two_pow_pos (n + 2); omega⟩ :
          Fin (2 ^ (n + 2))) ∈ I :=
      hR (by simp)
    exact Submodule.add_mem _ htau (row_mem_polarCode_of_mem hr)
  · intro i
    rw [qam16Map_mul_exp_neg_pi_div_two, qam16RotCodeword_eq_perm_add_row]

/-- If $\mathcal{C}(2^{n+2}, \mathcal{I})$ is 2-cyclic and
$\mathcal{R}_{\mathrm{16-QAM}} \subseteq \mathcal{I}$, then
$\mathbf{x} e^{-j\pi/2} \in \mathcal{X}_{\mathrm{16-QAM}}$ for all
$\mathbf{x} \in \mathcal{X}_{\mathrm{16-QAM}}$. -/
theorem theorem1_qam16_rotational_symmetry {n : ℕ} {I : Finset (Fin (2 ^ (n + 2)))}
    (hI : IsTwoCyclicInfoSet (n + 1) I) (hR : qam16PhaseIndices n ⊆ I)
    {x : Fin (2 ^ n) → ℂ} (hx : x ∈ qam16PolarSignals n I) :
    (fun i ↦ x i * Complex.exp (-Complex.I * (Real.pi / 2))) ∈ qam16PolarSignals n I := by
  rcases hx with ⟨c, hc, rfl⟩
  obtain ⟨hc', hmap⟩ := theorem1_qam16_codeword hI hR hc
  exact ⟨_, hc', funext hmap⟩

/-- Iterated quarter-turn symmetry for 16-QAM polar signals under $e^{-j m \pi / 2}$ for all
$m \in \mathbb{N}$. -/
theorem theorem1_qam16_rotational_symmetry_pow {n : ℕ} {I : Finset (Fin (2 ^ (n + 2)))}
    (hI : IsTwoCyclicInfoSet (n + 1) I) (hR : qam16PhaseIndices n ⊆ I)
    {x : Fin (2 ^ n) → ℂ} (hx : x ∈ qam16PolarSignals n I) (m : ℕ) :
    (fun i ↦ x i * Complex.exp (-Complex.I * ((m : ℝ) * (Real.pi / 2)))) ∈
      qam16PolarSignals n I := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    have hfun :
        (fun i ↦ x i *
          Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℝ) * (Real.pi / 2)))) =
        (fun i ↦ (x i *
          Complex.exp (-Complex.I * ((m : ℝ) * (Real.pi / 2)))) *
          Complex.exp (-Complex.I * (Real.pi / 2))) := by
      funext i
      push_cast
      have harg :
          -Complex.I * (((m : ℂ) + 1) * ((Real.pi : ℂ) / 2)) =
            -Complex.I * ((m : ℂ) * ((Real.pi : ℂ) / 2)) +
              -Complex.I * ((Real.pi : ℂ) / 2) := by
        ring
      rw [harg, Complex.exp_add, mul_assoc]
    rw [hfun]
    exact theorem1_qam16_rotational_symmetry hI hR ih

/-! ### Remark: BPSK $\pi$-Rotational Symmetry -/

/-- **BPSK Codeword Complement Construction**: If $N - 1 \in \mathcal{I}$ for $N = 2^{n+1}$,
then adding the all-ones last row $\mathbf{g}_{N-1}$ of $G_N$ preserves codeword membership and
corresponds to multiplying the BPSK signal by $e^{j\pi} = -1$. -/
theorem remark_bpsk_codeword {n : ℕ} {I : Finset (Fin (2 ^ (n + 1)))}
    (hR : (⟨2 ^ (n + 1) - 1, by have := Nat.two_pow_pos (n + 1); omega⟩ :
      Fin (2 ^ (n + 1))) ∈ I)
    {c : Fin (2 ^ (n + 1)) → ZMod 2} (hc : c ∈ polarCode (n + 1) I) :
    let c' : Fin (2 ^ (n + 1)) → ZMod 2 :=
      c + (polarMatrix (n + 1)).row
        ⟨2 ^ (n + 1) - 1, by have := Nat.two_pow_pos (n + 1); omega⟩
    c' ∈ polarCode (n + 1) I ∧
      ∀ i : Fin (2 ^ (n + 1)),
        bpskMap c i * Complex.exp (Complex.I * Real.pi) = bpskMap c' i := by
  dsimp only
  refine ⟨Submodule.add_mem _ hc (row_mem_polarCode_of_mem hR), fun i ↦ ?_⟩
  rw [bpskMap_mul_exp_pi]
  congr 1
  ext j
  simp [polarMatrix_last_row]

/-- **Remark (BPSK $\pi$-Rotational Symmetry)**: If $N - 1 \in \mathcal{I}$ for $N = 2^{n+1}$,
then $\mathbf{x} e^{j\pi} \in \mathcal{X}_{\mathrm{BPSK}}$ for all
$\mathbf{x} \in \mathcal{X}_{\mathrm{BPSK}}$. -/
theorem remark_bpsk_rotational_symmetry {n : ℕ} {I : Finset (Fin (2 ^ (n + 1)))}
    (hR : (⟨2 ^ (n + 1) - 1, by have := Nat.two_pow_pos (n + 1); omega⟩ :
      Fin (2 ^ (n + 1))) ∈ I)
    {x : Fin (2 ^ (n + 1)) → ℂ} (hx : x ∈ bpskPolarSignals n I) :
    (fun i ↦ x i * Complex.exp (Complex.I * Real.pi)) ∈ bpskPolarSignals n I := by
  rcases hx with ⟨c, hc, rfl⟩
  obtain ⟨hc', hmap⟩ := remark_bpsk_codeword hR hc
  exact ⟨_, hc', funext hmap⟩

/-! ### Constellation $\pi/2$-Invariance Bridge for ML Blind Phase Estimation -/

private lemma exp_neg_I_mul_exp_pos_I_pi_div_two :
    Complex.exp (-Complex.I * (Real.pi / 2)) * Complex.exp (Complex.I * (Real.pi / 2)) = 1 := by
  rw [← Complex.exp_add]
  have harg : -Complex.I * (Real.pi / 2) + Complex.I * (Real.pi / 2) = 0 := by ring
  rw [harg, Complex.exp_zero]

private lemma qpskRotBits_inv_apply (b : Fin 2 → ZMod 2) :
    qpskRotBits ![b 1, 1 + b 0] = b := by
  ext i
  fin_cases i
  · simp only [qpskRotBits_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases zmod2_cases_local (b 0) with hb | hb <;> simp [hb] <;> rfl
  · simp

private lemma qam16RotBits_inv_apply (b : Fin 4 → ZMod 2) :
    qam16RotBits ![b 1, 1 + b 0, b 3, b 2] = b := by
  ext i
  fin_cases i
  · simp only [qam16RotBits_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases zmod2_cases_local (b 0) with hb | hb <;> simp [hb] <;> rfl
  · simp
  · simp
  · simp

/-- The QPSK constellation is non-empty. -/
theorem qpskConstellation_nonempty : qpskConstellation.Nonempty :=
  ⟨qpskSymbol ![0, 0], qpskSymbol_mem_qpskConstellation _⟩

/-- The QPSK constellation is closed under counterclockwise $\pi/2$ rotation
$z \mapsto z e^{j\pi/2}$. -/
theorem qpskConstellation_rot_closed :
    ∀ z ∈ qpskConstellation, z * Complex.exp (Complex.I * (Real.pi / 2)) ∈ qpskConstellation := by
  intro z hz
  rw [mem_qpskConstellation_iff] at hz ⊢
  rcases hz with ⟨b, rfl⟩
  refine ⟨![b 1, 1 + b 0], ?_⟩
  have hrot := qpskSymbol_mul_exp_neg_pi_div_two ![b 1, 1 + b 0]
  rw [qpskRotBits_inv_apply] at hrot
  calc
    qpskSymbol ![b 1, 1 + b 0] =
        qpskSymbol ![b 1, 1 + b 0] *
          (Complex.exp (-Complex.I * (Real.pi / 2)) *
            Complex.exp (Complex.I * (Real.pi / 2))) := by
      rw [exp_neg_I_mul_exp_pos_I_pi_div_two, mul_one]
    _ = (qpskSymbol ![b 1, 1 + b 0] *
          Complex.exp (-Complex.I * (Real.pi / 2))) *
          Complex.exp (Complex.I * (Real.pi / 2)) := by
      ring
    _ = qpskSymbol b * Complex.exp (Complex.I * (Real.pi / 2)) := by
      rw [hrot]

/-- The 16-QAM constellation is non-empty. -/
theorem qam16Constellation_nonempty : qam16Constellation.Nonempty :=
  ⟨qam16Symbol ![0, 0, 0, 0], qam16Symbol_mem_qam16Constellation _⟩

/-- The 16-QAM constellation is closed under counterclockwise $\pi/2$ rotation
$z \mapsto z e^{j\pi/2}$. -/
theorem qam16Constellation_rot_closed :
    ∀ z ∈ qam16Constellation, z * Complex.exp (Complex.I * (Real.pi / 2)) ∈ qam16Constellation := by
  intro z hz
  rw [mem_qam16Constellation_iff] at hz ⊢
  rcases hz with ⟨b, rfl⟩
  refine ⟨![b 1, 1 + b 0, b 3, b 2], ?_⟩
  have hrot := qam16Symbol_mul_exp_neg_pi_div_two ![b 1, 1 + b 0, b 3, b 2]
  rw [qam16RotBits_inv_apply] at hrot
  calc
    qam16Symbol ![b 1, 1 + b 0, b 3, b 2] =
        qam16Symbol ![b 1, 1 + b 0, b 3, b 2] *
          (Complex.exp (-Complex.I * (Real.pi / 2)) *
            Complex.exp (Complex.I * (Real.pi / 2))) := by
      rw [exp_neg_I_mul_exp_pos_I_pi_div_two, mul_one]
    _ = (qam16Symbol ![b 1, 1 + b 0, b 3, b 2] *
          Complex.exp (-Complex.I * (Real.pi / 2))) *
          Complex.exp (Complex.I * (Real.pi / 2)) := by
      ring
    _ = qam16Symbol b * Complex.exp (Complex.I * (Real.pi / 2)) := by
      rw [hrot]

/-- The ML blind phase log-likelihood for QPSK is $\pi/2$-periodic. -/
theorem qpsk_mlPhaseLogLikelihood_add_pi_div_two {Nc : ℕ} (σsq : ℝ)
    (y : Fin Nc → ℂ) (ϕ : ℝ) :
    mlPhaseLogLikelihood qpskConstellation σsq y (ϕ + Real.pi / 2) =
      mlPhaseLogLikelihood qpskConstellation σsq y ϕ :=
  mlPhaseLogLikelihood_add_pi_div_two qpskConstellation_rot_closed σsq y ϕ

/-- The ML blind phase log-likelihood for 16-QAM is $\pi/2$-periodic. -/
theorem qam16_mlPhaseLogLikelihood_add_pi_div_two {Nc : ℕ} (σsq : ℝ)
    (y : Fin Nc → ℂ) (ϕ : ℝ) :
    mlPhaseLogLikelihood qam16Constellation σsq y (ϕ + Real.pi / 2) =
      mlPhaseLogLikelihood qam16Constellation σsq y ϕ :=
  mlPhaseLogLikelihood_add_pi_div_two qam16Constellation_rot_closed σsq y ϕ

/-- The ML blind phase log-likelihood for QPSK depends only on the fractional phase offset
$\phi_{\mathrm{f}} \in [0, \pi/2)$. -/
theorem qpsk_mlPhaseLogLikelihood_eq_fractional {Nc : ℕ} (σsq : ℝ)
    (y : Fin Nc → ℂ) (ϕ : ℝ) :
    mlPhaseLogLikelihood qpskConstellation σsq y ϕ =
      mlPhaseLogLikelihood qpskConstellation σsq y (phaseFractionalPart ϕ) :=
  mlPhaseLogLikelihood_eq_fractional qpskConstellation_rot_closed σsq y ϕ

/-- The ML blind phase log-likelihood for 16-QAM depends only on the fractional phase offset
$\phi_{\mathrm{f}} \in [0, \pi/2)$. -/
theorem qam16_mlPhaseLogLikelihood_eq_fractional {Nc : ℕ} (σsq : ℝ)
    (y : Fin Nc → ℂ) (ϕ : ℝ) :
    mlPhaseLogLikelihood qam16Constellation σsq y ϕ =
      mlPhaseLogLikelihood qam16Constellation σsq y (phaseFractionalPart ϕ) :=
  mlPhaseLogLikelihood_eq_fractional qam16Constellation_rot_closed σsq y ϕ

end

end Papers.arxiv_2305_01972
