module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vatsal Pramod Jha, Udaya Parampalli, Abhay
   Kumar Singh, "A Symbol-Pair Decoder for CSS Codes", arXiv:2409.10979 (v1),
   https://arxiv.org/abs/2409.10979. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.CSSCode
public import Papers.arxiv_2409_10979.QuantumStabilizer
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# CSS Stabilizer Parameters (Theorem 2) and CSS Bit/Phase Reduction (Theorem 5)

This module formalizes Theorem 2 (`\label{css correction}`, `introduction.tex:72–76`) and the
sharp CSS repair of Theorem 5 (`\label{folklore}`, `section2.tex:80–82`) of V. P. Jha,
U. Parampalli, and A. K. Singh, *"A Symbol-Pair Decoder for CSS Codes"* (`arXiv:2409.10979v1`), on
canonical Hilbert-space Pauli and CSS stabilizer carriers under standard Lean axioms. For the
genuine $[[5, 1, 2]]$ non-CSS counterexample refuting literal Theorem 5 for general quantum codes
(Erratum #2), see `Papers.arxiv_2409_10979.FolkloreCounterexample`.

1. **CSS stabilizer construction and Theorem 2**:
   - `cssStabilizer C₁ C₂ = C₁.euclideanDual.prod C₂` (matching the paper's check matrix
     $\begin{bmatrix} H_{C_1} & 0 \\ 0 & H_{C_2^\perp} \end{bmatrix}$ and its symplectic dual
     $C_2^{\perp_{\mathrm{Euc}}} \times C_1$).
   - `css_parityCheck_mul_transpose_eq_zero_iff` ($H_1 H_2^T = 0 \iff C_2 \subseteq C_1$).
   - `css_correction` (symplectic form) and `css_quantum_code_parameters` (genuine Hilbert-space
     `QuantumCode.cssStabilizerSubgroup H₁ H₂` with $|G| = 2^{n + k_2 - k_1}$, true codespace
     dimension $\dim_{\mathbb{C}} C(G) = 2^{k_1 - k_2}$ correcting the paper's typographical
     $2^{n + k_2 - k_1}$, and minimum distance at least
     $\min(d_{\mathrm{H}}(C_1), d_{\mathrm{H}}(C_2^{\perp_{\mathrm{Euc}}}))$).
2. **Theorem 5 (`\label{folklore}`, sharp CSS repair)**:
   - `folklore_css_syndrome_correction` (CSS syndrome form) and
     `folklore_css_quantum_error_correction` (genuine Hilbert-space Knill–Laflamme form on
     `QuantumCode.cssStabilizerSubgroup HX HZ`): for any CSS code, correcting all bit-flip errors
     and all phase-flip errors of weight at most $t$ implies correcting all combined Pauli errors
     of symplectic weight at most $t$.

## Main declarations

* `Papers.arxiv_2409_10979.cssStabilizer`,
  `Papers.arxiv_2409_10979.symplecticDual_cssStabilizer`,
  `Papers.arxiv_2409_10979.isSymplecticSelfOrthogonal_cssStabilizer_iff`,
  `Papers.arxiv_2409_10979.finrank_cssStabilizer`,
  `Papers.arxiv_2409_10979.css_parityCheck_mul_transpose_eq_zero_iff`,
  `Papers.arxiv_2409_10979.css_correction`,
  `Papers.arxiv_2409_10979.css_quantum_code_parameters`.
* `Papers.arxiv_2409_10979.folklore_css_syndrome_correction`,
  `Papers.arxiv_2409_10979.folklore_css_quantum_error_correction`.
-/

namespace Papers.arxiv_2409_10979

open PaperLib
open scoped Matrix

public section

/-! ### 1. Theorem 2: CSS stabilizer code and Hilbert-space parameters -/

/-- The CSS binary symplectic stabilizer subspace
$S = C_1^{\perp_{\mathrm{Euc}}} \times C_2 \subseteq (\mathbb{F}_2^n)^2$ matching the CSS check
matrix $\begin{bmatrix} H_{C_1} & 0 \\ 0 & H_{C_2^\perp} \end{bmatrix}$
(`introduction.tex:63–67`). -/
def cssStabilizer {n : ℕ} (C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  C₁.euclideanDual.prod C₂

/-- Definitional expansion of `cssStabilizer`. -/
theorem cssStabilizer_def {n : ℕ} (C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    cssStabilizer C₁ C₂ = C₁.euclideanDual.prod C₂ := by rfl

/-- Membership characterization for `cssStabilizer C₁ C₂`. -/
@[simp, grind =]
theorem mem_cssStabilizer_iff {n : ℕ} {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    x ∈ cssStabilizer C₁ C₂ ↔ x.1 ∈ C₁.euclideanDual ∧ x.2 ∈ C₂ := Iff.rfl

/-- The symplectic dual of `cssStabilizer C₁ C₂` is $C_2^{\perp_{\mathrm{Euc}}} \times C_1$. -/
@[simp]
theorem symplecticDual_cssStabilizer {n : ℕ} (C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    symplecticDual (cssStabilizer C₁ C₂) = C₂.euclideanDual.prod C₁ := by
  rw [symplecticDual_def, cssStabilizer_def, TauCeti.symplecticDual_prod,
    Submodule.euclideanDual_euclideanDual]

/-- `cssStabilizer C₁ C₂` is symplectic self-orthogonal if and only if $C_2 \subseteq C_1$. -/
theorem isSymplecticSelfOrthogonal_cssStabilizer_iff {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} :
    IsSymplecticSelfOrthogonal (cssStabilizer C₁ C₂) ↔ C₂ ≤ C₁ := by
  rw [isSymplecticSelfOrthogonal_def, symplecticDual_cssStabilizer, cssStabilizer_def]
  constructor
  · intro h c hc
    have hmem : ((0 : Fin n → ZMod 2), c) ∈ C₁.euclideanDual.prod C₂ :=
      ⟨C₁.euclideanDual.zero_mem, hc⟩
    exact (h hmem).2
  · intro h ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    exact ⟨Submodule.euclideanDual_antitone h hx₁, h hx₂⟩

/-- Stabilizer dimension of `cssStabilizer C₁ C₂`:
$\dim (C_1^{\perp_{\mathrm{Euc}}} \times C_2) = (n - \dim C_1) + \dim C_2$. -/
theorem finrank_cssStabilizer {n : ℕ} (C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    Module.finrank (ZMod 2) (cssStabilizer C₁ C₂) + Module.finrank (ZMod 2) C₁ =
      n + Module.finrank (ZMod 2) C₂ := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C₁
  rw [Fintype.card_fin] at hsum
  have hprod :
      Module.finrank (ZMod 2) (cssStabilizer C₁ C₂) =
        Module.finrank (ZMod 2) C₁.euclideanDual + Module.finrank (ZMod 2) C₂ := by
    rw [cssStabilizer_def, (Submodule.prodEquiv C₁.euclideanDual C₂).finrank_eq,
      Module.finrank_prod]
  omega

/-- If $H_1$ is a parity-check matrix for $C_1$ and $H_2$ is a parity-check matrix for
$C_2^{\perp_{\mathrm{Euc}}}$, then the CSS orthogonality condition `QuantumCode.IsCSSPair H₁ H₂`
($H_1 H_2^T = 0$) holds if and only if $C_2 \subseteq C_1$. -/
theorem css_parityCheck_mul_transpose_eq_zero_iff {n : ℕ} {ρ₁ ρ₂ : Type*} [Finite ρ₂]
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {H₁ : Matrix ρ₁ (Fin n) (ZMod 2)} {H₂ : Matrix ρ₂ (Fin n) (ZMod 2)}
    (hH₁ : C₁.IsParityCheckMatrix H₁)
    (hH₂ : TauCeti.LinearCode.IsParityCheckMatrix C₂.euclideanDual H₂) :
    QuantumCode.IsCSSPair H₁ H₂ ↔ C₂ ≤ C₁ := by
  cases nonempty_fintype ρ₂
  have hG₂ : C₂.IsGeneratorMatrix H₂ := by
    have h := TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH₂
    rwa [Submodule.euclideanDual_euclideanDual] at h
  rw [QuantumCode.isCSSPair_iff]
  rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hH₁
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG₂
  rw [← Matrix.generatedBy_le_checkedBy_iff, hG₂, hH₁]

/-- **Theorem 2 (`\label{css correction}`, symplectic form)**: for binary linear codes
$C_2 \subseteq C_1 \subseteq \mathbb{F}_2^n$ with $\dim C_1 = k_1$ and
$\dim C_2^{\perp_{\mathrm{Euc}}} = n - k_2$ ($k_2 \le n$), `cssStabilizer C₁ C₂` is symplectic
self-orthogonal of dimension $n + k_2 - k_1$, encodes $k_1 - k_2$ logical qubits, and every
undetected nontrivial error $x \in S^{\perp_{\mathrm{symp}}} \setminus S$ has symplectic weight
at least $\min(d_{\mathrm{H}}(C_1), d_{\mathrm{H}}(C_2^{\perp_{\mathrm{Euc}}}))$. -/
theorem css_correction {n k₁ k₂ : ℕ} {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hsub : C₂ ≤ C₁)
    (hk₁ : Module.finrank (ZMod 2) C₁ = k₁)
    (hk₂ : Module.finrank (ZMod 2) C₂.euclideanDual = n - k₂)
    (hk₂_le : k₂ ≤ n := by omega) :
    IsSymplecticSelfOrthogonal (cssStabilizer C₁ C₂) ∧
      Module.finrank (ZMod 2) (cssStabilizer C₁ C₂) = n + k₂ - k₁ ∧
      n - Module.finrank (ZMod 2) (cssStabilizer C₁ C₂) = k₁ - k₂ ∧
      (∀ x ∈ (symplecticDual (cssStabilizer C₁ C₂) :
          Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) \
        (cssStabilizer C₁ C₂ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))),
        min (C₁ : Set (Fin n → ZMod 2)).hammingMinDist
          (C₂.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist ≤
          symplecticWeight x) ∧
      (C₂ < C₁ →
        min (C₁ : Set (Fin n → ZMod 2)).hammingMinDist
          (C₂.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist ≤
          symplecticCodeDist (cssStabilizer C₁ C₂)) := by
  have hsum₂ := Submodule.finrank_add_finrank_euclideanDual C₂
  rw [Fintype.card_fin] at hsum₂
  have hsum₁ := Submodule.finrank_add_finrank_euclideanDual C₁
  rw [Fintype.card_fin] at hsum₁
  have hmono := Submodule.finrank_mono hsub
  have hfin := finrank_cssStabilizer C₁ C₂
  have hbound :
      ∀ x ∈ (symplecticDual (cssStabilizer C₁ C₂) :
          Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) \
        (cssStabilizer C₁ C₂ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))),
        min (C₁ : Set (Fin n → ZMod 2)).hammingMinDist
          (C₂.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist ≤
          symplecticWeight x := by
    intro x ⟨hx_dual, hx_not⟩
    rw [SetLike.mem_coe, symplecticDual_cssStabilizer, Submodule.mem_prod] at hx_dual
    rw [SetLike.mem_coe, mem_cssStabilizer_iff] at hx_not
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := by
        intro hx2
        exact hx_not ⟨hx1 ▸ C₁.euclideanDual.zero_mem, hx2 ▸ C₂.zero_mem⟩
      have hd1 : (C₁ : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm x.2 :=
        Set.hammingMinDist_le_hammingNorm C₁.zero_mem hx_dual.2 hx2
      exact (min_le_left _ _).trans (hd1.trans (TauCeti.hammingNorm_snd_le_symplecticWeight x))
    · have hd2 : (C₂.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist ≤ hammingNorm x.1 :=
        Set.hammingMinDist_le_hammingNorm C₂.euclideanDual.zero_mem hx_dual.1 hx1
      exact (min_le_right _ _).trans (hd2.trans (TauCeti.hammingNorm_fst_le_symplecticWeight x))
  refine ⟨isSymplecticSelfOrthogonal_cssStabilizer_iff.mpr hsub, by omega, by omega, hbound, ?_⟩
  intro hlt
  obtain ⟨c, hc₁, hc₂⟩ := IsConcreteLE.exists_of_lt hlt
  have hmem : ((0 : Fin n → ZMod 2), c) ∈
      (symplecticDual (cssStabilizer C₁ C₂) :
        Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) \
      (cssStabilizer C₁ C₂ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))) := by
    refine ⟨?_, fun h ↦ hc₂ h.2⟩
    rw [SetLike.mem_coe, symplecticDual_cssStabilizer, Submodule.mem_prod]
    exact ⟨C₂.euclideanDual.zero_mem, hc₁⟩
  rw [symplecticCodeDist_def]
  refine le_csInf ⟨symplecticWeight (0, c), ⟨(0, c), hmem, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hbound y hy

/-- **Theorem 2 (`\label{css correction}`, genuine Hilbert-space CSS stabilizer subgroup)**:
for binary linear codes $C_2 \subseteq C_1 \subseteq \mathbb{F}_2^n$ with $\dim C_1 = k_1$,
$\dim C_2^{\perp_{\mathrm{Euc}}} = n - k_2$ ($k_2 \le n$), and parity-check matrices $H_1$ for
$C_1$ and $H_2$ for $C_2^{\perp_{\mathrm{Euc}}}$, the canonical CSS stabilizer subgroup
$G = \mathrm{QuantumCode.cssStabilizerSubgroup}\ H_1\ H_2 \le \mathcal{P}_n$ satisfies:
1. `QuantumCode.IsCSSPair H₁ H₂` and `QuantumCode.IsStabilizerSubgroup G`;
2. $|G| = 2^{n + k_2 - k_1}$;
3. $\dim_{\mathbb{C}} C(G) = 2^{k_1 - k_2}$ (the true CSS codespace dimension, correcting the
   paper's typographical $2^{n + k_2 - k_1}$);
4. whenever $C_2 < C_1$,
   $\min(d_{\mathrm{H}}(C_1), d_{\mathrm{H}}(C_2^{\perp_{\mathrm{Euc}}})) \le
   \mathrm{stabilizerMinDist}(G)$. -/
theorem css_quantum_code_parameters {n k₁ k₂ : ℕ} {ρ₁ ρ₂ : Type*} [Finite ρ₁] [Finite ρ₂]
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hsub : C₂ ≤ C₁)
    (hk₁ : Module.finrank (ZMod 2) C₁ = k₁)
    (hk₂ : Module.finrank (ZMod 2) C₂.euclideanDual = n - k₂)
    (hk₂_le : k₂ ≤ n := by omega)
    {H₁ : Matrix ρ₁ (Fin n) (ZMod 2)} {H₂ : Matrix ρ₂ (Fin n) (ZMod 2)}
    (hH₁ : C₁.IsParityCheckMatrix H₁)
    (hH₂ : TauCeti.LinearCode.IsParityCheckMatrix C₂.euclideanDual H₂) :
    let G := QuantumCode.cssStabilizerSubgroup H₁ H₂
    QuantumCode.IsCSSPair H₁ H₂ ∧
      QuantumCode.IsStabilizerSubgroup G ∧
      Nat.card G = 2 ^ (n + k₂ - k₁) ∧
      Module.finrank ℂ (QuantumCode.stabilizerCodespace G) = 2 ^ (k₁ - k₂) ∧
      (C₂ < C₁ →
        min (C₁ : Set (Fin n → ZMod 2)).hammingMinDist
          (C₂.euclideanDual : Set (Fin n → ZMod 2)).hammingMinDist ≤
          QuantumCode.stabilizerMinDist G) := by
  cases nonempty_fintype ρ₁
  cases nonempty_fintype ρ₂
  dsimp only
  set G := QuantumCode.cssStabilizerSubgroup H₁ H₂
  have hcss : QuantumCode.IsCSSPair H₁ H₂ :=
    (css_parityCheck_mul_transpose_eq_zero_iff hH₁ hH₂).mpr hsub
  have hstab : QuantumCode.IsStabilizerSubgroup G :=
    QuantumCode.isStabilizerSubgroup_cssStabilizerSubgroup hcss
  have hgen₁ : H₁.generatedBy = C₁.euclideanDual := by
    have h := TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH₁
    rw [TauCeti.LinearCode.isGeneratorMatrix_def] at h
    exact h
  have hgen₂ : H₂.generatedBy = C₂ := by
    have h := TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH₂
    rw [Submodule.euclideanDual_euclideanDual, TauCeti.LinearCode.isGeneratorMatrix_def] at h
    exact h
  have hchk₁ : H₁.checkedBy = C₁ := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hH₁
    exact hH₁
  have hchk₂ : H₂.checkedBy = C₂.euclideanDual := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hH₂
    exact hH₂
  have hsum₁ := Submodule.finrank_add_finrank_euclideanDual C₁
  have hsum₂ := Submodule.finrank_add_finrank_euclideanDual C₂
  rw [Fintype.card_fin] at hsum₁ hsum₂
  have hmono := Submodule.finrank_mono hsub
  have hcard : Nat.card G = 2 ^ (n + k₂ - k₁) := by
    rw [QuantumCode.natCard_cssStabilizerSubgroup hcss, hgen₁, hgen₂]
    congr 1
    omega
  have hdim : Module.finrank ℂ (QuantumCode.stabilizerCodespace G) = 2 ^ (k₁ - k₂) := by
    rw [QuantumCode.finrank_stabilizerCodespace_cssStabilizerSubgroup hcss, Fintype.card_fin,
      hchk₁, hchk₂]
    congr 1
    omega
  refine ⟨hcss, hstab, hcard, hdim, ?_⟩
  intro hlt
  have hlt_dual : C₁.euclideanDual < C₂.euclideanDual := by
    refine lt_of_le_of_ne (Submodule.euclideanDual_antitone hsub) fun heq ↦ ?_
    have hCeq : C₁ = C₂ := by
      have h := congrArg Submodule.euclideanDual heq
      simpa only [Submodule.euclideanDual_euclideanDual] using h
    exact hlt.ne' hCeq
  obtain ⟨x, hx₂, hx₁⟩ := IsConcreteLE.exists_of_lt hlt_dual
  obtain ⟨z, hz₁, hz₂⟩ := IsConcreteLE.exists_of_lt hlt
  have hneX : ∃ x : Fin n → ZMod 2, x ∈ H₂.checkedBy ∧ x ∉ H₁.generatedBy :=
    ⟨x, hchk₂.symm ▸ hx₂, hgen₁.symm ▸ hx₁⟩
  have hneZ : ∃ z : Fin n → ZMod 2, z ∈ H₁.checkedBy ∧ z ∉ H₂.generatedBy :=
    ⟨z, hchk₁.symm ▸ hz₁, hgen₂.symm ▸ hz₂⟩
  rw [QuantumCode.stabilizerMinDist_cssStabilizerSubgroup_eq_cssMinDist hcss hneX hneZ,
    QuantumCode.cssMinDist_def]
  refine le_min ?_ ?_
  · rw [QuantumCode.le_cssDistX_iff hneX]
    intro v hv_chk hv_not
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_not (h0 ▸ H₁.generatedBy.zero_mem)
    rw [hchk₂] at hv_chk
    exact (min_le_right _ _).trans
      (Set.hammingMinDist_le_hammingNorm C₂.euclideanDual.zero_mem hv_chk hv_ne)
  · rw [QuantumCode.le_cssDistZ_iff hneZ]
    intro v hv_chk hv_not
    have hv_ne : v ≠ 0 := fun h0 ↦ hv_not (h0 ▸ H₂.generatedBy.zero_mem)
    rw [hchk₁] at hv_chk
    exact (min_le_left _ _).trans
      (Set.hammingMinDist_le_hammingNorm C₁.zero_mem hv_chk hv_ne)

/-! ### 2. Theorem 5: sharp CSS repair -/

/-- **Theorem 5 (CSS syndrome form)**: if a CSS syndrome map `(H₁ b, H₂ a)` uniquely identifies all
pure bit-flip errors `(a | 0)` of weight at most $t$ and all pure phase-flip errors `(0 | b)` of
weight at most $t$, then it uniquely identifies all combined errors $e = (a \mid b)$ of symplectic
weight at most $t$. -/
theorem folklore_css_syndrome_correction {n t : ℕ} {ρ₁ ρ₂ : Type*}
    (H₁ : Matrix ρ₁ (Fin n) (ZMod 2)) (H₂ : Matrix ρ₂ (Fin n) (ZMod 2))
    (hbit : ∀ a₁ a₂ : Fin n → ZMod 2,
      hammingNorm a₁ ≤ t → hammingNorm a₂ ≤ t → H₂ *ᵥ a₁ = H₂ *ᵥ a₂ → a₁ = a₂)
    (hphase : ∀ b₁ b₂ : Fin n → ZMod 2,
      hammingNorm b₁ ≤ t → hammingNorm b₂ ≤ t → H₁ *ᵥ b₁ = H₁ *ᵥ b₂ → b₁ = b₂)
    {e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (he₁ : symplecticWeight e₁ ≤ t) (he₂ : symplecticWeight e₂ ≤ t)
    (h1 : H₁ *ᵥ e₁.2 = H₁ *ᵥ e₂.2) (h2 : H₂ *ᵥ e₁.1 = H₂ *ᵥ e₂.1) :
    e₁ = e₂ :=
  Prod.ext
    (hbit e₁.1 e₂.1 ((TauCeti.hammingNorm_fst_le_symplecticWeight e₁).trans he₁)
      ((TauCeti.hammingNorm_fst_le_symplecticWeight e₂).trans he₂) h2)
    (hphase e₁.2 e₂.2 ((TauCeti.hammingNorm_snd_le_symplecticWeight e₁).trans he₁)
      ((TauCeti.hammingNorm_snd_le_symplecticWeight e₂).trans he₂) h1)

/-- **Theorem 5 (genuine Hilbert-space CSS Knill–Laflamme form)**: for any CSS stabilizer subgroup
$G = \mathrm{QuantumCode.cssStabilizerSubgroup}\ H_X\ H_Z$ (`IsCSSPair HX HZ`), if every pure
bit-flip error $X^a$ ($\mathrm{wt}_{\mathrm{H}}(a) \le 2 t$) in $\ker H_Z$ lies in the row space
of $H_X$ and every pure phase-flip error $Z^b$ ($\mathrm{wt}_{\mathrm{H}}(b) \le 2 t$) in
$\ker H_X$ lies in the row space of $H_Z$, then every pair of Pauli errors
$E_1, E_2 \in \mathcal{P}_n$ with $\mathrm{wt}(E_1), \mathrm{wt}(E_2) \le t$ satisfies the exact
Knill–Laflamme error-correction condition on `QuantumCode.stabilizerCodespace G`. -/
theorem folklore_css_quantum_error_correction {n t : ℕ} {rX rZ : Type*} [Fintype rX] [Fintype rZ]
    {HX : Matrix rX (Fin n) (ZMod 2)} {HZ : Matrix rZ (Fin n) (ZMod 2)}
    (hcss : QuantumCode.IsCSSPair HX HZ)
    (hbit : ∀ a : Fin n → ZMod 2, hammingNorm a ≤ 2 * t →
      a ∈ HZ.checkedBy → a ∈ HX.generatedBy)
    (hphase : ∀ b : Fin n → ZMod 2, hammingNorm b ≤ 2 * t →
      b ∈ HX.checkedBy → b ∈ HZ.generatedBy)
    {E₁ E₂ : Matrix.pauliGroup (Fin n)}
    (hE₁ : QuantumCode.pauliWeight E₁ ≤ t) (hE₂ : QuantumCode.pauliWeight E₂ ≤ t) :
    let G := QuantumCode.cssStabilizerSubgroup HX HZ
    ∃ lam : ℂ, ∀ ψ ∈ QuantumCode.stabilizerCodespace G,
      ∀ φ ∈ QuantumCode.stabilizerCodespace G,
        star ψ ⬝ᵥ ((E₁⁻¹ * E₂).1.1 *ᵥ φ) = lam * (star ψ ⬝ᵥ φ) := by
  dsimp only
  set G := QuantumCode.cssStabilizerSubgroup HX HZ
  have hstab := QuantumCode.isStabilizerSubgroup_cssStabilizerSubgroup hcss
  by_cases hnorm : E₁⁻¹ * E₂ ∈ Subgroup.normalizer
      (G.subgroupOf (Matrix.pauliGroup (Fin n)) : Set (Matrix.pauliGroup (Fin n)))
  · set E := E₁⁻¹ * E₂
    set a := (Matrix.pauliSymplecticRepr E).1
    set b := (Matrix.pauliSymplecticRepr E).2
    have hE_wt : symplecticWeight (a, b) ≤ 2 * t := by
      have hrepr : Matrix.pauliSymplecticRepr E =
          Matrix.pauliSymplecticRepr E₁ + Matrix.pauliSymplecticRepr E₂ := by
        have hinv : Matrix.pauliSymplecticRepr E₁⁻¹ = Matrix.pauliSymplecticRepr E₁ := by
          have h0 := Matrix.pauliSymplecticRepr_mul E₁⁻¹ E₁
          rw [inv_mul_cancel, Matrix.pauliSymplecticRepr_one] at h0
          ext i
          · exact CharTwo.add_eq_zero.mp (congrFun (congrArg Prod.fst h0) i).symm
          · exact CharTwo.add_eq_zero.mp (congrFun (congrArg Prod.snd h0) i).symm
        rw [show E = E₁⁻¹ * E₂ from rfl, Matrix.pauliSymplecticRepr_mul, hinv]
      have h1 : symplecticWeight (Matrix.pauliSymplecticRepr E₁) ≤ t := by
        rwa [← pauliSymplecticWeight_eq_symplecticWeight, ← QuantumCode.pauliWeight_def]
      have h2 : symplecticWeight (Matrix.pauliSymplecticRepr E₂) ≤ t := by
        rwa [← pauliSymplecticWeight_eq_symplecticWeight, ← QuantumCode.pauliWeight_def]
      have hpair : (a, b) = Matrix.pauliSymplecticRepr E := rfl
      rw [hpair, hrepr]
      calc symplecticWeight (Matrix.pauliSymplecticRepr E₁ + Matrix.pauliSymplecticRepr E₂)
          ≤ symplecticWeight (Matrix.pauliSymplecticRepr E₁) +
              symplecticWeight (Matrix.pauliSymplecticRepr E₂) :=
            symplecticWeight_add_le _ _
        _ ≤ t + t := Nat.add_le_add h1 h2
        _ = 2 * t := (two_mul t).symm
    have hcomm := hstab.mem_normalizer_iff_commute.mp hnorm
    have ha_chk : a ∈ HZ.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext j
      have hmemZ : Matrix.pauliOpUnitary 0 (HZ.row j) ∈ G :=
        (QuantumCode.mem_cssStabilizerSubgroup_iff hcss).mpr
          ⟨0, HX.generatedBy.zero_mem, HZ.row j,
            by rw [Matrix.generatedBy_eq_span_rows]; exact Submodule.subset_span ⟨j, rfl⟩, rfl⟩
      have hcj : Commute E ⟨Matrix.pauliOpUnitary 0 (HZ.row j),
          Matrix.pauliOpUnitary_mem_pauliGroup 0 (HZ.row j)⟩ :=
        Subtype.ext (hcomm _ hmemZ)
      have hp := (Matrix.mem_pauliGroup_comm_iff _ _).mp hcj
      rw [Matrix.pauliSymplecticRepr_pauliOp, QuantumCode.symplecticPairing_def] at hp
      have hp' : HZ.row j ⬝ᵥ a = 0 := by simpa [dotProduct_comm, a] using hp
      simpa [Matrix.mulVec, Matrix.row] using hp'
    have hb_chk : b ∈ HX.checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      ext i
      have hmemX : Matrix.pauliOpUnitary (HX.row i) 0 ∈ G :=
        (QuantumCode.mem_cssStabilizerSubgroup_iff hcss).mpr
          ⟨HX.row i,
            by rw [Matrix.generatedBy_eq_span_rows]; exact Submodule.subset_span ⟨i, rfl⟩,
            0, HZ.generatedBy.zero_mem, rfl⟩
      have hci : Commute E ⟨Matrix.pauliOpUnitary (HX.row i) 0,
          Matrix.pauliOpUnitary_mem_pauliGroup (HX.row i) 0⟩ :=
        Subtype.ext (hcomm _ hmemX)
      have hp := (Matrix.mem_pauliGroup_comm_iff _ _).mp hci
      rw [Matrix.pauliSymplecticRepr_pauliOp, QuantumCode.symplecticPairing_def] at hp
      have hp' : HX.row i ⬝ᵥ b = 0 := by simpa [dotProduct_comm, b] using hp
      simpa [Matrix.mulVec, Matrix.row] using hp'
    have ha_gen : a ∈ HX.generatedBy :=
      hbit a ((TauCeti.hammingNorm_fst_le_symplecticWeight (a, b)).trans hE_wt) ha_chk
    have hb_gen : b ∈ HZ.generatedBy :=
      hphase b ((TauCeti.hammingNorm_snd_le_symplecticWeight (a, b)).trans hE_wt) hb_chk
    have hP_mem : Matrix.pauliOpUnitary a b ∈ G :=
      (QuantumCode.mem_cssStabilizerSubgroup_iff hcss).mpr ⟨a, ha_gen, b, hb_gen, rfl⟩
    refine ⟨Complex.I ^ (Matrix.pauliPhase E).val, fun ψ _ φ hφ ↦ ?_⟩
    have hEmat := Matrix.pauliGroup_coe_eq_phase_smul_pauliOp E
    have hPφ : Matrix.pauliOp a b *ᵥ φ = φ :=
      (QuantumCode.mem_stabilizerCodespace_iff.mp hφ) (Matrix.pauliOpUnitary a b) hP_mem
    change star ψ ⬝ᵥ (E.1.1 *ᵥ φ) = _
    rw [hEmat, Matrix.smul_mulVec, hPφ, dotProduct_smul, smul_eq_mul]
  · refine ⟨0, fun ψ hψ φ hφ ↦ ?_⟩
    rw [zero_mul]
    exact QuantumCode.error_detection_stabilizerCodespace hstab hnorm hψ hφ

end

end Papers.arxiv_2409_10979
