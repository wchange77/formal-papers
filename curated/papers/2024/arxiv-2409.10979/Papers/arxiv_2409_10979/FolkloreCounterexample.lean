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

public import Papers.arxiv_2409_10979.QuantumStabilizer

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Counterexample to Literal Theorem 5 for General Non-CSS Quantum Codes (Erratum #2)

Theorem 5 (`\label{folklore}`, `section2.tex:80–82`) of V. P. Jha, U. Parampalli, and A. K. Singh,
*"A Symbol-Pair Decoder for CSS Codes"* (`arXiv:2409.10979v1`), asserts without restricting to CSS
codes that if a quantum error-correcting code corrects up to $t$ bit-flip errors and up to $t$
phase-flip errors, then it corrects up to $t$ arbitrary Pauli errors.

While this holds for CSS codes (`Papers.arxiv_2409_10979.folklore_css_quantum_error_correction`),
it is false for general non-CSS stabilizer codes. This module constructs a genuine $[[5, 1, 2]]$
non-CSS stabilizer subgroup `fiveQubitDist2Stabilizer` ($\dim_{\mathbb{C}} C(G_5) = 2$) on canonical
Hilbert-space Pauli carriers and proves (`folklore_non_css_counterexample`) that:

1. `fiveQubitDist2Stabilizer` satisfies exact Knill–Laflamme orthogonality across ALL 11 errors
   $\{I, X_0, \dots, X_4, Z_0, \dots, Z_4\}$ (so it corrects every single-qubit bit-flip error and
   every single-qubit phase-flip error, even jointly);
2. `QuantumCode.stabilizerMinDist fiveQubitDist2Stabilizer = 2`;
3. the weight-`1` Pauli error pair $(E_1, E_2) = (X_0, Y_3)$ violates the Knill–Laflamme
   error-correction condition on `QuantumCode.stabilizerCodespace fiveQubitDist2Stabilizer`.

## Main declarations

* `Papers.arxiv_2409_10979.fiveQubitDist2Gen`,
  `Papers.arxiv_2409_10979.fiveQubitDist2Subspace`,
  `Papers.arxiv_2409_10979.isSymplecticSelfOrthogonal_fiveQubitDist2Subspace`,
  `Papers.arxiv_2409_10979.fiveQubitDist2Stabilizer`,
  `Papers.arxiv_2409_10979.singleXZRepr5`,
  `Papers.arxiv_2409_10979.singleXZError5`,
  `Papers.arxiv_2409_10979.folklore_non_css_counterexample`.
-/

namespace Papers.arxiv_2409_10979

open scoped Matrix

public section

/-- The four symplectic stabilizer generators of a $[[5, 1, 2]]$ non-CSS stabilizer code:
$g_0 = (11111 \mid 00110)$, $g_1 = (10011 \mid 11100)$, $g_2 = (11000 \mid 01100)$, and
$g_3 = (00101 \mid 01101)$. -/
def fiveQubitDist2Gen : Fin 4 → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)
  | 0 => (![1, 1, 1, 1, 1], ![0, 0, 1, 1, 0])
  | 1 => (![1, 0, 0, 1, 1], ![1, 1, 1, 0, 0])
  | 2 => (![1, 1, 0, 0, 0], ![0, 1, 1, 0, 0])
  | 3 => (![0, 0, 1, 0, 1], ![0, 1, 1, 0, 1])

/-- The 4-dimensional binary symplectic subspace $S_5 \subseteq (\mathbb{F}_2^5)^2$ spanned by
`fiveQubitDist2Gen`. -/
def fiveQubitDist2Subspace : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range fiveQubitDist2Gen)

/-- Definitional expansion of `fiveQubitDist2Subspace`. -/
theorem fiveQubitDist2Subspace_def :
    fiveQubitDist2Subspace = Submodule.span (ZMod 2) (Set.range fiveQubitDist2Gen) := by rfl

/-- `fiveQubitDist2Subspace` is symplectic self-orthogonal. -/
theorem isSymplecticSelfOrthogonal_fiveQubitDist2Subspace :
    IsSymplecticSelfOrthogonal fiveQubitDist2Subspace := by
  have hgen : ∀ i j : Fin 4,
      symplecticInner (fiveQubitDist2Gen i) (fiveQubitDist2Gen j) = 0 := by decide
  rw [isSymplecticSelfOrthogonal_def, fiveQubitDist2Subspace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, mem_symplecticDual_iff]
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩
    exact hgen i j
  · simp [QuantumCode.symplecticPairing_def]
  · intro x y _ _ hx hy
    simp only [QuantumCode.symplecticPairing_def, Prod.fst_add, Prod.snd_add,
      add_dotProduct] at hx hy ⊢
    rw [add_add_add_comm, hx, hy, add_zero]
  · intro a x _ hx
    simp only [QuantumCode.symplecticPairing_def, Prod.smul_fst, Prod.smul_snd,
      smul_dotProduct, ← smul_add] at hx ⊢
    rw [hx, smul_zero]

/-- The genuine $[[5, 1, 2]]$ non-CSS Hilbert-space stabilizer subgroup
$G_5 \le \mathcal{P}_5$ associated to `fiveQubitDist2Subspace`. -/
noncomputable def fiveQubitDist2Stabilizer : Subgroup (Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ) :=
  symplecticStabilizerSubgroup fiveQubitDist2Subspace
    isSymplecticSelfOrthogonal_fiveQubitDist2Subspace

/-- Definitional expansion of `fiveQubitDist2Stabilizer`. -/
theorem fiveQubitDist2Stabilizer_def :
    fiveQubitDist2Stabilizer =
      symplecticStabilizerSubgroup fiveQubitDist2Subspace
        isSymplecticSelfOrthogonal_fiveQubitDist2Subspace := by rfl

/-- The symplectic vectors of the 11 errors $\{I, X_0, \dots, X_4, Z_0, \dots, Z_4\}$ on 5 qubits.
-/
def singleXZRepr5 : Fin 11 → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (Pi.single 0 1, 0)
  | ⟨2, _⟩ => (Pi.single 1 1, 0)
  | ⟨3, _⟩ => (Pi.single 2 1, 0)
  | ⟨4, _⟩ => (Pi.single 3 1, 0)
  | ⟨5, _⟩ => (Pi.single 4 1, 0)
  | ⟨6, _⟩ => (0, Pi.single 0 1)
  | ⟨7, _⟩ => (0, Pi.single 1 1)
  | ⟨8, _⟩ => (0, Pi.single 2 1)
  | ⟨9, _⟩ => (0, Pi.single 3 1)
  | ⟨10, _⟩ => (0, Pi.single 4 1)

/-- The 11 Pauli operators $\{I, X_0, \dots, X_4, Z_0, \dots, Z_4\}$ in `Matrix.pauliGroup (Fin 5)`.
-/
noncomputable def singleXZError5 (p : Fin 11) : Matrix.pauliGroup (Fin 5) :=
  ⟨pauliHermUnitary (singleXZRepr5 p).1 (singleXZRepr5 p).2,
    pauliHermUnitary_mem_pauliGroup _ _⟩

private lemma complex_I_pow_zmod4_natCast (k : ℕ) :
    (Complex.I : ℂ) ^ (k : ZMod 4).val = Complex.I ^ k := by
  rw [ZMod.val_natCast]
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by ring
  conv_rhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, h4, one_pow, one_mul]

private lemma finrank_fiveQubitDist2Subspace :
    Module.finrank (ZMod 2) fiveQubitDist2Subspace = 4 := by
  have hli : LinearIndependent (ZMod 2) fiveQubitDist2Gen := by
    rw [Fintype.linearIndependent_iff]
    have hdec : ∀ c : Fin 4 → ZMod 2,
        (∑ i : Fin 4, c i • fiveQubitDist2Gen i) = 0 → ∀ i : Fin 4, c i = 0 := by decide
    exact hdec
  rw [fiveQubitDist2Subspace_def, finrank_span_eq_card hli, Fintype.card_fin]

private lemma star_dotProduct_self_ne_zero {ι : Type*} [Fintype ι]
    {ψ : ι → ℂ} (hψ : ψ ≠ 0) : star ψ ⬝ᵥ ψ ≠ 0 := by
  intro h0
  have hre : (star ψ ⬝ᵥ ψ).re = 0 := by rw [h0]; rfl
  have hsum : ∑ i : ι, ((ψ i).re * (ψ i).re + (ψ i).im * (ψ i).im) = 0 := by
    have hterm : ∀ i : ι, (star (ψ i) * ψ i).re =
        (ψ i).re * (ψ i).re + (ψ i).im * (ψ i).im := fun i ↦ by
      simp [Complex.mul_re]
    simpa [dotProduct, Complex.re_sum, hterm] using hre
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ (ψ j).re * (ψ j).re + (ψ j).im * (ψ j).im := fun j _ ↦
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hzero : ∀ i : ι, (ψ i).re * (ψ i).re + (ψ i).im * (ψ i).im = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
  apply hψ
  ext i
  have hi := hzero i
  have hre0 : (ψ i).re = 0 := by nlinarith [mul_self_nonneg (ψ i).re, mul_self_nonneg (ψ i).im]
  have him0 : (ψ i).im = 0 := by nlinarith [mul_self_nonneg (ψ i).re, mul_self_nonneg (ψ i).im]
  exact Complex.ext hre0 him0

private lemma exists_eigenvector_extension {n : ℕ}
    {S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hS : IsSymplecticSelfOrthogonal S)
    (hdim : Module.finrank (ZMod 2) S + 1 = n)
    {e : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (he_dual : e ∈ symplecticDual S) (he_not : e ∉ S)
    (s : Bool) :
    ∃ ψ : (Fin n → ZMod 2) → ℂ, ψ ≠ 0 ∧
      ψ ∈ QuantumCode.stabilizerCodespace (symplecticStabilizerSubgroup S hS) ∧
      (pauliHermUnitary e.1 e.2).1 *ᵥ ψ = (if s then (1 : ℂ) else -1) • ψ := by
  set G := symplecticStabilizerSubgroup S hS
  have hstab := isStabilizerSubgroup_symplecticStabilizerSubgroup hS
  let E : Matrix.unitaryGroup (Fin n → ZMod 2) ℂ :=
    if s then pauliHermUnitary e.1 e.2
    else QuantumCode.negOneUnitary (Fin n) * pauliHermUnitary e.1 e.2
  have hE_pg : E ∈ Matrix.pauliGroup (Fin n) := by
    dsimp only [E]
    split_ifs
    · exact pauliHermUnitary_mem_pauliGroup e.1 e.2
    · refine (Matrix.pauliGroup (Fin n)).mul_mem ?_ (pauliHermUnitary_mem_pauliGroup e.1 e.2)
      rw [Matrix.mem_pauliGroup_iff]
      refine ⟨2, 0, 0, ?_⟩
      have h2 : (2 : ZMod 4).val = 2 := by decide
      rw [QuantumCode.coe_negOneUnitary, Matrix.pauliOp_zero_zero, h2, Complex.I_sq, neg_one_smul]
  have hE_repr : Matrix.pauliSymplecticRepr ⟨E, hE_pg⟩ = e := by
    dsimp only [E]
    split_ifs
    · exact pauliSymplecticRepr_pauliHermUnitary e.1 e.2
    · rw [Matrix.pauliSymplecticRepr_eq_iff]
      refine ⟨2 + ((∑ i : Fin n, (e.1 i * e.2 i).val : ℕ) : ZMod 4), ?_⟩
      change (QuantumCode.negOneUnitary (Fin n) * pauliHermUnitary e.1 e.2).1 = _
      rw [Submonoid.coe_mul, QuantumCode.coe_negOneUnitary, coe_pauliHermUnitary,
        Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.neg_mul, Matrix.one_mul]
      have hpow : Complex.I ^ (2 + ((∑ i : Fin n, (e.1 i * e.2 i).val : ℕ) : ZMod 4)).val =
          -(Complex.I ^ (∑ i : Fin n, (e.1 i * e.2 i).val)) := by
        have hcast :
            (Complex.I : ℂ) ^ (2 + ((∑ i : Fin n, (e.1 i * e.2 i).val : ℕ) : ZMod 4)).val =
              Complex.I ^ (2 + ∑ i : Fin n, (e.1 i * e.2 i).val) := by
          have h := complex_I_pow_zmod4_natCast (2 + ∑ i : Fin n, (e.1 i * e.2 i).val)
          simpa only [Nat.cast_add, Nat.cast_ofNat] using h
        rw [hcast, pow_add, Complex.I_sq, neg_one_mul]
      rw [hpow, neg_smul]
  have hE_sq : E * E = 1 := by
    dsimp only [E]
    split_ifs
    · exact pauliHermUnitary_mul_self e.1 e.2
    · apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_one,
        QuantumCode.coe_negOneUnitary, coe_pauliHermUnitary]
      simp [Matrix.pauliHermOp_mul_self]
  have hE_comm : ∀ V ∈ G, E * V = V * E := by
    intro V hV
    have hnorm : (⟨E, hE_pg⟩ : Matrix.pauliGroup (Fin n)) ∈ Subgroup.normalizer
        (G.subgroupOf (Matrix.pauliGroup (Fin n)) : Set (Matrix.pauliGroup (Fin n))) :=
      (mem_normalizer_symplecticStabilizerSubgroup_iff hS _).mpr (hE_repr.symm ▸ he_dual)
    exact (hstab.mem_normalizer_iff_commute.mp hnorm) V hV
  let Gext : Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ) :=
    { carrier := {U | ∃ V ∈ G, U = V ∨ U = V * E}
      one_mem' := ⟨1, G.one_mem, Or.inl rfl⟩
      mul_mem' := by
        rintro U₁ U₂ ⟨V₁, hV₁, h₁ | h₁⟩ ⟨V₂, hV₂, h₂ | h₂⟩ <;> rw [h₁, h₂]
        · exact ⟨V₁ * V₂, G.mul_mem hV₁ hV₂, Or.inl rfl⟩
        · exact ⟨V₁ * V₂, G.mul_mem hV₁ hV₂, Or.inr (mul_assoc V₁ V₂ E).symm⟩
        · refine ⟨V₁ * V₂, G.mul_mem hV₁ hV₂, Or.inr ?_⟩
          rw [mul_assoc, hE_comm V₂ hV₂, ← mul_assoc]
        · refine ⟨V₁ * V₂, G.mul_mem hV₁ hV₂, Or.inl ?_⟩
          calc V₁ * E * (V₂ * E) = V₁ * (E * V₂) * E := by group
            _ = V₁ * (V₂ * E) * E := by rw [hE_comm V₂ hV₂]
            _ = V₁ * V₂ * (E * E) := by group
            _ = V₁ * V₂ := by rw [hE_sq, mul_one]
      inv_mem' := by
        rintro U ⟨V, hV, h | h⟩ <;> rw [h]
        · exact ⟨V⁻¹, G.inv_mem hV, Or.inl rfl⟩
        · refine ⟨V⁻¹, G.inv_mem hV, Or.inr ?_⟩
          have hE_inv : E⁻¹ = E := inv_eq_iff_mul_eq_one.mpr hE_sq
          rw [mul_inv_rev, hE_inv, hE_comm V⁻¹ (G.inv_mem hV)] }
  have hGext_stab : QuantumCode.IsStabilizerSubgroup Gext := by
    rw [QuantumCode.isStabilizerSubgroup_def]
    refine ⟨?_, ?_, ?_⟩
    · rintro U ⟨V, hV, h | h⟩ <;> rw [h]
      · exact hstab.1 hV
      · exact (Matrix.pauliGroup (Fin n)).mul_mem (hstab.1 hV) hE_pg
    · rintro U₁ ⟨V₁, hV₁, h₁ | h₁⟩ U₂ ⟨V₂, hV₂, h₂ | h₂⟩ <;> rw [h₁, h₂]
      · exact hstab.2.1 V₁ hV₁ V₂ hV₂
      · calc V₁ * (V₂ * E) = (V₁ * V₂) * E := (mul_assoc _ _ _).symm
          _ = (V₂ * V₁) * E := by rw [hstab.2.1 V₁ hV₁ V₂ hV₂]
          _ = V₂ * (V₁ * E) := mul_assoc _ _ _
          _ = V₂ * (E * V₁) := by rw [hE_comm V₁ hV₁]
          _ = V₂ * E * V₁ := (mul_assoc _ _ _).symm
      · calc V₁ * E * V₂ = V₁ * (E * V₂) := mul_assoc _ _ _
          _ = V₁ * (V₂ * E) := by rw [hE_comm V₂ hV₂]
          _ = (V₁ * V₂) * E := (mul_assoc _ _ _).symm
          _ = (V₂ * V₁) * E := by rw [hstab.2.1 V₁ hV₁ V₂ hV₂]
          _ = V₂ * (V₁ * E) := mul_assoc _ _ _
      · calc V₁ * E * (V₂ * E) = V₁ * (E * V₂) * E := by group
          _ = V₁ * (V₂ * E) * E := by rw [hE_comm V₂ hV₂]
          _ = (V₁ * V₂) * (E * E) := by group
          _ = (V₂ * V₁) * (E * E) := by rw [hstab.2.1 V₁ hV₁ V₂ hV₂]
          _ = V₂ * (V₁ * E) * E := by group
          _ = V₂ * (E * V₁) * E := by rw [hE_comm V₁ hV₁]
          _ = V₂ * E * (V₁ * E) := by group
    · rintro ⟨V, hV, hEq | hEq⟩
      · exact hstab.2.2 (hEq ▸ hV)
      · have hVE_mem : V * E ∈ Matrix.pauliGroup (Fin n) :=
          (Matrix.pauliGroup (Fin n)).mul_mem (hstab.1 hV) hE_pg
        have hrepr0 : Matrix.pauliSymplecticRepr ⟨V * E, hVE_mem⟩ = (0, 0) := by
          rw [Matrix.pauliSymplecticRepr_eq_iff]
          refine ⟨2, ?_⟩
          change (V * E).1 = _
          rw [← hEq, QuantumCode.coe_negOneUnitary, Matrix.pauliOp_zero_zero]
          have h2 : (2 : ZMod 4).val = 2 := by decide
          rw [h2, Complex.I_sq, neg_one_smul]
        have hmul : Matrix.pauliSymplecticRepr ⟨V * E, hVE_mem⟩ =
            Matrix.pauliSymplecticRepr ⟨V, hstab.1 hV⟩ + e := by
          rw [← hE_repr]
          exact Matrix.pauliSymplecticRepr_mul ⟨V, hstab.1 hV⟩ ⟨E, hE_pg⟩
        have hV_in_S : Matrix.pauliSymplecticRepr ⟨V, hstab.1 hV⟩ ∈ S := by
          rw [← mem_center_sup_symplecticStabilizerSubgroup_iff hS]
          exact Subgroup.mem_sup_right hV
        have he_eq : e = Matrix.pauliSymplecticRepr ⟨V, hstab.1 hV⟩ := by
          ext i
          · exact (CharTwo.add_eq_zero.mp
              (congrFun (congrArg Prod.fst (hmul.symm.trans hrepr0)) i)).symm
          · exact (CharTwo.add_eq_zero.mp
              (congrFun (congrArg Prod.snd (hmul.symm.trans hrepr0)) i)).symm
        exact he_not (he_eq ▸ hV_in_S)
  have hdisj : ∀ V₁ ∈ G, ∀ V₂ ∈ G, V₁ ≠ V₂ * E := by
    intro V₁ hV₁ V₂ hV₂ heq
    have hmul : Matrix.pauliSymplecticRepr ⟨V₁, hstab.1 hV₁⟩ =
        Matrix.pauliSymplecticRepr ⟨V₂, hstab.1 hV₂⟩ + e := by
      have h : (⟨V₁, hstab.1 hV₁⟩ : Matrix.pauliGroup (Fin n)) =
          ⟨V₂, hstab.1 hV₂⟩ * ⟨E, hE_pg⟩ := Subtype.ext heq
      rw [h, Matrix.pauliSymplecticRepr_mul, hE_repr]
    have h1S : Matrix.pauliSymplecticRepr ⟨V₁, hstab.1 hV₁⟩ ∈ S :=
      (mem_center_sup_symplecticStabilizerSubgroup_iff hS _).mp (Subgroup.mem_sup_right hV₁)
    have h2S : Matrix.pauliSymplecticRepr ⟨V₂, hstab.1 hV₂⟩ ∈ S :=
      (mem_center_sup_symplecticStabilizerSubgroup_iff hS _).mp (Subgroup.mem_sup_right hV₂)
    have he_eq : e = Matrix.pauliSymplecticRepr ⟨V₁, hstab.1 hV₁⟩ -
        Matrix.pauliSymplecticRepr ⟨V₂, hstab.1 hV₂⟩ := by
      rw [hmul, add_sub_cancel_left]
    exact he_not (he_eq ▸ S.sub_mem h1S h2S)
  let eqv : G × Bool ≃ Gext :=
    Equiv.ofBijective
      (fun p ↦ if p.2 then ⟨p.1.1 * E, ⟨p.1.1, p.1.2, Or.inr rfl⟩⟩
        else ⟨p.1.1, ⟨p.1.1, p.1.2, Or.inl rfl⟩⟩)
      ⟨by
        rintro ⟨⟨V₁, hV₁⟩, b₁⟩ ⟨⟨V₂, hV₂⟩, b₂⟩ h
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
          exact Prod.ext (Subtype.ext h) rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
          exact absurd h (hdisj V₁ hV₁ V₂ hV₂)
        · simp only [Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
          exact absurd h.symm (hdisj V₂ hV₂ V₁ hV₁)
        · simp only [↓reduceIte, Subtype.mk.injEq] at h
          exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl,
       by
        rintro ⟨U, ⟨V, hV, h | h⟩⟩
        · exact ⟨(⟨V, hV⟩, false), Subtype.ext h.symm⟩
        · exact ⟨(⟨V, hV⟩, true), Subtype.ext h.symm⟩⟩
  have hcard_ext : Nat.card Gext = 2 ^ n := by
    rw [← Nat.card_congr eqv, Nat.card_prod, natCard_symplecticStabilizerSubgroup hS,
      Nat.card_eq_fintype_card, Fintype.card_bool, ← pow_succ, hdim]
  have hfin_ext : Module.finrank ℂ (QuantumCode.stabilizerCodespace Gext) = 1 := by
    have hmul := QuantumCode.natCard_mul_finrank_stabilizerCodespace hGext_stab
    rw [hcard_ext, Fintype.card_fin] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (hmul.trans (mul_one _).symm)
  have hnt : QuantumCode.stabilizerCodespace Gext ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin_ext
    omega
  obtain ⟨ψ, hψ_mem, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnt
  refine ⟨ψ, hψ_ne, ?_, ?_⟩
  · rw [QuantumCode.mem_stabilizerCodespace_iff]
    intro V hV
    exact QuantumCode.mem_stabilizerCodespace_iff.mp hψ_mem V ⟨V, hV, Or.inl rfl⟩
  · have hE_mem : E ∈ Gext := ⟨1, G.one_mem, Or.inr (one_mul E).symm⟩
    have hEψ : E.1 *ᵥ ψ = ψ := QuantumCode.mem_stabilizerCodespace_iff.mp hψ_mem E hE_mem
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_smul]
      dsimp only [E] at hEψ
      simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_mul,
        QuantumCode.coe_negOneUnitary, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mulVec] at hEψ
      exact neg_eq_iff_eq_neg.mp hEψ
    · simp only [↓reduceIte, one_smul]
      exact hEψ

/-- **Counterexample to literal Theorem 5 (`\label{folklore}`, `section2.tex:80–82`) for general
non-CSS quantum error-correcting codes (Erratum #2)**:
the $[[5, 1, 2]]$ non-CSS stabilizer code `fiveQubitDist2Stabilizer` is a genuine $1$-logical-qubit
stabilizer code ($\dim_{\mathbb{C}} C(G_5) = 2$) that satisfies exact Knill–Laflamme orthogonality
across all 11 errors $\{I, X_0, \dots, X_4, Z_0, \dots, Z_4\}$ (so it corrects every single-qubit
bit-flip error and every single-qubit phase-flip error, even jointly), yet has minimum distance
`2` and violates the Knill–Laflamme error-correction condition on the weight-`1` error pair
$(E_1, E_2) = (X_0, Y_3)$. -/
theorem folklore_non_css_counterexample :
    let G := fiveQubitDist2Stabilizer
    QuantumCode.IsStabilizerSubgroup G ∧
      Module.finrank ℂ (QuantumCode.stabilizerCodespace G) = 2 ∧
      (∀ p q : Fin 11, p ≠ q →
        ∀ ψ ∈ QuantumCode.stabilizerCodespace G,
        ∀ φ ∈ QuantumCode.stabilizerCodespace G,
          star ψ ⬝ᵥ (((singleXZError5 p)⁻¹ * singleXZError5 q).1.1 *ᵥ φ) = 0) ∧
      QuantumCode.stabilizerMinDist G = 2 ∧
      ∃ E₁ E₂ : Matrix.pauliGroup (Fin 5),
        QuantumCode.pauliWeight E₁ = 1 ∧
        QuantumCode.pauliWeight E₂ = 1 ∧
        ¬ ∃ lam : ℂ,
          ∀ ψ ∈ QuantumCode.stabilizerCodespace G,
          ∀ φ ∈ QuantumCode.stabilizerCodespace G,
            star ψ ⬝ᵥ ((E₁⁻¹ * E₂).1.1 *ᵥ φ) = lam * (star ψ ⬝ᵥ φ) := by
  dsimp only
  set S := fiveQubitDist2Subspace
  have hS := isSymplecticSelfOrthogonal_fiveQubitDist2Subspace
  set G := fiveQubitDist2Stabilizer
  have hstab : QuantumCode.IsStabilizerSubgroup G :=
    isStabilizerSubgroup_symplecticStabilizerSubgroup hS
  have hdimS : Module.finrank (ZMod 2) S = 4 := finrank_fiveQubitDist2Subspace
  have hcodespace : Module.finrank ℂ (QuantumCode.stabilizerCodespace G) = 2 := by
    rw [show G = fiveQubitDist2Stabilizer from rfl, fiveQubitDist2Stabilizer_def,
      finrank_stabilizerCodespace_symplecticStabilizerSubgroup hS, hdimS]
    norm_num
  have hXZ : ∀ p q : Fin 11, p ≠ q →
      ∀ ψ ∈ QuantumCode.stabilizerCodespace G,
      ∀ φ ∈ QuantumCode.stabilizerCodespace G,
        star ψ ⬝ᵥ (((singleXZError5 p)⁻¹ * singleXZError5 q).1.1 *ᵥ φ) = 0 := by
    have hsyn_diff : ∀ p q : Fin 11, p ≠ q →
        ∃ k : Fin 4, symplecticInner (fiveQubitDist2Gen k)
          (singleXZRepr5 p + singleXZRepr5 q) ≠ 0 := by decide
    intro p q hpq ψ hψ φ hφ
    refine QuantumCode.error_detection_stabilizerCodespace hstab ?_ hψ hφ
    intro hnorm
    rw [show G = fiveQubitDist2Stabilizer from rfl, fiveQubitDist2Stabilizer_def,
      mem_normalizer_symplecticStabilizerSubgroup_iff hS, mem_symplecticDual_iff] at hnorm
    obtain ⟨k, hk⟩ := hsyn_diff p q hpq
    have hinv : Matrix.pauliSymplecticRepr (singleXZError5 p)⁻¹ = singleXZRepr5 p := by
      have h0 := Matrix.pauliSymplecticRepr_mul (singleXZError5 p)⁻¹ (singleXZError5 p)
      rw [inv_mul_cancel, Matrix.pauliSymplecticRepr_one,
        show Matrix.pauliSymplecticRepr (singleXZError5 p) = singleXZRepr5 p from
          pauliSymplecticRepr_pauliHermUnitary _ _] at h0
      ext i
      · exact CharTwo.add_eq_zero.mp (congrFun (congrArg Prod.fst h0) i).symm
      · exact CharTwo.add_eq_zero.mp (congrFun (congrArg Prod.snd h0) i).symm
    have hmul : Matrix.pauliSymplecticRepr ((singleXZError5 p)⁻¹ * singleXZError5 q) =
        singleXZRepr5 p + singleXZRepr5 q := by
      rw [Matrix.pauliSymplecticRepr_mul, hinv]
      congr 1
      exact pauliSymplecticRepr_pauliHermUnitary _ _
    have hzero := hnorm (fiveQubitDist2Gen k)
      (by rw [fiveQubitDist2Subspace_def]; exact Submodule.subset_span ⟨k, rfl⟩)
    rw [hmul] at hzero
    exact hk hzero
  let eLog : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) := (![1, 0, 0, 1, 0], ![0, 0, 0, 1, 0])
  have heLog_dual : eLog ∈ symplecticDual S := by
    rw [mem_symplecticDual_iff]
    have hgen : ∀ k : Fin 4, symplecticInner (fiveQubitDist2Gen k) eLog = 0 := by decide
    intro u hu
    rw [show S = fiveQubitDist2Subspace from rfl, fiveQubitDist2Subspace_def] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩
      exact hgen k
    · simp [QuantumCode.symplecticPairing_def]
    · intro x y _ _ hx hy
      simp only [QuantumCode.symplecticPairing_def, Prod.fst_add, Prod.snd_add,
        add_dotProduct] at hx hy ⊢
      rw [add_add_add_comm, hx, hy, add_zero]
    · intro a x _ hx
      simp only [QuantumCode.symplecticPairing_def, Prod.smul_fst, Prod.smul_snd,
        smul_dotProduct, ← smul_add] at hx ⊢
      rw [hx, smul_zero]
  have heLog_not : eLog ∉ S := by
    intro hmem
    rw [show S = fiveQubitDist2Subspace from rfl, fiveQubitDist2Subspace_def,
      Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hdec : ∀ c : Fin 4 → ZMod 2, (∑ i : Fin 4, c i • fiveQubitDist2Gen i) ≠ eLog := by decide
    exact hdec c hc
  have hwt1_detect : ∀ x : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
      symplecticWeight x = 1 → x ∉ symplecticDual S := by
    have hdec : ∀ (i : Fin 5) (a b : ZMod 2), (a, b) ≠ (0, 0) →
        ∃ k : Fin 4, symplecticInner (fiveQubitDist2Gen k) (Pi.single i a, Pi.single i b) ≠ 0 := by
      decide
    intro x hwt hx_dual
    rw [symplecticWeight_eq_card_filter, Finset.card_eq_one] at hwt
    obtain ⟨i, hi⟩ := hwt
    have hi_mem : i ∈ Finset.univ.filter fun j : Fin 5 ↦ (x.1 j, x.2 j) ≠ (0, 0) := by
      rw [hi]; exact Finset.mem_singleton_self i
    have hi_ne : (x.1 i, x.2 i) ≠ (0, 0) := (Finset.mem_filter.mp hi_mem).2
    have hx_eq : x = (Pi.single i (x.1 i), Pi.single i (x.2 i)) := by
      apply Prod.ext <;> ext j <;> by_cases hj : j = i
      · subst hj; simp
      · have hj_not : j ∉ Finset.univ.filter fun m : Fin 5 ↦ (x.1 m, x.2 m) ≠ (0, 0) := by
          rw [hi, Finset.mem_singleton]; exact hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Prod.mk.injEq] at hj_not
        simp [hj, hj_not.1]
      · subst hj; simp
      · have hj_not : j ∉ Finset.univ.filter fun m : Fin 5 ↦ (x.1 m, x.2 m) ≠ (0, 0) := by
          rw [hi, Finset.mem_singleton]; exact hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Prod.mk.injEq] at hj_not
        simp [hj, hj_not.2]
    obtain ⟨k, hk⟩ := hdec i (x.1 i) (x.2 i) hi_ne
    have hzero := (mem_symplecticDual_iff.mp hx_dual) (fiveQubitDist2Gen k)
      (by rw [show S = fiveQubitDist2Subspace from rfl, fiveQubitDist2Subspace_def]
          exact Submodule.subset_span ⟨k, rfl⟩)
    rw [hx_eq] at hzero
    exact hk hzero
  have hdist : QuantumCode.stabilizerMinDist G = 2 := by
    let Ulog : Matrix.pauliGroup (Fin 5) :=
      ⟨pauliHermUnitary eLog.1 eLog.2, pauliHermUnitary_mem_pauliGroup eLog.1 eLog.2⟩
    have hUlog_norm : Ulog ∈ Subgroup.normalizer
        (G.subgroupOf (Matrix.pauliGroup (Fin 5)) : Set (Matrix.pauliGroup (Fin 5))) :=
      (mem_normalizer_symplecticStabilizerSubgroup_iff hS Ulog).mpr
        (by rw [pauliSymplecticRepr_pauliHermUnitary]; exact heLog_dual)
    have hUlog_not : Ulog ∉ Subgroup.center (Matrix.pauliGroup (Fin 5)) ⊔
        G.subgroupOf (Matrix.pauliGroup (Fin 5)) := fun h ↦
      heLog_not (by
        have h' := (mem_center_sup_symplecticStabilizerSubgroup_iff hS Ulog).mp h
        rwa [pauliSymplecticRepr_pauliHermUnitary] at h')
    have hle2 : QuantumCode.stabilizerMinDist G ≤ 2 := by
      have hle := QuantumCode.stabilizerMinDist_le hUlog_norm hUlog_not
      have hwt : QuantumCode.pauliWeight Ulog = 2 := by
        rw [QuantumCode.pauliWeight_def, pauliSymplecticRepr_pauliHermUnitary,
          pauliSymplecticWeight_eq_symplecticWeight, symplecticWeight_eq_card_filter]
        decide
      exact hwt ▸ hle
    have hge2 : 2 ≤ QuantumCode.stabilizerMinDist G := by
      rw [QuantumCode.le_stabilizerMinDist_iff ⟨Ulog, hUlog_norm, hUlog_not⟩]
      intro U hUnorm hUnot
      rw [QuantumCode.pauliWeight_def, pauliSymplecticWeight_eq_symplecticWeight]
      by_contra hlt
      push Not at hlt
      change symplecticWeight (Matrix.pauliSymplecticRepr U) < 2 at hlt
      have hU_dual : Matrix.pauliSymplecticRepr U ∈ symplecticDual S :=
        (mem_normalizer_symplecticStabilizerSubgroup_iff hS U).mp hUnorm
      have hU_notS : Matrix.pauliSymplecticRepr U ∉ S := fun h ↦
        hUnot ((mem_center_sup_symplecticStabilizerSubgroup_iff hS U).mpr h)
      have hcases : symplecticWeight (Matrix.pauliSymplecticRepr U) = 0 ∨
          symplecticWeight (Matrix.pauliSymplecticRepr U) = 1 := by omega
      rcases hcases with h0 | h1
      · have hzero : Matrix.pauliSymplecticRepr U = 0 :=
          TauCeti.symplecticWeight_eq_zero_iff.mp h0
        exact hU_notS (hzero.symm ▸ S.zero_mem)
      · exact hwt1_detect _ h1 hU_dual
    omega
  let E₁ : Matrix.pauliGroup (Fin 5) :=
    ⟨pauliHermUnitary ![1, 0, 0, 0, 0] 0, pauliHermUnitary_mem_pauliGroup _ _⟩
  let E₂ : Matrix.pauliGroup (Fin 5) :=
    ⟨pauliHermUnitary ![0, 0, 0, 1, 0] ![0, 0, 0, 1, 0], pauliHermUnitary_mem_pauliGroup _ _⟩
  have hE₁_wt : QuantumCode.pauliWeight E₁ = 1 := by
    rw [QuantumCode.pauliWeight_def, pauliSymplecticRepr_pauliHermUnitary,
      pauliSymplecticWeight_eq_symplecticWeight, symplecticWeight_eq_card_filter]
    decide
  have hE₂_wt : QuantumCode.pauliWeight E₂ = 1 := by
    rw [QuantumCode.pauliWeight_def, pauliSymplecticRepr_pauliHermUnitary,
      pauliSymplecticWeight_eq_symplecticWeight, symplecticWeight_eq_card_filter]
    decide
  have hE₁₂_eq : (E₁⁻¹ * E₂).1.1 = (pauliHermUnitary eLog.1 eLog.2).1 := by
    have hE₁_inv : E₁⁻¹ = E₁ :=
      inv_eq_iff_mul_eq_one.mpr (Subtype.ext (pauliHermUnitary_mul_self _ _))
    rw [hE₁_inv]
    change (pauliHermUnitary ![1, 0, 0, 0, 0] 0).1 *
        (pauliHermUnitary ![0, 0, 0, 1, 0] ![0, 0, 0, 1, 0]).1 =
      (pauliHermUnitary eLog.1 eLog.2).1
    rw [coe_pauliHermUnitary, coe_pauliHermUnitary, coe_pauliHermUnitary,
      Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliHermOp_eq_smul_pauliOp,
      Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.pauliOp_mul, smul_smul]
    have hs1 : (∑ i : Fin 5, ((![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) i * (0 : Fin 5 → ZMod 2) i).val) =
        0 := by decide
    have hs2 : (∑ i : Fin 5, ((![0, 0, 0, 1, 0] : Fin 5 → ZMod 2) i *
        (![0, 0, 0, 1, 0] : Fin 5 → ZMod 2) i).val) = 1 := by decide
    have hs3 : (∑ i : Fin 5, (eLog.1 i * eLog.2 i).val) = 1 := by decide
    have hdot : (0 : Fin 5 → ZMod 2) ⬝ᵥ (![0, 0, 0, 1, 0] : Fin 5 → ZMod 2) = 0 := by decide
    have ha : (![1, 0, 0, 0, 0] : Fin 5 → ZMod 2) + ![0, 0, 0, 1, 0] = eLog.1 := by decide
    have hb : (0 : Fin 5 → ZMod 2) + ![0, 0, 0, 1, 0] = eLog.2 := by decide
    rw [hs1, hs2, hs3, hdot, ha, hb]
    simp
  have hKL_fail : ¬ ∃ lam : ℂ,
      ∀ ψ ∈ QuantumCode.stabilizerCodespace G,
      ∀ φ ∈ QuantumCode.stabilizerCodespace G,
        star ψ ⬝ᵥ ((E₁⁻¹ * E₂).1.1 *ᵥ φ) = lam * (star ψ ⬝ᵥ φ) := by
    rintro ⟨lam, hlam⟩
    have hdim_plus : Module.finrank (ZMod 2) S + 1 = 5 := by rw [hdimS]
    obtain ⟨ψp, hψp_ne, hψp_mem, hψp_eig⟩ :=
      exists_eigenvector_extension hS hdim_plus heLog_dual heLog_not true
    obtain ⟨ψm, hψm_ne, hψm_mem, hψm_eig⟩ :=
      exists_eigenvector_extension hS hdim_plus heLog_dual heLog_not false
    have hp := hlam ψp hψp_mem ψp hψp_mem
    have hm := hlam ψm hψm_mem ψm hψm_mem
    rw [hE₁₂_eq, hψp_eig] at hp
    rw [hE₁₂_eq, hψm_eig] at hm
    simp only [↓reduceIte, one_smul, Bool.false_eq_true, neg_one_smul, dotProduct_neg] at hp hm
    have hnorm_p : star ψp ⬝ᵥ ψp ≠ 0 := star_dotProduct_self_ne_zero hψp_ne
    have hnorm_m : star ψm ⬝ᵥ ψm ≠ 0 := star_dotProduct_self_ne_zero hψm_ne
    have hlam1 : lam = 1 := mul_right_cancel₀ hnorm_p (by rw [one_mul]; exact hp.symm)
    have hlam_neg1 : lam = -1 :=
      mul_right_cancel₀ hnorm_m (by rw [neg_one_mul]; exact hm.symm)
    rw [hlam1] at hlam_neg1
    norm_num at hlam_neg1
  exact ⟨hstab, hcodespace, hXZ, hdist, E₁, E₂, hE₁_wt, hE₂_wt, hKL_fail⟩

end

end Papers.arxiv_2409_10979
