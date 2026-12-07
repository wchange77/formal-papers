module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Access-Redundancy Tradeoffs in Quantized Linear Computations", arXiv:2305.06101v2,
   https://arxiv.org/abs/2305.06101, DOI: https://doi.org/10.1109/tit.2024.3425808. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06101.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Protocol Combinators and Finite-to-Asymptotic Lifts

Formalizes restriction, query-bound relaxation, server reindexing, block repetition, and disjoint
block direct-sum combinators for `LinearCompProtocol` and `AccessProtocol`, together with
systematicity and linear-decoding preservation and finite-to-asymptotic feasibility lifts under
standard Lean axioms (`arXiv:2305.06101v2`, Sections II.A, III.B, and III.E).

## Main declarations

* `Papers.«arxiv-2305.06101».LinearCompProtocol.monoFamily`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.monoAccess`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.monoBound`,
  `Papers.«arxiv-2305.06101».LinearCompProtocol.reindexNodes`: family/coefficient restriction,
  query-bound monotonicity, and server reindexing.
* `Papers.«arxiv-2305.06101».AccessProtocol.blockRepeat`,
  `Papers.«arxiv-2305.06101».AccessProtocol.blockDirectSum`: block repetition and disjoint
  coordinate-block direct sum.
* `Papers.«arxiv-2305.06101».isFeasible_of_finite_protocol`,
  `Papers.«arxiv-2305.06101».isSystematicFeasible_of_finite_protocol`,
  `Papers.«arxiv-2305.06101».isLinearDecFeasible_of_finite_protocol`: finite-to-asymptotic
  feasibility lifts via `blockRepeat`.

## Source correspondence

Sections II.A, III.B, and III.E of `Acess_full.tex`
(`arXiv:2305.06101v2`):
* Block-partitioned protocol repetition (lines 478–481, 677–680, 1216–1225):
  `AccessProtocol.blockRepeat`, `isFeasible_of_finite_protocol`,
  `isSystematicFeasible_of_finite_protocol`, `isLinearDecFeasible_of_finite_protocol`.
* Multi-protocol block concatenation (lines 677–680): `AccessProtocol.blockDirectSum`.
-/

public section

namespace Papers.arxiv_2305_06101

/-- Restrict a protocol from `W₂` to a smaller query family `W₁ ⊆ W₂`. -/
def LinearCompProtocol.monoFamily {k n l : ℕ} {W₁ W₂ : Set (Fin k → ℝ)}
    (hW : W₁ ⊆ W₂) (P : LinearCompProtocol k W₂ n l) : LinearCompProtocol k W₁ n l where
  encode := P.encode
  query w := P.query ⟨w.1, hW w.2⟩
  card_query_le w := P.card_query_le ⟨w.1, hW w.2⟩
  decode w := P.decode ⟨w.1, hW w.2⟩
  correct w x := P.correct ⟨w.1, hW w.2⟩ x

@[simp]
theorem LinearCompProtocol.monoFamily_encode {k n l : ℕ} {W₁ W₂ : Set (Fin k → ℝ)}
    (hW : W₁ ⊆ W₂) (P : LinearCompProtocol k W₂ n l) :
    (P.monoFamily hW).encode = P.encode := by rfl

/-- `monoFamily` preserves systematicity. -/
theorem LinearCompProtocol.isSystematic_monoFamily_iff {k n l : ℕ} {W₁ W₂ : Set (Fin k → ℝ)}
    (hW : W₁ ⊆ W₂) (P : LinearCompProtocol k W₂ n l) :
    (P.monoFamily hW).IsSystematic ↔ P.IsSystematic := by
  simp [LinearCompProtocol.isSystematic_iff]

/-- `monoFamily` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.monoFamily {k n l : ℕ} {W₁ W₂ : Set (Fin k → ℝ)}
    {hW : W₁ ⊆ W₂} {P : LinearCompProtocol k W₂ n l} (hP : P.HasLinearDecoding) :
    (P.monoFamily hW).HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢
  exact fun w ↦ hP ⟨w.1, hW w.2⟩

/-- Restrict an `A₂`-protocol to a smaller coefficient set `A₁ ⊆ A₂`. -/
def LinearCompProtocol.monoAccess {k n l : ℕ} {A₁ A₂ : Set ℝ}
    (hA : A₁ ⊆ A₂) (P : AccessProtocol A₂ k n l) : AccessProtocol A₁ k n l :=
  P.monoFamily (coeffVectors_mono hA k)

@[simp]
theorem LinearCompProtocol.monoAccess_encode {k n l : ℕ} {A₁ A₂ : Set ℝ}
    (hA : A₁ ⊆ A₂) (P : AccessProtocol A₂ k n l) :
    (P.monoAccess hA).encode = P.encode := by simp [LinearCompProtocol.monoAccess]

/-- `monoAccess` preserves systematicity. -/
theorem LinearCompProtocol.isSystematic_monoAccess_iff {k n l : ℕ} {A₁ A₂ : Set ℝ}
    (hA : A₁ ⊆ A₂) (P : AccessProtocol A₂ k n l) :
    (P.monoAccess hA).IsSystematic ↔ P.IsSystematic := by
  rw [LinearCompProtocol.monoAccess, LinearCompProtocol.isSystematic_monoFamily_iff]

/-- `monoAccess` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.monoAccess {k n l : ℕ} {A₁ A₂ : Set ℝ}
    {hA : A₁ ⊆ A₂} {P : AccessProtocol A₂ k n l} (hP : P.HasLinearDecoding) :
    (P.monoAccess hA).HasLinearDecoding := hP.monoFamily

/-- Relax the query-bound parameter of a protocol from `l₁` to `l₂` when `l₁ ≤ l₂`. -/
def LinearCompProtocol.monoBound {k n l₁ l₂ : ℕ} {W : Set (Fin k → ℝ)}
    (hl : l₁ ≤ l₂) (P : LinearCompProtocol k W n l₁) : LinearCompProtocol k W n l₂ where
  encode := P.encode
  query := P.query
  card_query_le w := (P.card_query_le w).trans hl
  decode := P.decode
  correct := P.correct

@[simp]
theorem LinearCompProtocol.monoBound_encode {k n l₁ l₂ : ℕ} {W : Set (Fin k → ℝ)}
    (hl : l₁ ≤ l₂) (P : LinearCompProtocol k W n l₁) :
    (P.monoBound hl).encode = P.encode := by rfl

/-- `monoBound` preserves systematicity. -/
theorem LinearCompProtocol.isSystematic_monoBound_iff {k n l₁ l₂ : ℕ} {W : Set (Fin k → ℝ)}
    (hl : l₁ ≤ l₂) (P : LinearCompProtocol k W n l₁) :
    (P.monoBound hl).IsSystematic ↔ P.IsSystematic := by
  simp [LinearCompProtocol.isSystematic_iff]

/-- `monoBound` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.monoBound {k n l₁ l₂ : ℕ} {W : Set (Fin k → ℝ)}
    {hl : l₁ ≤ l₂} {P : LinearCompProtocol k W n l₁} (hP : P.HasLinearDecoding) :
    (P.monoBound hl).HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢
  exact hP

/-- Reindex the `n` storage servers of a protocol along `e : Fin n ≃ Fin m`. -/
def LinearCompProtocol.reindexNodes {k n m l : ℕ} {W : Set (Fin k → ℝ)}
    (e : Fin n ≃ Fin m) (P : LinearCompProtocol k W n l) : LinearCompProtocol k W m l where
  encode := (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap.comp P.encode
  query w := (P.query w).map e.toEmbedding
  card_query_le w := by rw [Finset.card_map]; exact P.card_query_le w
  decode w v := P.decode w (fun i ↦ v ⟨e i.1, Finset.mem_map_of_mem e.toEmbedding i.2⟩)
  correct w x := by convert P.correct w x using 2; ext i; simp

@[simp]
theorem LinearCompProtocol.reindexNodes_encode_apply {k n m l : ℕ} {W : Set (Fin k → ℝ)}
    (e : Fin n ≃ Fin m) (P : LinearCompProtocol k W n l) (x : Fin k → ℝ) (j : Fin m) :
    (P.reindexNodes e).encode x j = P.encode x (e.symm j) := by rfl

/-- `reindexNodes` preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.reindexNodes {k n m l : ℕ} {W : Set (Fin k → ℝ)}
    {e : Fin n ≃ Fin m} {P : LinearCompProtocol k W n l} (hP : P.IsSystematic) :
    (P.reindexNodes e).IsSystematic := by
  rw [LinearCompProtocol.isSystematic_iff] at hP ⊢
  obtain ⟨emb, he⟩ := hP; exact ⟨emb.trans e.toEmbedding, fun x j ↦ by simp [he]⟩

/-- `reindexNodes` preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.reindexNodes {k n m l : ℕ} {W : Set (Fin k → ℝ)}
    {e : Fin n ≃ Fin m} {P : LinearCompProtocol k W n l} (hP : P.HasLinearDecoding) :
    (P.reindexNodes e).HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢
  intro w; obtain ⟨μ, hsupp, hdec⟩ := hP w
  refine ⟨fun j ↦ μ (e.symm j), fun j hj ↦ hsupp _ fun hm ↦ hj ?_, fun x ↦ ?_⟩
  · change j ∈ (P.query w).map e.toEmbedding
    rw [Finset.mem_map]; exact ⟨e.symm j, hm, by simp⟩
  · change P.decode w (fun i ↦ P.encode x (e.symm (e i.1))) =
      ∑ j ∈ (P.query w).map e.toEmbedding, μ (e.symm j) * P.encode x (e.symm j)
    rw [Finset.sum_map]; simp [← hdec x]

/-- Repeat an `A`-protocol `P` across `t` independent blocks of size `p`. -/
def AccessProtocol.blockRepeat {A : Set ℝ} {p n l : ℕ}
    (P : AccessProtocol A p n l) (t : ℕ) : AccessProtocol A (t * p) (t * n) (t * l) where
  encode :=
    { toFun := fun x idx ↦
        let bi := finProdFinEquiv.symm idx
        P.encode (fun j ↦ x (finProdFinEquiv (bi.1, j))) bi.2
      map_add' := fun _ _ ↦ by ext _; exact congrFun (P.encode.map_add _ _) _
      map_smul' := fun c _ ↦ by ext _; exact congrFun (P.encode.map_smul c _) _ }
  query w := Finset.univ.biUnion fun b : Fin t ↦
    (P.query ⟨fun j ↦ w.1 (finProdFinEquiv (b, j)),
      by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩).map
      ⟨fun i ↦ finProdFinEquiv (b, i),
        fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩
  card_query_le w := by
    calc (Finset.univ.biUnion fun b : Fin t ↦ _).card
        ≤ ∑ b : Fin t, ((P.query ⟨fun j ↦ w.1 (finProdFinEquiv (b, j)),
            by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩).map
            ⟨fun i ↦ finProdFinEquiv (b, i),
              fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩).card :=
          Finset.card_biUnion_le
      _ = ∑ b : Fin t, (P.query ⟨fun j ↦ w.1 (finProdFinEquiv (b, j)),
            by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩).card :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
      _ ≤ ∑ _b : Fin t, l := Finset.sum_le_sum fun _ _ ↦ P.card_query_le _
      _ = t * l := by simp
  decode w v := ∑ b : Fin t,
    P.decode ⟨fun j ↦ w.1 (finProdFinEquiv (b, j)),
      by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
      (fun i ↦ v ⟨finProdFinEquiv (b, i.1),
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩⟩)
  correct w x := by
    have hb : ∀ b : Fin t, P.decode ⟨fun j ↦ w.1 (finProdFinEquiv (b, j)),
        by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
        (fun i ↦ P.encode (fun j ↦ x (finProdFinEquiv ((finProdFinEquiv.symm
          (finProdFinEquiv (b, i.1))).1, j))) (finProdFinEquiv.symm
          (finProdFinEquiv (b, i.1))).2) =
        ∑ j : Fin p, w.1 (finProdFinEquiv (b, j)) * x (finProdFinEquiv (b, j)) := fun b ↦ by
      simpa using P.correct ⟨fun j ↦ w.1 (finProdFinEquiv (b, j)),
        by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
        (fun j ↦ x (finProdFinEquiv (b, j)))
    calc (∑ b : Fin t, _) = ∑ b : Fin t, ∑ j : Fin p,
          w.1 (finProdFinEquiv (b, j)) * x (finProdFinEquiv (b, j)) :=
        Finset.sum_congr rfl fun b _ ↦ hb b
      _ = ∑ bp : Fin t × Fin p, w.1 (finProdFinEquiv bp) * x (finProdFinEquiv bp) :=
        (Fintype.sum_prod_type (fun bp : Fin t × Fin p ↦
          w.1 (finProdFinEquiv bp) * x (finProdFinEquiv bp))).symm
      _ = ∑ idx : Fin (t * p), w.1 idx * x idx :=
        Equiv.sum_comp finProdFinEquiv (fun idx ↦ w.1 idx * x idx)

@[simp]
theorem AccessProtocol.blockRepeat_encode_apply {A : Set ℝ} {p n l : ℕ}
    (P : AccessProtocol A p n l) (t : ℕ) (x : Fin (t * p) → ℝ) (b : Fin t) (i : Fin n) :
    (P.blockRepeat t).encode x (finProdFinEquiv (b, i)) =
      P.encode (fun j ↦ x (finProdFinEquiv (b, j))) i := by
  dsimp [AccessProtocol.blockRepeat]
  rw [Equiv.symm_apply_apply]

/-- Block repetition preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.blockRepeat {A : Set ℝ} {p n l : ℕ}
    {P : AccessProtocol A p n l} (hP : P.IsSystematic) (t : ℕ) :
    (P.blockRepeat t).IsSystematic := by
  rw [LinearCompProtocol.isSystematic_iff] at hP ⊢
  obtain ⟨emb, he⟩ := hP
  let emb' : Fin (t * p) ↪ Fin (t * n) :=
    ⟨fun idx ↦ let bj := finProdFinEquiv.symm idx; finProdFinEquiv (bj.1, emb bj.2),
      fun _ _ h ↦ by
        have hp := finProdFinEquiv.injective h
        exact finProdFinEquiv.symm.injective
          (Prod.ext (Prod.ext_iff.mp hp).1 (emb.injective (Prod.ext_iff.mp hp).2))⟩
  refine ⟨emb', fun x idx ↦ ?_⟩
  have hemb : emb' idx =
      finProdFinEquiv ((finProdFinEquiv.symm idx).1, emb (finProdFinEquiv.symm idx).2) := rfl
  dsimp [AccessProtocol.blockRepeat]
  rw [hemb, Equiv.symm_apply_apply, he]
  exact congrArg x (finProdFinEquiv.apply_symm_apply idx)

/-- Block repetition preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.blockRepeat {A : Set ℝ} {p n l : ℕ}
    {P : AccessProtocol A p n l} (hP : P.HasLinearDecoding) (t : ℕ) :
    (P.blockRepeat t).HasLinearDecoding := by
  classical
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP ⊢
  intro w
  let wb : Fin t → {v : Fin p → ℝ // v ∈ coeffVectors A p} :=
    fun b ↦ ⟨fun j ↦ w.1 (finProdFinEquiv (b, j)),
      by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
  choose μb hsuppb hcomb using fun b ↦ hP (wb b)
  refine ⟨fun idx ↦ let bi := finProdFinEquiv.symm idx; μb bi.1 bi.2, fun idx hidx ↦ ?_,
    fun x ↦ ?_⟩
  · dsimp only
    exact hsuppb _ _ fun hm ↦ hidx (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _,
      Finset.mem_map.mpr ⟨_, hm, finProdFinEquiv.apply_symm_apply idx⟩⟩)
  · have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t)) (fun b : Fin t ↦
        (P.query (wb b)).map ⟨fun i ↦ finProdFinEquiv (b, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩) := by
      intro _ _ _ _ hb; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro _ h₁ h₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h₁; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h₂
      exact hb (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).1.symm
    dsimp [AccessProtocol.blockRepeat]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcb := hcomb b (fun j ↦ x (finProdFinEquiv (b, j)))
    rw [Finset.sum_map]
    calc
      (P.decode (wb b) fun i ↦
          P.encode (fun j ↦ x (finProdFinEquiv ((finProdFinEquiv.symm
            (finProdFinEquiv (b, i.1))).1, j)))
            (finProdFinEquiv.symm (finProdFinEquiv (b, i.1))).2)
        = P.decode (wb b) (fun i ↦ P.encode (fun j ↦ x (finProdFinEquiv (b, j))) i.1) := by
          congr 1; ext i; simp only [Equiv.symm_apply_apply]
      _ = ∑ i ∈ P.query (wb b), μb b i * P.encode (fun j ↦ x (finProdFinEquiv (b, j))) i := hcb
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by
          change _ = μb (finProdFinEquiv.symm (finProdFinEquiv (b, i))).1
            (finProdFinEquiv.symm (finProdFinEquiv (b, i))).2 *
            P.encode (fun j ↦ x (finProdFinEquiv ((finProdFinEquiv.symm
              (finProdFinEquiv (b, i))).1, j)))
              (finProdFinEquiv.symm (finProdFinEquiv (b, i))).2
          simp only [Equiv.symm_apply_apply]

/-- Direct sum of two `A`-protocols `P₁` and `P₂` on disjoint coordinate blocks. -/
def AccessProtocol.blockDirectSum {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ : ℕ}
    (P₁ : AccessProtocol A k₁ n₁ l₁) (P₂ : AccessProtocol A k₂ n₂ l₂) :
    AccessProtocol A (k₁ + k₂) (n₁ + n₂) (l₁ + l₂) where
  encode :=
    { toFun := fun x idx ↦ match finSumFinEquiv.symm idx with
        | Sum.inl i => P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) i
        | Sum.inr i => P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) i
      map_add' := fun x y ↦ by
        ext idx
        change (match finSumFinEquiv.symm idx with
            | Sum.inl i => P₁.encode (fun j ↦ (x + y) (finSumFinEquiv (Sum.inl j))) i
            | Sum.inr i => P₂.encode (fun j ↦ (x + y) (finSumFinEquiv (Sum.inr j))) i) =
          (match finSumFinEquiv.symm idx with
            | Sum.inl i => P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) i
            | Sum.inr i => P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) i) +
          (match finSumFinEquiv.symm idx with
            | Sum.inl i => P₁.encode (fun j ↦ y (finSumFinEquiv (Sum.inl j))) i
            | Sum.inr i => P₂.encode (fun j ↦ y (finSumFinEquiv (Sum.inr j))) i)
        cases finSumFinEquiv.symm idx with
        | inl i => exact congrFun (P₁.encode.map_add (fun j ↦ x (finSumFinEquiv (Sum.inl j)))
            (fun j ↦ y (finSumFinEquiv (Sum.inl j)))) i
        | inr i => exact congrFun (P₂.encode.map_add (fun j ↦ x (finSumFinEquiv (Sum.inr j)))
            (fun j ↦ y (finSumFinEquiv (Sum.inr j)))) i
      map_smul' := fun c x ↦ by
        ext idx
        change (match finSumFinEquiv.symm idx with
            | Sum.inl i => P₁.encode (fun j ↦ (c • x) (finSumFinEquiv (Sum.inl j))) i
            | Sum.inr i => P₂.encode (fun j ↦ (c • x) (finSumFinEquiv (Sum.inr j))) i) =
          c * (match finSumFinEquiv.symm idx with
            | Sum.inl i => P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) i
            | Sum.inr i => P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) i)
        cases finSumFinEquiv.symm idx with
        | inl i =>
          exact congrFun (P₁.encode.map_smul c (fun j ↦ x (finSumFinEquiv (Sum.inl j)))) i
        | inr i =>
          exact congrFun (P₂.encode.map_smul c (fun j ↦ x (finSumFinEquiv (Sum.inr j)))) i }
  query w :=
    ((P₁.query ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inl j)),
        by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩).map
        ⟨fun i ↦ finSumFinEquiv (Sum.inl i),
          fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩) ∪
      ((P₂.query ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inr j)),
        by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩).map
        ⟨fun i ↦ finSumFinEquiv (Sum.inr i),
          fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective h)⟩)
  card_query_le w := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map, Finset.card_map]
    exact Nat.add_le_add (P₁.card_query_le _) (P₂.card_query_le _)
  decode w v :=
    P₁.decode ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inl j)),
      by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
      (fun i ↦ v ⟨finSumFinEquiv (Sum.inl i.1),
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩) +
    P₂.decode ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inr j)),
      by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
      (fun i ↦ v ⟨finSumFinEquiv (Sum.inr i.1),
        Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩)
  correct w x := by
    have h₁ : P₁.decode ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inl j)),
        by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
        (fun i ↦ match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i.1)) with
          | Sum.inl a => P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) a
          | Sum.inr a => P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) a) =
        ∑ j : Fin k₁, w.1 (finSumFinEquiv (Sum.inl j)) * x (finSumFinEquiv (Sum.inl j)) := by
      simpa [Equiv.symm_apply_apply] using
        P₁.correct ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inl j)),
          by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
          (fun j ↦ x (finSumFinEquiv (Sum.inl j)))
    have h₂ : P₂.decode ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inr j)),
        by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
        (fun i ↦ match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i.1)) with
          | Sum.inl a => P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) a
          | Sum.inr a => P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) a) =
        ∑ j : Fin k₂, w.1 (finSumFinEquiv (Sum.inr j)) * x (finSumFinEquiv (Sum.inr j)) := by
      simpa [Equiv.symm_apply_apply] using
        P₂.correct ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inr j)),
          by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
          (fun j ↦ x (finSumFinEquiv (Sum.inr j)))
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [h₁, h₂, ← Fintype.sum_sum_type (fun s : Fin k₁ ⊕ Fin k₂ ↦
      w.1 (finSumFinEquiv s) * x (finSumFinEquiv s))]
    exact Equiv.sum_comp finSumFinEquiv (fun idx ↦ w.1 idx * x idx)

/-- Block direct sum preserves systematicity. -/
theorem LinearCompProtocol.IsSystematic.blockDirectSum {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ : ℕ}
    {P₁ : AccessProtocol A k₁ n₁ l₁} {P₂ : AccessProtocol A k₂ n₂ l₂}
    (hP₁ : P₁.IsSystematic) (hP₂ : P₂.IsSystematic) : (P₁.blockDirectSum P₂).IsSystematic := by
  rw [LinearCompProtocol.isSystematic_iff] at hP₁ hP₂ ⊢
  obtain ⟨emb₁, he₁⟩ := hP₁; obtain ⟨emb₂, he₂⟩ := hP₂
  let emb : Fin (k₁ + k₂) ↪ Fin (n₁ + n₂) :=
    ⟨fun idx ↦ match finSumFinEquiv.symm idx with
      | Sum.inl j => finSumFinEquiv (Sum.inl (emb₁ j))
      | Sum.inr j => finSumFinEquiv (Sum.inr (emb₂ j)),
    fun a b hab ↦ by
      have ha : finSumFinEquiv.symm a = finSumFinEquiv.symm b := by
        cases h₁ : finSumFinEquiv.symm a with
        | inl i =>
          cases h₂ : finSumFinEquiv.symm b with
          | inl j =>
            simp only [h₁, h₂] at hab
            exact congrArg Sum.inl (emb₁.injective (Sum.inl.inj (finSumFinEquiv.injective hab)))
          | inr j => simp only [h₁, h₂] at hab; cases finSumFinEquiv.injective hab
        | inr i =>
          cases h₂ : finSumFinEquiv.symm b with
          | inl j => simp only [h₁, h₂] at hab; cases finSumFinEquiv.injective hab
          | inr j =>
            simp only [h₁, h₂] at hab
            exact congrArg Sum.inr (emb₂.injective (Sum.inr.inj (finSumFinEquiv.injective hab)))
      exact finSumFinEquiv.symm.injective ha⟩
  refine ⟨emb, fun x idx ↦ ?_⟩
  change (match finSumFinEquiv.symm (emb idx) with
    | Sum.inl i => P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) i
    | Sum.inr i => P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) i) = x idx
  cases h : finSumFinEquiv.symm idx with
  | inl j =>
    have hemb : emb idx = finSumFinEquiv (Sum.inl (emb₁ j)) := by
      change (match finSumFinEquiv.symm idx with
        | Sum.inl j => finSumFinEquiv (Sum.inl (emb₁ j))
        | Sum.inr j => finSumFinEquiv (Sum.inr (emb₂ j))) = _
      rw [h]
    rw [hemb, Equiv.symm_apply_apply]; dsimp only; rw [he₁]
    exact congrArg x (by rw [← h, finSumFinEquiv.apply_symm_apply])
  | inr j =>
    have hemb : emb idx = finSumFinEquiv (Sum.inr (emb₂ j)) := by
      change (match finSumFinEquiv.symm idx with
        | Sum.inl j => finSumFinEquiv (Sum.inl (emb₁ j))
        | Sum.inr j => finSumFinEquiv (Sum.inr (emb₂ j))) = _
      rw [h]
    rw [hemb, Equiv.symm_apply_apply]; dsimp only; rw [he₂]
    exact congrArg x (by rw [← h, finSumFinEquiv.apply_symm_apply])

/-- Block direct sum preserves linear decoding. -/
theorem LinearCompProtocol.HasLinearDecoding.blockDirectSum {A : Set ℝ} {k₁ n₁ l₁ k₂ n₂ l₂ : ℕ}
    {P₁ : AccessProtocol A k₁ n₁ l₁} {P₂ : AccessProtocol A k₂ n₂ l₂}
    (hP₁ : P₁.HasLinearDecoding) (hP₂ : P₂.HasLinearDecoding) :
    (P₁.blockDirectSum P₂).HasLinearDecoding := by
  rw [LinearCompProtocol.hasLinearDecoding_iff] at hP₁ hP₂ ⊢
  intro w
  let w₁ : {v : Fin k₁ → ℝ // v ∈ coeffVectors A k₁} :=
    ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inl j)),
      by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
  let w₂ : {v : Fin k₂ → ℝ // v ∈ coeffVectors A k₂} :=
    ⟨fun j ↦ w.1 (finSumFinEquiv (Sum.inr j)),
      by rw [mem_coeffVectors]; exact fun j ↦ (mem_coeffVectors.mp w.2) _⟩
  obtain ⟨μ₁, hsupp₁, hdec₁⟩ := hP₁ w₁; obtain ⟨μ₂, hsupp₂, hdec₂⟩ := hP₂ w₂
  refine ⟨fun idx ↦ match finSumFinEquiv.symm idx with | Sum.inl i => μ₁ i | Sum.inr i => μ₂ i,
    fun idx hidx ↦ ?_, fun x ↦ ?_⟩
  · dsimp only; cases hs : finSumFinEquiv.symm idx with
    | inl i =>
      refine hsupp₁ i fun hm ↦ hidx ?_
      dsimp only [AccessProtocol.blockDirectSum]
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, hm, by
        change finSumFinEquiv (Sum.inl i) = idx; rw [← hs, finSumFinEquiv.apply_symm_apply]⟩)
    | inr i =>
      refine hsupp₂ i fun hm ↦ hidx ?_
      dsimp only [AccessProtocol.blockDirectSum]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hm, by
        change finSumFinEquiv (Sum.inr i) = idx; rw [← hs, finSumFinEquiv.apply_symm_apply]⟩)
  · have hdisj : Disjoint
        ((P₁.query w₁).map ⟨fun i ↦ finSumFinEquiv (Sum.inl i),
          fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩)
        ((P₂.query w₂).map ⟨fun i ↦ finSumFinEquiv (Sum.inr i),
          fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective h)⟩) := by
      rw [Finset.disjoint_left]; intro _ hi₁ hi₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hi₁; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hi₂
      cases finSumFinEquiv.injective heq
    have henc₁ : ∀ i : Fin n₁, (P₁.blockDirectSum P₂).encode x (finSumFinEquiv (Sum.inl i)) =
        P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) i := fun i ↦ by
      change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)) with
        | Sum.inl a => P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) a
        | Sum.inr a => P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) a) = _
      rw [Equiv.symm_apply_apply]
    have henc₂ : ∀ i : Fin n₂, (P₁.blockDirectSum P₂).encode x (finSumFinEquiv (Sum.inr i)) =
        P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) i := fun i ↦ by
      change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)) with
        | Sum.inl a => P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) a
        | Sum.inr a => P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) a) = _
      rw [Equiv.symm_apply_apply]
    change P₁.decode w₁ (fun i ↦ (P₁.blockDirectSum P₂).encode x (finSumFinEquiv (Sum.inl i.1))) +
        P₂.decode w₂ (fun i ↦ (P₁.blockDirectSum P₂).encode x (finSumFinEquiv (Sum.inr i.1))) =
      ∑ idx ∈ (P₁.query w₁).map ⟨fun i ↦ finSumFinEquiv (Sum.inl i),
            fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩ ∪
          (P₂.query w₂).map ⟨fun i ↦ finSumFinEquiv (Sum.inr i),
            fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective h)⟩,
        (match finSumFinEquiv.symm idx with | Sum.inl i => μ₁ i | Sum.inr i => μ₂ i) *
          (P₁.blockDirectSum P₂).encode x idx
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [henc₁, henc₂]; rw [hdec₁, hdec₂]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change μ₁ i * P₁.encode (fun j ↦ x (finSumFinEquiv (Sum.inl j))) i =
        (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)) with
          | Sum.inl a => μ₁ a | Sum.inr a => μ₂ a) *
          (P₁.blockDirectSum P₂).encode x (finSumFinEquiv (Sum.inl i))
      rw [Equiv.symm_apply_apply, henc₁]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      change μ₂ i * P₂.encode (fun j ↦ x (finSumFinEquiv (Sum.inr j))) i =
        (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)) with
          | Sum.inl a => μ₁ a | Sum.inr a => μ₂ a) *
          (P₁.blockDirectSum P₂).encode x (finSumFinEquiv (Sum.inr i))
      rw [Equiv.symm_apply_apply, henc₂]

private lemma tendsto_blockRepeat_pair (k n l : ℕ) :
    Filter.Tendsto
      (fun i ↦ ((((i + 1) * n : ℕ) : ℝ) / (((i + 1) * k : ℕ) : ℝ),
        (((i + 1) * l : ℕ) : ℝ) / (((i + 1) * k : ℕ) : ℝ)))
      Filter.atTop (nhds ((n : ℝ) / (k : ℝ), (l : ℝ) / (k : ℝ))) := by
  refine tendsto_const_nhds.congr (fun i ↦ ?_)
  have hi0 : ((i : ℝ) + 1) ≠ 0 := by positivity
  ext <;> simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] <;> rw [mul_div_mul_left _ _ hi0]

/-- Any finite `AccessProtocol A k n l` with `0 < k` makes `((n : ℝ) / k, (l : ℝ) / k)`
`A`-feasible. -/
theorem isFeasible_of_finite_protocol {A : Set ℝ} {k n l : ℕ} (hk : 0 < k)
    (P : AccessProtocol A k n l) : IsFeasible A ((n : ℝ) / (k : ℝ)) ((l : ℝ) / (k : ℝ)) :=
  isFeasible_iff.mpr <| isFeasibleFamily_iff.mpr
    ⟨fun i ↦ (i + 1) * k, fun i ↦ (i + 1) * n, fun i ↦ (i + 1) * l,
      fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hij 1) hk,
      fun i ↦ ⟨P.blockRepeat (i + 1)⟩, tendsto_blockRepeat_pair k n l⟩

/-- Any systematic finite `AccessProtocol A k n l` with `0 < k` makes
`((n : ℝ) / k, (l : ℝ) / k)` systematically `A`-feasible. -/
theorem isSystematicFeasible_of_finite_protocol {A : Set ℝ} {k n l : ℕ} (hk : 0 < k)
    {P : AccessProtocol A k n l} (hP : P.IsSystematic) :
    IsSystematicFeasible A ((n : ℝ) / (k : ℝ)) ((l : ℝ) / (k : ℝ)) :=
  isSystematicFeasible_iff.mpr
    ⟨fun i ↦ (i + 1) * k, fun i ↦ (i + 1) * n, fun i ↦ (i + 1) * l,
      fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hij 1) hk,
      fun i ↦ ⟨P.blockRepeat (i + 1), hP.blockRepeat (i + 1)⟩, tendsto_blockRepeat_pair k n l⟩

/-- Any linearly-decodable finite `AccessProtocol A k n l` with `0 < k` makes
`((n : ℝ) / k, (l : ℝ) / k)` linear-decoding `A`-feasible. -/
theorem isLinearDecFeasible_of_finite_protocol {A : Set ℝ} {k n l : ℕ} (hk : 0 < k)
    {P : AccessProtocol A k n l} (hP : P.HasLinearDecoding) :
    IsLinearDecFeasible A ((n : ℝ) / (k : ℝ)) ((l : ℝ) / (k : ℝ)) :=
  isLinearDecFeasible_iff.mpr
    ⟨fun i ↦ (i + 1) * k, fun i ↦ (i + 1) * n, fun i ↦ (i + 1) * l,
      fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right hij 1) hk,
      fun i ↦ ⟨P.blockRepeat (i + 1), hP.blockRepeat (i + 1)⟩, tendsto_blockRepeat_pair k n l⟩

end Papers.arxiv_2305_06101
