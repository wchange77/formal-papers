module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ning Kang, Shanzhao Qiu, Shifeng Zhang,
Zhenguo Li, Shutao Xia, "PILC: Practical Image Lossless Compression with an End-to-end GPU
Oriented Neural Framework", arXiv:2206.05279 (v1), https://arxiv.org/abs/2206.05279.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2206_05279.Autoregressive
public import Papers.arxiv_2206_05279.CoderBounds
public import Papers.arxiv_2206_05279.CoderStream
public import Papers.arxiv_2206_05279.VqVaeAndLogistic

/-!
# End-to-End PILC Lossless Compression Pipeline (`arXiv:2206.05279v1`)

Formalization of the end-to-end PILC lossless image compression and decompression pipeline
(Section 3.1, Figure 1a ) and concrete non-degenerate intended-domain
benchmark instantiations from Ning Kang, Shanzhao Qiu, Shifeng Zhang, Zhenguo Li, and Shutao Xia,
*PILC: Practical Image Lossless Compression with an End-to-end GPU Oriented Neural Framework*
(`arXiv:2206.05279v1`):

1. **End-to-End PILC Compression and Decompression Pipeline (`pilcCompress`, `pilcDecompress`,
   `pilcDecompress_pilcCompress`, Figure 1a )**:
   Composition of TWAR residual transform (`twarResidual`), VQ-VAE nearest-neighbor codebook
   quantization (`vqNearestIndexTensor`, `vqQuantizeTensor`), VQ-VAE decoder parameter lookup,
   modular `uint8` shift (`uint8ShiftEquiv`), two-stream semi-dynamic ANS-AI coding
   (`ansAiEncodeStream`, `ansAiDecodeStream`), and parallel TWAR decoding (`twarDecode`), proving
   exact lossless recovery of any padded `ZMod 256` RGB image from its compressed bitstreams alone.
2. **Non-Degenerate Intended-Domain Witnesses ($M = 12$ and $M = 11$)**:
   Explicit non-uniform distributions at $M = 12$ and $M = 11$ together with a concrete
   end-to-end PILC RGB image witness (`pilcBenchmarkPmf12_joint_verification`).

## Main declarations

- `Papers.arxiv_2206_05279.pilcLatentCoords`,
  `Papers.arxiv_2206_05279.pilcInteriorCoords`,
  `Papers.arxiv_2206_05279.pilcReconstructResidual`,
  `Papers.arxiv_2206_05279.pilcCompress`, `Papers.arxiv_2206_05279.pilcDecompress`,
  `Papers.arxiv_2206_05279.pilcDecompress_pilcCompress`.
- `Papers.arxiv_2206_05279.pilcBenchmarkPmf12`,
  `Papers.arxiv_2206_05279.pilcBenchmarkPmf11`,
  `Papers.arxiv_2206_05279.pilcBenchmarkTwarParams`,
  `Papers.arxiv_2206_05279.pilcBenchmarkPmf12_joint_verification`.

## Source correspondence

In `arxiv.tex`:
- Section 3.1 (, , lines 329–333):
  `pilcCompress`, `pilcDecompress`, `pilcDecompress_pilcCompress`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05279

open scoped BigOperators
open Finset

/-! ### Section 3.1 & Figure 1a: End-to-End PILC Compression and Decompression Pipeline -/

/-- Canonical enumeration of spatial latent coordinates `Fin h × Fin w`. -/
def pilcLatentCoords (h w : ℕ) : List (Fin h × Fin w) :=
  (List.finRange h).flatMap fun u ↦ (List.finRange w).map fun v ↦ (u, v)

/-- Canonical enumeration of interior RGB image coordinates `RgbChannel × Fin H × Fin W`. -/
def pilcInteriorCoords (H W : ℕ) : List (RgbChannel × Fin H × Fin W) :=
  [RgbChannel.r, .g, .b].flatMap fun c ↦
    (List.finRange H).flatMap fun u ↦
      (List.finRange W).map fun v ↦ (c, u, v)

/-- Reconstructs a top/left-padded residual image on `ℕ × ℕ` from fixed boundary padding
`padTop`, `padLeft` and decoded interior residuals on `Fin H × Fin W` (Section 3.1, line 352). -/
def pilcReconstructResidual (H W : ℕ)
    (padTop : RgbChannel → ℕ → ZMod 256) (padLeft : RgbChannel → ℕ → ZMod 256)
    (resInterior : RgbChannel → Fin H → Fin W → ZMod 256)
    (c : RgbChannel) : ℕ → ℕ → ZMod 256
  | 0, v => padTop c v
  | u + 1, 0 => padLeft c u
  | u + 1, v + 1 =>
      if hu : u < H then
        if hv : v < W then resInterior c ⟨u, hu⟩ ⟨v, hv⟩ else 0
      else 0

private lemma zip_map_right {ι α : Type*} (l : List ι) (f : ι → α) :
    List.zip l (l.map f) = l.map (fun i ↦ (i, f i)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private lemma lookup_map_pair_of_nodup {ι α : Type*} [DecidableEq ι]
    {l : List ι} (hl : l.Nodup) (f : ι → α) {p : ι} (hp : p ∈ l) :
    (l.map (fun i ↦ (i, f i))).lookup p = some (f p) := by
  induction l with
  | nil => cases hp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.mem_cons] at hp
    simp only [List.map_cons, List.lookup_cons]
    rcases hp with rfl | hpt
    · simp
    · have hne : (p == a) = false := beq_false_of_ne (fun h ↦ hl.1 (h ▸ hpt))
      rw [hne]
      exact ih hl.2 hpt

private lemma pilcLatentCoords_nodup (h w : ℕ) : (pilcLatentCoords h w).Nodup := by
  rw [pilcLatentCoords, List.nodup_flatMap]
  refine ⟨fun u _ ↦ (List.nodup_finRange w).map fun v₁ v₂ hEq ↦ by simpa using hEq, ?_⟩
  refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange h) fun u₁ _ u₂ _ hne p hp₁ hp₂ ↦ ?_
  rw [List.mem_map] at hp₁ hp₂
  rcases hp₁ with ⟨v₁, _, rfl⟩
  rcases hp₂ with ⟨v₂, _, hEq⟩
  exact hne (congrArg Prod.fst hEq).symm

private lemma mem_pilcLatentCoords {h w : ℕ} (u : Fin h) (v : Fin w) :
    (u, v) ∈ pilcLatentCoords h w := by
  rw [pilcLatentCoords, List.mem_flatMap]
  exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩

private lemma pilcInteriorCoords_nodup (H W : ℕ) : (pilcInteriorCoords H W).Nodup := by
  rw [pilcInteriorCoords, List.nodup_flatMap]
  constructor
  · intro c _
    rw [List.nodup_flatMap]
    refine ⟨fun u _ ↦ (List.nodup_finRange W).map fun v₁ v₂ hEq ↦ by simpa using hEq, ?_⟩
    refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange H)
      fun u₁ _ u₂ _ hne p hp₁ hp₂ ↦ ?_
    rw [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨v₁, _, rfl⟩
    rcases hp₂ with ⟨v₂, _, hEq⟩
    exact hne (congrArg (fun x ↦ x.2.1) hEq).symm
  · have hc : ([RgbChannel.r, .g, .b] : List RgbChannel).Nodup := by decide
    refine hc.pairwise_of_forall_ne fun c₁ _ c₂ _ hne p hp₁ hp₂ ↦ ?_
    rw [List.mem_flatMap] at hp₁ hp₂
    rcases hp₁ with ⟨u₁, _, hp₁⟩
    rcases hp₂ with ⟨u₂, _, hp₂⟩
    rw [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨v₁, _, rfl⟩
    rcases hp₂ with ⟨v₂, _, hEq⟩
    exact hne (congrArg Prod.fst hEq).symm

private lemma mem_pilcInteriorCoords {H W : ℕ} (c : RgbChannel) (u : Fin H) (v : Fin W) :
    (c, u, v) ∈ pilcInteriorCoords H W := by
  rw [pilcInteriorCoords, List.mem_flatMap]
  refine ⟨c, by cases c <;> simp, ?_⟩
  rw [List.mem_flatMap]
  exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩

/-- Canonical `uint8` equivalence between `ZMod 256` and `Fin 256`. -/
def zmod256EquivFin256 : ZMod 256 ≃ Fin 256 :=
  Equiv.refl (Fin 256)

/-- **End-to-end PILC compression pipeline** (Section 3.1, , lines 329–330):
1. Computes the TWAR residual $r = x - \hat{x}$ (`twarResidual params x`).
2. Evaluates the VQ-VAE encoder $\hat{z} = E(x)$, quantizes $\hat{z}$ to nearest codebook indices
   (`vqNearestIndexTensor`) and codewords $z_q = q(\hat{z})$ (`vqQuantizeTensor`), and evaluates
   the VQ-VAE decoder $(\mu, d) = D(z_q)$.
3. Applies the modular `uint8` shift `uint8ShiftEquiv μ` (Section 3.3) to each interior residual
   and encodes both the VQ-VAE latent index sequence and the shifted residual sequence with the
   semi-dynamic ANS-AI coder `ansAiEncodeStream` starting from $S_0 = 2^M$, returning the pair of
   compressed `(state, bitstream)` streams. -/
noncomputable def pilcCompress {H W h w K DVec DLat DDist : ℕ} (M : ℕ)
    (params : TwarParams (ZMod 256))
    (encoder : (RgbChannel → ℕ → ℕ → ZMod 256) → Fin h → Fin w → EuclideanSpace ℝ (Fin DVec))
    (codebook : Fin (K + 1) → EuclideanSpace ℝ (Fin DVec))
    (decoder : (Fin h → Fin w → EuclideanSpace ℝ (Fin DVec)) →
      RgbChannel → Fin H → Fin W → Fin 256 × Fin DDist)
    (latentDist : Fin h → Fin w → Fin DLat)
    (latentPmf : Fin DLat → Fin (K + 1) → ℕ)
    (resPmf : Fin DDist → Fin 256 → ℕ)
    (x : RgbChannel → ℕ → ℕ → ZMod 256) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let r := twarResidual params x
  let zHat := encoder x
  let idx := vqNearestIndexTensor codebook zHat
  let zQ := vqQuantizeTensor codebook zHat
  let distParams := decoder zQ
  let latItems := (pilcLatentCoords h w).map fun p ↦ (latentDist p.1 p.2, idx p.1 p.2)
  let resItems := (pilcInteriorCoords H W).map fun q ↦
    let dp := distParams q.1 q.2.1 q.2.2
    (dp.2, uint8ShiftEquiv dp.1 (zmod256EquivFin256 (r q.1 (q.2.1.val + 1) (q.2.2.val + 1))))
  (ansAiEncodeStream M latentPmf latItems (2 ^ M) 0,
    ansAiEncodeStream M resPmf resItems (2 ^ M) 0)

/-- **End-to-end PILC decompression pipeline** (Section 3.1, ,
lines 332–333): operating solely on the compressed bitstreams and shared model/coder parameters
(with zero access to the original image or encoder):
1. Decodes the VQ-VAE latent codebook indices via `ansAiDecodeStream` and looks up $z_q$ in
   `codebook`.
2. Runs the VQ-VAE decoder $D(z_q)$ to recover $(\mu, d)$ for every interior pixel.
3. Decodes the modularly shifted residuals via `ansAiDecodeStream`, inverts `uint8ShiftEquiv μ`,
   reattaches the fixed top/left boundary padding, and recovers the original RGB image via the
   parallel TWAR decoder `twarDecode`. -/
noncomputable def pilcDecompress {H W h w K DVec DLat DDist : ℕ} (M : ℕ)
    (params : TwarParams (ZMod 256))
    (padTop : RgbChannel → ℕ → ZMod 256)
    (padLeft : RgbChannel → ℕ → ZMod 256)
    (codebook : Fin (K + 1) → EuclideanSpace ℝ (Fin DVec))
    (decoder : (Fin h → Fin w → EuclideanSpace ℝ (Fin DVec)) →
      RgbChannel → Fin H → Fin W → Fin 256 × Fin DDist)
    (latentDist : Fin h → Fin w → Fin DLat)
    (latentPmf : Fin DLat → Fin (K + 1) → ℕ)
    (hLatSum : ∀ d, ∑ k : Fin (K + 1), latentPmf d k = 2 ^ M)
    (resPmf : Fin DDist → Fin 256 → ℕ)
    (hResSum : ∀ d, ∑ s : Fin 256, resPmf d s = 2 ^ M)
    (compressed : (ℕ × ℕ) × (ℕ × ℕ)) : Option (RgbChannel → ℕ → ℕ → ZMod 256) :=
  let latDists := ((pilcLatentCoords h w).map fun p ↦ latentDist p.1 p.2).reverse
  match ansAiDecodeStream latentPmf hLatSum latDists compressed.1.1 compressed.1.2 with
  | none => none
  | some (idxRev, _, _) =>
      let idxPairs := List.zip (pilcLatentCoords h w) idxRev.reverse
      let idxRec : Fin h → Fin w → Fin (K + 1) :=
        fun u v ↦ (idxPairs.lookup (u, v)).getD ⟨0, Nat.zero_lt_succ K⟩
      let zQRec : Fin h → Fin w → EuclideanSpace ℝ (Fin DVec) :=
        fun u v ↦ codebook (idxRec u v)
      let distParams := decoder zQRec
      let resDists :=
        ((pilcInteriorCoords H W).map fun q ↦ (distParams q.1 q.2.1 q.2.2).2).reverse
      match ansAiDecodeStream resPmf hResSum resDists compressed.2.1 compressed.2.2 with
      | none => none
      | some (resRev, _, _) =>
          let resPairs := List.zip (pilcInteriorCoords H W) resRev.reverse
          let resInterior : RgbChannel → Fin H → Fin W → ZMod 256 := fun c u v ↦
            let shifted := (resPairs.lookup (c, u, v)).getD 0
            zmod256EquivFin256.symm ((uint8ShiftEquiv (distParams c u v).1).symm shifted)
          some (twarDecode params (pilcReconstructResidual H W padTop padLeft resInterior))

/-- **Exact lossless end-to-end PILC round-trip theorem** (Section 3.1, ,
lines 329–353): for any `ZMod 256` RGB image $x$ obeying the fixed top-row and left-column padding
rules on `[0, H] × [0, W]` and any quantized latent and residual distributions summing to $2^M$,
compressing $x$ with `pilcCompress` and decompressing the resulting bitstreams with
`pilcDecompress` succeeds and recovers $x$ identically at every pixel and channel. -/
theorem pilcDecompress_pilcCompress {H W h w K DVec DLat DDist : ℕ} (M : ℕ)
    (params : TwarParams (ZMod 256))
    (padTop : RgbChannel → ℕ → ZMod 256)
    (padLeft : RgbChannel → ℕ → ZMod 256)
    (encoder : (RgbChannel → ℕ → ℕ → ZMod 256) → Fin h → Fin w → EuclideanSpace ℝ (Fin DVec))
    (codebook : Fin (K + 1) → EuclideanSpace ℝ (Fin DVec))
    (decoder : (Fin h → Fin w → EuclideanSpace ℝ (Fin DVec)) →
      RgbChannel → Fin H → Fin W → Fin 256 × Fin DDist)
    (latentDist : Fin h → Fin w → Fin DLat)
    (latentPmf : Fin DLat → Fin (K + 1) → ℕ)
    (hLatPos : ∀ d k, 1 ≤ latentPmf d k)
    (hLatSum : ∀ d, ∑ k : Fin (K + 1), latentPmf d k = 2 ^ M)
    (resPmf : Fin DDist → Fin 256 → ℕ)
    (hResPos : ∀ d s, 1 ≤ resPmf d s)
    (hResSum : ∀ d, ∑ s : Fin 256, resPmf d s = 2 ^ M)
    (x : RgbChannel → ℕ → ℕ → ZMod 256)
    (hTop : ∀ c v, v ≤ W → x c 0 v = padTop c v)
    (hLeft : ∀ c u, u < H → x c (u + 1) 0 = padLeft c u) :
    ∃ xRec,
      pilcDecompress M params padTop padLeft codebook decoder latentDist latentPmf hLatSum
        resPmf hResSum
        (pilcCompress M params encoder codebook decoder latentDist latentPmf resPmf x) =
        some xRec ∧
      ∀ (c : RgbChannel) (u : Fin (H + 1)) (v : Fin (W + 1)),
        xRec c u.val v.val = x c u.val v.val := by
  have h2M_le : 2 ^ M ≤ 2 ^ M := le_refl _
  have h2M_lt : 2 ^ M < 2 ^ (M + 1) := by
    have : 0 < 2 ^ M := Nat.two_pow_pos M
    rw [Nat.pow_succ]
    omega
  set r := twarResidual params x
  set zHat := encoder x
  set idx := vqNearestIndexTensor codebook zHat
  set zQ := vqQuantizeTensor codebook zHat
  set distParams := decoder zQ
  set latItems := (pilcLatentCoords h w).map fun p ↦ (latentDist p.1 p.2, idx p.1 p.2)
  set resItems := (pilcInteriorCoords H W).map fun q ↦
    let dp := distParams q.1 q.2.1 q.2.2
    (dp.2, uint8ShiftEquiv dp.1 (zmod256EquivFin256 (r q.1 (q.2.1.val + 1) (q.2.2.val + 1))))
  have hLatFst : latItems.map Prod.fst =
      (pilcLatentCoords h w).map fun p ↦ latentDist p.1 p.2 := by
    simp [latItems, Function.comp_def]
  have hLatSnd : latItems.map Prod.snd =
      (pilcLatentCoords h w).map fun p ↦ idx p.1 p.2 := by
    simp [latItems, Function.comp_def]
  have hLatDec := ansAiDecodeStream_ansAiEncodeStream latentPmf hLatPos hLatSum
    latItems (2 ^ M) 0 h2M_le h2M_lt
  rw [hLatFst, hLatSnd] at hLatDec
  have hzQRec : (fun u v ↦ codebook (((List.zip (pilcLatentCoords h w)
      ((pilcLatentCoords h w).map fun p ↦ idx p.1 p.2).reverse.reverse).lookup (u, v)).getD
        ⟨0, Nat.zero_lt_succ K⟩)) = zQ := by
    funext u v
    rw [List.reverse_reverse, zip_map_right,
      lookup_map_pair_of_nodup (pilcLatentCoords_nodup h w) _ (mem_pilcLatentCoords u v)]
    dsimp only [Option.getD_some, idx, zQ]
    rw [vqQuantizeTensor_apply, vqNearestIndexTensor_apply, vqQuantize_def]
  have hResFst : resItems.map Prod.fst =
      (pilcInteriorCoords H W).map fun q ↦ (distParams q.1 q.2.1 q.2.2).2 := by
    simp [resItems, Function.comp_def]
  have hResSnd : resItems.map Prod.snd =
      (pilcInteriorCoords H W).map fun q ↦
        uint8ShiftEquiv (distParams q.1 q.2.1 q.2.2).1
          (zmod256EquivFin256 (r q.1 (q.2.1.val + 1) (q.2.2.val + 1))) := by
    simp [resItems, Function.comp_def]
  have hResDec := ansAiDecodeStream_ansAiEncodeStream resPmf hResPos hResSum
    resItems (2 ^ M) 0 h2M_le h2M_lt
  rw [hResFst, hResSnd] at hResDec
  let resInteriorRec : RgbChannel → Fin H → Fin W → ZMod 256 := fun c u v ↦
    let shifted := ((List.zip (pilcInteriorCoords H W)
      ((pilcInteriorCoords H W).map fun q ↦
        uint8ShiftEquiv (distParams q.1 q.2.1 q.2.2).1
          (zmod256EquivFin256 (r q.1 (q.2.1.val + 1) (q.2.2.val + 1)))).reverse.reverse).lookup
            (c, u, v)).getD 0
    zmod256EquivFin256.symm ((uint8ShiftEquiv (distParams c u v).1).symm shifted)
  let rRec := pilcReconstructResidual H W padTop padLeft resInteriorRec
  refine ⟨twarDecode params rRec, ?_, ?_⟩
  · unfold pilcCompress pilcDecompress
    change
      (match ansAiDecodeStream latentPmf hLatSum
          ((pilcLatentCoords h w).map fun p ↦ latentDist p.1 p.2).reverse
          (ansAiEncodeStream M latentPmf latItems (2 ^ M) 0).1
          (ansAiEncodeStream M latentPmf latItems (2 ^ M) 0).2 with
      | none => none
      | some (idxRev, _, _) =>
          let idxPairs := List.zip (pilcLatentCoords h w) idxRev.reverse
          let idxRec : Fin h → Fin w → Fin (K + 1) :=
            fun u v ↦ (idxPairs.lookup (u, v)).getD ⟨0, Nat.zero_lt_succ K⟩
          let zQRec : Fin h → Fin w → EuclideanSpace ℝ (Fin DVec) :=
            fun u v ↦ codebook (idxRec u v)
          let dpRec := decoder zQRec
          let resDists :=
            ((pilcInteriorCoords H W).map fun q ↦ (dpRec q.1 q.2.1 q.2.2).2).reverse
          match ansAiDecodeStream resPmf hResSum resDists
              (ansAiEncodeStream M resPmf resItems (2 ^ M) 0).1
              (ansAiEncodeStream M resPmf resItems (2 ^ M) 0).2 with
          | none => none
          | some (resRev, _, _) =>
              let resPairs := List.zip (pilcInteriorCoords H W) resRev.reverse
              let resInt : RgbChannel → Fin H → Fin W → ZMod 256 := fun c u v ↦
                let shifted := (resPairs.lookup (c, u, v)).getD 0
                zmod256EquivFin256.symm ((uint8ShiftEquiv (dpRec c u v).1).symm shifted)
              some (twarDecode params (pilcReconstructResidual H W padTop padLeft resInt))) =
      some (twarDecode params rRec)
    rw [hLatDec]
    dsimp only
    rw [hzQRec]
    change
      (match ansAiDecodeStream resPmf hResSum
          ((pilcInteriorCoords H W).map fun q ↦ (distParams q.1 q.2.1 q.2.2).2).reverse
          (ansAiEncodeStream M resPmf resItems (2 ^ M) 0).1
          (ansAiEncodeStream M resPmf resItems (2 ^ M) 0).2 with
      | none => none
      | some (resRev, _, _) =>
          let resPairs := List.zip (pilcInteriorCoords H W) resRev.reverse
          let resInt : RgbChannel → Fin H → Fin W → ZMod 256 := fun c u v ↦
            let shifted := (resPairs.lookup (c, u, v)).getD 0
            zmod256EquivFin256.symm ((uint8ShiftEquiv (distParams c u v).1).symm shifted)
          some (twarDecode params (pilcReconstructResidual H W padTop padLeft resInt))) =
      some (twarDecode params rRec)
    rw [hResDec]
  · intro c u v
    have hr_eq : ∀ c' u' v', u' ≤ u.val → v' ≤ v.val → rRec c' u' v' = r c' u' v' := by
      intro c' u' v' hu' hv'
      rcases u' with _ | u'
      · simp [rRec, pilcReconstructResidual, r, hTop c' v' (by omega)]
      · rcases v' with _ | v'
        · simp [rRec, pilcReconstructResidual, r, hLeft c' u' (by omega)]
        · have huH : u' < H := by omega
          have hvW : v' < W := by omega
          have hlook :
              resInteriorRec c' ⟨u', huH⟩ ⟨v', hvW⟩ = r c' (u' + 1) (v' + 1) := by
            dsimp only [resInteriorRec]
            rw [List.reverse_reverse, zip_map_right,
              lookup_map_pair_of_nodup (pilcInteriorCoords_nodup H W) _
                (mem_pilcInteriorCoords c' ⟨u', huH⟩ ⟨v', hvW⟩)]
            dsimp only [Option.getD_some]
            rw [(uint8ShiftEquiv (distParams c' ⟨u', huH⟩ ⟨v', hvW⟩).1).symm_apply_apply,
              zmod256EquivFin256.symm_apply_apply]
          simpa [rRec, pilcReconstructResidual, huH, hvW] using hlook
    rw [twarDecode_eq_of_le params hr_eq c, twarDecode_twarResidual]

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses ($M = 12$ and $M = 11$) -/

/-- Explicit non-uniform quantized symbol weight distribution on $X = 4$ symbols at the paper's
target resolution $M = 12$: $P = (1000, 1000, 1000, 1096)$, with each $P_x \in [1, 2^{11})$ and
$\sum_x P_x = 4096 = 2^{12}$. -/
@[expose] def pilcBenchmarkWeights12 : Fin 4 → ℕ
  | ⟨0, _⟩ => 1000
  | ⟨1, _⟩ => 1000
  | ⟨2, _⟩ => 1000
  | ⟨3, _⟩ => 1096

/-- Every symbol of `pilcBenchmarkWeights12` has strictly positive mass in $[1, 2^{11})$. -/
theorem pilcBenchmarkWeights12_bounds (x : Fin 4) :
    1 ≤ pilcBenchmarkWeights12 x ∧ pilcBenchmarkWeights12 x < 2 ^ (12 - 1) := by
  revert x
  decide

/-- The weights of `pilcBenchmarkWeights12` sum to $2^{12} = 4096$. -/
theorem pilcBenchmarkWeights12_sum :
    ∑ x : Fin 4, pilcBenchmarkWeights12 x = 2 ^ 12 := by
  decide

/-- Bundled `QuantizedPmf 12 4` witness at the paper's target resolution $M = 12$. -/
@[expose] def pilcBenchmarkPmf12 : QuantizedPmf 12 4 where
  pmf := pilcBenchmarkWeights12
  pos x := (pilcBenchmarkWeights12_bounds x).1
  sum_eq := pilcBenchmarkWeights12_sum

/-- Explicit non-uniform quantized symbol weight distribution on $X = 4$ symbols at resolution
$M = 11$ including a dominant symbol with $P_3 = 1100 \in [2^{10}, 2^{11})$ (probability $> 0.5$)
to witness the signed 16-bit regime of Corollary 2.1:
$P = (300, 300, 348, 1100)$, summing to $2048 = 2^{11}$. -/
@[expose] def pilcBenchmarkWeights11 : Fin 4 → ℕ
  | ⟨0, _⟩ => 300
  | ⟨1, _⟩ => 300
  | ⟨2, _⟩ => 348
  | ⟨3, _⟩ => 1100

/-- Every symbol of `pilcBenchmarkWeights11` lies in $[1, 2^{11})$. -/
theorem pilcBenchmarkWeights11_bounds (x : Fin 4) :
    1 ≤ pilcBenchmarkWeights11 x ∧ pilcBenchmarkWeights11 x < 2 ^ 11 := by
  revert x
  decide

/-- The weights of `pilcBenchmarkWeights11` sum to $2^{11} = 2048$. -/
theorem pilcBenchmarkWeights11_sum :
    ∑ x : Fin 4, pilcBenchmarkWeights11 x = 2 ^ 11 := by
  decide

/-- Bundled `QuantizedPmf 11 4` witness for Corollary 2.1. -/
@[expose] def pilcBenchmarkPmf11 : QuantizedPmf 11 4 where
  pmf := pilcBenchmarkWeights11
  pos x := (pilcBenchmarkWeights11_bounds x).1
  sum_eq := pilcBenchmarkWeights11_sum

/-- Non-uniform 256-symbol quantized PMF at $M = 12$ ($15 \cdot 255 + 271 = 4096 = 2^{12}$) for
end-to-end PILC RGB pixel residual coding. -/
def pilcBenchmarkResWeights12 : Fin 256 → ℕ :=
  fun s ↦ if s.val = 128 then 271 else 15

/-- Every symbol of `pilcBenchmarkResWeights12` lies in $[1, 2^{11})$. -/
theorem pilcBenchmarkResWeights12_bounds (s : Fin 256) :
    1 ≤ pilcBenchmarkResWeights12 s ∧ pilcBenchmarkResWeights12 s < 2 ^ (12 - 1) := by
  dsimp only [pilcBenchmarkResWeights12]
  split_ifs <;> omega

/-- The weights of `pilcBenchmarkResWeights12` sum to $2^{12} = 4096$. -/
theorem pilcBenchmarkResWeights12_sum :
    ∑ s : Fin 256, pilcBenchmarkResWeights12 s = 2 ^ 12 := by
  let c128 : Fin 256 := ⟨128, by decide⟩
  have h1 : ∀ s : Fin 256,
      pilcBenchmarkResWeights12 s = 15 + if s = c128 then 256 else 0 := by
    intro s
    dsimp only [pilcBenchmarkResWeights12]
    by_cases hs : s.val = 128
    · have hfin : s = c128 := Fin.ext hs
      rw [ite_eq_left hs, ite_eq_left hfin]
    · have hfin : s ≠ c128 := fun h ↦ hs (congrArg Fin.val h)
      rw [ite_eq_right hs, ite_eq_right hfin]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq' Finset.univ c128, ite_eq_left (Finset.mem_univ c128)]
  decide

/-- Non-degenerate TWAR parameter instance over `ZMod 256` with non-zero weights and biases
across all three color channels. -/
def pilcBenchmarkTwarParams : TwarParams (ZMod 256) where
  wR1 := 1
  wR2 := 2
  wR3 := 3
  bR := 10
  wG1 := 1
  wG2 := 255
  wG3 := 1
  bG := 5
  wB1 := 2
  wB2 := 254
  wB3 := 1
  bB := 7

/-- Concrete top-row padding function for the non-degenerate $2 \times 2$ RGB benchmark image. -/
def pilcBenchmarkPadTop : RgbChannel → ℕ → ZMod 256 :=
  fun _ v ↦ ((v + 17 : ℕ) : ZMod 256)

/-- Concrete left-column padding function for the non-degenerate $2 \times 2$ RGB benchmark
image. -/
def pilcBenchmarkPadLeft : RgbChannel → ℕ → ZMod 256 :=
  fun _ u ↦ ((u + 31 : ℕ) : ZMod 256)

/-- Concrete non-constant $2 \times 2$ padded RGB image over `ZMod 256` for end-to-end PILC
verification. -/
def pilcBenchmarkImage : RgbChannel → ℕ → ℕ → ZMod 256
  | c, 0, v => pilcBenchmarkPadTop c v
  | c, u + 1, 0 => pilcBenchmarkPadLeft c u
  | .r, u + 1, v + 1 => ((20 * u + 7 * v + 100 : ℕ) : ZMod 256)
  | .g, u + 1, v + 1 => ((20 * u + 7 * v + 105 : ℕ) : ZMod 256)
  | .b, u + 1, v + 1 => ((20 * u + 7 * v + 112 : ℕ) : ZMod 256)

/-- Concrete 4-entry VQ-VAE codebook in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pilcBenchmarkCodebook : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fun k ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if j.val = 0 then (k.val : ℝ) else 1)

/-- Concrete VQ-VAE encoder mapping an RGB image to a $1 \times 1$ latent vector in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pilcBenchmarkEncoder :
    (RgbChannel → ℕ → ℕ → ZMod 256) → Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun img _ _ ↦ WithLp.toLp 2 (fun j : Fin 2 ↦
    if j.val = 0 then ((img .r 1 1).val : ℝ) / 100 else 1)

/-- Concrete VQ-VAE decoder mapping quantized latent features to $(\mu, d)$ residual distribution
parameters. -/
noncomputable def pilcBenchmarkDecoder :
    (Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2)) → RgbChannel → Fin 2 → Fin 2 → Fin 256 × Fin 1 :=
  fun zQ _ _ _ ↦ (⟨Int.toNat (⌊(zQ 0 0).ofLp 0⌋) % 256, Nat.mod_lt _ (by decide)⟩, 0)

/-- Joint intended-domain non-vacuity theorem verifying that `pilcBenchmarkPmf12` ($M = 12$),
`pilcBenchmarkPmf11` ($M = 11$), `pilcBenchmarkResWeights12`, `pilcBenchmarkTwarParams`, and
`pilcBenchmarkImage` simultaneously satisfy:
1. Lemma 1's BPD overhead bound $\mathrm{BPD}(\text{ANS-AI}) - \mathrm{ransEntropyBound} \le
   2 - \log_2 e$,
2. Lemma 2's unsigned 16-bit offset table bound $0 < \delta < 2^{16}$ and $\phi < 2^{16}$ at
   $M = 12$,
3. Corollary 2.1's signed 16-bit offset table bound $-2^{15} \le \delta < 2^{15}$ at $M = 11$
   (with dominant symbol $\delta < 0$),
4. Exact ANS-AI single-step encode/decode round-trip recovery for all symbols
   $x \in \mathrm{Fin}\, 4$ and states $S \in [2^{12}, 2^{13})$,
5. Exact end-to-end PILC compression and decompression round-trip recovery (`pilcDecompress` after
   `pilcCompress`) on `pilcBenchmarkImage`. -/
theorem pilcBenchmarkPmf12_joint_verification :
    (bpdAnsAi 12 pilcBenchmarkPmf12.pmf - ransEntropyBound 12 pilcBenchmarkPmf12.pmf ≤
      2 - Real.logb 2 (Real.exp 1)) ∧
    (∀ x : Fin 4,
      let Px := pilcBenchmarkPmf12.pmf x
      let k := ansAiShiftExp 12 Px
      0 < ansAiDelta 12 k Px ∧ ansAiDelta 12 k Px < (2 ^ 16 : ℤ) ∧
        ansAiPhi 12 Px (cdf pilcBenchmarkPmf12.pmf x) < 2 ^ 16) ∧
    (∀ x : Fin 4,
      let Px := pilcBenchmarkPmf11.pmf x
      let k := ansAiShiftExp 11 Px
      (-(2 ^ 15 : ℤ) ≤ ansAiDelta 11 k Px ∧ ansAiDelta 11 k Px < (2 ^ 15 : ℤ))) ∧
    ansAiDelta 11 (ansAiShiftExp 11 (pilcBenchmarkPmf11.pmf 3)) (pilcBenchmarkPmf11.pmf 3) < 0 ∧
    (∀ (x : Fin 4) (S : ℕ) (hS_lo : 2 ^ 12 ≤ S) (hS_hi : S < 2 ^ (12 + 1)),
      have hstate := ansAiEncodeStep_state_mem_Ico 12 pilcBenchmarkPmf12.pmf x S
        (pilcBenchmarkPmf12.pos x) (cdf_add_le_two_pow pilcBenchmarkPmf12.sum_eq x) hS_lo hS_hi
      ansAiDecodeStep pilcBenchmarkPmf12.pmf pilcBenchmarkPmf12.sum_eq
        (ansAiEncodeStep 12 pilcBenchmarkPmf12.pmf x S).2.2 hstate.2.2.1 hstate.2.2.2
        (ansAiEncodeStep 12 pilcBenchmarkPmf12.pmf x S).2.1 = (x, S)) ∧
    (∃ xRec,
      pilcDecompress 12 pilcBenchmarkTwarParams pilcBenchmarkPadTop pilcBenchmarkPadLeft
        pilcBenchmarkCodebook pilcBenchmarkDecoder (fun _ _ ↦ (0 : Fin 1))
        (fun _ ↦ pilcBenchmarkPmf12.pmf) (fun _ ↦ pilcBenchmarkPmf12.sum_eq)
        (fun _ ↦ pilcBenchmarkResWeights12) (fun _ ↦ pilcBenchmarkResWeights12_sum)
        (pilcCompress 12 pilcBenchmarkTwarParams pilcBenchmarkEncoder pilcBenchmarkCodebook
          pilcBenchmarkDecoder (fun _ _ ↦ (0 : Fin 1)) (fun _ ↦ pilcBenchmarkPmf12.pmf)
          (fun _ ↦ pilcBenchmarkResWeights12) pilcBenchmarkImage) = some xRec ∧
      ∀ (c : RgbChannel) (u : Fin 3) (v : Fin 3),
        xRec c u.val v.val = pilcBenchmarkImage c u.val v.val) := by
  refine ⟨bpdAnsAi_sub_ransEntropyBound_le 12 pilcBenchmarkPmf12.pmf
    pilcBenchmarkPmf12.pos pilcBenchmarkPmf12.sum_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hlo, hhi⟩ := pilcBenchmarkWeights12_bounds x
    have hle : pilcBenchmarkPmf12.pmf x ≤ 2 ^ 12 := by
      change pilcBenchmarkWeights12 x ≤ 2 ^ 12
      omega
    obtain ⟨hk_lo, hk_hi⟩ := ansAiShiftExp_spec hlo hle
    obtain ⟨_, hpos, hlt⟩ :=
      ansAiDelta_pos_and_lt_two_pow_sixteen (le_refl 12) hlo hhi hk_lo hk_hi
    have hphi := ansAiPhi_lt_two_pow_sixteen (le_refl 12) hlo
      (cdf_add_le_two_pow pilcBenchmarkPmf12.sum_eq x)
    exact ⟨hpos, hlt, hphi⟩
  · intro x
    obtain ⟨hlo, hhi⟩ := pilcBenchmarkWeights11_bounds x
    have hle : pilcBenchmarkPmf11.pmf x ≤ 2 ^ 11 := le_of_lt hhi
    obtain ⟨hk_lo, hk_hi⟩ := ansAiShiftExp_spec hlo hle
    obtain ⟨_, hge, hlt⟩ :=
      ansAiDelta_mem_Ico_signed_sixteen (le_refl 11) hlo hhi hk_lo hk_hi
    exact ⟨hge, hlt⟩
  · have hp3 : pilcBenchmarkPmf11.pmf 3 = 1100 := rfl
    have hk3 : ansAiShiftExp 11 1100 = 1 := by
      rw [ansAiShiftExp_def]
      have hlog10 : Nat.log 2 1100 = 10 :=
        (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by decide, by decide⟩
      omega
    rw [hp3, hk3, ansAiDelta_def]
    decide
  · intro x S hS_lo hS_hi
    exact ansAiDecodeStep_ansAiEncodeStep pilcBenchmarkPmf12.pmf
      pilcBenchmarkPmf12.pos pilcBenchmarkPmf12.sum_eq x S hS_lo hS_hi
  · exact pilcDecompress_pilcCompress 12 pilcBenchmarkTwarParams pilcBenchmarkPadTop
      pilcBenchmarkPadLeft pilcBenchmarkEncoder pilcBenchmarkCodebook pilcBenchmarkDecoder
      (fun _ _ ↦ (0 : Fin 1)) (fun _ ↦ pilcBenchmarkPmf12.pmf)
      (fun _ k ↦ pilcBenchmarkPmf12.pos k) (fun _ ↦ pilcBenchmarkPmf12.sum_eq)
      (fun _ ↦ pilcBenchmarkResWeights12) (fun _ s ↦ (pilcBenchmarkResWeights12_bounds s).1)
      (fun _ ↦ pilcBenchmarkResWeights12_sum) pilcBenchmarkImage
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

end Papers.arxiv_2206_05279
