/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FirstSuccessTotalVariation
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capped block rejection sampling from fair bits

This module proves `totalVariationDist_cappedBlockRejection_le`: drawing at most $T$ fresh
independent uniform $k$-bit blocks, accepting blocks in $A$ mapped by $f : A \to S$ with
uniformly proportional fiber sizes $|f^{-1}(s)| = |A|\,\mu(\{s\})$, and returning a fixed
fallback $d \in S$ on exhaustion achieves total variation distance at most $(1 - |A|/2^k)^T$
from $\mu$. Specializing to little-endian binary integers of $\lceil \log_2 m \rceil$ bits
accepted below $m > 0$ yields total variation distance at most $(1/2)^T$ from the uniform
law on $\mathrm{Fin}\, m$.

Sources:
- ATLAS, *Capped block rejection sampling from fair bits*.
- D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*,
  third edition, Addison-Wesley, 1997.
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Probability
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal

namespace MathlibExt.Probability

/-- One uniform block of `k` independent fair bits, rejected outside `A` and mapped by `f`
on acceptance. `Sum.inl ()` records rejection. -/
noncomputable abbrev blockRejectionAttempt {S : Type*} [MeasurableSpace S]
    (k : ℕ) (A : Finset (Fin k → Bool)) (f : A → S) : Measure (Unit ⊕ S) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k → Bool))).map fun b =>
    if h : b ∈ A then Sum.inr (f ⟨b, h⟩) else Sum.inl ()

/-- One uniform block of `Nat.clog 2 m` fair bits, read as a little-endian binary integer.
Accept values below `m`; all other values record rejection. -/
noncomputable abbrev uniformBlockAttempt (m : ℕ) : Measure (Unit ⊕ Fin m) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (Nat.clog 2 m) → Bool))).map fun b =>
    let v : ℕ := Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat)
    if h : v < m then Sum.inr ⟨v, h⟩ else Sum.inl ()

private lemma uniformOn_univ_apply_finset {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (B : Finset α) :
    ProbabilityTheory.uniformOn (Set.univ : Set α) (B : Set α) =
      (B.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  rw [ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_apply MeasurableSet.univ,
    Set.univ_inter, Measure.count_apply_finite _ (Set.toFinite _),
    Measure.count_apply_finite _ (Set.toFinite _),
    div_eq_mul_inv, mul_comm]
  simp

private lemma uniformOn_univ_apply_singleton {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (a : α) :
    ProbabilityTheory.uniformOn (Set.univ : Set α) ({a} : Set α) =
      1 / (Fintype.card α : ℝ≥0∞) := by
  simpa using uniformOn_univ_apply_finset ({a} : Finset α)

private lemma isProbabilityMeasure_blockRejectionAttempt {S : Type*} [MeasurableSpace S]
    (k : ℕ) (A : Finset (Fin k → Bool)) (f : A → S) :
    IsProbabilityMeasure (blockRejectionAttempt k A f) := by
  have : IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k → Bool))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  exact ⟨by
    rw [blockRejectionAttempt, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma comap_inr_blockRejectionAttempt {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ]
    (k : ℕ) (A : Finset (Fin k → Bool)) (f : A → S)
    (hfib : ∀ s : S, (Nat.card {b : A // f b = s} : ℝ) =
      (A.card : ℝ) * (μ {s}).toReal) :
    (blockRejectionAttempt k A f).comap Sum.inr =
      ENNReal.ofReal ((A.card : ℝ) / (2 : ℝ) ^ k) • μ := by
  classical
  refine Measure.ext_of_singleton fun s => ?_
  have hsing : MeasurableSet ({Sum.inr s} : Set (Unit ⊕ S)) := by
    rw [← Set.image_singleton]
    exact (MeasurableSet.singleton s).inr_image
  rw [Measure.comap_apply _ Sum.inr_injective (fun _ hs => hs.inr_image) _
      (MeasurableSet.singleton s),
    Set.image_singleton, blockRejectionAttempt,
    Measure.map_apply (measurable_of_countable _) hsing]
  let B : Finset (Fin k → Bool) := A.filter fun b => ∃ h : b ∈ A, f ⟨b, h⟩ = s
  have hpre : (fun b => if h : b ∈ A then Sum.inr (f ⟨b, h⟩) else Sum.inl ()) ⁻¹'
      {Sum.inr s} = (B : Set (Fin k → Bool)) := by
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, B, Finset.mem_filter]
    by_cases h : b ∈ A <;> simp [h]
  rw [hpre, uniformOn_univ_apply_finset B]
  have hcardB : B.card = Nat.card {b : A // f b = s} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨b, hb⟩ =>
          ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, (Finset.mem_filter.mp hb).2.choose_spec⟩
        invFun := fun ⟨⟨b, hbA⟩, hfb⟩ =>
          ⟨b, Finset.mem_filter.mpr ⟨hbA, hbA, hfb⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hcard_univ : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp
  rw [hcardB, hcard_univ]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv : ((Nat.card {b : A // f b = s} : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal ((Nat.card {b : A // f b = s} : ℝ) / (2 : ℝ) ^ k) := by
    rw [ENNReal.ofReal_div_of_pos hpow_pos, ENNReal.ofReal_natCast,
      show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by norm_cast, ENNReal.ofReal_natCast]
  rw [hdiv, hfib s, mul_div_right_comm,
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (measure_ne_top μ {s})]
  rfl

private def bitsToNat {k : ℕ} (b : Fin k → Bool) : ℕ :=
  Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat)

private lemma bitsToNat_succ {k : ℕ} (b : Fin (k + 1) → Bool) :
    bitsToNat b = (b 0).toNat + 2 * bitsToNat (fun i => b i.succ) := by
  rw [bitsToNat, List.ofFn_succ]
  rfl

private lemma bitsToNat_lt {k : ℕ} (b : Fin k → Bool) : bitsToNat b < 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    rw [bitsToNat_succ, pow_succ']
    have h0 : (b 0).toNat < 2 := by cases b 0 <;> decide
    have h1 := ih (fun i => b i.succ)
    omega

private lemma bitsToNat_injective {k : ℕ} : Function.Injective (@bitsToNat k) := by
  induction k with
  | zero =>
    intro b₁ b₂ _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro b₁ b₂ h
    rw [bitsToNat_succ, bitsToNat_succ] at h
    have hb0 : (b₁ 0).toNat < 2 := by cases b₁ 0 <;> decide
    have hb0' : (b₂ 0).toNat < 2 := by cases b₂ 0 <;> decide
    have hhead : (b₁ 0).toNat = (b₂ 0).toNat := by omega
    have htail : bitsToNat (fun i => b₁ i.succ) = bitsToNat (fun i => b₂ i.succ) := by omega
    have htail_eq := ih htail
    funext i
    refine Fin.cases ?_ ?_ i
    · cases hb₁ : b₁ 0 <;> cases hb₂ : b₂ 0 <;> simp_all
    · intro j
      exact congrFun htail_eq j

private def natToBits (k n : ℕ) : Fin k → Bool :=
  fun i => n.testBit i.1

private lemma bitsToNat_natToBits {k n : ℕ} (hn : n < 2 ^ k) :
    bitsToNat (natToBits k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this
    simp [bitsToNat]
  | succ k ih =>
    rw [bitsToNat_succ]
    have h0 : (natToBits (k + 1) n 0).toNat = n % 2 := by
      simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    have htail_fn : (fun i : Fin k => natToBits (k + 1) n i.succ) = natToBits k (n / 2) := by
      funext i
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ]
    rw [h0, htail_fn, ih (by rw [pow_succ'] at hn; omega)]
    omega

private lemma pow_clog_two_le_two_mul {m : ℕ} (hm : 0 < m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1
    norm_num
  · have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      by_contra hge
      have hle : m ≤ 2 ^ (Nat.clog 2 m - 1) := by omega
      have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega]
      rw [pow_succ']
    omega

private lemma totalVariationDist_blockRejection_part1
    (S : Type*) [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsProbabilityMeasure μ] (k : ℕ) (A : Finset (Fin k → Bool))
    (f : A → S)
    (hfib : ∀ s : S, (Nat.card {b : A // f b = s} : ℝ) =
      (A.card : ℝ) * (μ {s}).toReal) (d : S) (T : ℕ) :
    totalVariationDist (firstSuccessLaw (blockRejectionAttempt k A f) d T) μ ≤
      (1 - (A.card : ℝ) / (2 : ℝ) ^ k) ^ T := by
  have : IsProbabilityMeasure (blockRejectionAttempt k A f) :=
    isProbabilityMeasure_blockRejectionAttempt k A f
  have hcard_le : A.card ≤ 2 ^ k := by
    have hle : A.card ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ A
    simpa using hle
  have hp : (A.card : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hcard_le
  exact (totalVariationDist_firstSuccessLaw_le (blockRejectionAttempt k A f) μ
    ((A.card : ℝ) / (2 : ℝ) ^ k) hp d
    (comap_inr_blockRejectionAttempt μ k A f hfib)).1 T

set_option linter.unusedVariables false in
/-- **Capped block rejection sampling from fair bits.** On a finite discrete output space `S`,
let `μ` be a probability measure and let `f : A → S` be onto, where `A` is a subset of the
`k`-bit blocks. Assume each fiber has cardinality `|A| * μ {s}`. Drawing at most `T` fresh
independent uniform blocks and returning the first accepted image, or a fixed `d : S` on
exhaustion, gives total variation distance at most `(1 - |A| / 2^k)^T` from `μ`.

In particular, for every `m > 0`, reading `Nat.clog 2 m = ⌈log₂ m⌉` fair bits as a binary
integer, accepting values below `m`, and retrying at most `T` times with a fixed fallback
`d : Fin m` gives distance at most `(1 / 2)^T` from the uniform law on `Fin m`.
Both clauses include `T = 0`; the refinement includes `m = 1` and zero-bit blocks. A fallback
makes the output space nonempty. Statistical distance uses the measurable-set supremum
convention of `totalVariationDist`, and fresh independent retries use `firstSuccessLaw`.

Source: ATLAS, *Capped block rejection sampling from fair bits*, for the capped statement.

Source: D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*,
third edition, Addison-Wesley, 1997, for background on random sampling.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, for background on statistical distance. -/
theorem totalVariationDist_cappedBlockRejection_le :
    (∀ (S : Type*) [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (μ : Measure S) [IsProbabilityMeasure μ] (k : ℕ) (A : Finset (Fin k → Bool))
      (f : A → S) (hf : Function.Surjective f)
      (hfib : ∀ s : S, (Nat.card {b : A // f b = s} : ℝ) =
        (A.card : ℝ) * (μ {s}).toReal) (d : S) (T : ℕ),
      totalVariationDist (firstSuccessLaw (blockRejectionAttempt k A f) d T) μ ≤
        (1 - (A.card : ℝ) / (2 : ℝ) ^ k) ^ T) ∧
    (∀ (m : ℕ) (hm : 0 < m) (d : Fin m) (T : ℕ),
      totalVariationDist (firstSuccessLaw (uniformBlockAttempt m) d T)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) ≤ (1 / 2 : ℝ) ^ T) := by
  refine ⟨fun S _ _ _ μ _ k A f _ hfib d T =>
    totalVariationDist_blockRejection_part1 S μ k A f hfib d T, ?_⟩
  intro m hm d T
  have : Nonempty (Fin m) := ⟨d⟩
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  set k : ℕ := Nat.clog 2 m
  let A : Finset (Fin k → Bool) := Finset.univ.filter fun b => bitsToNat b < m
  let f : A → Fin m := fun b => ⟨bitsToNat b.1, (Finset.mem_filter.mp b.2).2⟩
  have hattempt : uniformBlockAttempt m = blockRejectionAttempt k A f := by
    unfold uniformBlockAttempt blockRejectionAttempt
    congr 1
    funext b
    dsimp only
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h1⟩) h2
    · exact absurd (Finset.mem_filter.mp h2).2 h1
    · rfl
  have hm_le : m ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) m
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h
      have hval : bitsToNat b₁.1 = bitsToNat b₂.1 := congrArg Fin.val h
      exact Subtype.ext (bitsToNat_injective hval)
    · intro s
      have hs_lt : s.1 < 2 ^ k := lt_of_lt_of_le s.2 hm_le
      have hval : bitsToNat (natToBits k s.1) = s.1 := bitsToNat_natToBits hs_lt
      have hmem : natToBits k s.1 ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hval]
        exact s.2
      exact ⟨⟨natToBits k s.1, hmem⟩, Fin.ext hval⟩
  have hAcard : A.card = m := by
    rw [← Fintype.card_coe, Fintype.card_of_bijective hf_bij, Fintype.card_fin]
  have hfib : ∀ s : Fin m, (Nat.card {b : A // f b = s} : ℝ) =
      (A.card : ℝ) *
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)) {s}).toReal := by
    intro s
    have hcard1 : Nat.card {b : A // f b = s} = 1 := by
      obtain ⟨b₀, hb₀⟩ := hf_bij.2 s
      have : Unique {b : A // f b = s} :=
        { default := ⟨b₀, hb₀⟩
          uniq := fun ⟨b, hb⟩ => Subtype.ext (hf_bij.1 (hb.trans hb₀.symm)) }
      exact Nat.card_unique
    rw [hcard1, hAcard, uniformOn_univ_apply_singleton s, Fintype.card_fin]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [hm_ne]
  have hpart1 : totalVariationDist (firstSuccessLaw (uniformBlockAttempt m) d T)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) ≤
      (1 - (A.card : ℝ) / (2 : ℝ) ^ k) ^ T := by
    simpa only [hattempt] using
      totalVariationDist_blockRejection_part1 (Fin m)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) k A f hfib d T
  calc totalVariationDist (firstSuccessLaw (uniformBlockAttempt m) d T)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m)))
      ≤ (1 - (A.card : ℝ) / (2 : ℝ) ^ k) ^ T := hpart1
    _ ≤ (1 / 2 : ℝ) ^ T := by
        rw [hAcard]
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hle1 : (m : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
          rw [div_le_one h2k_pos]
          exact_mod_cast hm_le
        have hge_half : (1 / 2 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ k := by
          rw [div_le_div_iff₀ (by positivity) h2k_pos, one_mul]
          have h2m : (2 ^ k : ℕ) ≤ 2 * m := pow_clog_two_le_two_mul hm
          have h2m' : ((2 : ℝ) ^ k) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
          linarith
        exact pow_le_pow_left₀ (by linarith) (by linarith) T

end MathlibExt.Probability

end
