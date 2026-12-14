/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.LatticeFolding.StrongSamplingSet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negacyclic constant-term exponent extraction

Proves Lemma 2.2 of Boneh and Chen (*LatticeFold+*, CRYPTO 2025, ePrint 2025/247):
in the negacyclic ring $(\mathbb{Z}/q\mathbb{Z})[X]/(X^{2^j} + 1)$ with $j > 0$, multiplying
any exponent encoding of $a \in (-2^{j-1}, 2^{j-1})$ by the extraction element
$\sum_{i=1}^{2^{j-1}-1} i(X^{-i} + X^i)$ yields constant term $a \pmod q$, and conversely
monomiality plus extraction recovers an in-range integer representative.
-/

@[expose] public section

open Polynomial

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- The zero element and the coefficient-one monomials in the negacyclic quotient. -/
noncomputable def negacyclicMonomials (q j : ℕ) :
    Set (AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :=
  {b | b = 0 ∨ ∃ k : ℕ, k < 2 ^ j ∧
    b = AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ k}

/-- For `-2^j < a < 2^j`, the signed power `sgn(a) X^a`, with value zero at zero.
For negative `a`, the relation `X^(2^j) = -1` gives `-X^a = X^(a + 2^j)`. -/
noncomputable def negacyclicExp (q j : ℕ) (a : ℤ) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]) :=
  if a = 0 then 0 else
    AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^
      (if a < 0 then (a + (2 ^ j : ℕ)).toNat else a.toNat)

/-- The exponent encodings: for `d = 2^j`, `EXP(0) = {0, 1, X^(d/2)}` (natural-number division),
and `EXP(a) = {negacyclicExp q j a}` for `a ≠ 0`. -/
noncomputable def negacyclicExpSet (q j : ℕ) (a : ℤ) :
    Set (AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :=
  if a = 0 then
    {0, 1, AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (2 ^ j / 2)}
  else {negacyclicExp q j a}

/-- The extraction element `∑_{1 ≤ i < 2^j/2} i (X^(-i) + X^i)`.
The polynomial representative uses `X^(-i) = -X^(2^j - i)`. -/
noncomputable def negacyclicExtractionElement (q j : ℕ) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]) :=
  AdjoinRoot.mk _ (∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
    C (i : ZMod q) * (X ^ i - X ^ (2 ^ j - i)))

/-- The constant coefficient of the canonical remainder in the negacyclic quotient. -/
noncomputable def negacyclicConstantTerm (q j : ℕ)
    (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) : ZMod q :=
  (AdjoinRoot.modByMonicHom (show (X ^ (2 ^ j) + 1 : (ZMod q)[X]).Monic from by
    simpa using monic_X_pow_add_C (1 : ZMod q)
      (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))) b).coeff 0

private lemma negacyclicPoly_monic (q j : ℕ) :
    (X ^ (2 ^ j) + 1 : (ZMod q)[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ZMod q) (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))

private lemma negacyclicConstantTerm_zero (q j : ℕ) :
    negacyclicConstantTerm q j 0 = 0 := by
  simp [negacyclicConstantTerm]

private lemma negacyclicConstantTerm_add (q j : ℕ)
    (x y : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :
    negacyclicConstantTerm q j (x + y) =
      negacyclicConstantTerm q j x + negacyclicConstantTerm q j y := by
  simp [negacyclicConstantTerm, map_add]

private lemma negacyclicConstantTerm_sub (q j : ℕ)
    (x y : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :
    negacyclicConstantTerm q j (x - y) =
      negacyclicConstantTerm q j x - negacyclicConstantTerm q j y := by
  simp [negacyclicConstantTerm, map_sub]

private lemma negacyclicConstantTerm_sum {ι : Type*} (q j : ℕ) (s : Finset ι)
    (f : ι → AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :
    negacyclicConstantTerm q j (∑ i ∈ s, f i) = ∑ i ∈ s, negacyclicConstantTerm q j (f i) := by
  simp [negacyclicConstantTerm, map_sum]

private lemma negacyclicConstantTerm_C_mul (q j : ℕ) (c : ZMod q)
    (x : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :
    negacyclicConstantTerm q j (AdjoinRoot.mk _ (C c) * x) =
      c * negacyclicConstantTerm q j x := by
  unfold negacyclicConstantTerm
  have h1 : AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (C c) =
      algebraMap (ZMod q) _ c := rfl
  rw [h1, ← Algebra.smul_def, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private lemma negacyclicConstantTerm_X_pow_lt (q j m : ℕ) (hm : m < 2 ^ j) :
    negacyclicConstantTerm q j (AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (X ^ m)) =
      if m = 0 then 1 else 0 := by
  rcases eq_or_ne (q : ℕ) 1 with rfl | hq1
  · exact Subsingleton.elim _ _
  · have hnt : Nontrivial (ZMod q) := by
      cases q with
      | zero => infer_instance
      | succ n =>
          have : Fact (1 < n + 1) := ⟨by omega⟩
          exact ZMod.nontrivial (n + 1)
    unfold negacyclicConstantTerm
    rw [AdjoinRoot.modByMonicHom_mk]
    have hdeg : (X ^ m : (ZMod q)[X]).degree < (X ^ (2 ^ j) + 1 : (ZMod q)[X]).degree := by
      have h1 : (X ^ m : (ZMod q)[X]).degree ≤ m := degree_X_pow_le m
      have h2 : (X ^ (2 ^ j) + 1 : (ZMod q)[X]).degree = (2 ^ j : ℕ) := by
        simpa using degree_X_pow_add_C (show 0 < 2 ^ j from pow_pos (by decide) j) (1 : ZMod q)
      rw [h2]
      exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr hm)
    rw [modByMonic_eq_self_iff (negacyclicPoly_monic q j) |>.mpr hdeg, coeff_X_pow]
    by_cases h0 : m = 0 <;> simp [h0, eq_comm]

private lemma negacyclicConstantTerm_X_pow_between (q j m : ℕ)
    (hm1 : 2 ^ j ≤ m) (hm2 : m < 2 * 2 ^ j) :
    negacyclicConstantTerm q j (AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (X ^ m)) =
      if m = 2 ^ j then -1 else 0 := by
  have hsplit : X ^ m = (X ^ (2 ^ j) : (ZMod q)[X]) * X ^ (m - 2 ^ j) := by
    rw [← pow_add, Nat.add_sub_cancel' hm1]
  have hroot : AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (X ^ (2 ^ j)) = -1 := by
    have h0 : AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (X ^ (2 ^ j) + 1) = 0 :=
      AdjoinRoot.mk_self
    rw [map_add, map_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [hsplit, map_mul, hroot, neg_one_mul]
  have hneg : negacyclicConstantTerm q j
      (-AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (X ^ (m - 2 ^ j))) =
      -negacyclicConstantTerm q j
        (AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (X ^ (m - 2 ^ j))) := by
    simp [negacyclicConstantTerm, map_neg]
  rw [hneg, negacyclicConstantTerm_X_pow_lt q j (m - 2 ^ j)
    (Nat.sub_lt_left_of_lt_add hm1 (by linarith))]
  have hiff : m - 2 ^ j = 0 ↔ m = 2 ^ j :=
    ⟨fun h => le_antisymm (Nat.le_of_sub_eq_zero h) hm1, fun h => by rw [h, Nat.sub_self]⟩
  by_cases hm : m = 2 ^ j <;> simp [hiff, hm]

private lemma negacyclicConstantTerm_root_pow_mul_extraction (q j k : ℕ)
    (hj : 0 < j) (hk : k < 2 ^ j) :
    negacyclicConstantTerm q j
        (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ k *
          negacyclicExtractionElement q j) =
      if k = 0 then 0
      else if k < 2 ^ j / 2 then (k : ZMod q)
      else if k = 2 ^ j / 2 then 0
      else -((2 ^ j - k : ℕ) : ZMod q) := by
  have hd_pos : 0 < 2 ^ j := pow_pos (by decide) j
  have hd_even : 2 ^ j = 2 * (2 ^ j / 2) := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [pow_succ']
    omega
  have hroot : AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ k =
      AdjoinRoot.mk _ (X ^ k) := by
    change (AdjoinRoot.mk _ X) ^ k = AdjoinRoot.mk _ (X ^ k)
    rw [← map_pow]
  rw [hroot, negacyclicExtractionElement, ← map_mul, Finset.mul_sum, map_sum,
    negacyclicConstantTerm_sum]
  have hterm : ∀ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
      negacyclicConstantTerm q j
        (AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X])
          (X ^ k * (C (i : ZMod q) * (X ^ i - X ^ (2 ^ j - i))))) =
        (if k = 2 ^ j - i then -(i : ZMod q) else 0) +
          (if k = i then (i : ZMod q) else 0) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hpoly : X ^ k * (C (i : ZMod q) * (X ^ i - X ^ (2 ^ j - i))) =
        C (i : ZMod q) * X ^ (k + i) - C (i : ZMod q) * X ^ (k + (2 ^ j - i)) := by
      ring
    rw [hpoly, map_sub, map_mul, map_mul, negacyclicConstantTerm_sub,
      negacyclicConstantTerm_C_mul, negacyclicConstantTerm_C_mul]
    have h1 : negacyclicConstantTerm q j
        (AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (X ^ (k + i))) =
        if k = 2 ^ j - i then -1 else 0 := by
      by_cases hlt : k + i < 2 ^ j
      · rw [negacyclicConstantTerm_X_pow_lt q j (k + i) hlt]
        have hi0 : i ≠ 0 := by omega
        have hne' : k ≠ 2 ^ j - i := by omega
        simp [hi0, hne']
      · rw [negacyclicConstantTerm_X_pow_between q j (k + i) (by omega) (by omega)]
        have hiff : k + i = 2 ^ j ↔ k = 2 ^ j - i := by omega
        simp [hiff]
    have h2 : negacyclicConstantTerm q j
        (AdjoinRoot.mk (X ^ (2 ^ j) + 1 : (ZMod q)[X]) (X ^ (k + (2 ^ j - i)))) =
        if k = i then -1 else 0 := by
      have hi_lt : i < 2 ^ j := by omega
      have hsum_lt : k + (2 ^ j - i) < 2 * 2 ^ j := by
        have hsub : 2 ^ j - i < 2 ^ j := by omega
        linarith
      by_cases hlt2 : k + (2 ^ j - i) < 2 ^ j
      · rw [negacyclicConstantTerm_X_pow_lt q j (k + (2 ^ j - i)) hlt2]
        have hne0 : 2 ^ j - i ≠ 0 := by omega
        have hki : k ≠ i := by omega
        simp [hne0, hki]
      · rw [negacyclicConstantTerm_X_pow_between q j (k + (2 ^ j - i)) (by omega) hsum_lt]
        have hiff : k + (2 ^ j - i) = 2 ^ j ↔ k = i := by omega
        simp [hiff]
    rw [h1, h2]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  split_ifs with hk0 hlt hmid
  · subst hk0
    have hs1 : ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
        (if (0 : ℕ) = 2 ^ j - i then -(i : ZMod q) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Ico] at hi
        simp [show (0 : ℕ) ≠ 2 ^ j - i by omega]
    have hs2 : ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
        (if (0 : ℕ) = i then (i : ZMod q) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Ico] at hi
        simp [show (0 : ℕ) ≠ i by omega]
    rw [hs1, hs2, add_zero]
  · have hs1 : ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
        (if k = 2 ^ j - i then -(i : ZMod q) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Ico] at hi
        simp [show k ≠ 2 ^ j - i by omega]
    have hs2 : ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
        (if k = i then (i : ZMod q) else 0) = (k : ZMod q) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro hk_mem
        exfalso
        apply hk_mem
        rw [Finset.mem_Ico]
        omega
    rw [hs1, hs2, zero_add]
  · subst hmid
    have hs1 : ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
        (if 2 ^ j / 2 = 2 ^ j - i then -(i : ZMod q) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Ico] at hi
        simp [show 2 ^ j / 2 ≠ 2 ^ j - i by omega]
    have hs2 : ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
        (if 2 ^ j / 2 = i then (i : ZMod q) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Ico] at hi
        simp [show 2 ^ j / 2 ≠ i by omega]
    rw [hs1, hs2, add_zero]
  · have hs1 : ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
        (if k = 2 ^ j - i then -(i : ZMod q) else 0) = -((2 ^ j - k : ℕ) : ZMod q) := by
      rw [Finset.sum_eq_single (2 ^ j - k)]
      · by_cases heq : k = 2 ^ j - (2 ^ j - k)
        · split_ifs <;> first | rfl | contradiction
        · omega
      · intro i _ hne
        simp [show k ≠ 2 ^ j - i by omega]
      · intro hmem
        exfalso
        apply hmem
        rw [Finset.mem_Ico]
        omega
    have hs2 : ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
        (if k = i then (i : ZMod q) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_Ico] at hi
        simp [show k ≠ i by omega]
    rw [hs1, hs2, add_zero]

/-- Constant-term extraction of exponents in the negacyclic ring, from Boneh and Chen,
*LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*,
CRYPTO 2025, IACR ePrint 2025/247, Section 2, Lemma 2.2 and the definitions of `M`, `exp`,
and `EXP` (https://eprint.iacr.org/2025/247).

With `d = 2^j` and `d' = d/2`, every encoding of an integer in `(-d', d')` extracts that
integer modulo `q`. Conversely, monomiality together with the extraction equality recovers
an integer representative in this range and its encoding. Thus both checks certify a range
claim about the residue; monomiality alone does not bind a separately claimed residue.

The condition `0 < j` excludes `d = 1`, whose range is empty. The converse assumes
`d - 1 ≤ q`, which makes the in-range representative of each residue unique; without it a
residue need not determine which in-range integer was encoded, as `q = 3`, `d = 8`, and
`b = X^3` show. No primality or strong-sampling-set assumption is needed for extraction. -/
theorem constantTerm_exp_and_converse (q j : ℕ) (hj : 0 < j) :
    (∀ (a : ℤ) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
      -(↑(2 ^ j / 2) : ℤ) < a → a < (↑(2 ^ j / 2) : ℤ) →
      b ∈ negacyclicExpSet q j a →
      negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = (a : ZMod q)) ∧
    (2 ^ j - 1 ≤ q →
      ∀ (a : ZMod q) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
        b ∈ negacyclicMonomials q j →
        negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = a →
        ∃ t : ℤ, -(↑(2 ^ j / 2) : ℤ) < t ∧ t < (↑(2 ^ j / 2) : ℤ) ∧
          (t : ZMod q) = a ∧ b ∈ negacyclicExpSet q j t) := by
  set d := 2 ^ j
  set d2 := d / 2
  have hd_even : d = 2 * d2 := by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    dsimp only [d, d2]
    rw [pow_succ']
    omega
  have hd2_pos : 0 < d2 := by
    have : 2 ≤ d := Nat.one_lt_pow hj.ne' (by decide)
    omega
  refine ⟨?_, ?_⟩
  · intro a b ha1 ha2 hb
    change -(d2 : ℤ) < a at ha1
    change a < (d2 : ℤ) at ha2
    by_cases ha0 : a = 0
    · subst ha0
      simp only [negacyclicExpSet, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl | rfl
      · rw [zero_mul, negacyclicConstantTerm_zero]; simp
      · rw [← pow_zero (AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
          negacyclicConstantTerm_root_pow_mul_extraction q j 0 hj (pow_pos (by decide) j)]
        simp
      · rw [negacyclicConstantTerm_root_pow_mul_extraction q j d2 hj (by omega)]
        dsimp only [d, d2]
        simp
    · simp only [negacyclicExpSet, ha0, ↓reduceIte, Set.mem_singleton_iff, negacyclicExp] at hb
      subst hb
      by_cases haneg : a < 0
      · simp only [haneg, ↓reduceIte]
        set k := (a + (d : ℕ)).toNat
        have hk_gt : d2 < k := by omega
        have hk_lt : k < d := by omega
        rw [negacyclicConstantTerm_root_pow_mul_extraction q j k hj hk_lt]
        have hk0 : k ≠ 0 := by omega
        have hknlt : ¬ k < d2 := by omega
        have hkneq : k ≠ d2 := by omega
        change (if k = 0 then (0 : ZMod q)
          else if k < d2 then (k : ZMod q)
          else if k = d2 then 0
          else -((d - k : ℕ) : ZMod q)) = _
        simp only [hk0, ↓reduceIte, hknlt, hkneq]
        have hZ : (-(d - k : ℕ) : ℤ) = a := by omega
        rw [← hZ, Int.cast_neg, Int.cast_natCast]
      · simp only [haneg, ↓reduceIte]
        set k := a.toNat
        have hk_pos : 0 < k := by omega
        have hk_lt : k < d2 := by omega
        rw [negacyclicConstantTerm_root_pow_mul_extraction q j k hj (by omega)]
        change (if k = 0 then (0 : ZMod q)
          else if k < d2 then (k : ZMod q)
          else if k = d2 then 0
          else -((d - k : ℕ) : ZMod q)) = _
        simp only [hk_pos.ne', ↓reduceIte, hk_lt]
        have hZ : (k : ℤ) = a := by omega
        rw [← hZ, Int.cast_natCast]
  · intro hq a b hb hct
    have _ := hq
    rcases hb with rfl | ⟨k, hk, rfl⟩
    · rw [zero_mul, negacyclicConstantTerm_zero] at hct
      refine ⟨0, by change -(d2 : ℤ) < 0; omega, by change (0 : ℤ) < d2; omega,
        by simpa using hct, ?_⟩
      simp [negacyclicExpSet]
    · have hkd : k < d := hk
      rw [negacyclicConstantTerm_root_pow_mul_extraction q j k hj hk] at hct
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte] at hct
        refine ⟨0, by change -(d2 : ℤ) < 0; omega, by change (0 : ℤ) < d2; omega,
          by simpa using hct, ?_⟩
        simp [negacyclicExpSet]
      · by_cases hklt : k < d2
        · change (if k = 0 then (0 : ZMod q)
            else if k < d2 then (k : ZMod q)
            else if k = d2 then 0
            else -((d - k : ℕ) : ZMod q)) = a at hct
          simp only [hk0, ↓reduceIte, hklt] at hct
          refine ⟨(k : ℤ), by change -(d2 : ℤ) < k; omega, by change (k : ℤ) < d2; omega,
            by simpa using hct, ?_⟩
          have hk0Z : (k : ℤ) ≠ 0 := by omega
          simp only [negacyclicExpSet, hk0Z, ↓reduceIte, Set.mem_singleton_iff, negacyclicExp]
          have hnotneg : ¬ (k : ℤ) < 0 := by omega
          simp [hnotneg]
        · by_cases hkeq : k = d2
          · subst hkeq
            change (if d2 = 0 then (0 : ZMod q)
              else if d2 < d2 then (d2 : ZMod q)
              else if d2 = d2 then 0
              else -((d - d2 : ℕ) : ZMod q)) = a at hct
            simp only [hk0, ↓reduceIte, hklt] at hct
            refine ⟨0, by change -(d2 : ℤ) < 0; omega, by change (0 : ℤ) < d2; omega,
              by simpa using hct, ?_⟩
            simp [negacyclicExpSet, d, d2]
          · change (if k = 0 then (0 : ZMod q)
              else if k < d2 then (k : ZMod q)
              else if k = d2 then 0
              else -((d - k : ℕ) : ZMod q)) = a at hct
            simp only [hk0, ↓reduceIte, hklt, hkeq] at hct
            refine ⟨-((d - k : ℕ) : ℤ), by change -(d2 : ℤ) < -((d - k : ℕ) : ℤ); omega,
              by change -((d - k : ℕ) : ℤ) < d2; omega, ?_, ?_⟩
            · simpa using hct
            · have ht0 : (-((d - k : ℕ) : ℤ)) ≠ 0 := by omega
              have htneg : (-((d - k : ℕ) : ℤ)) < 0 := by omega
              simp only [negacyclicExpSet, ht0, ↓reduceIte, Set.mem_singleton_iff, negacyclicExp,
                htneg]
              congr 2
              omega

end Cslib.Crypto.Protocols.LatticeFolding
