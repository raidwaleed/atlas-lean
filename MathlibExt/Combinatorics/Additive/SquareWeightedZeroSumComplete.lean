/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Squarefree.Basic
public import MathlibExt.Combinatorics.Additive.WeightedDavenport
public import MathlibExt.Combinatorics.Additive.SquareSetPrimePowerCount
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
public import MathlibExt.Combinatorics.Additive.SquareWeightedConsecutiveOddPower
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumFivePower
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumTwoPower
public import MathlibExt.Combinatorics.Additive.SquareWeightedConsecutiveTwoPower
public import MathlibExt.Combinatorics.Additive.UnitSquareConsecutiveTwentyFive
public import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddPrimePower
public import MathlibExt.Combinatorics.Additive.SquareWeightedDavenportOddSquareLowerBound
public import MathlibExt.NumberTheory.UnitSquareThreeSumset
public import MathlibExt.Combinatorics.Additive.SquareWeightedOddTwoValuation
public import MathlibExt.Combinatorics.Additive.SquareWeightedFourTermPattern
public import MathlibExt.Combinatorics.Additive.SquareWeightedConsecutiveOddTwoPower
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsEvenSquare
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumSquareSetConstantsNonsquareEvenTwoValuation
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLeNine
public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumWeightedConsecutiveConstantSquareSetOddSquareLargePrime

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum

/-!
# Remaining square-weighted zero-sum theorems (Paul and Paul)

Proves the five remaining theorems from Krishnendu Paul and Shameek Paul,
*Square-Weighted Zero-Sum Constants*, Journal of Integer Sequences 27 (2024), Article 24.6.6:

1. `weightedDavenport_squareSet_even_twoValuation_lowerBound` (Theorem 20),
2. `weightedConsecutiveConstant_squareSet_largePrimePower_le_five` (Theorem 34),
3. `weightedConsecutiveConstant_squareSet_fivePower_le_seven` (Theorem 37),
4. `weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth` (Corollary 38),
5. `weightedConsecutiveConstant_squareSet_square_oddSquarefree` (Theorem 39).
-/

namespace MetaMathlibExt

@[expose] public section

open Pointwise

/-- **Units modulo n.** For a natural number $n$, $U(n)$ is the set of units of the ring
$\mathbb{Z}/n\mathbb{Z}$ of integers modulo $n$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Introduction. -/
public def unitSet (n : ℕ) : Set (ZMod n) := {x | IsUnit x}

/-- **Weighted zero-sum subsequences are monotone in the weight set.** Let
$A \subseteq B \subseteq \mathbb{Z}/n\mathbb{Z}$ and let $S$ be a finite sequence in
$\mathbb{Z}/n\mathbb{Z}$. If $S$ has an $A$-weighted zero-sum subsequence, then $S$ has a
$B$-weighted zero-sum subsequence.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Introduction. -/
public theorem HasWeightedZeroSumSubseq.mono {n k : ℕ} {A B : Set (ZMod n)}
    {S : Fin k → ZMod n} (hAB : A ⊆ B) (h : HasWeightedZeroSumSubseq A S) :
    HasWeightedZeroSumSubseq B S := by
  rcases h with ⟨J, hJ, a, ha, hsum⟩
  exact ⟨J, hJ, a, fun i hi => hAB (ha i hi), hsum⟩

/-- **The one-term zero sequence has a square-weighted zero sum.** Let $n \ge 2$ and let $S(n)$ be
the set of nonzero squares in $\mathbb{Z}_n$. The sequence over $\mathbb{Z}_n$ whose only term is
$0$ has an $S(n)$-weighted zero sum: there is a weight $a \in S(n)$ with $a \cdot 0 = 0$.

The weight $a = 1$ works; it lies in $S(n)$ because $1 \ne 0$ in $\mathbb{Z}_n$ when $n \ge 2$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Introduction. -/
public theorem zeroSingleton_hasWeightedZeroSum (n : ℕ) (hn : 2 ≤ n) :
    HasWeightedZeroSum (squareSet n) (fun _ : Fin 1 => 0) := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro i
    refine ⟨?_, 1, by simp⟩
    intro h
    have h' : ((1 : ℕ) : ZMod n) = 0 := by simpa only [Nat.cast_one] using h
    have hd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp h'
    have hle : n ≤ 1 := Nat.le_of_dvd (by omega) hd
    omega
  · simp

/-! ### Theorem 1: `weightedDavenport_squareSet_even_twoValuation_lowerBound` -/

/-- A pair of units in `ZMod (p ^ r)` (`r ≥ 1`) whose reductions modulo `p` avoid `squareSet p`
also avoids `squareSet (p ^ r)`. -/
private theorem no_squareWeightedSubseq_pair_primePower (p r : ℕ) (hp : p.Prime)
    (hr : 0 < r) (S : Fin 2 → ZMod (p ^ r))
    (hred : ¬HasWeightedZeroSumSubseq (squareSet p) (fun j => (ZMod.cast (S j) : ZMod p))) :
    ¬HasWeightedZeroSumSubseq (squareSet (p ^ r)) S := by
  classical
  let : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  intro hsum
  obtain ⟨J, hJ, a, ha, hsum⟩ := hasWeightedZeroSumSubseq_iff.mp hsum
  have hsquares := (squareSet_primePower_decomposition p r hp hr).1
  have hdecomp (i : J) : ∃ (k : ℕ) (u : ZMod (p ^ r)),
      2 * k < r ∧ IsUnit u ∧ a i = (p : ZMod (p ^ r)) ^ (2 * k) * u ^ 2 := by
    have hi := ha i i.property
    rw [hsquares, Set.mem_iUnion] at hi
    obtain ⟨k, hk⟩ := hi
    obtain ⟨_, ⟨u, hu, rfl⟩, hku⟩ := Set.mem_smul_set.mp hk
    exact ⟨k, u, by omega, hu, hku.symm⟩
  choose k u hk hu hw using hdecomp
  obtain ⟨i₀, hi₀, hmin⟩ :=
    Finset.exists_min_image J.attach k (Finset.attach_nonempty_iff.mpr hJ)
  have hle (i : J) : k i₀ ≤ k i := hmin i (Finset.mem_attach J i)
  let B := ∑ i ∈ J.attach, p ^ (2 * (k i - k i₀)) * (u i).val ^ 2 * (S i).val
  have hB : ((p ^ (2 * k i₀) * B : ℕ) : ZMod (p ^ r)) = 0 := by
    simp only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, ZMod.natCast_zmod_val, Finset.mul_sum]
    rw [← Finset.sum_attach] at hsum
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
    rw [← mul_assoc, ← mul_assoc, ← pow_add,
      show 2 * k i₀ + 2 * (k i - k i₀) = 2 * k i by have := hle i; omega, hw i]
  have hpB : p ∣ B := by
    have hbound : 2 * k i₀ + 1 ≤ r := by have := hk i₀; omega
    have hd := (pow_dvd_pow p hbound).trans ((ZMod.natCast_eq_zero_iff _ _).mp hB)
    rw [pow_succ] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hd
  let I : Finset (Fin 2) := (J.attach.filter fun i => k i = k i₀).map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hI : I.Nonempty := ⟨i₀.1, Finset.mem_map.mpr
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, rfl⟩, rfl⟩⟩
  let w : Fin 2 → ZMod p := fun j =>
    if hj : j ∈ J then ((u ⟨j, hj⟩).val : ZMod p) ^ 2 else 0
  have hup (i : J) : ((u i).val : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ (u i).val := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hnu : ¬p ∣ (u i).val := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mp
      (by simpa only [ZMod.natCast_zmod_val] using hu i)
    exact hnu hd
  have hw_mem (j : Fin 2) (hj : j ∈ I) : w j ∈ squareSet p := by
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    dsimp only [Function.Embedding.coeFn_mk]
    simp only [w, dite_eq_left i.property]
    exact mem_squareSet_iff.mpr ⟨pow_ne_zero 2 (hup i), ((u i).val : ZMod p), rfl⟩
  have hsum_p : ∑ j ∈ I, w j * (ZMod.cast (S j) : ZMod p) = 0 := by
    have hB0 : (B : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpB
    rw [← hB0]
    dsimp only [B, I]
    rw [Finset.sum_map, Nat.cast_sum]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not J.attach (fun i => k i = k i₀)]
    have hother : ∑ i ∈ J.attach.filter (fun i => ¬k i = k i₀),
        ((p ^ (2 * (k i - k i₀)) * (u i).val ^ 2 * (S i).val : ℕ) : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : k i ≠ k i₀ := (Finset.mem_filter.mp hi).2
      have hpos : 0 < 2 * (k i - k i₀) := by have := hle i; omega
      simp [zero_pow hpos.ne']
    rw [hother, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have heq : k i = k i₀ := (Finset.mem_filter.mp hi).2
    simp only [Function.Embedding.coeFn_mk, w, dite_eq_left i.property, heq, Nat.sub_self,
      mul_zero, pow_zero, one_mul, Nat.cast_mul, Nat.cast_pow, ZMod.cast_eq_val]
  exact hred (hasWeightedZeroSumSubseq_iff.mpr ⟨I, hI, w, hw_mem, hsum_p⟩)

/-- **Square-weighted Davenport constant for an even 2-adic valuation of at least two.** Let
$n \ge 2$ be a natural number whose exponent $v_2(n)$ of $2$ is even and at least $2$. Write
$S(n)$ for the set of nonzero squares in $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ and
$D_{S(n)} \in \mathbb{N} \cup \{\infty\}$ for the weighted Davenport constant of $\mathbb{Z}_n$
with weight set $S(n)$, a weight acting by multiplication. Then $D_{S(n)} \ge 3$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 20. -/
public theorem weightedDavenport_squareSet_even_twoValuation_lowerBound (n : ℕ)
    (hn : 2 ≤ n) (hvalEven : Even (n.factorization 2))
    (hval : 2 ≤ n.factorization 2) :
    3 ≤ weightedDavenport (zmodWeightReps (squareSet n)) (ZMod n) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hpairs (p : ℕ) (hp : p ∈ n.primeFactors) (hp₂ : p ≠ 2) :
      ∃ z : Fin 2 → ZMod p, (∀ j, IsUnit (z j)) ∧
        ¬HasWeightedZeroSumSubseq (squareSet p) z := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpodd := hprime.eq_two_or_odd'.resolve_left hp₂
    obtain ⟨u, v, hu, hv, hav⟩ := exists_pair_units_avoiding_prime_squareWeights p
      hprime.two_le hpodd
    refine ⟨![u, v], fun j => by fin_cases j <;> assumption, ?_⟩
    simpa [ZMod.cast_id'] using hav p hprime dvd_rfl
  choose! z hz using hpairs
  let moduli (p : ℕ) : ℕ := if p = 2 then 4 else p
  let residues (p : ℕ) : Fin 2 → ℕ := if p = 2 then fun _ => 1 else fun j => (z p j).val
  have hcrt (i : Fin 2) :
      ∃ t : ℕ, ∀ p ∈ n.primeFactors, t ≡ residues p i [MOD moduli p] := by
    obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset (fun p => residues p i) moduli n.primeFactors
      (fun p hp => by
        dsimp only [moduli]
        split_ifs
        · decide
        · exact (Nat.prime_of_mem_primeFactors hp).ne_zero)
      (fun p hp q hq hpq => by
        dsimp only [Function.onFun, moduli]
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hq' := Nat.prime_of_mem_primeFactors hq
        by_cases h1 : p = 2 <;> by_cases h2 : q = 2
        · exact absurd (h1.trans h2.symm) hpq
        · subst p
          simp only [↓reduceIte, h2]
          have hcop := (Nat.coprime_primes Nat.prime_two hq').mpr hpq
          simpa [show (4 : ℕ) = 2 ^ 2 by decide] using hcop.pow_left 2
        · subst q
          simp only [h1, ↓reduceIte]
          have hcop := (Nat.coprime_primes hp' Nat.prime_two).mpr hpq
          simpa [show (4 : ℕ) = 2 ^ 2 by decide] using hcop.pow_right 2
        · simp only [h1, h2, ↓reduceIte]
          exact (Nat.coprime_primes hp' hq').mpr hpq)
    exact ⟨t, ht⟩
  choose t ht using hcrt
  let S (i : Fin 2) : ZMod n := t i
  have hav : ¬HasWeightedZeroSumSubseq (squareSet n) S := by
    intro hsum
    obtain ⟨J, hJ, w, hw, hsum⟩ := hasWeightedZeroSumSubseq_iff.mp hsum
    obtain ⟨i, hi⟩ := hJ
    obtain ⟨hwi, y, hy⟩ := mem_squareSet_iff.mp (hw i hi)
    have hval_wi : w i = ((y.val ^ 2 : ℕ) : ZMod n) := by
      simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using hy
    have hndvd : ¬n ∣ y.val ^ 2 := fun hd =>
      hwi (hval_wi.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    have hexp : ∃ p ∈ n.primeFactors, ¬p ^ (n.factorization p) ∣ y.val ^ 2 := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hndvd
      push Not at hndvd
      obtain ⟨p, k, hp, hpkn, hpkny⟩ := hndvd
      have hk0 : k ≠ 0 := by rintro rfl; exact hpkny (one_dvd _)
      have hpm : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hk0).trans hpkn, hn0⟩
      have hkle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hpkn
      exact ⟨p, hpm, fun hd => hpkny ((pow_dvd_pow p hkle).trans hd)⟩
    obtain ⟨p, hpm, hpy⟩ := hexp
    have hp := Nat.prime_of_mem_primeFactors hpm
    let r := n.factorization p
    have hr : 0 < r := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
    have hpr_dvd : p ^ r ∣ n := Nat.ordProj_dvd n p
    let f := ZMod.castHom hpr_dvd (ZMod (p ^ r))
    let T (j : Fin 2) : ZMod (p ^ r) := f (S j)
    have hproj : HasWeightedZeroSumSubseq (squareSet (p ^ r)) T := by
      let I := J.filter fun j => f (w j) ≠ 0
      have hwi' : f (w i) ≠ 0 := by
        rw [hval_wi, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
        exact hpy
      refine hasWeightedZeroSumSubseq_iff.mpr
        ⟨I, ⟨i, Finset.mem_filter.mpr ⟨hi, hwi'⟩⟩, fun j => f (w j), ?_, ?_⟩
      · intro j hj
        obtain ⟨hjJ, hj0⟩ := Finset.mem_filter.mp hj
        obtain ⟨-, u, hu⟩ := mem_squareSet_iff.mp (hw j hjJ)
        exact mem_squareSet_iff.mpr ⟨hj0, f u, by simp only [hu, map_pow]⟩
      · have hsum' : ∑ j ∈ J, f (w j) * T j = 0 := by
          simpa only [T, map_sum, map_mul, map_zero] using congrArg f hsum
        rw [← hsum']
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjI => ?_
        have heq : f (w j) = 0 := by simpa [I, hj] using hjI
        simp [heq]
    by_cases hp₂ : p = 2
    · subst p
      have h4dvd : 4 ∣ 2 ^ r := by
        change 2 ^ 2 ∣ 2 ^ r
        exact pow_dvd_pow 2 hval
      have hmod2 (j : Fin 2) : (ZMod.cast (T j) : ZMod 4) = 1 := by
        dsimp only [T, f, S]
        rw [map_natCast, ZMod.cast_natCast h4dvd]
        simpa [moduli, residues] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht j 2 h2mem)
      let T3 : Fin 3 → ZMod (2 ^ r) := ![T 0, T 1, 1]
      have hunit3 (j : Fin 3) : IsUnit (T3 j) := by
        have h1 (j : Fin 2) : IsUnit (T j) := by
          dsimp only [T, f, S]
          rw [map_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two hr]
          intro hd
          have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht j 2 h2mem)
          simp only [moduli, residues, ↓reduceIte, Nat.cast_one] at h4
          have h2eq := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) h4
          simp only [map_natCast, map_one, (ZMod.natCast_eq_zero_iff _ _).mpr hd,
            zero_ne_one] at h2eq
        fin_cases j
        · exact h1 0
        · exact h1 1
        · exact isUnit_one
      have hred3 (j : Fin 3) : (ZMod.cast (T3 j) : ZMod 4) = 1 := by
        fin_cases j
        · exact hmod2 0
        · exact hmod2 1
        · change (ZMod.cast (1 : ZMod (2 ^ r)) : ZMod 4) = 1
          exact ZMod.cast_one h4dvd
      have hno3 := no_squareWeightedSubseq_three_units_twoPower r hr.ne' hvalEven T3 hunit3 hred3
      obtain ⟨I, hI, b, hb, hsumI⟩ := hasWeightedZeroSumSubseq_iff.mp hproj
      let emb : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective 2⟩
      apply hno3
      refine hasWeightedZeroSumSubseq_iff.mpr
        ⟨I.map emb, hI.map, fun j => if hj : j.1 < 2 then b ⟨j.1, hj⟩ else 0, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_map.mp hj with ⟨j₀, hj₀, rfl⟩
        dsimp only [emb, Function.Embedding.coeFn_mk, Fin.val_castSucc]
        rw [dite_eq_left j₀.isLt]
        exact hb j₀ hj₀
      · rw [Finset.sum_map]
        refine (Finset.sum_congr rfl fun j₀ _ => ?_).trans hsumI
        have hT3 : T3 (emb j₀) = T j₀ := by fin_cases j₀ <;> rfl
        rw [hT3]
        dsimp only [emb, Function.Embedding.coeFn_mk, Fin.val_castSucc]
        rw [dite_eq_left j₀.isLt]
    · have hmodp (j : Fin 2) : (ZMod.cast (T j) : ZMod p) = z p j := by
        dsimp only [T, f, S]
        rw [map_natCast, ZMod.cast_natCast (dvd_pow_self p hr.ne')]
        have hmt : t j ≡ (z p j).val [MOD p] := by
          simpa [moduli, residues, hp₂] using ht j p hpm
        have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmt
        let : NeZero p := ⟨hp.ne_zero⟩
        simpa only [ZMod.natCast_zmod_val] using h
      have hred :
          ¬HasWeightedZeroSumSubseq (squareSet p) (fun j => (ZMod.cast (T j) : ZMod p)) := by
        convert (hz p hpm hp₂).2 using 2
        funext j
        exact hmodp j
      exact no_squareWeightedSubseq_pair_primePower p r hp hr T hred hproj
  let L : List (ZMod n) := [S 0, S 1]
  have hfree : IsWeightedZeroSumFree (zmodWeightReps (squareSet n)) L := by
    by_contra h
    obtain ⟨J, hJ, w, hw, hsum⟩ := not_isWeightedZeroSumFree_iff_exists_zmod_weights.mp h
    have hget (i : Fin 2) : L.get i = S i := by fin_cases i <;> rfl
    apply hav ∘ hasWeightedZeroSumSubseq_iff.mpr
    refine ⟨J, hJ, w, hw, ?_⟩
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (hget j).symm
  have hlt := lt_weightedDavenport hfree
  change (2 : ℕ∞) < _ at hlt
  exact (ENat.add_one_le_iff (by simp : (2 : ℕ∞) ≠ ⊤)).mpr hlt

/-! ### Theorem 2: `weightedConsecutiveConstant_squareSet_largePrimePower_le_five` -/

/-- **Square-weighted consecutive constant of $p^r$ for prime $p \ge 7$ and even $r \ge 4$ is at
most five.** Let $p \ge 7$ be a prime and $r \ge 4$ an even natural number. Write $S(p^r)$ for the
set of nonzero squares in $\mathbb{Z}_{p^r} = \mathbb{Z}/p^r\mathbb{Z}$ and $C_{S(p^r)}$ for the
$S(p^r)$-weighted consecutive constant of $\mathbb{Z}_{p^r}$. Then $C_{S(p^r)} \le 5$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 34. -/
public theorem weightedConsecutiveConstant_squareSet_largePrimePower_le_five
    (p r : ℕ) (hp : p.Prime) (hpSeven : 7 ≤ p) (hrEven : Even r)
    (hrFour : 4 ≤ r) :
    weightedConsecutiveConstant (p ^ r) (squareSet (p ^ r)) ≤ 5 := by
  have hn : 2 ≤ p ^ r := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hodd : Odd (p ^ r) := (hp.odd_of_ne_two (by omega)).pow
  have hsq : IsSquare (p ^ r) := by
    obtain ⟨k, rfl⟩ := hrEven
    exact ⟨p ^ k, by rw [← pow_add]⟩
  have hdiv : p ^ 4 ∣ p ^ r := pow_dvd_pow p hrFour
  exact (weightedConsecutiveConstant_squareSet_oddSquare_largePrime (p ^ r) p
    hn hodd hsq hp hpSeven hdiv).2.le

/-! ### Theorems 3 & 4: powers of 5 and squares divisible by `5^4` -/

/-- Every 7-term sequence modulo `5 ^ r` (`r ≥ 4` even) has a consecutive `squareSet (5 ^ r)`-
weighted zero-sum subsequence. -/
private theorem squareWeightedBlock_seven_fivePower (r : ℕ) (hrEven : Even r) (hrFour : 4 ≤ r)
    (S : Fin 7 → ZMod (5 ^ r)) :
    HasConsecutiveWeightedZeroSumSubseq (squareSet (5 ^ r)) S := by
  classical
  have hp5 : Nat.Prime 5 := by decide
  have : Nontrivial (ZMod (5 ^ r)) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp5.one_lt (by omega)).ne'
  have hpSq : (5 : ZMod (5 ^ r)) ^ 2 ≠ 0 := by
    have h : ((5 ^ 2 : ℕ) : ZMod (5 ^ r)) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (pow_pos hp5.pos _)
        (Nat.pow_lt_pow_right hp5.one_lt (by omega))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  by_cases hzero : ∃ i, 5 ^ 2 ∣ (S i).val
  · obtain ⟨i, hi⟩ := hzero
    obtain ⟨j, hj⟩ := hrEven
    let c : ZMod (5 ^ r) := (5 ^ (r - 2) : ℕ)
    have hc : c ∈ squareSet (5 ^ r) := by
      refine ⟨?_, (5 : ZMod (5 ^ r)) ^ (j - 1), ?_⟩
      · change ((5 ^ (r - 2) : ℕ) : ZMod (5 ^ r)) ≠ 0
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (pow_pos hp5.pos _)
          (Nat.pow_lt_pow_right hp5.one_lt (by omega))
      · dsimp only [c]
        have hexp : r - 2 = (j - 1) * 2 := by omega
        rw [← pow_mul, ← hexp]
        norm_cast
    have hsum : c * S i = 0 := by
      let : NeZero (5 ^ r) := ⟨pow_ne_zero _ hp5.ne_zero⟩
      rw [← ZMod.natCast_zmod_val (S i), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have hmul := Nat.mul_dvd_mul_left (5 ^ (r - 2)) hi
      simpa only [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)] using hmul
    exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨i, i, le_rfl, fun _ => c, fun _ _ => hc, by simpa using hsum⟩
  have hzero' (i : Fin 7) : ¬ 5 ^ 2 ∣ (S i).val := fun hi => hzero ⟨i, hi⟩
  have hfull : HasWeightedZeroSum (squareSet (5 ^ r)) S := by
    by_cases hunit : 4 ≤ (Finset.univ.filter fun i => IsUnit (S i)).card
    · obtain ⟨w, hw, hsum⟩ := unitSquareWeightedZeroSum_modFivePower_of_four_units r 7
        (by omega) S ⟨Finset.univ.filter fun i => IsUnit (S i), hunit,
          fun i hi => (Finset.mem_filter.mp hi).2⟩
      refine ⟨w, fun i => ?_, hsum⟩
      obtain ⟨u, hu, he⟩ := mem_unitSquareSet_iff.mp (hw i)
      exact mem_squareSet_iff.mpr ⟨he ▸ (hu.pow 2).ne_zero, u, he⟩
    have hdiv (i : Fin 7) (hi : ¬ IsUnit (S i)) : 5 ∣ (S i).val := by
      let : NeZero (5 ^ r) := ⟨pow_ne_zero _ hp5.ne_zero⟩
      by_contra h
      apply hi
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp5 (by omega : 0 < r)).mpr h
    let T (i : Fin 7) : ZMod (5 ^ r) :=
      if IsUnit (S i) then (5 : ZMod (5 ^ r)) * S i else ((S i).val / 5 : ℕ)
    have hT (i : Fin 7) (hi : ¬ IsUnit (S i)) : IsUnit (T i) := by
      dsimp only [T]
      rw [ite_eq_right hi]
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp5 (by omega : 0 < r)).mpr
      intro hd
      apply hzero' i
      simpa only [pow_two, Nat.mul_div_cancel' (hdiv i hi)] using Nat.mul_dvd_mul_left 5 hd
    have hcard : 4 ≤ (Finset.univ.filter fun i => IsUnit (T i)).card := by
      have hcount := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7)))
        (fun i => IsUnit (S i))
      have hsub : (Finset.univ.filter fun i => ¬ IsUnit (S i)) ⊆
          Finset.univ.filter fun i => IsUnit (T i) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT i (Finset.mem_filter.mp hi).2⟩
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hcount
      omega
    obtain ⟨w, hw, hsum⟩ := unitSquareWeightedZeroSum_modFivePower_of_four_units r 7
      (by omega) T ⟨Finset.univ.filter fun i => IsUnit (T i), hcard,
        fun i hi => (Finset.mem_filter.mp hi).2⟩
    let a (i : Fin 7) : ZMod (5 ^ r) :=
      if IsUnit (S i) then (5 : ZMod (5 ^ r)) ^ 2 * w i else w i
    have ha (i : Fin 7) : a i ∈ squareSet (5 ^ r) := by
      obtain ⟨u, hu, he⟩ := mem_unitSquareSet_iff.mp (hw i)
      dsimp only [a]
      rw [he]
      split_ifs with hi
      · exact mem_squareSet_iff.mpr
          ⟨fun h => hpSq ((hu.pow 2).mul_left_eq_zero.mp h),
            (5 : ZMod (5 ^ r)) * u, by rw [mul_pow]⟩
      · exact mem_squareSet_iff.mpr ⟨(hu.pow 2).ne_zero, u, rfl⟩
    have hrel (i : Fin 7) : a i * S i = (5 : ZMod (5 ^ r)) * (w i * T i) := by
      let : NeZero (5 ^ r) := ⟨pow_ne_zero _ hp5.ne_zero⟩
      by_cases hi : IsUnit (S i)
      · simp only [a, T, ite_eq_left hi, pow_two]; ac_rfl
      · simp only [a, T, ite_eq_right hi]
        rw [← mul_assoc, mul_comm (5 : ZMod (5 ^ r)) (w i), mul_assoc]
        congr 1
        change S i = ((5 : ℕ) : ZMod (5 ^ r)) * ((S i).val / 5 : ℕ)
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (hdiv i hi), ZMod.natCast_zmod_val]
    refine ⟨a, ha, ?_⟩
    simp only [hrel, ← Finset.mul_sum, hsum, mul_zero]
  obtain ⟨a, ha, hsum⟩ := hfull
  exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨0, 6, by decide, a, fun i _ => ha i, by
      simpa only [show Finset.Icc (0 : Fin 7) 6 = Finset.univ from by decide] using hsum⟩

/-- **Square-weighted consecutive constant of $5^r$ for even $r \ge 4$ is at most seven.** Let
$r \ge 4$ be an even natural number. Write $S(5^r)$ for the set of nonzero squares in
$\mathbb{Z}_{5^r} = \mathbb{Z}/5^r\mathbb{Z}$ and $C_{S(5^r)}$ for the $S(5^r)$-weighted consecutive
constant of $\mathbb{Z}_{5^r}$. Then $C_{S(5^r)} \le 7$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 37. -/
public theorem weightedConsecutiveConstant_squareSet_fivePower_le_seven (r : ℕ)
    (hrEven : Even r) (hrFour : 4 ≤ r) :
    weightedConsecutiveConstant (5 ^ r) (squareSet (5 ^ r)) ≤ 7 := by
  apply Nat.sInf_le
  exact mem_weightedConsecutiveDefiningSet.mpr
    ⟨by decide, squareWeightedBlock_seven_fivePower r hrEven hrFour⟩

/-- **Square-weighted consecutive constant of squares divisible by 625 is at most seven.** Let
$n \ge 2$ be a perfect square with $5^4 \mid n$. Write $S(n)$ for the set of nonzero squares in
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ and $C_{S(n)}$ for the $S(n)$-weighted consecutive constant
of $\mathbb{Z}_n$. Then $C_{S(n)} \le 7$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Corollary 38. -/
public theorem weightedConsecutiveConstant_squareSet_square_divisible_fiveFourth
    (n : ℕ) (hn : 2 ≤ n) (hnSquare : IsSquare n) (hdiv : 5 ^ 4 ∣ n) :
    weightedConsecutiveConstant n (squareSet n) ≤ 7 := by
  have hp5 : Nat.Prime 5 := by decide
  have h5n : 5 ∣ n := (dvd_pow_self 5 (by decide : 4 ≠ 0)).trans hdiv
  let r := n.factorization 5
  have hrFour : 4 ≤ r := (hp5.pow_dvd_iff_le_factorization (by omega)).mp hdiv
  have hrEven : Even r := Nat.isSquare_iff_even_factorization.mp hnSquare 5 hp5
  exact (weightedConsecutiveConstant_squareSet_le_primePower n 5 r hn hp5 h5n rfl).trans
    (weightedConsecutiveConstant_squareSet_fivePower_le_seven r hrEven hrFour)

/-! ### Theorem 5: `weightedConsecutiveConstant_squareSet_square_oddSquarefree` -/

/-- **Consecutive square-weighted constant of the square of an odd squarefree number.** Let $m$
be an odd squarefree natural number and let $n = m^2$ with $n \ge 2$. Write $S(n)$ for the set
of nonzero squares of $\mathbb{Z}/n\mathbb{Z}$. Then there is a positive length $k$ such that
every sequence $x_1, \dots, x_k$ in $\mathbb{Z}/n\mathbb{Z}$ has a nonempty block of
consecutive terms $x_i, \dots, x_j$ and weights $a_i, \dots, a_j \in S(n)$ with
$a_i x_i + \dots + a_j x_j = 0$, and the consecutive $S(n)$-weighted zero-sum constant
$C_{S(n)}$, the least such $k$, equals $9$.

The hypothesis $n \ge 2$ is the paper's standing convention.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 39. -/
public theorem weightedConsecutiveConstant_squareSet_square_oddSquarefree
    (n m : ℕ) (hn : 2 ≤ n) (hnm : n = m ^ 2) (hmOdd : Odd m)
    (hmSquarefree : Squarefree m) :
    (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty ∧
      weightedConsecutiveConstant n (squareSet n) = 9 := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at hnm; omega
  let : NeZero n := ⟨hn0⟩
  have h1mem : (1 : ZMod n) ∈ squareSet n :=
    mem_squareSet_iff.mpr
      ⟨fun h => (by omega : 1 < n).ne' (ZMod.one_eq_zero_iff.mp h), 1, by simp⟩
  have hne : (weightedConsecutiveDefiningSet n (squareSet n)).Nonempty := by
    refine ⟨n, ?_⟩
    have h := (consecutive_constant_eq_card (ZMod n)).1
    rw [Set.mem_ofPred_eq, ZMod.card] at h
    refine mem_weightedConsecutiveDefiningSet.mpr ⟨h.1, fun S => ?_⟩
    obtain ⟨s, t, hst, a, ha, hsum⟩ := h.2 S
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨s, t, hst, fun _ => 1, fun _ _ => h1mem, ?_⟩
    simp only [one_mul]
    exact (Finset.sum_congr rfl fun i hi => by
      rw [Set.mem_singleton_iff.mp (ha i hi), one_zsmul]).symm.trans hsum
  have hle9 : weightedConsecutiveConstant n (squareSet n) ≤ 9 :=
    weightedConsecutiveConstant_squareSet_oddSquare_le_nine n hn (hnm ▸ hmOdd.pow)
      ⟨m, by rw [hnm, sq]⟩
  -- Build a length-8 sequence `S` avoiding all consecutive `squareSet n`-weighted zero sums.
  have hpairs (p : ℕ) (hp : p ∈ m.primeFactors) :
      ∃ u v : ZMod (p ^ 2), IsUnit u ∧ IsUnit v ∧
        ¬HasWeightedZeroSumSubseq (squareSet p)
          ![(ZMod.cast u : ZMod p), (ZMod.cast v : ZMod p)] := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpodd : Odd p := by
      rcases hprime.eq_two_or_odd' with rfl | h
      · exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
          (Nat.not_even_iff_odd.mpr hmOdd)
      · exact h
    obtain ⟨u, v, hu, hv, hav⟩ := exists_pair_units_avoiding_prime_squareWeights (p ^ 2)
      (hprime.two_le.trans (Nat.le_self_pow two_ne_zero p)) hpodd.pow
    refine ⟨u, v, hu, hv, ?_⟩
    have h := hav p hprime (dvd_pow_self p two_ne_zero)
    convert h using 2
    funext i; fin_cases i <;> rfl
  choose! u v hu hv havp using hpairs
  let res (p : ℕ) : Fin 8 → ℕ :=
    ![p * (u p).val, p * (v p).val, (u p).val, p * (u p).val, p * (v p).val,
      (v p).val, p * (u p).val, p * (v p).val]
  have hcrt (i : Fin 8) : ∃ t : ℕ, ∀ p ∈ m.primeFactors, t ≡ res p i [MOD p ^ 2] := by
    obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset (fun p => res p i) (· ^ 2) m.primeFactors
      (fun p hp => pow_ne_zero 2 (Nat.prime_of_mem_primeFactors hp).ne_zero)
      (fun p hp q hq hpq => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow 2 2)
    exact ⟨t, ht⟩
  choose t ht using hcrt
  let S (i : Fin 8) : ZMod n := t i
  -- Any nonzero square in `ZMod (m ^ 2)` has a prime `p ∣ m` not dividing its root.
  have hprime_of_square (w : ZMod n) (hw : w ∈ squareSet n) :
      ∃ p ∈ m.primeFactors, ∃ y : ℕ, w = ((y ^ 2 : ℕ) : ZMod n) ∧ ¬p ∣ y := by
    obtain ⟨hw0, y, hy⟩ := mem_squareSet_iff.mp hw
    have hval : w = ((y.val ^ 2 : ℕ) : ZMod n) := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val, ← hy]
    have hndvd : ¬m ∣ y.val := by
      intro hd
      have hsq : n ∣ y.val ^ 2 := hnm.symm ▸ pow_dvd_pow_of_dvd hd 2
      exact hw0 (hval.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hsq))
    have hex : ∃ p ∈ m.primeFactors, ¬p ∣ y.val := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hndvd
      push Not at hndvd
      obtain ⟨p, k, hp, hpkm, hpkny⟩ := hndvd
      have hk0 : k ≠ 0 := by rintro rfl; exact hpkny (one_dvd _)
      have hpm : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hk0).trans hpkm, hm0⟩
      have hkle : k ≤ 1 := by
        by_contra h2
        have hpp : p * p ∣ m := (pow_two p) ▸ ((pow_dvd_pow p (by omega : 2 ≤ k)).trans hpkm)
        exact hp.ne_one (Nat.isUnit_iff.mp (hmSquarefree p hpp))
      have hk1 : k = 1 := by omega
      subst hk1
      exact ⟨p, hpm, by simpa using hpkny⟩
    obtain ⟨p, hpm, hpy⟩ := hex
    exact ⟨p, hpm, y.val, hval, hpy⟩
  have hno8 : ¬HasConsecutiveWeightedZeroSumSubseq (squareSet n) S := by
    intro hcon
    obtain ⟨s, t₀, hst, w, hw, hsum⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp hcon
    let I : Finset (Fin 8) := Finset.Icc s t₀
    have hmod_p2 {p : ℕ} (hp : p ∈ m.primeFactors) (i : Fin 8) :
        (t i : ZMod (p ^ 2)) = (res p i : ℕ) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht i p hp)
    by_cases hunitIdx : (2 : Fin 8) ∈ I ∨ (5 : Fin 8) ∈ I
    · -- Case 1: `I` contains index `2` or `5`. Reduce modulo a prime `p ∣ m` where its weight
      -- survives; all other indices in `I` vanish modulo `p`.
      obtain ⟨i₀, hi₀I, hi₀25⟩ : ∃ i₀ ∈ I, i₀ = 2 ∨ i₀ = 5 := by
        rcases hunitIdx with h2 | h5
        · exact ⟨2, h2, Or.inl rfl⟩
        · exact ⟨5, h5, Or.inr rfl⟩
      obtain ⟨p, hpm, y, hyw, hpy⟩ := hprime_of_square (w i₀) (hw i₀ hi₀I)
      have hp := Nat.prime_of_mem_primeFactors hpm
      have : Fact p.Prime := ⟨hp⟩
      have hpn : p ∣ n := by
        rw [hnm]; exact (Nat.dvd_of_mem_primeFactors hpm).trans (dvd_pow_self m two_ne_zero)
      let f := ZMod.castHom hpn (ZMod p)
      have hfS (i : Fin 8) : f (S i) =
          if i = 2 then (ZMod.cast (u p) : ZMod p)
          else if i = 5 then (ZMod.cast (v p) : ZMod p) else 0 := by
        have h1 : f (S i) = (t i : ZMod p) := map_natCast f (t i)
        have h2 : (t i : ZMod p) = (res p i : ℕ) := by
          have := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) (hmod_p2 hpm i)
          simpa only [map_natCast] using this
        rw [h1, h2]
        let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
        fin_cases i
        · simp [res]
        · simp [res]
        · exact (ZMod.cast_eq_val (u p)).symm
        · simp [res]
        · simp [res]
        · exact (ZMod.cast_eq_val (v p)).symm
        · simp [res]
        · simp [res]
      have hfwi₀ : f (w i₀) ≠ 0 := by
        rw [hyw, map_natCast, Nat.cast_pow]
        exact pow_ne_zero 2 (fun h0 => hpy ((ZMod.natCast_eq_zero_iff _ _).mp h0))
      let K : Finset (Fin 2) := Finset.univ.filter fun j : Fin 2 =>
        let idx : Fin 8 := if j = 0 then 2 else 5
        idx ∈ I ∧ f (w idx) ≠ 0
      have hK : K.Nonempty := by
        rcases hi₀25 with rfl | rfl
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀I, hfwi₀⟩⟩
        · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀I, hfwi₀⟩⟩
      let wp : Fin 2 → ZMod p := fun j => f (w (if j = 0 then 2 else 5))
      have hwp (j : Fin 2) (hj : j ∈ K) : wp j ∈ squareSet p := by
        have hj' := (Finset.mem_filter.mp hj).2
        obtain ⟨-, z, hz⟩ := mem_squareSet_iff.mp (hw _ hj'.1)
        exact mem_squareSet_iff.mpr ⟨hj'.2, f z, by simp only [wp, hz, map_pow]⟩
      have hsum_p :
          ∑ j ∈ K, wp j * ![(ZMod.cast (u p) : ZMod p), (ZMod.cast (v p) : ZMod p)] j = 0 := by
        have hsum' : ∑ i ∈ I, f (w i) * f (S i) = 0 := by
          simpa only [map_sum, map_mul, map_zero] using congrArg f hsum
        rw [← hsum']
        have hterm (i : Fin 8) : f (w i) * f (S i) =
            if i = 2 then f (w 2) * (ZMod.cast (u p) : ZMod p)
            else if i = 5 then f (w 5) * (ZMod.cast (v p) : ZMod p) else 0 := by
          rw [hfS i]
          split_ifs with h1 h2
          · rw [h1]
          · rw [h2]
          · simp
        simp only [hterm]
        have hKsplit : ∑ j ∈ K,
            wp j * ![(ZMod.cast (u p) : ZMod p), (ZMod.cast (v p) : ZMod p)] j =
            (if (2 : Fin 8) ∈ I then f (w 2) * (ZMod.cast (u p) : ZMod p) else 0) +
            (if (5 : Fin 8) ∈ I then f (w 5) * (ZMod.cast (v p) : ZMod p) else 0) := by
          rw [Finset.sum_filter, Fin.sum_univ_two]
          simp only [wp, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          congr 1
          · by_cases h1 : (2 : Fin 8) ∈ I <;> by_cases h2 : f (w 2) = 0 <;> simp [h1, h2]
          · by_cases h1 : (5 : Fin 8) ∈ I <;> by_cases h2 : f (w 5) = 0 <;> simp [h1, h2]
        rw [hKsplit]
        have hIsplit : ∑ i ∈ I,
            (if i = (2 : Fin 8) then f (w 2) * (ZMod.cast (u p) : ZMod p)
             else if i = (5 : Fin 8) then f (w 5) * (ZMod.cast (v p) : ZMod p) else 0) =
            (if (2 : Fin 8) ∈ I then f (w 2) * (ZMod.cast (u p) : ZMod p) else 0) +
            (if (5 : Fin 8) ∈ I then f (w 5) * (ZMod.cast (v p) : ZMod p) else 0) := by
          have hadd : ∀ i ∈ I,
              (if i = (2 : Fin 8) then f (w 2) * (ZMod.cast (u p) : ZMod p)
               else if i = (5 : Fin 8) then f (w 5) * (ZMod.cast (v p) : ZMod p) else 0) =
              (if i = (2 : Fin 8) then f (w 2) * (ZMod.cast (u p) : ZMod p) else 0) +
              (if i = (5 : Fin 8) then f (w 5) * (ZMod.cast (v p) : ZMod p) else 0) := by
            intro i _
            split_ifs with h1 h2
            · exact absurd (h1.symm.trans h2) (by decide)
            · simp
            · simp
            · simp
          rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.sum_ite_eq']
        exact hIsplit.symm
      exact havp p hpm (hasWeightedZeroSumSubseq_iff.mpr ⟨K, hK, wp, hwp, hsum_p⟩)
    · -- Case 2: `I` avoids both `2` and `5`, so `I` lies inside `{0, 1}`, `{3, 4}`, or `{6, 7}`.
      push Not at hunitIdx
      obtain ⟨h2not, h5not⟩ := hunitIdx
      have hsI : s ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hst⟩
      obtain ⟨p, hpm, y, hyw, hpy⟩ := hprime_of_square (w s) (hw s hsI)
      have hp := Nat.prime_of_mem_primeFactors hpm
      have : Fact p.Prime := ⟨hp⟩
      let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
      have hp2n : p ^ 2 ∣ n := by
        rw [hnm]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hpm) 2
      let f2 := ZMod.castHom hp2n (ZMod (p ^ 2))
      let f1 := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
      have hpair_sub : ∃ a b : Fin 8, a ≠ b ∧ I ⊆ {a, b} ∧
          f2 (S a) = (p : ZMod (p ^ 2)) * u p ∧ f2 (S b) = (p : ZMod (p ^ 2)) * v p := by
        have hSval (i : Fin 8) : f2 (S i) = (res p i : ℕ) :=
          (map_natCast f2 (t i)).trans (hmod_p2 hpm i)
        have h2mem' : ¬(s ≤ 2 ∧ (2 : Fin 8) ≤ t₀) := fun h => h2not (Finset.mem_Icc.mpr h)
        have h5mem' : ¬(s ≤ 5 ∧ (5 : Fin 8) ≤ t₀) := fun h => h5not (Finset.mem_Icc.mpr h)
        have hcases : (t₀.1 ≤ 1) ∨ (3 ≤ s.1 ∧ t₀.1 ≤ 4) ∨ (6 ≤ s.1) := by
          have hs8 := s.isLt; have ht8 := t₀.isLt
          have hst' : s.1 ≤ t₀.1 := hst
          have h2' : ¬(s.1 ≤ 2 ∧ 2 ≤ t₀.1) := fun ⟨a, b⟩ => h2mem' ⟨a, b⟩
          have h5' : ¬(s.1 ≤ 5 ∧ 5 ≤ t₀.1) := fun ⟨a, b⟩ => h5mem' ⟨a, b⟩
          omega
        rcases hcases with h01 | ⟨h3, h4⟩ | h67
        · refine ⟨0, 1, by decide, fun i hi => ?_, ?_, ?_⟩
          · have hi' := Finset.mem_Icc.mp hi
            have hle : i.1 ≤ 1 := le_trans hi'.2 h01
            simp only [Finset.mem_insert, Finset.mem_singleton]
            fin_cases i <;> simp_all
          · rw [hSval 0]; simp [res]
          · rw [hSval 1]; simp [res]
        · refine ⟨3, 4, by decide, fun i hi => ?_, ?_, ?_⟩
          · have hi' := Finset.mem_Icc.mp hi
            have hge : 3 ≤ i.1 := le_trans h3 hi'.1
            have hle : i.1 ≤ 4 := le_trans hi'.2 h4
            simp only [Finset.mem_insert, Finset.mem_singleton]
            fin_cases i <;> simp_all
          · rw [hSval 3]; simp [res]
          · rw [hSval 4]; simp [res]
        · refine ⟨6, 7, by decide, fun i hi => ?_, ?_, ?_⟩
          · have hi' := Finset.mem_Icc.mp hi
            have hge : 6 ≤ i.1 := le_trans h67 hi'.1
            simp only [Finset.mem_insert, Finset.mem_singleton]
            fin_cases i <;> simp_all
          · rw [hSval 6]; simp [res]
          · rw [hSval 7]; simp [res]
      obtain ⟨a, b, hab, hIab, hSa, hSb⟩ := hpair_sub
      -- Cancel `p` from `∑ i ∈ I, f2 (w i) * f2 (S i) = 0` in `ZMod (p ^ 2)`.
      have hsum2 : ∑ i ∈ I, f2 (w i) * f2 (S i) = 0 := by
        simpa only [map_sum, map_mul, map_zero] using congrArg f2 hsum
      have hsum_pair :
          (if a ∈ I then (f2 (w a)).val * (u p).val else 0) +
          (if b ∈ I then (f2 (w b)).val * (v p).val else 0) ≡ 0 [MOD p] := by
        have hnat : p ^ 2 ∣
            p * ((if a ∈ I then (f2 (w a)).val * (u p).val else 0) +
                 (if b ∈ I then (f2 (w b)).val * (v p).val else 0)) := by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          have h1 : ∑ i ∈ ({a, b} : Finset (Fin 8)),
              (if i ∈ I then f2 (w i) * f2 (S i) else 0) = 0 := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIab, hsum2]
          rw [Finset.sum_pair hab, hSa, hSb] at h1
          rw [← h1]
          push_cast
          split_ifs <;> simp <;> ring
        rw [Nat.ModEq, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]
        have hnat' : p * p ∣
            p * ((if a ∈ I then (f2 (w a)).val * (u p).val else 0) +
                 (if b ∈ I then (f2 (w b)).val * (v p).val else 0)) :=
          (pow_two p) ▸ hnat
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hnat'
      have hsum_modp :
          (if a ∈ I then f1 (f2 (w a)) * (ZMod.cast (u p) : ZMod p) else 0) +
          (if b ∈ I then f1 (f2 (w b)) * (ZMod.cast (v p) : ZMod p) else 0) = 0 := by
        have h0 := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hsum_pair
        simp only [Nat.cast_add, Nat.cast_zero] at h0
        refine Eq.trans ?_ h0
        congr 1
        · by_cases ha : a ∈ I
          · simp only [ha, ↓reduceIte, Nat.cast_mul, f1, ZMod.castHom_apply]
            rw [ZMod.cast_eq_val, ZMod.cast_eq_val]
          · simp only [ha, ↓reduceIte, Nat.cast_zero]
        · by_cases hb : b ∈ I
          · simp only [hb, ↓reduceIte, Nat.cast_mul, f1, ZMod.castHom_apply]
            rw [ZMod.cast_eq_val, ZMod.cast_eq_val]
          · simp only [hb, ↓reduceIte, Nat.cast_zero]
      have hs_ab : s = a ∨ s = b := by
        have := hIab hsI; simpa using this
      have hf1s : f1 (f2 (w s)) ≠ 0 := by
        have heq : f1 (f2 (w s)) = ((y ^ 2 : ℕ) : ZMod p) := by
          rw [hyw, map_natCast, map_natCast]
        rw [heq, Nat.cast_pow]
        exact pow_ne_zero 2 (fun h0 => hpy ((ZMod.natCast_eq_zero_iff _ _).mp h0))
      let K : Finset (Fin 2) := Finset.univ.filter fun j : Fin 2 =>
        let idx : Fin 8 := if j = 0 then a else b
        idx ∈ I ∧ f1 (f2 (w idx)) ≠ 0
      have hK : K.Nonempty := by
        rcases hs_ab with rfl | rfl
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsI, hf1s⟩⟩
        · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsI, hf1s⟩⟩
      let wp : Fin 2 → ZMod p := fun j => f1 (f2 (w (if j = 0 then a else b)))
      have hwp (j : Fin 2) (hj : j ∈ K) : wp j ∈ squareSet p := by
        have hj' := (Finset.mem_filter.mp hj).2
        obtain ⟨-, z, hz⟩ := mem_squareSet_iff.mp (hw _ hj'.1)
        exact mem_squareSet_iff.mpr ⟨hj'.2, f1 (f2 z), by simp only [wp, hz, map_pow]⟩
      have hKsum : ∑ j ∈ K, wp j * ![(ZMod.cast (u p) : ZMod p), (ZMod.cast (v p) : ZMod p)] j =
          0 := by
        refine Eq.trans ?_ hsum_modp
        rw [Finset.sum_filter, Fin.sum_univ_two]
        simp only [wp, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        congr 1
        · by_cases h1 : a ∈ I <;> by_cases h2 : f1 (f2 (w a)) = 0 <;> simp [h1, h2]
        · by_cases h1 : b ∈ I <;> by_cases h2 : f1 (f2 (w b)) = 0 <;> simp [h1, h2]
      exact havp p hpm (hasWeightedZeroSumSubseq_iff.mpr ⟨K, hK, wp, hwp, hKsum⟩)
  -- No `k ≤ 8` can belong to `weightedConsecutiveDefiningSet n (squareSet n)`.
  have hge9 : 9 ≤ weightedConsecutiveConstant n (squareSet n) := by
    refine le_csInf hne fun k hk => ?_
    by_contra hlt
    have hk8 : k ≤ 8 := by omega
    obtain ⟨_, hforce⟩ := mem_weightedConsecutiveDefiningSet.mp hk
    let emb : Fin k → Fin 8 := fun i => ⟨i.1, lt_of_lt_of_le i.isLt hk8⟩
    obtain ⟨s, t₀, hst, w, hw, hsum⟩ :=
      hasConsecutiveWeightedZeroSumSubseq_iff.mp (hforce (fun i => S (emb i)))
    apply hno8
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨emb s, emb t₀, hst, fun j => if hj : j.1 < k then w ⟨j.1, hj⟩ else 0, ?_, ?_⟩
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hjk : j.1 < k := lt_of_le_of_lt hj'.2 t₀.isLt
      simp only [dite_eq_left hjk]
      exact hw ⟨j.1, hjk⟩ (Finset.mem_Icc.mpr ⟨hj'.1, hj'.2⟩)
    · rw [← hsum]
      refine Finset.sum_bij
        (fun j hj => (⟨j.1, lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 t₀.isLt⟩ : Fin k))
        ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨hj'.1, hj'.2⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      · intro i hi
        have hi' := Finset.mem_Icc.mp hi
        exact ⟨emb i, Finset.mem_Icc.mpr ⟨hi'.1, hi'.2⟩, by ext; rfl⟩
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hjk : j.1 < k := lt_of_le_of_lt hj'.2 t₀.isLt
        simp [emb, hjk]
  exact ⟨hne, le_antisymm hle9 hge9⟩

end

end MetaMathlibExt
