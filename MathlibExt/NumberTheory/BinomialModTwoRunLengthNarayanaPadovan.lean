/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NarayanaSequence
public import MathlibExt.NumberTheory.BinomialModTwoRunLength
public import MathlibExt.NumberTheory.PadovanSequence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.IntervalCases

/-!
# Narayana and shifted Padovan run length transforms of binomial parity sums

We use the one-digit form of Lucas's theorem to count admissible bits of `k` from the least
significant end, tracking the carries in `6 * k` (for Theorem 7) and in `(7 * k - n, n + k)`
(for Theorem 12). Finite certificates verify closure, transitions, and terminal values on the
reachable carry states, showing that the two parity sums equal the run length transforms of
`N_{i+1}` (Narayana's cows sequence) and `p_{i+2}` (shifted Padovan sequence).

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Theorems 7 and 12.
  https://math.colgate.edu/~integers/y73/y73.pdf
-/

namespace MetaMathlibExt

private theorem choose_digit (n k a b : ℕ) :
    (2 * n + a).choose (2 * k + b) ≡
      (a % 2).choose (b % 2) * (n + a / 2).choose (k + b / 2) [MOD 2] := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [show (2 * n + a) % 2 = a % 2 by omega,
    show (2 * k + b) % 2 = b % 2 by omega,
    show (2 * n + a) / 2 = n + a / 2 by omega,
    show (2 * k + b) / 2 = k + b / 2 by omega] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 * n + a) (k := 2 * k + b))

private theorem choose_small {a b : ℕ} (ha : a < 2) (hb : b < 2) :
    a.choose b = if b ≤ a then 1 else 0 := by
  interval_cases a <;> interval_cases b <;> decide

private def intChoose (u : ℤ) (v : ℕ) : ℕ :=
  if u < 0 then 0 else u.toNat.choose v

private theorem intChoose_digit (u d : ℤ) (v e : ℕ) :
    intChoose (2 * u + d) (2 * v + e) ≡
      (d % 2).toNat.choose (e % 2) * intChoose (u + d / 2) (v + e / 2) [MOD 2] := by
  have hsign : 2 * u + d < 0 ↔ u + d / 2 < 0 := by omega
  by_cases hneg : 2 * u + d < 0
  · simp [intChoose, hneg, hsign.mp hneg]
    rfl
  · have hneg' : ¬ u + d / 2 < 0 := fun h => hneg (hsign.mpr h)
    have hsplit : (2 * u + d).toNat = 2 * (u + d / 2).toNat + (d % 2).toNat := by omega
    have hmod : (d % 2).toNat % 2 = (d % 2).toNat := by omega
    have hdiv : (d % 2).toNat / 2 = 0 := by omega
    simp only [intChoose, hneg, hneg', ite_false, hsplit]
    simpa only [hmod, hdiv, Nat.add_zero] using
      choose_digit (u + d / 2).toNat v (d % 2).toNat e

private theorem intChoose_eq_nat_sub {a b v : ℕ} (hv : a < b → 0 < v) :
    intChoose ((a : ℤ) - b) v = (a - b).choose v := by
  by_cases hlt : a < b
  · have hneg : (a : ℤ) - b < 0 := by omega
    have hsub : a - b = 0 := Nat.sub_eq_zero_of_le hlt.le
    rw [intChoose, ite_eq_left hneg, hsub, Nat.choose_eq_zero_of_lt (hv hlt)]
  · have hnn : ¬ (a : ℤ) - b < 0 := by omega
    have hto : ((a : ℤ) - b).toNat = a - b := by omega
    rw [intChoose, ite_eq_right hnn, hto]

/-! ### Theorem 7: Narayana's cows sequence -/

private abbrev Carry7 := Fin 6

private def nextCarry7 (s : Carry7) (x y : Bool) : Option Carry7 :=
  if y.toNat ≤ x.toNat ∧ (6 * y.toNat + s.val) % 2 ≤ x.toNat - y.toNat then
    some ⟨(6 * y.toNat + s.val) / 2, by
      have := s.isLt
      cases x <;> cases y <;> simp <;> omega⟩
  else none

private def successors7 (s : Carry7) (x : Bool) : List Carry7 :=
  (nextCarry7 s x false).toList ++ (nextCarry7 s x true).toList

private def parityTerm7 (n k : ℕ) (s : Carry7) : ℤ :=
  (((n - k).choose (6 * k + s.val) * n.choose k) % 2 : ℕ)

private theorem parityTerm7_bit (n k : ℕ) (hk : k ≤ n) (s : Carry7) (x y : Bool) :
    parityTerm7 (Nat.bit x n) (Nat.bit y k) s =
      ((nextCarry7 s x y).toList.map (parityTerm7 n k)).sum := by
  have hx : x.toNat < 2 := by cases x <;> decide
  have hy : y.toNat < 2 := by cases y <;> decide
  have hin := choose_digit n k x.toNat y.toNat
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    Nat.add_zero, Nat.add_zero] at hin
  by_cases hxy : y.toNat ≤ x.toNat
  · have htop : Nat.bit x n - Nat.bit y k = 2 * (n - k) + (x.toNat - y.toNat) := by
      simp only [Nat.bit_val]
      omega
    have hbot : 6 * Nat.bit y k + s.val = 2 * (6 * k) + (6 * y.toNat + s.val) := by
      simp only [Nat.bit_val]
      omega
    have hsub : x.toNat - y.toNat < 2 := by omega
    have hcarry := choose_digit (n - k) (6 * k) (x.toNat - y.toNat) (6 * y.toNat + s.val)
    rw [Nat.mod_eq_of_lt hsub, Nat.div_eq_of_lt hsub, Nat.add_zero] at hcarry
    unfold parityTerm7
    rw [htop, hbot, Nat.bit_val, Nat.bit_val]
    rw [show _ % 2 = _ % 2 from hcarry.mul hin]
    rw [choose_small hx hy, choose_small hsub (Nat.mod_lt _ (by decide))]
    by_cases huv : (6 * y.toNat + s.val) % 2 ≤ x.toNat - y.toNat <;>
      simp [nextCarry7, hxy, huv]
  · have hlt : x.toNat < y.toNat := by omega
    have hz : (2 * n + x.toNat).choose (2 * k + y.toNat) % 2 = 0 := by
      simpa [Nat.choose_eq_zero_of_lt hlt] using (show _ % 2 = _ % 2 from hin)
    have hzero : parityTerm7 (Nat.bit x n) (Nat.bit y k) s = 0 := by
      unfold parityTerm7
      rw [Nat.bit_val, Nat.bit_val, Nat.mul_mod _ ((2 * n + x.toNat).choose _) 2, hz,
        mul_zero, Nat.zero_mod]
      rfl
    simp [hzero, nextCarry7, hxy]

private def parityCount7 (n : ℕ) (s : Carry7) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), parityTerm7 n k s

private theorem parityCount7_bit (n : ℕ) (s : Carry7) (x : Bool) :
    parityCount7 (Nat.bit x n) s = ((successors7 s x).map (parityCount7 n)).sum := by
  let f := fun k => parityTerm7 (Nat.bit x n) k s
  have hbound : Nat.bit x n + 1 ≤ (n + 1) * 2 := by cases x <;> simp [Nat.bit_val] <;> omega
  have hpad : (∑ k ∈ Finset.range (Nat.bit x n + 1), f k) =
      ∑ k : Fin ((n + 1) * 2), f k := by
    rw [Fin.sum_univ_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono hbound)
    intro k _ hk
    have hk' : Nat.bit x n < k := by simpa using hk
    simp [f, parityTerm7, Nat.choose_eq_zero_of_lt hk']
  change (∑ k ∈ Finset.range (Nat.bit x n + 1), f k) = _
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [hpad, ← e.sum_comp (fun k => f k), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (2 * k)),
    Fin.sum_univ_eq_sum_range (fun k => f (2 * k + 1))]
  have hf₀ : ∑ k ∈ Finset.range (n + 1), f (2 * k) =
      ∑ k ∈ Finset.range (n + 1), ((nextCarry7 s x false).toList.map (parityTerm7 n k)).sum := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simpa only [Nat.bit_false_apply] using
      parityTerm7_bit n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) s x false
  have hf₁ : ∑ k ∈ Finset.range (n + 1), f (2 * k + 1) =
      ∑ k ∈ Finset.range (n + 1), ((nextCarry7 s x true).toList.map (parityTerm7 n k)).sum := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hbit : Nat.bit true k = 2 * k + 1 := by simp [Nat.bit_val]
    simpa only [hbit] using
      parityTerm7_bit n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) s x true
  rw [hf₀, hf₁]
  simp only [successors7, List.map_append, List.sum_append]
  cases nextCarry7 s x false <;> cases nextCarry7 s x true <;> simp [parityCount7]

private inductive Phase7 where
  | zero | three | one
  deriving DecidableEq

private def classify7 (s : Carry7) : Option Phase7 :=
  match s.val with
  | 0 => some .zero
  | 3 => some .three
  | 1 => some .one
  | _ => none

private def phaseSuccessors7 : Phase7 → Bool → List Phase7
  | .zero, false => [.zero]
  | .zero, true => [.zero, .three]
  | .three, true => [.one]
  | .one, true => [.zero]
  | _, _ => []

private theorem transition7_certificate (s : Carry7) (x : Bool) (p : Phase7)
    (h : classify7 s = some p) :
    (successors7 s x).mapM classify7 = some (phaseSuccessors7 p x) := by
  cases p <;> revert h x s <;> decide

private theorem terminal7_certificate (s : Carry7) (p : Phase7) (h : classify7 s = some p) :
    parityTerm7 0 0 s = if p = .zero then 1 else 0 := by
  cases p <;> revert h s <;> decide

private theorem sum_mapM7 (f : Carry7 → ℤ) (g : Phase7 → ℤ)
    (hf : ∀ s p, classify7 s = some p → f s = g p)
    {ss : List Carry7} {ps : List Phase7} (h : ss.mapM classify7 = some ps) :
    (ss.map f).sum = (ps.map g).sum := by
  induction ss generalizing ps with
  | nil => simp at h; subst ps; rfl
  | cons s ss ih =>
    cases hs : classify7 s with
    | none => simp [hs] at h
    | some p =>
      cases ht : ss.mapM classify7 with
      | none => simp [hs, ht] at h
      | some qs =>
        simp [hs, ht] at h
        subst ps
        simp [hf s p hs, ih ht]

private def runProduct7 (bs : List ℕ) (c : ℕ) : ℤ :=
  ((bitRunLengths bs c).map (fun i => (narayanaCowsSequence (i + 1) : ℤ))).prod

private theorem runProduct7_nil (c : ℕ) : runProduct7 [] c = narayanaCowsSequence (c + 1) := by
  by_cases hc : c = 0 <;> simp [runProduct7, bitRunLengths_nil, hc, narayanaCowsSequence]

private theorem runProduct7_cons_zero (bs : List ℕ) (c : ℕ) :
    runProduct7 (0 :: bs) c = narayanaCowsSequence (c + 1) * runProduct7 bs 0 := by
  by_cases hc : c = 0 <;> simp [runProduct7, bitRunLengths_cons, hc, narayanaCowsSequence]

private theorem runProduct7_cons_one (bs : List ℕ) (c : ℕ) :
    runProduct7 (1 :: bs) c = runProduct7 bs (c + 1) := by
  simp [runProduct7, bitRunLengths_cons]

private theorem narayana_add_three (j : ℕ) :
    narayanaCowsSequence (j + 3) = narayanaCowsSequence (j + 2) + narayanaCowsSequence j := rfl

private theorem runProduct7_add_three (bs : List ℕ) (c : ℕ) :
    runProduct7 bs (c + 3) = runProduct7 bs (c + 2) + runProduct7 bs c := by
  induction bs generalizing c with
  | nil =>
    simp only [runProduct7_nil]
    have : c + 3 + 1 = (c + 1) + 3 := by omega
    rw [this, narayana_add_three]
    push_cast
    rfl
  | cons b bs ih =>
    by_cases hb : b = 1
    · subst b
      simpa only [runProduct7_cons_one, Nat.add_right_comm c] using ih (c + 1)
    · have h (d : ℕ) : runProduct7 (b :: bs) d =
          narayanaCowsSequence (d + 1) * runProduct7 bs 0 := by
        by_cases hd : d = 0 <;> simp [runProduct7, bitRunLengths_cons, hb, hd, narayanaCowsSequence]
      simp only [h]
      have : c + 3 + 1 = (c + 1) + 3 := by omega
      rw [this, narayana_add_three, Nat.cast_add, add_mul]

private def phaseValue7 (bs : List ℕ) : Phase7 → ℤ
  | .zero => runProduct7 bs 0
  | .three => runProduct7 bs 1 - runProduct7 bs 0
  | .one => runProduct7 bs 2 - runProduct7 bs 1

private theorem phaseValue7_cons (bs : List ℕ) (x : Bool) (p : Phase7) :
    phaseValue7 (x.toNat :: bs) p = ((phaseSuccessors7 p x).map (phaseValue7 bs)).sum := by
  cases x <;> cases p <;>
    simp [phaseValue7, phaseSuccessors7, runProduct7_cons_zero, runProduct7_cons_one,
      runProduct7_add_three bs 0, narayanaCowsSequence]

private theorem phaseValue7_bit (n : ℕ) (x : Bool) (p : Phase7) :
    phaseValue7 (Nat.digits 2 (Nat.bit x n)) p =
      ((phaseSuccessors7 p x).map (phaseValue7 (Nat.digits 2 n))).sum := by
  by_cases h : Nat.bit x n = 0
  · obtain ⟨rfl, rfl⟩ := Nat.bit_eq_zero_iff.mp h
    cases p <;> simp [phaseValue7, phaseSuccessors7, runProduct7_nil, narayanaCowsSequence]
  · rw [Nat.digits_eq_cons_digits_div (by decide) h, Nat.bit_mod_two, Nat.bit_div_two]
    exact phaseValue7_cons _ _ _

private theorem parityCount7_eq_phaseValue7 (n : ℕ) (s : Carry7) (p : Phase7)
    (h : classify7 s = some p) : parityCount7 n s = phaseValue7 (Nat.digits 2 n) p := by
  induction n using Nat.binaryRec generalizing s p with
  | zero =>
    have ht := terminal7_certificate s p h
    cases p <;> simp [parityCount7, ht, phaseValue7, runProduct7_nil, narayanaCowsSequence]
  | bit x n ih =>
    rw [parityCount7_bit, phaseValue7_bit]
    exact sum_mapM7 _ _ ih (transition7_certificate s x p h)

/-- **Rampersad–Wiebe Theorem 7.** Let $(N_j)_{j \ge 0}$ be Narayana's cows sequence, $N_0 = 0$,
$N_1 = N_2 = 1$ and $N_j = N_{j-1} + N_{j-3}$ for $j \ge 3$, and let $T$ be the run length
transform of $S(i) = N_{i+1}$, i.e. of $1, 1, 1, 2, 3, 4, 6, 9, \dots$. Then for every natural
number $n$, $\sum_{k=0}^{n} \left(\binom{n - k}{6k} \binom{n}{k} \bmod 2\right) = T(n)$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 7. -/
public theorem runLengthTransform_choose_sub_six_mul_narayanaCows (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n - k).choose (6 * k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (narayanaCowsSequence (i + 1) : ℤ)) n := by
  rw [Nat.cast_sum, runLengthTransform_eq_prod]
  simpa [parityCount7, parityTerm7, phaseValue7, runProduct7] using
    parityCount7_eq_phaseValue7 n 0 .zero rfl

/-! ### Theorem 12: Shifted Padovan sequence at offset 5 -/

private abbrev Carry12 := Fin 7 × Fin 2

private def upperDigit12 (s : Carry12) (x y : Bool) : ℤ :=
  7 * (y.toNat : ℤ) - (x.toNat : ℤ) + ((s.1.val : ℤ) - 1)

private def lowerDigit12 (s : Carry12) (x y : Bool) : ℕ :=
  x.toNat + y.toNat + s.2.val

private def nextCarry12 (s : Carry12) (x y : Bool) : Option Carry12 :=
  if hxy : y.toNat ≤ x.toNat ∧ lowerDigit12 s x y % 2 ≤ (upperDigit12 s x y % 2).toNat then
    some (⟨(upperDigit12 s x y / 2 + 1).toNat, by
        have h1 := s.1.isLt
        cases x <;> cases y <;> simp [upperDigit12] at hxy ⊢ <;> omega⟩,
      ⟨lowerDigit12 s x y / 2, by
        have h2 := s.2.isLt
        cases x <;> cases y <;> simp [lowerDigit12] <;> omega⟩)
  else none

private def successors12 (s : Carry12) (x : Bool) : List Carry12 :=
  (nextCarry12 s x false).toList ++ (nextCarry12 s x true).toList

private def parityTerm12 (n k : ℕ) (s : Carry12) : ℤ :=
  ((intChoose (7 * (k : ℤ) - n + ((s.1.val : ℤ) - 1)) (n + k + s.2.val) * n.choose k) % 2 : ℕ)

private theorem parityTerm12_bit (n k : ℕ) (s : Carry12) (x y : Bool) :
    parityTerm12 (Nat.bit x n) (Nat.bit y k) s =
      ((nextCarry12 s x y).toList.map (parityTerm12 n k)).sum := by
  have hx : x.toNat < 2 := by cases x <;> decide
  have hy : y.toNat < 2 := by cases y <;> decide
  have hu : 7 * (Nat.bit y k : ℤ) - (Nat.bit x n : ℤ) + ((s.1.val : ℤ) - 1) =
      2 * (7 * (k : ℤ) - n) + upperDigit12 s x y := by
    simp only [Nat.bit_val, upperDigit12]
    push_cast
    ring
  have hv : Nat.bit x n + Nat.bit y k + s.2.val = 2 * (n + k) + lowerDigit12 s x y := by
    simp only [Nat.bit_val, lowerDigit12]
    omega
  have hin := choose_digit n k x.toNat y.toNat
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    Nat.add_zero, Nat.add_zero] at hin
  have hcarry := intChoose_digit (7 * (k : ℤ) - n) (upperDigit12 s x y) (n + k)
    (lowerDigit12 s x y)
  have hu_lt : (upperDigit12 s x y % 2).toNat < 2 := by omega
  unfold parityTerm12
  rw [hu, hv, Nat.bit_val, Nat.bit_val]
  rw [show _ % 2 = _ % 2 from hcarry.mul hin]
  rw [choose_small hx hy, choose_small hu_lt (Nat.mod_lt _ (by decide))]
  by_cases hxy : y.toNat ≤ x.toNat
  · by_cases huv : lowerDigit12 s x y % 2 ≤ (upperDigit12 s x y % 2).toNat
    · have hmax : max (upperDigit12 s x y / 2 + 1) 0 - 1 = upperDigit12 s x y / 2 := by
        have h1 := s.1.isLt
        cases x <;> cases y <;> simp [upperDigit12] at hxy ⊢ <;> omega
      simp [nextCarry12, hxy, huv, hmax]
    · simp [nextCarry12, hxy, huv]
  · simp [nextCarry12, hxy]

private def parityCount12 (n : ℕ) (s : Carry12) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), parityTerm12 n k s

private theorem parityCount12_bit (n : ℕ) (s : Carry12) (x : Bool) :
    parityCount12 (Nat.bit x n) s = ((successors12 s x).map (parityCount12 n)).sum := by
  let f := fun k => parityTerm12 (Nat.bit x n) k s
  have hbound : Nat.bit x n + 1 ≤ (n + 1) * 2 := by cases x <;> simp [Nat.bit_val] <;> omega
  have hpad : (∑ k ∈ Finset.range (Nat.bit x n + 1), f k) =
      ∑ k : Fin ((n + 1) * 2), f k := by
    rw [Fin.sum_univ_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono hbound)
    intro k _ hk
    have hk' : Nat.bit x n < k := by simpa using hk
    simp [f, parityTerm12, Nat.choose_eq_zero_of_lt hk']
  change (∑ k ∈ Finset.range (Nat.bit x n + 1), f k) = _
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [hpad, ← e.sum_comp (fun k => f k), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (2 * k)),
    Fin.sum_univ_eq_sum_range (fun k => f (2 * k + 1))]
  have hf₀ (k : ℕ) : f (2 * k) =
      ((nextCarry12 s x false).toList.map (parityTerm12 n k)).sum := by
    simpa only [Nat.bit_false_apply] using parityTerm12_bit n k s x false
  have hf₁ (k : ℕ) : f (2 * k + 1) =
      ((nextCarry12 s x true).toList.map (parityTerm12 n k)).sum := by
    have hbit : Nat.bit true k = 2 * k + 1 := by simp [Nat.bit_val]
    simpa only [hbit] using parityTerm12_bit n k s x true
  simp only [hf₀, hf₁, successors12, List.map_append, List.sum_append]
  cases nextCarry12 s x false <;> cases nextCarry12 s x true <;> simp [parityCount12]

private inductive Phase12 where
  | start | two | three | dead
  deriving DecidableEq

private def classify12 (s : Carry12) : Option Phase12 :=
  match (s.1.val, s.2.val) with
  | (1, 0) | (2, 0) | (2, 1) => some .start
  | (4, 1) => some .two
  | (5, 1) => some .three
  | (0, 0) | (0, 1) | (1, 1) | (3, 1) => some .dead
  | _ => none

private def isLive12 : Phase12 → Bool
  | .dead => false
  | _ => true

private def livePhases12 (ss : List Carry12) : Option (List Phase12) :=
  (ss.mapM classify12).map (·.filter isLive12)

private def phaseSuccessors12 : Phase12 → Bool → List Phase12
  | .start, false => [.start]
  | .start, true => [.two]
  | .two, false => [.start]
  | .two, true => [.start, .three]
  | .three, true => [.start]
  | _, _ => []

private theorem transition12_certificate (s : Carry12) (x : Bool) (p : Phase12)
    (h : classify12 s = some p) :
    livePhases12 (successors12 s x) = some (phaseSuccessors12 p x) := by
  cases p <;> revert h x s <;> decide

private theorem terminal12_certificate (s : Carry12) (p : Phase12) (h : classify12 s = some p) :
    parityTerm12 0 0 s = if p = .start ∨ p = .two then 1 else 0 := by
  cases p <;> revert h s <;> decide

private theorem sum_livePhases12 (f : Carry12 → ℤ) (g : Phase12 → ℤ)
    (hf : ∀ s p, classify12 s = some p → f s = g p) (hd : g .dead = 0)
    {ss : List Carry12} {ps : List Phase12} (h : livePhases12 ss = some ps) :
    (ss.map f).sum = (ps.map g).sum := by
  induction ss generalizing ps with
  | nil => simp [livePhases12] at h; subst ps; rfl
  | cons s ss ih =>
    cases hs : classify12 s with
    | none => simp [livePhases12, hs] at h
    | some p =>
      cases ht : ss.mapM classify12 with
      | none => simp [livePhases12, hs, ht] at h
      | some qs =>
        have htail : (ss.map f).sum = ((qs.filter isLive12).map g).sum :=
          ih (by simp [livePhases12, ht])
        cases p <;> simp [livePhases12, hs, ht, isLive12] at h <;> subst ps <;>
          simp [hf s _ hs, hd, htail, List.filter_cons, isLive12]

private def runProduct12 (bs : List ℕ) (c : ℕ) : ℤ :=
  ((bitRunLengths bs c).map (fun i => (shiftedPadovanSequence (i + 2) : ℤ))).prod

private theorem runProduct12_nil (c : ℕ) :
    runProduct12 [] c = shiftedPadovanSequence (c + 2) := by
  by_cases hc : c = 0 <;> simp [runProduct12, bitRunLengths_nil, hc]

private theorem runProduct12_cons_zero (bs : List ℕ) (c : ℕ) :
    runProduct12 (0 :: bs) c = shiftedPadovanSequence (c + 2) * runProduct12 bs 0 := by
  by_cases hc : c = 0 <;> simp [runProduct12, bitRunLengths_cons, hc]

private theorem runProduct12_cons_one (bs : List ℕ) (c : ℕ) :
    runProduct12 (1 :: bs) c = runProduct12 bs (c + 1) := by
  simp [runProduct12, bitRunLengths_cons]

private theorem runProduct12_add_three (bs : List ℕ) (c : ℕ) :
    runProduct12 bs (c + 3) = runProduct12 bs (c + 1) + runProduct12 bs c := by
  induction bs generalizing c with
  | nil =>
    simp only [runProduct12_nil]
    have : c + 3 + 2 = (c + 2) + 3 := by omega
    rw [this, shiftedPadovanSequence_add_three]
    push_cast
    rfl
  | cons b bs ih =>
    by_cases hb : b = 1
    · subst b
      simpa only [runProduct12_cons_one, Nat.add_right_comm c] using ih (c + 1)
    · have h (d : ℕ) : runProduct12 (b :: bs) d =
          shiftedPadovanSequence (d + 2) * runProduct12 bs 0 := by
        by_cases hd : d = 0 <;> simp [runProduct12, bitRunLengths_cons, hb, hd]
      simp only [h]
      have : c + 3 + 2 = (c + 2) + 3 := by omega
      rw [this, shiftedPadovanSequence_add_three, Nat.cast_add, add_mul]

private def phaseValue12 (bs : List ℕ) : Phase12 → ℤ
  | .start => runProduct12 bs 0
  | .two => runProduct12 bs 1
  | .three => runProduct12 bs 2 - runProduct12 bs 0
  | .dead => 0

private theorem phaseValue12_cons (bs : List ℕ) (x : Bool) (p : Phase12) :
    phaseValue12 (x.toNat :: bs) p = ((phaseSuccessors12 p x).map (phaseValue12 bs)).sum := by
  cases x <;> cases p <;>
    simp [phaseValue12, phaseSuccessors12, runProduct12_cons_zero, runProduct12_cons_one,
      runProduct12_add_three bs 0, shiftedPadovanSequence]

private theorem phaseValue12_bit (n : ℕ) (x : Bool) (p : Phase12) :
    phaseValue12 (Nat.digits 2 (Nat.bit x n)) p =
      ((phaseSuccessors12 p x).map (phaseValue12 (Nat.digits 2 n))).sum := by
  by_cases h : Nat.bit x n = 0
  · obtain ⟨rfl, rfl⟩ := Nat.bit_eq_zero_iff.mp h
    cases p <;> simp [phaseValue12, phaseSuccessors12, runProduct12_nil, shiftedPadovanSequence]
  · rw [Nat.digits_eq_cons_digits_div (by decide) h, Nat.bit_mod_two, Nat.bit_div_two]
    exact phaseValue12_cons _ _ _

private theorem parityCount12_eq_phaseValue12 (n : ℕ) (s : Carry12) (p : Phase12)
    (h : classify12 s = some p) : parityCount12 n s = phaseValue12 (Nat.digits 2 n) p := by
  induction n using Nat.binaryRec generalizing s p with
  | zero =>
    have ht := terminal12_certificate s p h
    cases p <;> simp [parityCount12, ht, phaseValue12, runProduct12_nil, shiftedPadovanSequence]
  | bit x n ih =>
    rw [parityCount12_bit, phaseValue12_bit]
    exact sum_livePhases12 _ _ ih rfl (transition12_certificate s x p h)

/-- **Rampersad–Wiebe Theorem 12.** Let $(p_j)_{j \ge 0}$ be the shifted Padovan sequence,
$p_0 = 1$, $p_1 = 0$, $p_2 = 1$ and $p_{j+3} = p_{j+1} + p_j$, and let $T$ be the run length
transform of $S(i) = p_{i+2}$, i.e. of $1, 1, 1, 2, 2, 3, 4, 5, \dots$ (the Padovan numbers,
OEIS A000931, from offset $5$). Then for every natural number $n$,
$\sum_{k=0}^{n} \left(\binom{7k - n}{n + k} \binom{n}{k} \bmod 2\right) = T(n)$, where a binomial
coefficient $\binom{a}{b}$ with $a < 0$ is $0$.

Equivalently, a negative top entry $7k - n$ may be replaced by $0$, since the bottom entry $n + k$
is then positive.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 12. -/
public theorem runLengthTransform_choose_seven_mul_sub_padovan_five (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((7 * k - n).choose (n + k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => (shiftedPadovanSequence (i + 2) : ℤ)) n := by
  have hsum :
      ((∑ k ∈ Finset.range (n + 1), ((7 * k - n).choose (n + k) * n.choose k) % 2 : ℕ) : ℤ) =
        parityCount12 n (1, 0) := by
    rw [Nat.cast_sum, parityCount12]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : intChoose (7 * (k : ℤ) - n + ((1 : ℤ) - 1)) (n + k + 0) =
        (7 * k - n).choose (n + k) := by
      have h1 : (7 * (k : ℤ) - n + ((1 : ℤ) - 1)) = ((7 * k : ℕ) : ℤ) - (n : ℤ) := by
        push_cast; ring
      rw [h1, Nat.add_zero]
      exact intChoose_eq_nat_sub (fun hlt => by omega)
    simp only [parityTerm12, Fin.val_one, Fin.val_zero, Nat.cast_one, heq]
  rw [hsum, runLengthTransform_eq_prod]
  simpa [phaseValue12, runProduct12] using parityCount12_eq_phaseValue12 n (1, 0) .start rfl

end MetaMathlibExt
