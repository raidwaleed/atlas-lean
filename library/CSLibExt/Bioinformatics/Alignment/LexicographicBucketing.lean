/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.SensitiveBucketing
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Order.WellFounded
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographic bucket numbers for edit distance

The substitution stars of `CSLibExt.Bioinformatics.Alignment.SensitiveBucketing` are numbered here
in the order in which a scan of all words in lexicographic order opens them
(`openingNumber`, `lexBuckets`), and `bucketNumbers` computes the numbers of the buckets of a word
of length `n` with at most `21 n` arithmetic operations. `lexicographic_optimal_bucketing` states
that this numbering is an optimal `(1, 2)`-sensitive bucketing and that the algorithm is correct.

The cost model charges one operation, a tick `✓`, for each addition, each multiplication and each
comparison with zero, whatever the size of the numbers. The numbers grow with `q ^ n`, so this is
not a bound on bit operations. List operations are not charged.

Letters are `0, …, q - 1`, the smallest being `0`; positions are `0, …, n - 1`; buckets are numbered
from `1`.

Source: K. Chen and M. Shao, *Locality-sensitive bucketing functions for the edit distance*,
Algorithms for Molecular Biology 18, 7 (2023), Lemmas 1–5 and Theorem 1,
<https://doi.org/10.1186/s13015-023-00234-2> (not read; unverified).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Alignment.SensitiveBucketing

open Cslib.Algorithms.Lean

/-! ### Buckets in opening order -/

/-- The number of the bucket opened by the word `r` at its position `i`, when the words over the
letters `0 < 1 < … < q - 1` are scanned in lexicographic order, each from left to right, and each
occurrence of the smallest letter `0` opens the next bucket: one plus the number of pairs
`(r', i')` with `r' i' = 0` that come before `(r, i)`. -/
noncomputable def openingNumber {q n : ℕ} (r : Fin n → Fin q) (i : Fin n) : ℕ :=
  1 + {p : (Fin n → Fin q) × Fin n |
    (p.1 p.2 : ℕ) = 0 ∧ toLex (toLex p.1, p.2) < toLex (toLex r, i)}.ncard

/-- The word `s` with its letter at position `i` replaced by the smallest letter `0`. -/
def zeroAt {q n : ℕ} (s : Fin n → Fin q) (i : Fin n) : Fin n → Fin q :=
  Function.update s i ⟨0, (s i).pos⟩

/-- The buckets of the word `s`: for each position `i`, the bucket that `s` with its `i`th letter
replaced by `0` opens at position `i`. -/
noncomputable def lexBuckets {q n : ℕ} (s : Fin n → Fin q) : Set ℕ :=
  Set.range fun i ↦ openingNumber (zeroAt s i) i

/-! ### The algorithm -/

namespace LexicographicBucketing

/-- Counts attached to a word `w` of length `m` over the letters `0, …, q - 1`. -/
structure Counts where
  /-- The number `q ^ m` of words of length `m`. -/
  words : ℕ
  /-- The number of zeros in all words of length `m` together. -/
  zeros : ℕ
  /-- The number of words of length `m` before `w`. -/
  rank : ℕ
  /-- The number of zeros in the words of length `m` before `w`. -/
  before : ℕ

/-- The counts of `a :: w` from those of `w`. -/
def Counts.cons (q a : ℕ) (c : Counts) : TimeM ℕ Counts := do
  ✓ let words := c.words * q
  ✓ let z := q * c.zeros
  ✓ let zeros := c.words + z
  ✓ let u := a * c.words
  ✓ let rank := u + c.rank
  ✓ if a = 0 then
    ✓ let before := c.rank + c.before
    return ⟨words, zeros, rank, before⟩
  else
    ✓ let v := a * c.zeros
    ✓ let x := c.words + v
    ✓ let before := x + c.before
    return ⟨words, zeros, rank, before⟩

/-- The pass from right to left: each letter with the counts of the word after it, and the counts
of the whole word. -/
def suffixCounts (q : ℕ) : List ℕ → TimeM ℕ (List (ℕ × Counts) × Counts)
  | [] => return ([], ⟨1, 0, 0, 0⟩)
  | a :: w => do
    let r ← suffixCounts q w
    let c ← r.2.cons q a
    return ((a, r.2) :: r.1, c)

/-- The pass from left to right: `k` is the number of zeros read so far, and `b` counts the zeros
in the words that leave the input before the current position. -/
def numbers : ℕ → ℕ → List (ℕ × Counts) → TimeM ℕ (List ℕ)
  | _, _, [] => return []
  | k, b, (a, c) :: l => do
    ✓ let k' := k + 1
    ✓ let u := b + k'
    ✓ let v := k' * c.rank
    ✓ let x := u + v
    ✓ let y := x + c.before
    ✓ if a = 0 then
      let r ← numbers k' b l
      return y :: r
    else
      ✓ let ka := k * a
      ✓ let k₁ := ka + 1
      ✓ let d := k₁ * c.words
      ✓ let e := a * c.zeros
      ✓ let b₁ := b + d
      ✓ let b' := b₁ + e
      let r ← numbers k b' l
      return y :: r

/-- The bucket numbers of a word over the letters `0, …, q - 1`, one per position. -/
def bucketNumbers (q : ℕ) (w : List ℕ) : TimeM ℕ (List ℕ) := do
  let r ← suffixCounts q w
  numbers 0 0 r.1

end LexicographicBucketing

open LexicographicBucketing

/-! ### Cost -/

private theorem Counts.time_cons (q a : ℕ) (c : Counts) : (c.cons q a).time ≤ 9 := by
  rcases a with _ | a
  · exact (by decide : 7 ≤ 9)
  · exact (by decide : 9 ≤ 9)

private theorem Counts.ret_cons (q a : ℕ) (c : Counts) : (c.cons q a).ret =
    ⟨c.words * q, c.words + q * c.zeros, a * c.words + c.rank,
      if a = 0 then c.rank + c.before else c.words + a * c.zeros + c.before⟩ := by
  rcases a with _ | a <;> rfl

private theorem time_numbers_zero (k b : ℕ) (c : Counts) (l : List (ℕ × Counts)) :
    (numbers k b ((0, c) :: l)).time =
      1 + (1 + (1 + (1 + (1 + (1 + ((numbers (k + 1) b l).time + 0)))))) := rfl

private theorem ret_numbers_zero (k b : ℕ) (c : Counts) (l : List (ℕ × Counts)) :
    (numbers k b ((0, c) :: l)).ret =
      (b + (k + 1) + (k + 1) * c.rank + c.before) :: (numbers (k + 1) b l).ret := rfl

private theorem time_numbers_succ (k b a : ℕ) (c : Counts) (l : List (ℕ × Counts)) :
    (numbers k b ((a + 1, c) :: l)).time =
      1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((numbers k
        (b + (k * (a + 1) + 1) * c.words + (a + 1) * c.zeros) l).time + 0)))))))))))) := rfl

private theorem ret_numbers_succ (k b a : ℕ) (c : Counts) (l : List (ℕ × Counts)) :
    (numbers k b ((a + 1, c) :: l)).ret = (b + (k + 1) + (k + 1) * c.rank + c.before) ::
      (numbers k (b + (k * (a + 1) + 1) * c.words + (a + 1) * c.zeros) l).ret := rfl

private theorem time_suffixCounts (q : ℕ) (w : List ℕ) :
    (suffixCounts q w).time ≤ 9 * w.length ∧ (suffixCounts q w).ret.1.length = w.length := by
  induction w with
  | nil => exact ⟨le_rfl, rfl⟩
  | cons a w ih =>
    refine ⟨?_, congrArg (· + 1) ih.2⟩
    have h : (suffixCounts q (a :: w)).time =
        (suffixCounts q w).time + (((suffixCounts q w).ret.2.cons q a).time + 0) := rfl
    have := Counts.time_cons q a (suffixCounts q w).ret.2
    rw [List.length_cons]
    omega

private theorem time_numbers (l : List (ℕ × Counts)) (k b : ℕ) :
    (numbers k b l).time ≤ 12 * l.length := by
  induction l generalizing k b with
  | nil => exact le_rfl
  | cons p l ih =>
    obtain ⟨_ | a, c⟩ := p
    · have := ih (k + 1) b
      rw [time_numbers_zero, List.length_cons]
      omega
    · have := ih k (b + (k * (a + 1) + 1) * c.words + (a + 1) * c.zeros)
      rw [time_numbers_succ, List.length_cons]
      omega

private theorem time_bucketNumbers (q : ℕ) (w : List ℕ) :
    (bucketNumbers q w).time ≤ 21 * w.length := by
  have h1 := time_suffixCounts q w
  have h2 := time_numbers (suffixCounts q w).ret.1 0 0
  simp only [bucketNumbers, TimeM.time_bind]
  omega

/-! ### Counting in lexicographic order -/

section Counting

open Finset

open scoped Classical in
/- The sum of `φ` over the words before `s`. -/
private noncomputable def below {q n : ℕ} (φ : (Fin n → Fin q) → ℕ) (s : Fin n → Fin q) : ℕ :=
  ∑ r, if toLex r < toLex s then φ r else 0

private def zeroCount {q n : ℕ} (r : Fin n → Fin q) : ℕ := ∑ i, if (r i : ℕ) = 0 then 1 else 0

private theorem zeroCount_cons {q n : ℕ} (a : Fin q) (w : Fin n → Fin q) :
    zeroCount (Fin.cons a w : Fin (n + 1) → Fin q) =
      (if (a : ℕ) = 0 then 1 else 0) + zeroCount w := by
  simp only [zeroCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem cons_lt_cons {q n : ℕ} (a b : Fin q) (v w : Fin n → Fin q) :
    toLex (Fin.cons b v : Fin (n + 1) → Fin q) < toLex (Fin.cons a w) ↔
      b < a ∨ b = a ∧ toLex v < toLex w := by
  change (∃ i, (∀ j, j < i → _) ∧ _) ↔ _ ∨ _ ∧ (∃ i, (∀ j, j < i → _) ∧ _)
  simp [Fin.exists_fin_succ, Fin.forall_fin_succ, Fin.succ_pos, and_assoc]

private theorem sum_words {q n : ℕ} (φ : (Fin (n + 1) → Fin q) → ℕ) :
    ∑ r, φ r = ∑ b, ∑ v, φ (Fin.cons b v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Fin q) _ _ fun _ ↦ rfl).symm

private theorem below_cons {q n : ℕ} (φ : (Fin (n + 1) → Fin q) → ℕ) (a : Fin q)
    (w : Fin n → Fin q) : below φ (Fin.cons a w) =
      ∑ b, (if b < a then ∑ v, φ (Fin.cons b v) else 0) + below (fun v ↦ φ (Fin.cons a v)) w := by
  classical
  have h (b : Fin q) : (∑ v, if toLex (Fin.cons b v : Fin (n + 1) → Fin q) < toLex (Fin.cons a w)
      then φ (Fin.cons b v) else 0) = (if b < a then ∑ v, φ (Fin.cons b v) else 0) +
        if b = a then below (fun v ↦ φ (Fin.cons a v)) w else 0 := by
    simp only [cons_lt_cons]
    rcases lt_trichotomy b a with h | rfl | h
    · simp [h, h.ne]
    · simp [below]
    · simp [h.not_gt, h.ne']
  rw [below, sum_words, sum_congr rfl fun b _ ↦ h b, sum_add_distrib, sum_ite_eq' univ a]
  simp

private theorem sum_lt {q : ℕ} (a : Fin q) (g : ℕ → ℕ) :
    ∑ b : Fin q, (if b < a then g b else 0) = ∑ b ∈ range a, g b := by
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun b ↦ if b < (a : ℕ) then g b else 0) q, ← sum_filter]
  congr 1
  ext b
  simp only [mem_filter, mem_range]
  exact ⟨And.right, fun h ↦ ⟨h.trans a.isLt, h⟩⟩

/- The four counts of a word. -/
private noncomputable def counts {q n : ℕ} (s : Fin n → Fin q) : Counts :=
  ⟨q ^ n, ∑ r : Fin n → Fin q, zeroCount r, below (fun _ ↦ 1) s, below zeroCount s⟩

private theorem sum_zeroCount_succ (q n : ℕ) (hq : 0 < q) :
    ∑ r : Fin (n + 1) → Fin q, zeroCount r = q ^ n + q * ∑ r : Fin n → Fin q, zeroCount r := by
  simp only [sum_words, zeroCount_cons, sum_add_distrib, sum_const, card_univ, Fintype.card_pi,
    Fintype.card_fin, prod_const, smul_eq_mul]
  rw [← mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun b ↦ if b = 0 then 1 else 0) q]
  simp [hq]

private theorem rank_cons {q n : ℕ} (a : Fin q) (w : Fin n → Fin q) :
    below (fun _ ↦ 1) (Fin.cons a w : Fin (n + 1) → Fin q) = a * q ^ n + below (fun _ ↦ 1) w := by
  rw [below_cons, sum_lt a fun _ ↦ ∑ _ : Fin n → Fin q, 1]
  simp

private theorem below_add {q n : ℕ} (φ ψ : (Fin n → Fin q) → ℕ) (s : Fin n → Fin q) :
    below (fun r ↦ φ r + ψ r) s = below φ s + below ψ s := by
  rw [below, below, below, ← sum_add_distrib]
  exact sum_congr rfl fun r _ ↦ by split_ifs <;> rfl

private theorem before_cons {q n : ℕ} (a : Fin q) (w : Fin n → Fin q) :
    below zeroCount (Fin.cons a w : Fin (n + 1) → Fin q) =
      if (a : ℕ) = 0 then below (fun _ ↦ 1) w + below zeroCount w
      else q ^ n + a * ∑ r : Fin n → Fin q, zeroCount r + below zeroCount w := by
  have h (b : Fin q) : ∑ v : Fin n → Fin q, zeroCount (Fin.cons b v : Fin (n + 1) → Fin q) =
      (if (b : ℕ) = 0 then q ^ n else 0) + ∑ r : Fin n → Fin q, zeroCount r := by
    simp only [zeroCount_cons, sum_add_distrib, sum_const, card_univ, Fintype.card_pi,
      Fintype.card_fin, prod_const, smul_eq_mul]
    split_ifs <;> simp
  rw [below_cons]
  simp only [h]
  rw [sum_lt a fun b ↦ (if b = 0 then q ^ n else 0) + ∑ r : Fin n → Fin q, zeroCount r]
  simp only [zeroCount_cons, below_add]
  split_ifs with ha
  · simp [ha]
  · rw [sum_add_distrib, sum_ite_eq' (range a) 0, ite_eq_left (mem_range.2 (Nat.pos_of_ne_zero ha))]
    simp [below]

/- The number of zeros before position `i`. -/
private def zerosBefore {q n : ℕ} (r : Fin n → Fin q) (i : Fin n) : ℕ :=
  ∑ j, if j < i ∧ (r j : ℕ) = 0 then 1 else 0

private theorem openingNumber_eq {q n : ℕ} (r : Fin n → Fin q) (i : Fin n) :
    openingNumber r i = 1 + below zeroCount r + zerosBefore r i := by
  classical
  have h (r' : Fin n → Fin q) : (∑ j, if (r' j : ℕ) = 0 ∧
      toLex (toLex r', j) < toLex (toLex r, i) then 1 else 0) =
        (if toLex r' < toLex r then zeroCount r' else 0) +
          if r' = r then zerosBefore r i else 0 := by
    simp only [Prod.Lex.toLex_lt_toLex, toLex_inj]
    by_cases hlt : toLex r' < toLex r
    · have hne : r' ≠ r := fun h ↦ hlt.ne (congrArg toLex h)
      simp [hlt, hne, zeroCount]
    · by_cases he : r' = r
      · subst he
        rw [ite_eq_right hlt, ite_eq_left rfl, zero_add, zerosBefore]
        refine sum_congr rfl fun j _ ↦ if_congr ?_ rfl rfl
        simp only [hlt, false_or, true_and, and_comm]
      · simp [hlt, he]
  rw [openingNumber, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter,
    Fintype.sum_prod_type, sum_congr rfl fun r' _ ↦ h r', sum_add_distrib, sum_ite_eq' univ r]
  simp [below, add_assoc]

end Counting

/-! ### Correctness of the algorithm -/

private theorem ret_suffixCounts_cons (q a : ℕ) (w : List ℕ) : (suffixCounts q (a :: w)).ret =
    ((a, (suffixCounts q w).ret.2) :: (suffixCounts q w).ret.1,
      ((suffixCounts q w).ret.2.cons q a).ret) := rfl

private theorem suffixCounts_ofFn {q n : ℕ} (s : Fin n → Fin q) :
    (suffixCounts q (List.ofFn fun i ↦ (s i : ℕ))).ret.2 = counts s := by
  induction n with
  | zero =>
    have h (φ : (Fin 0 → Fin q) → ℕ) : below φ s = 0 := Finset.sum_eq_zero fun r _ ↦
      ite_eq_right ((Subsingleton.elim r s) ▸ lt_irrefl _)
    simp [suffixCounts, counts, h, zeroCount]
  | succ n ih =>
    obtain ⟨a, w, rfl⟩ : ∃ a w, s = Fin.cons a w := ⟨_, _, (Fin.cons_self_tail s).symm⟩
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ret_suffixCounts_cons, ih, Counts.ret_cons]
    simp only [counts, rank_cons, before_cons, sum_zeroCount_succ q n a.pos, pow_succ]

private theorem zeroAt_cons_zero {q n : ℕ} (a : Fin q) (w : Fin n → Fin q) :
    zeroAt (Fin.cons a w : Fin (n + 1) → Fin q) 0 = Fin.cons ⟨0, a.pos⟩ w := by
  simp [zeroAt]

private theorem zeroAt_cons_succ {q n : ℕ} (a : Fin q) (w : Fin n → Fin q) (i : Fin n) :
    zeroAt (Fin.cons a w : Fin (n + 1) → Fin q) i.succ = Fin.cons a (zeroAt w i) := by
  simp [zeroAt, Fin.cons_update]

private theorem numbers_ofFn {q n : ℕ} (s : Fin n → Fin q) (k b : ℕ) :
    (numbers k b (suffixCounts q (List.ofFn fun i ↦ (s i : ℕ))).ret.1).ret =
      List.ofFn fun i ↦ 1 + b + k + k * below (fun _ ↦ 1) (zeroAt s i) +
        below zeroCount (zeroAt s i) + zerosBefore (zeroAt s i) i := by
  induction n generalizing k b with
  | zero => simp [suffixCounts, numbers]
  | succ n ih =>
    obtain ⟨a, w, rfl⟩ : ∃ a w, s = Fin.cons a w := ⟨_, _, (Fin.cons_self_tail s).symm⟩
    have hz (r : Fin n → Fin q) (i : Fin n) :
        zerosBefore (Fin.cons a r : Fin (n + 1) → Fin q) i.succ =
          (if (a : ℕ) = 0 then 1 else 0) + zerosBefore r i := by
      simp only [zerosBefore, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_pos,
        true_and, Fin.succ_lt_succ_iff]
    have hz0 (r : Fin (n + 1) → Fin q) : zerosBefore r 0 = 0 := by simp [zerosBefore]
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ret_suffixCounts_cons, suffixCounts_ofFn,
      zeroAt_cons_zero, zeroAt_cons_succ, rank_cons, before_cons, hz, hz0]
    obtain ⟨_ | a, ha⟩ := a
    · rw [ret_numbers_zero, ih]
      simp only [counts, ite_true]
      refine congrArg₂ _ (by ring) (congrArg List.ofFn (funext fun i ↦ by ring))
    · rw [ret_numbers_succ, ih]
      simp only [counts, ite_true, Nat.succ_ne_zero, ite_false]
      refine congrArg₂ _ (by ring) (congrArg List.ofFn (funext fun i ↦ by ring))

private theorem bucketNumbers_ofFn {q n : ℕ} (s : Fin n → Fin q) :
    (bucketNumbers q (List.ofFn fun i ↦ (s i : ℕ))).ret =
      List.ofFn fun i ↦ openingNumber (zeroAt s i) i := by
  simp only [bucketNumbers, TimeM.ret_bind, numbers_ofFn, openingNumber_eq]
  congr 1
  funext i
  ring

private theorem mapM_bucketNumbers (q : ℕ) (X : List (List ℕ)) {n : ℕ}
    (hX : ∀ w ∈ X, w.length = n) :
    (X.mapM (bucketNumbers q)).ret = X.map (fun w ↦ (bucketNumbers q w).ret) ∧
      (X.mapM (bucketNumbers q)).time ≤ 21 * n * X.length := by
  induction X with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons w X ih =>
    obtain ⟨h1, h2⟩ := ih fun v hv ↦ hX v (List.mem_cons_of_mem _ hv)
    have h3 := time_bucketNumbers q w
    rw [hX w List.mem_cons_self] at h3
    rw [List.mapM_cons]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure, h1, List.map_cons,
      List.length_cons, true_and]
    linarith

/-! ### The numbers are a bijection onto an initial segment -/

private theorem image_rank {α β : Type*} [LinearOrder α] [Finite β] {K : β → α}
    (hK : Function.Injective K) (P : Set β) :
    Set.InjOn (fun b ↦ {p | p ∈ P ∧ K p < K b}.ncard) P ∧
      (fun b ↦ {p | p ∈ P ∧ K p < K b}.ncard) '' P = Set.Iio P.ncard := by
  have hmono {b c : β} (hb : b ∈ P) (hlt : K b < K c) :
      {p | p ∈ P ∧ K p < K b}.ncard < {p | p ∈ P ∧ K p < K c}.ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨fun p hp ↦ ⟨hp.1, hp.2.trans hlt⟩,
      b, ⟨hb, hlt⟩, fun h ↦ lt_irrefl _ h.2⟩) (Set.toFinite _)
  have hinj : Set.InjOn (fun b ↦ {p | p ∈ P ∧ K p < K b}.ncard) P := by
    intro b hb c hc h
    rcases lt_trichotomy (K b) (K c) with hlt | heq | hlt
    · exact ((hmono hb hlt).ne h).elim
    · exact hK heq
    · exact ((hmono hc hlt).ne' h).elim
  refine ⟨hinj, Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_Iio _)⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨fun p hp ↦ hp.1, b, hb,
      fun h ↦ lt_irrefl _ h.2⟩) (Set.toFinite _)
  · rw [hinj.ncard_image, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/- The number of the star with free position `b.1` and other letters `b.2`. -/
private noncomputable def starNumber {q k : ℕ} (hq : 0 < q) (b : Fin (k + 1) × (Fin k → Fin q)) :
    ℕ :=
  openingNumber (b.1.insertNth (α := fun _ ↦ Fin q) ⟨0, hq⟩ b.2) b.1

private theorem starNumber_spec {q k : ℕ} (hq : 0 < q) :
    Function.Injective (starNumber (k := k) hq) ∧
      Set.range (starNumber (k := k) hq) = Set.Icc 1 ((k + 1) * q ^ k) := by
  let h : Fin (k + 1) × (Fin k → Fin q) → (Fin (k + 1) → Fin q) × Fin (k + 1) :=
    fun b ↦ (b.1.insertNth (α := fun _ ↦ Fin q) ⟨0, hq⟩ b.2, b.1)
  let P : Set ((Fin (k + 1) → Fin q) × Fin (k + 1)) := {p | (p.1 p.2 : ℕ) = 0}
  have hh : Function.Injective h := by
    rintro ⟨i, z⟩ ⟨j, w⟩ he
    obtain ⟨h1, rfl⟩ : i.insertNth (α := fun _ ↦ Fin q) ⟨0, hq⟩ z =
      j.insertNth (α := fun _ ↦ Fin q) ⟨0, hq⟩ w ∧ i = j := Prod.ext_iff.1 he
    have := congrArg i.removeNth h1
    rw [Fin.removeNth_insertNth, Fin.removeNth_insertNth] at this
    rw [this]
  have hP : Set.range h = P := by
    ext ⟨r, i⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hb
      simp [P, h]
    · intro hr
      refine ⟨(i, i.removeNth r), Prod.ext ?_ rfl⟩
      have h0 : (⟨0, hq⟩ : Fin q) = r i := Fin.ext (Eq.symm hr)
      simp only [h, h0, Fin.insertNth_self_removeNth]
  have hcard : P.ncard = (k + 1) * q ^ k := by
    rw [← hP, ← Set.image_univ, Set.ncard_image_of_injective _ hh, Set.ncard_univ]
    simp
  obtain ⟨hinj, himg⟩ := image_rank (K := fun p : (Fin (k + 1) → Fin q) × Fin (k + 1) ↦
    toLex (toLex p.1, p.2)) (fun p p' he ↦ by
      have := toLex_inj.1 he
      exact Prod.ext (toLex_inj.1 (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2) P
  have hmem (b) : h b ∈ P := hP ▸ Set.mem_range_self b
  refine ⟨fun b c he ↦ hh (hinj (hmem b) (hmem c) (Nat.add_left_cancel he)), ?_⟩
  have : Set.range (starNumber (k := k) hq) = (fun m ↦ 1 + m) '' Set.Iio ((k + 1) * q ^ k) := by
    rw [← hcard, ← (congrArg (Set.image _) hP).trans himg, ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [this]
  ext m
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_Icc]
  exact ⟨by rintro ⟨l, hl, rfl⟩; omega, fun h ↦ ⟨m - 1, by omega, by omega⟩⟩

private theorem lexBuckets_eq {q k : ℕ} (hq : 0 < q) (s : Fin (k + 1) → Fin q) :
    lexBuckets s = starNumber hq '' stars s := by
  have h (i : Fin (k + 1)) : openingNumber (zeroAt s i) i = starNumber hq (i, i.removeNth s) := by
    simp only [starNumber, Fin.insertNth_removeNth, zeroAt]
  ext m
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i, i.removeNth s), rfl, (h i).symm⟩
  · rintro ⟨⟨i, z⟩, hz, rfl⟩
    obtain rfl : i.removeNth s = z := hz
    exact ⟨i, h i⟩

universe u v w

/-- **Optimal (1, 2)-sensitive bucketing in lexicographic order.** Distances are unit-cost
Levenshtein distances between words of the same length.

* Packing bound: if `f` is `(d₁, d₂)`-sensitive and `X` is a set of words within distance `d₁` of
  `s` and pairwise at distance at least `d₂`, then `s` has at least `|X|` buckets.

Let `1 < q` and `0 < n`, and consider the words of length `n` over the letters `0, …, q - 1`. Scan
them in lexicographic order, each from left to right, and let each occurrence of the letter `0`
open the next bucket, numbered from `1`. The word `s` lies in the bucket opened at position `i` by
`s` with its `i`th letter replaced by `0`, for each `i` (`lexBuckets`).

* This bucketing is `(1, 2)`-sensitive. The buckets are `1, …, n q ^ (n - 1)`, each word lies in
  exactly `n` of them, and each of them contains exactly `q` words.
* Every `(1, 2)`-sensitive bucketing has at least `n q ^ (n - 1)` buckets and puts each word in at
  least `n` of them.
* The algorithm `bucketNumbers` returns the `n` bucket numbers of a word, in the order of the
  positions, with at most `21 n` arithmetic operations (additions, multiplications and comparisons
  with zero, of numbers of any size). For a list `X` of words it needs at most `21 n |X|`.

Source: K. Chen and M. Shao, *Locality-sensitive bucketing functions for the edit distance*,
Algorithms for Molecular Biology 18, 7 (2023), Lemmas 1–5 and Theorem 1,
<https://doi.org/10.1186/s13015-023-00234-2> (not read; unverified). -/
theorem lexicographic_optimal_bucketing :
    (∀ (α : Type u) (β : Type v) [DecidableEq α] (n d₁ d₂ : ℕ) (f : (Fin n → α) → Set β),
      IsSensitive d₁ d₂ f → ∀ (s : Fin n → α) (X : Set (Fin n → α)),
      (∀ x ∈ X, (editDistance (List.ofFn s) (List.ofFn x)).ret.distance ≤ d₁) →
      (X.Pairwise fun x y ↦ d₂ ≤ (editDistance (List.ofFn x) (List.ofFn y)).ret.distance) →
      X.encard ≤ (f s).encard) ∧
    ∀ q n : ℕ, 1 < q → 0 < n →
      (IsSensitive 1 2 (lexBuckets (q := q) (n := n)) ∧
        (∀ s : Fin n → Fin q, lexBuckets s ⊆ Set.Icc 1 (n * q ^ (n - 1)) ∧
          (lexBuckets s).encard = n) ∧
        ∀ b ∈ Set.Icc 1 (n * q ^ (n - 1)), {s : Fin n → Fin q | b ∈ lexBuckets s}.encard = q) ∧
      (∀ (β : Type w) (g : (Fin n → Fin q) → Set β), IsSensitive 1 2 g →
        ↑(n * q ^ (n - 1)) ≤ ENat.card β ∧ ∀ s, ↑n ≤ (g s).encard) ∧
      (∀ s : Fin n → Fin q, (bucketNumbers q (List.ofFn fun i ↦ (s i : ℕ))).ret =
          List.ofFn (fun i ↦ openingNumber (zeroAt s i) i) ∧
        (bucketNumbers q (List.ofFn fun i ↦ (s i : ℕ))).time ≤ 21 * n) ∧
      ∀ X : List (Fin n → Fin q),
        ((X.map fun s ↦ List.ofFn fun i ↦ (s i : ℕ)).mapM (bucketNumbers q)).ret =
          X.map (fun s ↦ List.ofFn fun i ↦ openingNumber (zeroAt s i) i) ∧
        ((X.map fun s ↦ List.ofFn fun i ↦ (s i : ℕ)).mapM (bucketNumbers q)).time ≤
          21 * n * X.length := by
  refine ⟨fun _ _ _ _ _ _ _ hf s X ↦ hf.packing_bound s X, fun q n hq hn ↦ ⟨?_, ?_, fun s ↦
    ⟨bucketNumbers_ofFn s, (time_bucketNumbers q _).trans_eq (by rw [List.length_ofFn])⟩,
    fun X ↦ ?_⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hq0 : 0 < q := zero_lt_one.trans hq
    obtain ⟨hinj, hrange⟩ := starNumber_spec (k := k) hq0
    have hst := stars_sensitive (Fin q) k
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, ← hrange]
    refine ⟨⟨hst.lt, fun x y h ↦ ?_, fun x y h ↦ ?_⟩, fun s ↦ ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨b, hx, hy⟩ := hst.near_inter x y h
      rw [lexBuckets_eq hq0, lexBuckets_eq hq0]
      exact ⟨_, ⟨b, hx, rfl⟩, b, hy, rfl⟩
    · rw [lexBuckets_eq hq0, lexBuckets_eq hq0, Set.disjoint_image_iff hinj]
      exact hst.far_disjoint x y h
    · rw [lexBuckets_eq hq0]
      exact Set.image_subset_range _ _
    · rw [lexBuckets_eq hq0, hinj.encard_image, encard_stars]
    · rintro _ ⟨b, rfl⟩
      simp only [lexBuckets_eq hq0, hinj.mem_set_image]
      rw [encard_star_fiber]
      simp
  · intro β g hg
    have := (optimal_bucketing (Fin q) (by simpa using hq) n hn).2 β g hg
    simpa using this
  · have h := mapM_bucketNumbers q (X.map fun s ↦ List.ofFn fun i ↦ (s i : ℕ)) (n := n) (by simp)
    refine ⟨h.1.trans ?_, h.2.trans_eq (by rw [List.length_map])⟩
    rw [List.map_map]
    exact List.map_congr_left fun s _ ↦ bucketNumbers_ofFn s

end Cslib.Bioinformatics.Alignment.SensitiveBucketing
