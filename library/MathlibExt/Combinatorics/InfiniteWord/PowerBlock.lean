/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.Factor
public import MathlibExt.Combinatorics.InfiniteWord.SquareFreeWord
public import Mathlib.Order.Monotone.Defs

/-!
# Integer powers and squares in a sequence

For a sequence `a : ℕ → α` and an integer exponent `p ≥ 2`, a `p`-power is a contiguous block of
`a` made of `p` adjacent copies of one nonempty word. It is located by its starting position `i`
and by the length `m ≥ 1` of one copy, so that the whole block has length `p * m`.

Source: Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*, Theoretical
Computer Science 907 (2022), 34–44, DOI 10.1016/j.tcs.2022.01.018; arXiv:2005.09507v3, §5,
definition before Theorem M (not read; unverified).

## Main definitions

* `InfiniteWord.IsPowerAt` — `a` has a `p`-power starting at `i` whose copies have length `m`.
* `InfiniteWord.IsSquareAt` — the case `p = 2`.

## Main statements

* `InfiniteWord.isPowerAt_iff_factorList` — with `p ≥ 2` and `m ≥ 1`, a `p`-power at `(i, m)`
  is a block equal to the `p`-fold concatenation of its first copy.
* `InfiniteWord.exists_isPowerAt_iff` — `a` has a `p`-power if and only if `p ≥ 2` and, for
  some nonempty word `w`, the concatenation of `p` copies of `w` is a nonempty factor of `a`.
* `InfiniteWord.isSquareAt_iff` — the square condition written out.
* `InfiniteWord.isInfiniteSquareFreeWord_iff_forall_not_isSquareAt` — a sequence is square-free
  if and only if it has no square.
* `InfiniteWord.isPowerAt_one_iff` — a `p`-power with copies of length one is a run of `p` equal
  consecutive terms.
* `InfiniteWord.not_isPowerAt_of_strictMono` — a strictly increasing sequence with values in a
  preordered type has no `p`-power for any `p`.
-/

@[expose] public section

namespace InfiniteWord

variable {α : Type*}

/-- **Integer power in a sequence.** Let $a = (a(n))_{n \ge 0}$ be a sequence with values in
$\alpha$ and let $p \ge 2$ be an integer exponent. For natural numbers $i$ and $m$, the sequence
$a$ has a $p$-power at $(i, m)$ when $m \ge 1$ and the block of length $p m$ starting at
position $i$ consists of $p$ adjacent copies of the word $a(i) a(i+1) \cdots a(i+m-1)$:
$a(i + s m + t) = a(i + t)$ for all $0 \le s < p$ and $0 \le t < m$. Here $m$ is the length of
one copy, not of the whole block.

The requirement $p \ge 2$ is part of the definition, so `IsPowerAt a p i m` is false for
$p \le 1$. -/
structure IsPowerAt (a : ℕ → α) (p i m : ℕ) : Prop where
  /-- The exponent is at least $2$. -/
  two_le : 2 ≤ p
  /-- Each copy is nonempty. -/
  one_le : 1 ≤ m
  /-- The $s$-th copy, for $0 \le s < p$, agrees with the first one. -/
  eq : ∀ s < p, ∀ t < m, a (i + s * m + t) = a (i + t)

/-- **Square in a sequence.** For a sequence $a = (a(n))_{n \ge 0}$ with values in $\alpha$ and
natural numbers $i$ and $m$, the sequence $a$ has a square at $(i, m)$ when it has a $2$-power
there: $m \ge 1$ and the block of length $2m$ starting at position $i$ consists of two adjacent
copies of the word $a(i) a(i+1) \cdots a(i+m-1)$. -/
def IsSquareAt (a : ℕ → α) (i m : ℕ) : Prop :=
  IsPowerAt a 2 i m

private theorem factorList_add (a : ℕ → α) (k l i : ℕ) :
    factorList a (k + l) i = factorList a k i ++ factorList a l (i + k) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [factorList, List.getElem_ofFn, factor_apply, List.getElem_append]
    split_ifs with h
    · simp
    · simp only [List.length_ofFn]
      congr 1
      simp only [List.length_ofFn] at h
      omega

private theorem factorList_eq_factorList_iff (a : ℕ → α) (m i j : ℕ) :
    factorList a m j = factorList a m i ↔ ∀ t < m, a (j + t) = a (i + t) := by
  simp only [factorList, List.ofFn_inj, funext_iff, factor_apply, Fin.forall_iff]

private theorem factorList_mul_eq_iff (a : ℕ → α) (m i : ℕ) (n : ℕ) :
    factorList a (n * m) i = (List.replicate n (factorList a m i)).flatten ↔
      ∀ s < n, factorList a m (i + s * m) = factorList a m i := by
  induction n with
  | zero => simp [factorList]
  | succ n ih =>
    rw [Nat.succ_mul, factorList_add, List.replicate_succ', List.flatten_append,
      List.flatten_singleton, Nat.forall_lt_succ_right]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
      exact ⟨ih.mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [ih.mpr h1, h2]

/-- **Powers as concatenations of copies.** Let $a = (a(n))_{n \ge 0}$ be a sequence with values
in $\alpha$, and let $p$, $i$ and $m$ be natural numbers. Then $a$ has a $p$-power at $(i, m)$ if
and only if $p \ge 2$, $m \ge 1$, and the length-$pm$ factor of $a$ at position $i$, as a list,
is the concatenation of $p$ copies of the length-$m$ factor at position $i$. -/
theorem isPowerAt_iff_factorList (a : ℕ → α) (p i m : ℕ) :
    IsPowerAt a p i m ↔ 2 ≤ p ∧ 1 ≤ m ∧
      factorList a (p * m) i = (List.replicate p (factorList a m i)).flatten := by
  rw [factorList_mul_eq_iff]
  simp only [factorList_eq_factorList_iff]
  exact ⟨fun h => ⟨h.two_le, h.one_le, h.eq⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- **Existence of a power via factors.** Let $a = (a(n))_{n \ge 0}$ be a sequence with values in
$\alpha$ and $p$ a natural number. Then $a$ has a $p$-power at some $(i, m)$ if and only if
$p \ge 2$ and there is a nonempty finite word $w$ over $\alpha$ such that the concatenation
$w w \cdots w$ of $p$ copies of $w$ is a nonempty factor of $a$. -/
theorem exists_isPowerAt_iff (a : ℕ → α) (p : ℕ) :
    (∃ i m, IsPowerAt a p i m) ↔
      2 ≤ p ∧ ∃ w : List α, w ≠ [] ∧ IsNonemptyFactor (List.replicate p w).flatten a := by
  constructor
  · rintro ⟨i, m, h⟩
    obtain ⟨hp, hm, hlist⟩ := (isPowerAt_iff_factorList a p i m).mp h
    have hw : factorList a m i ≠ [] := by
      rw [← List.length_pos_iff, factorList_length]
      exact hm
    refine ⟨hp, factorList a m i, hw, ?_⟩
    rw [isNonemptyFactor_iff_exists_factorList]
    refine ⟨?_, i, ?_⟩
    · simp [hw]
      omega
    · simpa [List.length_flatten, Nat.mul_comm] using hlist
  · rintro ⟨hp, w, hw, hfac⟩
    rw [isNonemptyFactor_iff_exists_factorList] at hfac
    obtain ⟨-, i, hi⟩ := hfac
    have hlen : ((List.replicate p w).flatten).length = p * w.length := by
      simp [List.length_flatten]
    rw [hlen] at hi
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hfirst : factorList a w.length i = w := by
      have h := congrArg (List.take w.length) hi
      rw [Nat.succ_mul, Nat.add_comm, factorList_add, List.take_left' (by simp),
        List.replicate_succ, List.flatten_cons, List.take_left' rfl] at h
      exact h
    refine ⟨i, w.length, (isPowerAt_iff_factorList a (q + 1) i w.length).mpr
      ⟨hp, List.length_pos_iff.mpr hw, ?_⟩⟩
    rw [hfirst, hi]

/-- **Squares written out.** For a sequence $a = (a(n))_{n \ge 0}$ with values in $\alpha$ and
natural numbers $i$ and $m$, the sequence $a$ has a square at $(i, m)$ if and only if $m \ge 1$
and $a(i + m + t) = a(i + t)$ for every $0 \le t < m$. -/
theorem isSquareAt_iff (a : ℕ → α) (i m : ℕ) :
    IsSquareAt a i m ↔ 1 ≤ m ∧ ∀ t < m, a (i + m + t) = a (i + t) := by
  constructor
  · intro h
    exact ⟨h.one_le, fun t ht => by simpa using h.eq 1 (by decide) t ht⟩
  · rintro ⟨hm, h⟩
    refine ⟨le_rfl, hm, fun s hs t ht => ?_⟩
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · simp
    · simpa using h t ht

/-- **Square-free sequences have no squares.** A sequence $a = (a(n))_{n \ge 0}$ with values in
$\alpha$ is a square-free infinite word (no two adjacent equal nonempty blocks) if and only if
there are no natural numbers $i$ and $m$ such that $a$ has a square at $(i, m)$. -/
theorem isInfiniteSquareFreeWord_iff_forall_not_isSquareAt (a : ℕ → α) :
    MetaMathlibExt.IsInfiniteSquareFreeWord a ↔ ∀ i m, ¬ IsSquareAt a i m := by
  simp only [MetaMathlibExt.IsInfiniteSquareFreeWord, isSquareAt_iff, not_and, not_forall]
  refine forall_congr' fun i => forall_congr' fun m => ?_
  constructor
  · intro h hm
    obtain ⟨t, ht, hne⟩ := h hm
    exact ⟨t, ht, fun heq => hne heq.symm⟩
  · intro h hm
    obtain ⟨t, ht, hne⟩ := h hm
    exact ⟨t, ht, fun heq => hne heq.symm⟩

/-- **Powers with copies of length one are constant runs.** For a sequence
$a = (a(n))_{n \ge 0}$ with values in $\alpha$ and natural numbers $p$ and $i$, the sequence $a$
has a $p$-power at $(i, 1)$ if and only if $p \ge 2$ and $a(i + s) = a(i)$ for every
$0 \le s < p$, that is, the $p$ consecutive terms $a(i), \ldots, a(i + p - 1)$ are equal. -/
theorem isPowerAt_one_iff (a : ℕ → α) (p i : ℕ) :
    IsPowerAt a p i 1 ↔ 2 ≤ p ∧ ∀ s < p, a (i + s) = a i := by
  constructor
  · intro h
    exact ⟨h.two_le, fun s hs => by simpa using h.eq s hs 0 Nat.one_pos⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, le_rfl, fun s hs t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    simpa using h s hs

/-- **Powers and strictly increasing sequences.** If a sequence $a = (a(n))_{n \ge 0}$ with
values in a preordered type $\alpha$ is strictly increasing, then for all natural numbers $p$,
$i$ and $m$ the sequence $a$ has no $p$-power at $(i, m)$.

Proof sketch. A $p$-power at $(i, m)$ has $p \ge 2$ and $m \ge 1$, so its second copy would give
$a(i + m) = a(i)$, while $a(i) < a(i + m)$ because $i < i + m$. -/
theorem not_isPowerAt_of_strictMono [Preorder α] {a : ℕ → α} (ha : StrictMono a) (p i m : ℕ) :
    ¬ IsPowerAt a p i m := by
  intro h
  have h1 := h.eq 1 (by have := h.two_le; omega) 0 h.one_le
  simp only [Nat.one_mul, Nat.add_zero] at h1
  exact (ha (show i < i + m by have := h.one_le; omega)).ne' h1

end InfiniteWord
