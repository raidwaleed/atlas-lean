/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ReducedComplexities
import Mathlib.Order.Interval.Set.Nat

/-!
# Reduced complexity and alternations of the Thue–Morse word

`rhoRed_thueMorse_odd` gives the recurrence for odd natural lengths by reflecting the
attainable change counts. `rhoRed_thueMorse_even` gives the reduced-complexity recurrences for
positive lengths congruent to zero and two modulo four. In every aligned block of four adjacent
pairs, the change indicators are 1, 0, 1, and the indicator at the corresponding position of the
original sequence.

`minAlt_maxAlt_four_mul` gives the quadrupling recurrences for alternation extrema at $n \ge 1$.
`minAlt_maxAlt_two_mul` gives the doubling recurrences for alternation extrema at $n \ge 2$:
adjacent pairs at even positions always alternate, and those at odd positions complement the
corresponding change indicator in the original sequence.

## References

* John M. Campbell, James D. Currie, and Narad Rampersad,
  [Reduced Complexities for Sequences Over Finite Alphabets](https://math.colgate.edu/~integers/aa34/aa34.pdf),
  INTEGERS 26 (2026), Article A34, pp. 1–15, Lemmas 2–3 and Theorem 1 (§2.1, pp. 4–8).
-/

namespace MathlibExt.Combinatorics.ReducedComplexitiesWanted

open MetaMathlibExt InfiniteWord

-- The second half of a block of length 2^(k+1) complements its first half.
private theorem thueMorse_shift (k i : ℕ) (hi : i < 2 ^ k) :
    thueMorse (2 ^ k + i) = !thueMorse i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    decide +kernel
  | succ k ih =>
    rw [pow_succ] at hi ⊢
    obtain h | h : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
    · rw [show 2 ^ k * 2 + i = 2 * (2 ^ k + i / 2) by omega, thueMorse_double,
        ih _ (by omega), ← thueMorse_double (i / 2), ← h]
    · rw [show 2 ^ k * 2 + i = 2 * (2 ^ k + i / 2) + 1 by omega,
        thueMorse_double_add_one, ih _ (by omega), ← thueMorse_double_add_one (i / 2), ← h]

private def edge (i : ℕ) : ℕ := if thueMorse i = thueMorse (i + 1) then 0 else 1

private theorem edge_le_one (i : ℕ) : edge i ≤ 1 := by
  unfold edge
  split <;> decide

-- A length-(n+1) factor at i contains n adjacent pairs.
private def changes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => changes n (i + 1) + edge i

private theorem changes_snoc (n i : ℕ) :
    changes (n + 1) i = changes n i + edge (i + n) := by
  induction n generalizing i with
  | zero => simp [changes]
  | succ n ih =>
    change changes (n + 1) (i + 1) + edge i = changes n (i + 1) + edge i + _
    rw [ih, show i + 1 + n = i + (n + 1) by omega]
    omega

private theorem changes_shift (k n i : ℕ) (hi : i + n < 2 ^ k) :
    changes n (2 ^ k + i) = changes n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [changes, Nat.add_assoc, ih (i + 1) (by omega), edge,
      thueMorse_shift k i (by omega), thueMorse_shift k (i + 1) (by omega)]
    cases thueMorse i <;> cases thueMorse (i + 1) <;> rfl

-- Either first letter occurs with each attainable number of changes.
private theorem exists_start (n i : ℕ) (b : Bool) :
    ∃ j, thueMorse j = b ∧ changes n j = changes n i := by
  by_cases h : thueMorse i = b
  · exact ⟨i, h, rfl⟩
  let k := i + n
  have hk : i + n < 2 ^ k := Nat.lt_two_pow_self
  refine ⟨2 ^ k + i, ?_, changes_shift k n i hk⟩
  rw [thueMorse_shift k i (by omega)]
  cases b <;> cases ht : thueMorse i <;> simp_all

private def alternatingWord : Bool → ℕ → List Bool
  | b, 0 => [b]
  | b, n + 1 => b :: alternatingWord (!b) n

private theorem alternatingWord_length (b : Bool) (n : ℕ) :
    (alternatingWord b n).length = n + 1 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [alternatingWord, ih]

private theorem alternatingWord_injective :
    Function.Injective (fun p : Bool × ℕ => alternatingWord p.1 p.2) := by
  rintro ⟨b, n⟩ ⟨c, m⟩ h
  change alternatingWord b n = alternatingWord c m at h
  have hl := congrArg List.length h
  simp only [alternatingWord_length, Nat.add_right_cancel_iff] at hl
  subst m
  cases n <;> simpa [alternatingWord] using congrArg List.head? h

private theorem redWord_factor (n i : ℕ) :
    redWord (factorList thueMorse (n + 1) i) = alternatingWord (thueMorse i) (changes n i) := by
  induction n generalizing i with
  | zero =>
    simp [factorList, redWord, changes, alternatingWord]
  | succ n ih =>
    rw [factorList_succ, factorList_succ n (i + 1), redWord, ← factorList_succ, ih]
    by_cases h : thueMorse i = thueMorse (i + 1)
    · simp [h, changes, edge]
    · have h' : (!thueMorse i) = thueMorse (i + 1) := by
        cases hi : thueMorse i <;> cases hj : thueMorse (i + 1) <;> simp_all
      simp [h, changes, edge, alternatingWord, h']

private structure ChangeBounds (n lo hi : ℕ) : Prop where
  bounds : ∀ i, lo ≤ changes n i ∧ changes n i ≤ hi
  reachesLo : lo ∈ Set.range (changes n)
  reachesHi : hi ∈ Set.range (changes n)

/-- A window of `n` edges starting at `i` has at most `n` changes. -/
private theorem changes_le_length (n i : ℕ) : changes n i ≤ n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [changes]
    exact Nat.add_le_add (ih _) (edge_le_one i)

/-- If `h` gives attained bounds `[lo, hi]` for `n` edges, then `lo ≤ hi ≤ n`. -/
private theorem ChangeBounds.endpoints_le {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    lo ≤ hi ∧ hi ≤ n := by
  obtain ⟨i, rfl⟩ := h.reachesHi
  exact ⟨(h.bounds i).1, changes_le_length n i⟩

private theorem exists_changeBounds (n : ℕ) : ∃ lo hi, ChangeBounds n lo hi := by
  let s := Set.range (changes n)
  have hb : BddAbove s := ⟨n, fun _ ⟨i, hi⟩ => hi ▸ changes_le_length n i⟩
  have hne : s.Nonempty := Set.range_nonempty _
  exact ⟨sInf s, sSup s, fun i =>
    ⟨Nat.sInf_le (Set.mem_range_self i), le_csSup hb (Set.mem_range_self i)⟩,
    Nat.sInf_mem hne, Nat.sSup_mem hne hb⟩

-- Sliding the window changes its count by at most one, so it takes every intermediate value.
private theorem changes_range {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    Set.range (changes n) = Set.Icc lo hi := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    exact h.bounds i
  intro x ⟨hlo, hhi⟩
  by_contra hmiss
  have ne (i : ℕ) : changes n i ≠ x := fun he => hmiss ⟨i, he⟩
  have side (i : ℕ) : changes n i < x ↔ changes n 0 < x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      have hs := changes_snoc n i
      change changes n (i + 1) + edge i = changes n i + edge (i + n) at hs
      have := edge_le_one i
      have := edge_le_one (i + n)
      have := ne i
      have := ne (i + 1)
      omega
  obtain ⟨i, hi'⟩ := h.reachesLo
  obtain ⟨j, hj⟩ := h.reachesHi
  have := (side i).trans (side j).symm
  have := ne i
  omega

private theorem rhoRed_of_bounds {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    rhoRed thueMorse (n + 1) = 2 * (hi + 1 - lo) := by
  let encode (p : Bool × ℕ) := alternatingWord p.1 p.2
  have words : (fun v => redWord (List.ofFn v)) '' factorSet thueMorse (n + 1) =
      encode '' (Set.univ ×ˢ Set.Icc lo hi) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨(thueMorse i, changes n i), ⟨Set.mem_univ _, h.bounds i⟩, (redWord_factor n i).symm⟩
    · rintro _ ⟨⟨b, a⟩, ⟨_, ha⟩, rfl⟩
      obtain ⟨i, hi⟩ : a ∈ Set.range (changes n) := changes_range h ▸ ha
      obtain ⟨j, hj, hj'⟩ := exists_start n i b
      refine ⟨factor thueMorse (n + 1) j, ⟨j, rfl⟩, ?_⟩
      exact (redWord_factor n j).trans (by simp [encode, hj, hj', hi])
  rw [rhoRed, words, Set.ncard_image_of_injective _ alternatingWord_injective, Set.ncard_prod]
  simp

private theorem edge_double (i : ℕ) : edge (2 * i) = 1 := by
  rw [edge, thueMorse_double, thueMorse_double_add_one]
  cases thueMorse i <;> rfl

private theorem edge_double_add_one (i : ℕ) : edge (2 * i + 1) = 1 - edge i := by
  simp only [edge, thueMorse_double_add_one, show 2 * i + 1 + 1 = 2 * (i + 1) by omega,
    thueMorse_double]
  cases thueMorse i <;> cases thueMorse (i + 1) <;> rfl

private theorem alternations_factor (n i : ℕ) :
    alternations (factorList thueMorse (n + 1) i) = changes n i := by
  induction n generalizing i with
  | zero => simp [factorList, alternations, changes]
  | succ n ih =>
    rw [factorList_succ (n + 1) i, changes, ← ih (i + 1), factorList_succ n (i + 1)]
    simp [alternations, List.countP_cons, edge]

private theorem extrema_of_bounds {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    minAlt (n + 1) = lo ∧ maxAlt (n + 1) = hi := by
  have counts : (fun v => alternations (List.ofFn v)) '' factorSet thueMorse (n + 1) =
      Set.Icc lo hi := by
    rw [factorSet, ← Set.range_comp', ← changes_range h]
    exact congrArg Set.range (funext (alternations_factor n))
  have hlohi := (h.bounds 0).1.trans (h.bounds 0).2
  rw [minAlt, maxAlt, counts]
  exact ⟨csInf_Icc hlohi, csSup_Icc hlohi⟩

/-- **Reduced Thue–Morse complexity from alternation extrema.** For every natural number $n$,
the reduced factor complexity at length $n+1$ is $2(M_{n+1}-m_{n+1}+1)$, where $m_{n+1}$
and $M_{n+1}$ are the minimum and maximum numbers of alternations among factors of that
length. Every count in the interval occurs with both starting bits. -/
public theorem rhoRed_thueMorse_eq_maxAlt_sub_minAlt (n : ℕ) :
    rhoRed thueMorse (n + 1) = 2 * (maxAlt (n + 1) + 1 - minAlt (n + 1)) := by
  obtain ⟨lo, hi, h⟩ := exists_changeBounds n
  obtain ⟨hmin, hmax⟩ := extrema_of_bounds h
  rw [rhoRed_of_bounds h, hmin, hmax]

-- Each pair of edges contributes one mandatory change and the complement of an old edge.
-- State the counts additively so that no subtraction of an edge count is needed.
private theorem changes_two_mul (n i : ℕ) :
    changes (2 * n) (2 * i) + changes n i = 2 * n ∧
      changes (2 * n) (2 * i + 1) + changes n i = 2 * n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have he := edge_le_one (i + n)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [changes_snoc, show 2 * i + 2 * n = 2 * (i + n) by omega,
      show 2 * i + (2 * n + 1) = 2 * (i + n) + 1 by omega,
      show 2 * i + 1 + 2 * n = 2 * (i + n) + 1 by omega,
      show 2 * i + 1 + (2 * n + 1) = 2 * (i + n + 1) by omega,
      edge_double, edge_double_add_one]
    omega

/-- Let `h` and `h'` give attained bounds `[lo, hi]` and `[lo', hi']` for `n` and `m` edges,
with the first counts pointwise at most the second (`hle`). If the `k`-edge counts at even
and odd starts respectively complement those counts to `k` (`count`), their attained bounds
are `[k - hi', k - lo]`. -/
private theorem bounds_of_reflection {n m k lo hi lo' hi' : ℕ}
    (h : ChangeBounds n lo hi) (h' : ChangeBounds m lo' hi')
    (hle : ∀ i, changes n i ≤ changes m i)
    (count : ∀ i, changes k (2 * i) + changes n i = k ∧
      changes k (2 * i + 1) + changes m i = k) :
    ChangeBounds k (k - hi') (k - lo) := by
  obtain ⟨iLo, rfl⟩ := h.reachesLo
  obtain ⟨iHi, rfl⟩ := h'.reachesHi
  refine ⟨fun i => ?_, ⟨2 * iHi + 1, Nat.eq_sub_of_add_eq (count iHi).2⟩,
    ⟨2 * iLo, Nat.eq_sub_of_add_eq (count iLo).1⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
  have := (h.bounds j).1
  have := (h'.bounds j).2
  have := hle j
  have := count j
  rcases hj with rfl | rfl <;> omega

/-- Given attained bounds `h` for `n` edges, both start parities reflect them for `2 * n`. -/
private theorem bounds_two_mul {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    ChangeBounds (2 * n) (2 * n - hi) (2 * n - lo) :=
  bounds_of_reflection h h (fun _ => le_rfl) (changes_two_mul n)

/-- **Reduced complexity of the Thue–Morse word at odd lengths.** Let $t$ be the Thue–Morse
sequence and $\rho^{\mathrm{red}}_t$ its reduced factor complexity. For every odd natural
number $n$, $\rho^{\mathrm{red}}_t(n) = \rho^{\mathrm{red}}_t((n+1)/2)$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Theorem 1. -/
public theorem rhoRed_thueMorse_odd (n : ℕ) (hn : Odd n) :
    rhoRed thueMorse n = rhoRed thueMorse ((n + 1) / 2) := by
  obtain ⟨m, hm⟩ := hn
  have hn : n = 2 * m + 1 := by omega
  subst n
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  obtain ⟨lo, hi, h⟩ := exists_changeBounds m
  obtain ⟨hmin, hmax⟩ := extrema_of_bounds h
  obtain ⟨hmin', hmax'⟩ := extrema_of_bounds (bounds_two_mul h)
  rw [rhoRed_thueMorse_eq_maxAlt_sub_minAlt (2 * m), rhoRed_thueMorse_eq_maxAlt_sub_minAlt m,
    hmin, hmax, hmin', hmax']
  obtain ⟨i, hi'⟩ := h.reachesHi
  have := (changes_two_mul m i).1
  have := h.bounds i
  omega

private theorem changes_two_mul_add_one (n i : ℕ) :
    changes (2 * n + 1) (2 * i) + changes n i = 2 * n + 1 ∧
      changes (2 * n + 1) (2 * i + 1) + changes (n + 1) i = 2 * n + 1 := by
  have h := changes_two_mul n i
  have he := edge_le_one (i + n)
  simp only [changes_snoc, show 2 * i + 2 * n = 2 * (i + n) by omega,
    show 2 * i + 1 + 2 * n = 2 * (i + n) + 1 by omega, edge_double, edge_double_add_one]
  omega

/-- Given attained bounds `h` for `n` edges and `h'` for `n + 1` edges, the bounds for
`2 * n + 1` edges reflect the longer window's maximum `hi'` and the shorter one's minimum `lo`. -/
private theorem bounds_two_mul_add_one {n lo hi lo' hi' : ℕ}
    (h : ChangeBounds n lo hi) (h' : ChangeBounds (n + 1) lo' hi') :
    ChangeBounds (2 * n + 1) (2 * n + 1 - hi') (2 * n + 1 - lo) := by
  apply bounds_of_reflection h h' _ (changes_two_mul_add_one n)
  intro i
  rw [changes_snoc]
  exact Nat.le_add_right _ _

/-- For positive `n` (`hn`), given attained bounds `h` for `n` edges and `h'` for `n - 1`
edges, the bounds for `2 * n - 1` edges reflect the maximum `hi` and the minimum `lo'`. -/
private theorem bounds_two_mul_sub_one {n lo hi lo' hi' : ℕ} (hn : 0 < n)
    (h : ChangeBounds n lo hi) (h' : ChangeBounds (n - 1) lo' hi') :
    ChangeBounds (2 * n - 1) (2 * n - 1 - hi) (2 * n - 1 - lo') := by
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]
  exact bounds_two_mul_add_one h' (by rwa [Nat.sub_add_cancel hn])

/-- If `h` gives attained bounds `[lo, hi]` for `n` edges, the bounds for `4 * n + 1`
are `[2 * n + lo, 2 * n + hi + 1]`. -/
private theorem bounds_four_add_one {n lo hi : ℕ} (h : ChangeBounds n lo hi) :
    ChangeBounds (4 * n + 1) (2 * n + lo) (2 * n + hi + 1) := by
  obtain ⟨lo', hi', h'⟩ := exists_changeBounds (n + 1)
  have := h.endpoints_le
  convert bounds_two_mul_add_one (bounds_two_mul h) (bounds_two_mul_add_one h h') using 1 <;> omega

/-- For positive `n` (`hn`), if `h` gives attained bounds `[lo, hi]` for `n` edges, the
bounds for `4 * n - 1` are `[2 * n + lo - 1, 2 * n + hi]`. -/
private theorem bounds_four_sub_one {n lo hi : ℕ} (hn : 0 < n) (h : ChangeBounds n lo hi) :
    ChangeBounds (4 * n - 1) (2 * n + lo - 1) (2 * n + hi) := by
  obtain ⟨lo', hi', h'⟩ := exists_changeBounds (n - 1)
  have := h.endpoints_le
  convert bounds_two_mul_sub_one (by omega) (bounds_two_mul h)
    (bounds_two_mul_sub_one hn h h') using 1 <;> omega

/-- **Doubling recurrences for Thue–Morse alternation extrema.** For a natural number $k$, let
$m_k$ and $M_k$ be the least and the largest number of alternations (positions where two adjacent
letters differ) among the length-$k$ factors of the Thue–Morse sequence. Then for every $n \ge 2$,
$m_{2n} = 2n - 1 - M_{n+1}$, $M_{2n} = 2n - 1 - m_n$, $m_{2n+1} = 2n - M_{n+1}$ and
$M_{2n+1} = 2n - m_{n+1}$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 2. -/
public theorem minAlt_maxAlt_two_mul (n : ℕ) (hn : 2 ≤ n) :
    (minAlt (2 * n) : ℤ) = 2 * n - 1 - maxAlt (n + 1) ∧
      (maxAlt (2 * n) : ℤ) = 2 * n - 1 - minAlt n ∧
      (minAlt (2 * n + 1) : ℤ) = 2 * n - maxAlt (n + 1) ∧
      (maxAlt (2 * n + 1) : ℤ) = 2 * n - minAlt (n + 1) := by
  have hn' : n - 1 + 1 = n := by omega
  obtain ⟨lo, hi, h⟩ := exists_changeBounds n
  obtain ⟨lo', hi', h'⟩ := exists_changeBounds (n - 1)
  obtain ⟨hmin, hmax⟩ := extrema_of_bounds h
  have hmin' := (extrema_of_bounds h').1
  rw [hn'] at hmin'
  rw [hmin, hmax, hmin']
  -- An even-length factor has one fewer edge than the next odd-length factor.
  have heven := extrema_of_bounds (bounds_two_mul_sub_one (by omega) h h')
  rw [show 2 * n - 1 + 1 = 2 * n by omega] at heven
  have hodd := extrema_of_bounds (bounds_two_mul h)
  -- Attainment rules out truncation in the natural-number subtractions.
  have := h.endpoints_le
  have := h'.endpoints_le
  omega

/-- **Quadrupling recurrences for Thue–Morse alternation extrema.** For a natural number $k$, let
$m_k$ and $M_k$ be the least and the largest number of alternations (positions where two adjacent
letters differ) among the length-$k$ factors of the Thue–Morse sequence. Then for every $n \ge 1$,
$m_{4n} = 2n - 1 + m_{n+1}$, $M_{4n} = 2n + M_{n+1}$, $m_{4n+2} = 2n + m_{n+1}$ and
$M_{4n+2} = 2n + 1 + M_{n+1}$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Lemma 3. -/
public theorem minAlt_maxAlt_four_mul (n : ℕ) (hn : 1 ≤ n) :
    (minAlt (4 * n) : ℤ) = 2 * n - 1 + minAlt (n + 1) ∧
      (maxAlt (4 * n) : ℤ) = 2 * n + maxAlt (n + 1) ∧
      (minAlt (4 * n + 2) : ℤ) = 2 * n + minAlt (n + 1) ∧
      (maxAlt (4 * n + 2) : ℤ) = 2 * n + 1 + maxAlt (n + 1) := by
  obtain ⟨lo, hi, h⟩ := exists_changeBounds n
  obtain ⟨hmin, hmax⟩ := extrema_of_bounds h
  obtain ⟨hmin₄, hmax₄⟩ := extrema_of_bounds (bounds_four_sub_one hn h)
  obtain ⟨hmin₂, hmax₂⟩ := extrema_of_bounds (bounds_four_add_one h)
  rw [show 4 * n - 1 + 1 = 4 * n by omega] at hmin₄ hmax₄
  rw [show 4 * n + 1 + 1 = 4 * n + 2 by rfl] at hmin₂ hmax₂
  omega

/-- **Reduced complexity of the Thue–Morse word at even lengths.** Let $t$ be the Thue–Morse
sequence and $\rho^{\mathrm{red}}_t$ its reduced factor complexity. For every natural number
$m \ge 1$, $\rho^{\mathrm{red}}_t(4m) = \rho^{\mathrm{red}}_t(m+1) + 2$, and for every natural
number $m \ge 0$, $\rho^{\mathrm{red}}_t(4m+2) = \rho^{\mathrm{red}}_t(m+1) + 2$.

Source: John M. Campbell, James D. Currie, and Narad
Rampersad, "Reduced Complexities for Sequences Over Finite
Alphabets", Theorem 1. -/
public theorem rhoRed_thueMorse_even (m : ℕ) :
    rhoRed thueMorse (4 * (m + 1)) = rhoRed thueMorse (m + 2) + 2 ∧
      rhoRed thueMorse (4 * m + 2) = rhoRed thueMorse (m + 1) + 2 := by
  constructor
  · obtain ⟨lo, hi, h⟩ := exists_changeBounds (m + 1)
    have hf := rhoRed_of_bounds (bounds_four_sub_one (by omega) h)
    rw [show 4 * (m + 1) - 1 + 1 = 4 * (m + 1) by omega] at hf
    rw [hf, rhoRed_of_bounds h]
    have := h.bounds 0
    omega
  · obtain ⟨lo, hi, h⟩ := exists_changeBounds m
    rw [rhoRed_of_bounds (bounds_four_add_one h), rhoRed_of_bounds h]
    have := h.bounds 0
    omega

end MathlibExt.Combinatorics.ReducedComplexitiesWanted
