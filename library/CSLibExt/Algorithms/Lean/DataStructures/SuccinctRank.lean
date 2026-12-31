/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-!
# Succinct rank structures and their optimal redundancy

For a bit array `A[1..n]`, `Rank(k) = ∑_{i ≤ k} A[i]` counts the ones among the first `k` bits,
and `Select(x)` is the position `k` with `Rank(k - 1) < x ≤ Rank(k)`. A succinct rank structure
with redundancy `r` stores the array in `n + r` bits, in cells of `w` bits, so that every rank
query is answered by probing at most `t` cells in the cell-probe model
(`Cslib.Algorithms.Lean.CellProbe.Program.run`). The question is the optimal redundancy
`r(n, w, t)` as a function of the probe budget `t`.

## Main definitions

* `rank A k` and `IsSelectAnswer A x k`: the rank and select queries.
* `IsSuccinctRankStructure n w r t S enc query`, `HasSuccinctRankStructure n w r t`: succinct rank
  structures with redundancy `r`, word width `w` and probe budget `t`.
* `optimalRedundancy n w t`: the optimal redundancy `r(n, w, t)`, in `ℕ∞`.

## Main results

* `existsUnique_isSelectAnswer`: `Select(x)` is well defined for `1 ≤ x ≤ Rank(n)`.
* `IsSuccinctRankStructure.le_mul`: every succinct rank structure occupies at least `n` bits, so
  the redundancy is the excess over the information-theoretic minimum.
* `HasSuccinctRankStructure.mono`: more redundancy or more probes never hurt.
* `optimalRedundancy_one_self`: with one-bit cells and `n` probes the optimal redundancy is `0`,
  by storing the array plainly and summing a prefix.

## References

* M. Pătraşcu and E. Viola, "Cell-Probe Lower Bounds for Succinct Partial Sums", SODA (2010),
  https://doi.org/10.1137/1.9781611973075.11.
* M. Pătraşcu, "Succincter", FOCS (2008), https://doi.org/10.1109/FOCS.2008.83.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe.SuccinctRank

open Finset

/-- **Rank** of a bit array: for `A : Fin n → Bool`, read as the array `A[1..n]` with
`A[i] = A ⟨i - 1⟩`, `rank A k = ∑_{i ≤ k} A[i]` is the number of ones among the first `k`
bits (positions beyond `n` add nothing, so `rank A k = rank A n` for `k ≥ n`).

Sources: M. Pătraşcu and E. Viola, "Cell-Probe Lower Bounds for Succinct Partial Sums", SODA (2010),
https://doi.org/10.1137/1.9781611973075.11; M. Pătraşcu, "Succincter", FOCS (2008),
https://doi.org/10.1109/FOCS.2008.83. -/
def rank {n : ℕ} (A : Fin n → Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, if h : i < n then (A ⟨i, h⟩).toNat else 0

/-- **Select**: `k` answers the select query `Select(x)` on the array `A[1..n]` when
`1 ≤ k ≤ n` and `Rank(k - 1) < x ≤ Rank(k)`, that is, `k` is the position of the `x`-th one.

Sources: M. Pătraşcu and E. Viola, "Cell-Probe Lower Bounds for Succinct Partial Sums", SODA (2010),
https://doi.org/10.1137/1.9781611973075.11; M. Pătraşcu, "Succincter", FOCS (2008),
https://doi.org/10.1109/FOCS.2008.83. -/
def IsSelectAnswer {n : ℕ} (A : Fin n → Bool) (x k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ rank A (k - 1) < x ∧ x ≤ rank A k

/-- **Succinct rank structure with redundancy `r`.** For bit arrays of length `n`, word width `w`
and probe budget `t`, a memory of `S` cells of `w` bits with `S * w ≤ n + r` (the array is stored
in `n + r` bits), an encoding `enc` of each array `A` as an initial memory, and, for each `k`, a
cell-probe query program `query k` (`Program.run`: adaptive reads and writes, unit cost per probe,
all other computation free) such that, for every array `A` and every `1 ≤ k ≤ n`, running
`query k` on `enc A` probes at most `t` cells and returns `rank A k`.

Sources: M. Pătraşcu and E. Viola, "Cell-Probe Lower Bounds for Succinct Partial Sums", SODA (2010),
https://doi.org/10.1137/1.9781611973075.11; M. Pătraşcu, "Succincter", FOCS (2008),
https://doi.org/10.1109/FOCS.2008.83. -/
def IsSuccinctRankStructure (n w r t S : ℕ) (enc : (Fin n → Bool) → Memory S w)
    (query : ℕ → Program S w ℕ) : Prop :=
  S * w ≤ n + r ∧ ∀ (A : Fin n → Bool) (k : ℕ), 1 ≤ k → k ≤ n →
    ((query k).run (enc A)).probes ≤ t ∧ ((query k).run (enc A)).result = rank A k

/-- There is a succinct rank structure for arrays of length `n` with word width `w`, redundancy
`r` and probe budget `t` (`IsSuccinctRankStructure`).

Sources: M. Pătraşcu and E. Viola, "Cell-Probe Lower Bounds for Succinct Partial Sums", SODA (2010),
https://doi.org/10.1137/1.9781611973075.11; M. Pătraşcu, "Succincter", FOCS (2008),
https://doi.org/10.1109/FOCS.2008.83. -/
def HasSuccinctRankStructure (n w r t : ℕ) : Prop :=
  ∃ (S : ℕ) (enc : (Fin n → Bool) → Memory S w) (query : ℕ → Program S w ℕ),
    IsSuccinctRankStructure n w r t S enc query

/-- The **optimal redundancy** `r(n, w, t)`: the least redundancy of a succinct rank structure
for arrays of length `n` with word width `w` and probe budget `t`, in `ℕ∞` (`⊤` when there is
none, for example with `w = 0` and `n ≥ 1`). The question of the sources is this function of the
probe budget `t`.

Sources: M. Pătraşcu and E. Viola, "Cell-Probe Lower Bounds for Succinct Partial Sums", SODA (2010),
https://doi.org/10.1137/1.9781611973075.11; M. Pătraşcu, "Succincter", FOCS (2008),
https://doi.org/10.1109/FOCS.2008.83. -/
noncomputable def optimalRedundancy (n w t : ℕ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasSuccinctRankStructure n w r t), (r : ℕ∞)

/-! ### Rank and select -/

section RankSelect

variable {n : ℕ} (A : Fin n → Bool)

@[simp] theorem rank_zero : rank A 0 = 0 := by simp [rank]

theorem rank_succ (k : ℕ) :
    rank A (k + 1) = rank A k + if h : k < n then (A ⟨k, h⟩).toNat else 0 := by
  simp only [rank, sum_range_succ]

theorem rank_mono : Monotone (rank A) := fun _ _ hkl =>
  sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hkl) fun _ _ _ => Nat.zero_le _

/-- **`Select` is well defined** (derived here): for `1 ≤ x ≤ Rank(n)` there is exactly one
position `k` with `1 ≤ k ≤ n` and `Rank(k - 1) < x ≤ Rank(k)`. -/
theorem existsUnique_isSelectAnswer {x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ rank A n) :
    ∃! k, IsSelectAnswer A x k := by
  classical
  have hex : ∃ k, x ≤ rank A k := ⟨n, hxn⟩
  have hs := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by rw [Nat.find_pos, rank_zero, not_le]; exact hx
  refine ⟨Nat.find hex, ⟨hpos, Nat.find_min' hex hxn,
    not_le.1 (Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)), hs⟩, ?_⟩
  rintro k ⟨-, -, hlt, hle⟩
  refine le_antisymm (le_of_not_gt fun h => ?_) (Nat.find_min' hex hle)
  exact hlt.not_ge (hs.trans (rank_mono A (Nat.le_sub_one_of_lt h)))

end RankSelect

/-! ### Structures -/

/-- **A succinct rank structure occupies at least `n` bits** (derived here): `n ≤ S * w`. The
query results determine every rank, hence the array, so the encoding is injective and
`2 ^ n ≤ (2 ^ w) ^ S`.
In particular the redundancy `r` of `IsSuccinctRankStructure` is the excess over the
information-theoretic minimum of `n` bits. -/
theorem IsSuccinctRankStructure.le_mul {n w r t S : ℕ} {enc : (Fin n → Bool) → Memory S w}
    {query : ℕ → Program S w ℕ} (h : IsSuccinctRankStructure n w r t S enc query) :
    n ≤ S * w := by
  classical
  have hinj : Function.Injective fun (A : Fin n → Bool) (i : Fin S) => (enc A i).toFin := by
    intro A A' he
    have he' : enc A = enc A' := funext fun i => BitVec.toFin_inj.mp (congrFun he i)
    have hrank (k : ℕ) (hk : k ≤ n) : rank A k = rank A' k := by
      rcases k.eq_zero_or_pos with rfl | h0
      · simp
      · rw [← (h.2 A k h0 hk).2, ← (h.2 A' k h0 hk).2, he']
    funext i
    have hs := hrank (i + 1) i.isLt
    rw [rank_succ, rank_succ, hrank i i.isLt.le, Nat.add_left_cancel_iff] at hs
    simp only [i.isLt, ↓reduceDIte, Fin.eta] at hs
    revert hs
    cases A i <;> cases A' i <;> simp
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  rw [← pow_mul, mul_comm] at hcard
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hcard

/-- **More redundancy or more probes never hurt** (derived here): a succinct rank structure with
redundancy `r` and probe budget `t` is one with any `r' ≥ r` and `t' ≥ t`. -/
theorem HasSuccinctRankStructure.mono {n w r r' t t' : ℕ} (h : HasSuccinctRankStructure n w r t)
    (hr : r ≤ r') (ht : t ≤ t') : HasSuccinctRankStructure n w r' t' := by
  obtain ⟨S, enc, query, hS, hq⟩ := h
  exact ⟨S, enc, query, by omega, fun A k hk1 hkn =>
    ⟨(hq A k hk1 hkn).1.trans ht, (hq A k hk1 hkn).2⟩⟩

/-- The optimal redundancy is at most the redundancy of any succinct rank structure. -/
theorem optimalRedundancy_le {n w r t : ℕ} (h : HasSuccinctRankStructure n w r t) :
    optimalRedundancy n w t ≤ r :=
  iInf₂_le r h

/-- The prefix-sum program on one-bit cells: it reads the cells `k - 1, …, 0` and returns `acc`
plus the number of ones among them. -/
def prefixCount (n : ℕ) : (k : ℕ) → k ≤ n → ℕ → Program n 1 ℕ
  | 0, _, acc => .pure acc
  | k + 1, h, acc => .read ⟨k, h⟩ fun b => prefixCount n k (Nat.le_of_succ_le h) (acc + b.toNat)

theorem run_prefixCount (n : ℕ) (mem : Memory n 1) :
    ∀ (k : ℕ) (h : k ≤ n) (acc : ℕ),
      ((prefixCount n k h acc).run mem).probes = k ∧
      ((prefixCount n k h acc).run mem).result =
        acc + ∑ i ∈ range k, if h' : i < n then (mem ⟨i, h'⟩).toNat else 0
  | 0, _, acc => by simp [prefixCount, Program.run]
  | k + 1, h, acc => by
    have ih := run_prefixCount n mem k (Nat.le_of_succ_le h) (acc + (mem ⟨k, h⟩).toNat)
    simp only [prefixCount, Program.run, sum_range_succ, show k < n from h, ↓reduceDIte]
    omega

/-- **Plain storage** (derived here): with one-bit cells, storing the array as it is and summing a
prefix gives a succinct rank structure with redundancy `0` and `n` probes. -/
theorem hasSuccinctRankStructure_plain (n : ℕ) : HasSuccinctRankStructure n 1 0 n := by
  refine ⟨n, fun A i => BitVec.ofBool (A i),
    fun k => if h : k ≤ n then prefixCount n k h 0 else .pure 0, by simp, ?_⟩
  intro A k _ hkn
  simp only [hkn, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := run_prefixCount n (fun i => BitVec.ofBool (A i)) k hkn 0
  refine ⟨by omega, ?_⟩
  rw [h2, zero_add, rank]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **With one-bit cells and `n` probes, the optimal redundancy is `0`** (derived here, from
`hasSuccinctRankStructure_plain`). -/
theorem optimalRedundancy_one_self (n : ℕ) : optimalRedundancy n 1 n = 0 :=
  le_antisymm (by simpa using optimalRedundancy_le (hasSuccinctRankStructure_plain n))
    bot_le

end Cslib.Algorithms.Lean.CellProbe.SuccinctRank
