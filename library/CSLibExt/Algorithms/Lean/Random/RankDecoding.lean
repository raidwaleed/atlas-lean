/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Order.Interval.Finset.Nat

/-!
# Exact sampling by integer rank decoding in a binary probability tree

Fix a depth `d` and natural-number masses `m w` on binary strings `w` (lists of bits, `false`
for `0` and `true` for `1`) with `m w = m (w ++ [false]) + m (w ++ [true])` whenever `w` has
length less than `d`. The rank decoder sends a rank `ρ < m []` to a string of length `d` by
walking down from the root: at node `w` with residual rank `ρ` it goes to `w ++ [false]` if
`ρ < m (w ++ [false])`, and otherwise to `w ++ [true]` with residual rank `ρ - m (w ++ [false])`.

## Main definitions

* `rankDecode m n w ρ`: the walk of `n` steps from node `w` with residual rank `ρ`; the decoder
  of a depth-`d` tree is `rankDecode m d [] ρ`.
* `rankDecodeTrace m n w ρ`: the same walk, returning its end node together with the list of the
  strings at which it reads a mass.

## Main statements

* `length_rankDecode`: the walk of `n` steps from `w` ends at a string of length `w.length + n`.
* `card_rankDecode_eq`: every leaf `w` of length `d` is the output of exactly `m w` ranks
  `ρ < m []`.
* `uniformFinset_map_rankDecode`: if `m [] ≠ 0`, decoding a uniform rank in `{0, …, m [] - 1}`
  outputs each leaf `w` of length `d` with probability `m w / m []`.
* `uniformFintype_map_rankDecode`: if `m [] = 2 ^ k`, decoding the rank
  `∑ i, b i * 2 ^ i` of `k` independent fair bits `b` (with `true` as `1`) outputs each leaf `w`
  of length `d` with probability `m w / 2 ^ k`.
* `rankDecode_pos`: every rank `ρ < m []` reaches a leaf of positive mass.
* `rankDecode_congr`: for a fixed rank, the output is determined by the `d` masses that the
  walk reads, one at the left child of each node from which it takes a step.
* `rankDecodeTrace_fst`, `length_rankDecodeTrace_snd`, `getElem?_rankDecodeTrace_snd`,
  `rankDecodeTrace_congr`: the traced walk ends where `rankDecode` does, reads `n` masses, the
  entry `i` being the left child of the node from which it takes step `i`, and, for a fixed
  start node, number of steps and rank, is determined by the masses it reads.
* `rankDecode_exact_sampling`: for the decoder of depth `d`, the counting and both law
  statements, and, for each rank `ρ < m []`, the length of its output, the positivity of its
  mass and the statements on its traced walk.

## Implementation notes

* Masses are given on all lists of bits; the additivity hypothesis only concerns strings of
  length less than `d`, and the decoder of depth `d` reads `m` only at strings of length at most
  `d`, so the values on longer strings play no role.
* The decoder is defined for every rank. `length_rankDecode`, `rankDecode_congr` and the
  statements on `rankDecodeTrace` hold for every rank; the counting, law and positivity
  statements concern ranks `ρ < m []` only, and the counting statement counts ranks in
  `Finset.range (m [])`. `rankDecode_exact_sampling` states its parts on a single rank for ranks
  `ρ < m []` only.
* Each of the `d` steps reads one mass, that of the left child of the current node, which depends on
  the earlier steps; `rankDecodeTrace` records the strings of these masses, and `rankDecode_congr`
  and `rankDecodeTrace_congr` state that, for a fixed rank, these `d` masses determine the output.
  The recorded list gives the number of mass queries; no other cost is modelled.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006 (not read; unverified).
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.Sampling

/-- **Rank decoder.** For masses `m` on lists of bits, `rankDecode m n w ρ` walks `n` steps
down from the node `w` with residual rank `ρ`: at node `v` with residual rank `r` it goes to
`v ++ [false]` with residual rank `r` if `r < m (v ++ [false])`, and otherwise to `v ++ [true]`
with residual rank `r - m (v ++ [false])` (truncated subtraction, here applied only when
`r ≥ m (v ++ [false])`). It returns the node reached after `n` steps.

The rank decoder of a tree of depth `d` is `rankDecode m d [] ρ`, which starts at the root (the
empty string). The definition applies to every rank. The separate length, congruence and trace
statements below hold for every rank; the counting, law and positivity statements, and the parts
of `rankDecode_exact_sampling` on a single rank, concern ranks `ρ < m []`. -/
def rankDecode (m : List Bool → ℕ) : ℕ → List Bool → ℕ → List Bool
  | 0, w, _ => w
  | n + 1, w, ρ =>
    if ρ < m (w ++ [false]) then rankDecode m n (w ++ [false]) ρ
    else rankDecode m n (w ++ [true]) (ρ - m (w ++ [false]))

/-- **Length of the decoder's output.** For any masses `m`, node `w` and rank `ρ`, the walk of
`n` steps from `w` ends at a string of length `w.length + n`.

In particular, the decoder `rankDecode m d [] ρ` returns a string of length `d`. -/
theorem length_rankDecode (m : List Bool → ℕ) (n : ℕ) (w : List Bool) (ρ : ℕ) :
    (rankDecode m n w ρ).length = w.length + n := by
  induction n generalizing w ρ with
  | zero => rfl
  | succ n ih =>
    simp only [rankDecode]
    split_ifs <;> simp [ih] <;> omega

-- The walk from `w` only extends `w`.
private theorem prefix_rankDecode (m : List Bool → ℕ) (n : ℕ) (w : List Bool) (ρ : ℕ) :
    w <+: rankDecode m n w ρ := by
  induction n generalizing w ρ with
  | zero => exact List.prefix_refl w
  | succ n ih =>
    simp only [rankDecode]
    split_ifs
    · exact (List.prefix_append w [false]).trans (ih _ _)
    · exact (List.prefix_append w [true]).trans (ih _ _)

-- A walk that starts at the child `w ++ [c]` never ends below the other child `w ++ [b]`.
private theorem rankDecode_ne_of_ne (m : List Bool → ℕ) (n : ℕ) (w u : List Bool) (ρ : ℕ)
    {b c : Bool} (hbc : b ≠ c) : rankDecode m n (w ++ [c]) ρ ≠ w ++ b :: u := by
  intro h
  have hp := prefix_rankDecode m n (w ++ [c]) ρ
  rw [h, List.prefix_append_right_inj, List.cons_prefix_cons] at hp
  exact hbc hp.1.symm

-- The counting statement for the walk from an arbitrary node `w`.
private theorem card_rankDecode_aux (m : List Bool → ℕ) (n : ℕ) (w u : List Bool)
    (hm : ∀ v : List Bool, v.length < w.length + n → m v = m (v ++ [false]) + m (v ++ [true]))
    (hu : u.length = n) :
    ((Finset.range (m w)).filter (fun ρ => rankDecode m n w ρ = w ++ u)).card = m (w ++ u) := by
  induction n generalizing w u with
  | zero =>
    rw [List.length_eq_zero_iff.mp hu, List.append_nil]
    simp [rankDecode]
  | succ n ih =>
    obtain ⟨b, u, rfl⟩ : ∃ b u', u = b :: u' := List.exists_cons_of_length_eq_add_one hu
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
    have hm' (c : Bool) :
        ∀ v : List Bool, v.length < (w ++ [c]).length + n →
          m v = m (v ++ [false]) + m (v ++ [true]) := fun v hv =>
      hm v (by simp only [List.length_append, List.length_singleton] at hv; omega)
    have hsplit := hm w (by omega)
    rw [hsplit, Finset.range_add_eq_union, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (by
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at hx hx'
        omega)), Finset.filter_map, Finset.card_map]
    have hl : (Finset.range (m (w ++ [false]))).filter
          (fun ρ => rankDecode m (n + 1) w ρ = w ++ b :: u) =
        (Finset.range (m (w ++ [false]))).filter
          (fun ρ => rankDecode m n (w ++ [false]) ρ = w ++ b :: u) :=
      Finset.filter_congr fun ρ hρ => by
        rw [Finset.mem_range] at hρ
        simp [rankDecode, hρ]
    have hr : (Finset.range (m (w ++ [true]))).filter
          ((fun ρ => rankDecode m (n + 1) w ρ = w ++ b :: u) ∘
            addLeftEmbedding (m (w ++ [false]))) =
        (Finset.range (m (w ++ [true]))).filter
          (fun ρ => rankDecode m n (w ++ [true]) ρ = w ++ b :: u) :=
      Finset.filter_congr fun ρ _ => by
        have hρ : ¬ m (w ++ [false]) + ρ < m (w ++ [false]) := by omega
        simp [rankDecode, hρ]
    rw [hl, hr]
    have happ (c : Bool) : w ++ c :: u = (w ++ [c]) ++ u := by simp
    have hz (b c : Bool) (hbc : b ≠ c) :
        ((Finset.range (m (w ++ [c]))).filter
          (fun ρ => rankDecode m n (w ++ [c]) ρ = w ++ b :: u)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun ρ _ => rankDecode_ne_of_ne m n w u ρ hbc
    cases b with
    | false =>
      rw [hz false true (by decide), add_zero, happ, ih (w ++ [false]) u (hm' false) hu]
    | true =>
      rw [hz true false (by decide), zero_add, happ, ih (w ++ [true]) u (hm' true) hu]

/-- **Number of ranks decoded to a leaf.** Let `d ∈ ℕ` and let `m` assign a
natural-number mass to every list of bits, with `m v = m (v ++ [false]) + m (v ++ [true])`
for every `v` of length less than `d`. Then for every string `w` of length `d`, exactly `m w`
ranks `ρ < m []` are decoded to `w` by `rankDecode m d [] ρ`.

When `m [] = 0` there is no rank, and both sides are `0`. -/
theorem card_rankDecode_eq (m : List Bool → ℕ) (d : ℕ)
    (hm : ∀ v : List Bool, v.length < d → m v = m (v ++ [false]) + m (v ++ [true]))
    (w : List Bool) (hw : w.length = d) :
    ((Finset.range (m [])).filter (fun ρ => rankDecode m d [] ρ = w)).card = m w :=
  card_rankDecode_aux m d [] w (by simpa using hm) hw

/-- **Law of a decoded uniform rank.** Let `d ∈ ℕ` and let `m` assign a
natural-number mass to every list of bits, with `m v = m (v ++ [false]) + m (v ++ [true])`
for every `v` of length less than `d`, and `m [] ≠ 0`. Decoding a uniformly random rank in
`{0, …, m [] - 1}` with `rankDecode m d []` outputs each string `w` of length `d` with
probability `m w / m []` (in `ℝ≥0∞`).

The hypothesis `m [] ≠ 0` makes `{0, …, m [] - 1}` nonempty, so that the uniform distribution on
it exists. -/
theorem uniformFinset_map_rankDecode (m : List Bool → ℕ) (d : ℕ)
    (hm : ∀ v : List Bool, v.length < d → m v = m (v ++ [false]) + m (v ++ [true]))
    (h0 : m [] ≠ 0) (w : List Bool) (hw : w.length = d) :
    (PMF.uniformFinset (Finset.range (m [])) (Finset.nonempty_range_iff.mpr h0)).map
        (rankDecode m d []) w = (m w : ℝ≥0∞) / m [] := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.range (m [])) (fun ρ hρ => by simp [hρ])]
  simp only [PMF.uniformFinset_apply, Finset.card_range]
  rw [Finset.sum_congr rfl (g := fun ρ => if rankDecode m d [] ρ = w then ((m [] : ℕ) : ℝ≥0∞)⁻¹
    else 0) (fun ρ hρ => by simp [hρ, eq_comm]), Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul, card_rankDecode_eq m d hm w hw, div_eq_mul_inv]

-- The rank of `k` bits, least significant first, as an equivalence onto `Fin (2 ^ k)`.
private def bitsEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

private theorem bitsEquiv_val (k : ℕ) (b : Fin k → Bool) :
    (bitsEquiv k b : ℕ) = ∑ i, (b i).toNat * 2 ^ (i : ℕ) := by
  simp only [bitsEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases b i <;> rfl

/-- **Law of decoded fair bits.** Let `d, k ∈ ℕ` and let `m` assign a natural-number mass to every
list of bits, with `m v = m (v ++ [false]) + m (v ++ [true])` for every `v` of length less than `d`,
and `m [] = 2 ^ k`. Read `k` independent fair bits, that is, a uniformly random `b : Fin k → Bool`,
as the rank `∑ i, b i * 2 ^ i < 2 ^ k`, with `true` as `1`: the bit `b i` has weight `2 ^ i`, and
for `k = 0` the rank is `0`. Decoding this rank with `rankDecode m d []` outputs each string `w` of
length `d` with probability `m w / 2 ^ k` (in `ℝ≥0∞`). -/
theorem uniformFintype_map_rankDecode (m : List Bool → ℕ) (d k : ℕ)
    (hm : ∀ v : List Bool, v.length < d → m v = m (v ++ [false]) + m (v ++ [true]))
    (hk : m [] = 2 ^ k) (w : List Bool) (hw : w.length = d) :
    (PMF.uniformFintype (Fin k → Bool)).map
        (fun b => rankDecode m d [] (∑ i : Fin k, (b i).toNat * 2 ^ (i : ℕ))) w =
      (m w : ℝ≥0∞) / 2 ^ k := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.sum_congr rfl (g := fun b : Fin k → Bool =>
      if rankDecode m d [] (∑ i : Fin k, (b i).toNat * 2 ^ (i : ℕ)) = w then
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ else 0) (fun b _ => by simp [eq_comm]),
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← card_rankDecode_eq m d hm w hw, hk, div_eq_mul_inv]
  push_cast
  congr 2
  · refine Finset.card_bij
      (fun (b : Fin k → Bool) _ => ∑ i : Fin k, (b i).toNat * 2 ^ (i : ℕ)) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_filter, Finset.mem_range, ← bitsEquiv_val]
      exact ⟨(bitsEquiv k b).isLt, by rw [bitsEquiv_val]; exact hb⟩
    · intro b _ c _ h
      simp only [← bitsEquiv_val] at h
      exact (bitsEquiv k).injective (Fin.ext h)
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_range] at hρ
      refine ⟨(bitsEquiv k).symm ⟨ρ, hρ.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← bitsEquiv_val,
          Equiv.apply_symm_apply]
        exact hρ.2
      · simp only [← bitsEquiv_val, Equiv.apply_symm_apply]

/-- **Mass of the leaf reached by a rank.** Let `d ∈ ℕ` and let `m` assign a
natural-number mass to every list of bits, with `m v = m (v ++ [false]) + m (v ++ [true])`
for every `v` of length less than `d`. Then every rank `ρ < m []` is decoded by
`rankDecode m d []` to a string of positive mass. -/
theorem rankDecode_pos (m : List Bool → ℕ) (d : ℕ)
    (hm : ∀ v : List Bool, v.length < d → m v = m (v ++ [false]) + m (v ++ [true]))
    {ρ : ℕ} (hρ : ρ < m []) : 0 < m (rankDecode m d [] ρ) := by
  rw [← card_rankDecode_eq m d hm _ (by simp [length_rankDecode])]
  exact Finset.card_pos.mpr ⟨ρ, by simp [hρ]⟩

-- For a fixed rank, the walk of `n` steps from `w` is determined by the masses of the left
-- children of the nodes from which it takes a step.
private theorem rankDecode_congr_aux (m m' : List Bool → ℕ) (n : ℕ) (w : List Bool) (ρ : ℕ)
    (h : ∀ i < n, m' ((rankDecode m n w ρ).take (w.length + i) ++ [false]) =
      m ((rankDecode m n w ρ).take (w.length + i) ++ [false])) :
    rankDecode m' n w ρ = rankDecode m n w ρ := by
  induction n generalizing w ρ with
  | zero => rfl
  | succ n ih =>
    have htake : (rankDecode m (n + 1) w ρ).take w.length = w :=
      (List.prefix_iff_eq_take.mp (prefix_rankDecode m (n + 1) w ρ)).symm
    have heq : m' (w ++ [false]) = m (w ++ [false]) := by
      simpa [htake] using h 0 (by omega)
    by_cases hc : ρ < m (w ++ [false])
    · have e : rankDecode m (n + 1) w ρ = rankDecode m n (w ++ [false]) ρ := by
        simp [rankDecode, hc]
      have e' : rankDecode m' (n + 1) w ρ = rankDecode m' n (w ++ [false]) ρ := by
        simp [rankDecode, heq, hc]
      rw [e, e']
      refine ih _ _ fun i hi => ?_
      have := h (i + 1) (by omega)
      rwa [e, show w.length + (i + 1) = (w ++ [false]).length + i by simp; omega] at this
    · have e : rankDecode m (n + 1) w ρ =
          rankDecode m n (w ++ [true]) (ρ - m (w ++ [false])) := by
        simp [rankDecode, hc]
      have e' : rankDecode m' (n + 1) w ρ =
          rankDecode m' n (w ++ [true]) (ρ - m (w ++ [false])) := by
        simp [rankDecode, heq, hc]
      rw [e, e']
      refine ih _ _ fun i hi => ?_
      have := h (i + 1) (by omega)
      rwa [e, show w.length + (i + 1) = (w ++ [true]).length + i by simp; omega] at this

/-- **Masses read by the decoder.** For any masses `m` and `m'` on lists of
bits, any depth `d` and any rank `ρ`, let `v` be the output `rankDecode m d [] ρ`. If `m'`
agrees with `m` at the `d` strings `v.take i ++ [false]` for `i < d`, then
`rankDecode m' d [] ρ = v`. No additivity is assumed.

These strings are the left children of the nodes from which the walk takes a step, each chosen
according to the earlier steps, so the output depends on `m` only through these `d` masses. -/
theorem rankDecode_congr (m m' : List Bool → ℕ) (d ρ : ℕ)
    (h : ∀ i < d, m' ((rankDecode m d [] ρ).take i ++ [false]) =
      m ((rankDecode m d [] ρ).take i ++ [false])) :
    rankDecode m' d [] ρ = rankDecode m d [] ρ :=
  rankDecode_congr_aux m m' d [] ρ (by simpa using h)

/-- **Rank decoder with its mass queries.** For masses `m` on lists of bits,
`rankDecodeTrace m n w ρ` walks `n` steps down from the node `w` with residual rank `ρ` by the
rule of `rankDecode`, and returns the node reached together with the list of the strings
`v ++ [false]`, one for each node `v` from which the walk takes a step, in the order of the
steps.

The list records the mass queries of the walk: at node `v` the walk compares its residual rank
with the mass of `v ++ [false]`, a string chosen according to the earlier steps. The recorded
list gives the number of mass queries; no other cost is modelled. -/
def rankDecodeTrace (m : List Bool → ℕ) : ℕ → List Bool → ℕ → List Bool × List (List Bool)
  | 0, w, _ => (w, [])
  | n + 1, w, ρ =>
    let r := if ρ < m (w ++ [false]) then rankDecodeTrace m n (w ++ [false]) ρ
      else rankDecodeTrace m n (w ++ [true]) (ρ - m (w ++ [false]))
    (r.1, (w ++ [false]) :: r.2)

private theorem rankDecode_succ_of_lt {m : List Bool → ℕ} {n : ℕ} {w : List Bool} {ρ : ℕ}
    (hc : ρ < m (w ++ [false])) : rankDecode m (n + 1) w ρ = rankDecode m n (w ++ [false]) ρ := by
  simp [rankDecode, hc]

private theorem rankDecode_succ_of_not_lt {m : List Bool → ℕ} {n : ℕ} {w : List Bool} {ρ : ℕ}
    (hc : ¬ ρ < m (w ++ [false])) :
    rankDecode m (n + 1) w ρ = rankDecode m n (w ++ [true]) (ρ - m (w ++ [false])) := by
  simp [rankDecode, hc]

private theorem rankDecodeTrace_succ_of_lt {m : List Bool → ℕ} {n : ℕ} {w : List Bool} {ρ : ℕ}
    (hc : ρ < m (w ++ [false])) : rankDecodeTrace m (n + 1) w ρ =
      ((rankDecodeTrace m n (w ++ [false]) ρ).1,
        (w ++ [false]) :: (rankDecodeTrace m n (w ++ [false]) ρ).2) := by
  simp [rankDecodeTrace, hc]

private theorem rankDecodeTrace_succ_of_not_lt {m : List Bool → ℕ} {n : ℕ} {w : List Bool}
    {ρ : ℕ} (hc : ¬ ρ < m (w ++ [false])) : rankDecodeTrace m (n + 1) w ρ =
      ((rankDecodeTrace m n (w ++ [true]) (ρ - m (w ++ [false]))).1,
        (w ++ [false]) :: (rankDecodeTrace m n (w ++ [true]) (ρ - m (w ++ [false]))).2) := by
  simp [rankDecodeTrace, hc]

/-- **End node of the traced walk.** For any masses `m`, number of steps `n`, node `w` and rank
`ρ`, the first component of `rankDecodeTrace m n w ρ` is `rankDecode m n w ρ`. -/
theorem rankDecodeTrace_fst (m : List Bool → ℕ) (n : ℕ) (w : List Bool) (ρ : ℕ) :
    (rankDecodeTrace m n w ρ).1 = rankDecode m n w ρ := by
  induction n generalizing w ρ with
  | zero => rfl
  | succ n ih =>
    by_cases hc : ρ < m (w ++ [false])
    · rw [rankDecodeTrace_succ_of_lt hc, rankDecode_succ_of_lt hc, ih]
    · rw [rankDecodeTrace_succ_of_not_lt hc, rankDecode_succ_of_not_lt hc, ih]

/-- **Number of mass queries of the traced walk.** For any masses `m`, number of steps `n`, node
`w` and rank `ρ`, the list of strings recorded by `rankDecodeTrace m n w ρ` has length `n`. -/
theorem length_rankDecodeTrace_snd (m : List Bool → ℕ) (n : ℕ) (w : List Bool) (ρ : ℕ) :
    (rankDecodeTrace m n w ρ).2.length = n := by
  induction n generalizing w ρ with
  | zero => rfl
  | succ n ih =>
    by_cases hc : ρ < m (w ++ [false])
    · rw [rankDecodeTrace_succ_of_lt hc, List.length_cons, ih]
    · rw [rankDecodeTrace_succ_of_not_lt hc, List.length_cons, ih]

/-- **Strings recorded by the traced walk.** For any masses `m`, number of steps `n`, node `w`,
rank `ρ` and `i < n`, the entry `i` of the list recorded by `rankDecodeTrace m n w ρ` is
`(rankDecode m n w ρ).take (w.length + i) ++ [false]`.

This string is the left child of the node from which the walk takes its step `i`, counting the
steps from `0`. -/
theorem getElem?_rankDecodeTrace_snd (m : List Bool → ℕ) (n : ℕ) (w : List Bool) (ρ : ℕ)
    {i : ℕ} (hi : i < n) :
    (rankDecodeTrace m n w ρ).2[i]? =
      some ((rankDecode m n w ρ).take (w.length + i) ++ [false]) := by
  induction n generalizing w ρ i with
  | zero => omega
  | succ n ih =>
    have htake : (rankDecode m (n + 1) w ρ).take w.length = w :=
      (List.prefix_iff_eq_take.mp (prefix_rankDecode m (n + 1) w ρ)).symm
    cases i with
    | zero =>
      by_cases hc : ρ < m (w ++ [false])
      · rw [rankDecodeTrace_succ_of_lt hc]
        simp [htake]
      · rw [rankDecodeTrace_succ_of_not_lt hc]
        simp [htake]
    | succ j =>
      by_cases hc : ρ < m (w ++ [false])
      · rw [rankDecodeTrace_succ_of_lt hc, rankDecode_succ_of_lt hc, List.getElem?_cons_succ,
          ih _ _ (by omega), show (w ++ [false]).length + j = w.length + (j + 1) by simp; omega]
      · rw [rankDecodeTrace_succ_of_not_lt hc, rankDecode_succ_of_not_lt hc,
          List.getElem?_cons_succ, ih _ _ (by omega),
          show (w ++ [true]).length + j = w.length + (j + 1) by simp; omega]

/-- **Congruence of the traced walk.** For any masses `m` and `m'` on lists of
bits, number of steps `n`, node `w` and rank `ρ`, if `m'` agrees with `m` at every string
recorded by `rankDecodeTrace m n w ρ`, then `rankDecodeTrace m' n w ρ = rankDecodeTrace m n w ρ`.
No additivity is assumed. -/
theorem rankDecodeTrace_congr (m m' : List Bool → ℕ) (n : ℕ) (w : List Bool) (ρ : ℕ)
    (h : ∀ v ∈ (rankDecodeTrace m n w ρ).2, m' v = m v) :
    rankDecodeTrace m' n w ρ = rankDecodeTrace m n w ρ := by
  induction n generalizing w ρ with
  | zero => rfl
  | succ n ih =>
    by_cases hc : ρ < m (w ++ [false])
    · rw [rankDecodeTrace_succ_of_lt hc] at h ⊢
      have heq : m' (w ++ [false]) = m (w ++ [false]) := h _ (by simp)
      rw [rankDecodeTrace_succ_of_lt (m := m') (by rwa [heq]),
        ih _ _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    · rw [rankDecodeTrace_succ_of_not_lt hc] at h ⊢
      have heq : m' (w ++ [false]) = m (w ++ [false]) := h _ (by simp)
      rw [rankDecodeTrace_succ_of_not_lt (m := m') (by rwa [heq]), heq,
        ih _ _ (fun v hv => h v (List.mem_cons_of_mem _ hv))]

/-- **Exact sampling by integer rank decoding in a binary mass tree.** Let `d ∈ ℕ` and let `m`
assign a natural-number mass to every list of bits, with
`m v = m (v ++ [false]) + m (v ++ [true])` for every `v` of length less than `d`. Then the
decoder `rankDecode m d []` has the following six properties.
1. For every rank `ρ < m []`, its output has length `d`.
2. For every string `w` of length `d`, exactly `m w` ranks `ρ < m []` are decoded to `w`.
3. If `m [] ≠ 0`, decoding a uniformly random rank in `{0, …, m [] - 1}` outputs each string `w`
   of length `d` with probability `m w / m []` (in `ℝ≥0∞`).
4. For every `k ∈ ℕ` with `m [] = 2 ^ k`, decoding the rank `∑ i, b i * 2 ^ i` of `k`
   independent fair bits (a uniformly random `b : Fin k → Bool`, with `true` as `1`: the bit
   `b i` has weight `2 ^ i`, and for `k = 0` the rank is `0`) outputs each string `w` of length
   `d` with probability `m w / 2 ^ k` (in `ℝ≥0∞`).
5. Every rank `ρ < m []` is decoded to a string of positive mass.
6. For every rank `ρ < m []`, the first component of `rankDecodeTrace m d [] ρ` is
   `rankDecode m d [] ρ`; its list of recorded strings has length `d`; the entry `i` of this
   list, for `i < d`, is `(rankDecode m d [] ρ).take i ++ [false]`; and for all masses `m'` on
   lists of bits that agree with `m` at every recorded string,
   `rankDecodeTrace m' d [] ρ = rankDecodeTrace m d [] ρ`.

Part 6 states that the decoder makes `d` adaptive mass queries: the recorded strings are the
left children of the nodes from which the walk takes a step, each chosen according to the
earlier steps, and the walk depends on `m` only through their masses. The recorded list gives
the number of mass queries; no other cost is modelled. -/
theorem rankDecode_exact_sampling (m : List Bool → ℕ) (d : ℕ)
    (hm : ∀ v : List Bool, v.length < d → m v = m (v ++ [false]) + m (v ++ [true])) :
    (∀ ρ < m [], (rankDecode m d [] ρ).length = d) ∧
    (∀ w : List Bool, w.length = d →
      ((Finset.range (m [])).filter (fun ρ => rankDecode m d [] ρ = w)).card = m w) ∧
    (∀ (h0 : m [] ≠ 0) (w : List Bool), w.length = d →
      (PMF.uniformFinset (Finset.range (m [])) (Finset.nonempty_range_iff.mpr h0)).map
        (rankDecode m d []) w = (m w : ℝ≥0∞) / m []) ∧
    (∀ k : ℕ, m [] = 2 ^ k → ∀ w : List Bool, w.length = d →
      (PMF.uniformFintype (Fin k → Bool)).map
          (fun b => rankDecode m d [] (∑ i : Fin k, (b i).toNat * 2 ^ (i : ℕ))) w =
        (m w : ℝ≥0∞) / 2 ^ k) ∧
    (∀ ρ < m [], 0 < m (rankDecode m d [] ρ)) ∧
    (∀ ρ < m [], (rankDecodeTrace m d [] ρ).1 = rankDecode m d [] ρ ∧
      (rankDecodeTrace m d [] ρ).2.length = d ∧
      (∀ i < d, (rankDecodeTrace m d [] ρ).2[i]? =
        some ((rankDecode m d [] ρ).take i ++ [false])) ∧
      ∀ m' : List Bool → ℕ, (∀ v ∈ (rankDecodeTrace m d [] ρ).2, m' v = m v) →
        rankDecodeTrace m' d [] ρ = rankDecodeTrace m d [] ρ) :=
  ⟨fun ρ _ => by simpa using length_rankDecode m d [] ρ,
    fun w hw => card_rankDecode_eq m d hm w hw,
    fun h0 w hw => uniformFinset_map_rankDecode m d hm h0 w hw,
    fun k hk w hw => uniformFintype_map_rankDecode m d k hm hk w hw,
    fun _ hρ => rankDecode_pos m d hm hρ,
    fun ρ _ => ⟨rankDecodeTrace_fst m d [] ρ, length_rankDecodeTrace_snd m d [] ρ,
      fun i hi => by simpa using getElem?_rankDecodeTrace_snd m d [] ρ hi,
      fun m' h => rankDecodeTrace_congr m m' d [] ρ h⟩⟩

end Cslib.Algorithms.Lean.Sampling
