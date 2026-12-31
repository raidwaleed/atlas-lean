/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Cast.Field

/-!
# Faà di Bruno's formula for Taylor coefficients

For `f g : ℝ → ℝ`, `a : ℝ` and `n : ℕ`, suppose `g` is
`n` times continuously differentiable near `a` and `f` is `n` times continuously differentiable
near `g a`. We express the Taylor coefficient of order `n` of `f ∘ g` at `a` as a sum over
integer partitions of `n`. We group the terms of Mathlib's ordered-partition formula by the
multiset of block sizes and count each group using the Bell recurrence.

The inner product space import supplies the `NormedSpace ℝ ℝ` instance inferred in the original
wanted statement via `RCLike.toInnerProductSpaceReal`.
-/

@[expose] public section

namespace MetaMathlibExt

namespace taylorCoeff_comp_eq_sum_partitions

open Finset OrderedFinpartition

variable {n : ℕ}

/-- The integer partition underlying an ordered finpartition, given by the
multiset of its block sizes. -/
private def toPartition (c : OrderedFinpartition n) : Nat.Partition n where
  parts := univ.val.map c.partSize
  parts_pos := by
    simp only [Multiset.mem_map]
    rintro _ ⟨j, -, rfl⟩
    exact c.partSize_pos j
  parts_sum := by
    change ∑ j, c.partSize j = n
    simpa using Fintype.card_congr c.equivSigma

/-- Extending on the left adds a singleton part. -/
private theorem toPartition_extendLeft_parts (c : OrderedFinpartition n) :
    (toPartition c.extendLeft).parts = 1 ::ₘ (toPartition c).parts := by
  change (univ : Finset (Fin (c.length + 1))).val.map (Fin.cons 1 c.partSize) = _
  rw [Fin.univ_succ]
  simp [toPartition, Function.comp_def]

/-- Extending in the middle grows one part by one. -/
private theorem toPartition_extendMiddle_parts (c : OrderedFinpartition n) (j : Fin c.length) :
    (toPartition (c.extendMiddle j)).parts =
      (c.partSize j + 1) ::ₘ (toPartition c).parts.erase (c.partSize j) := by
  have hj : j ∈ (univ : Finset (Fin c.length)).val := mem_univ j
  change (univ : Finset (Fin c.length)).val.map
    (Function.update c.partSize j (c.partSize j + 1)) = _
  rw [toPartition, ← Multiset.map_erase_of_mem _ _ hj]
  conv_lhs => rw [← Multiset.cons_erase hj, Multiset.map_cons, Function.update_self]
  congr 1
  refine Multiset.map_congr rfl fun k hk => Function.update_of_ne ?_ _ _
  rintro rfl
  exact univ.nodup.notMem_erase hk

/-- Adding one occurrence of a positive part `a` to a multiset: the analogue
of the private Mathlib lemma `Multiset.bell_cons_mul_count`, proved here from
`Multiset.bell_mul_eq`. -/
private theorem bell_cons_mul_count' (m : Multiset ℕ) {a : ℕ} (ha : a ≠ 0) :
    (a ::ₘ m).bell * (a ::ₘ m).count a = (m.sum + a).choose a * m.bell := by
  -- Use the same index set in both factorial products: a missing part contributes 0! = 1.
  let s := (insert a m.toFinset).erase 0
  have haS : a ∈ s := by simp [s, ha]
  have hsub : m.toFinset.erase 0 ⊆ s := erase_subset_erase 0 (subset_insert a _)
  have hm := Multiset.bell_mul_eq m
  have hcons := Multiset.bell_mul_eq (a ::ₘ m)
  rw [prod_subset hsub fun j hj hj' => by
      rw [Multiset.count_eq_zero_of_notMem fun h => hj'
        (mem_erase.2 ⟨ne_of_mem_erase hj, Multiset.mem_toFinset.2 h⟩), Nat.factorial_zero],
    ← mul_prod_erase _ _ haS] at hm
  rw [Multiset.toFinset_cons, ← mul_prod_erase _ _ haS, prod_congr rfl fun j hj => by
    rw [Multiset.count_cons_of_ne (ne_of_mem_erase hj)]] at hcons
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.count_cons_self,
    Nat.factorial_succ] at hcons ⊢
  rw [add_comm a, ← Nat.add_choose_mul_factorial_mul_factorial, ← hm] at hcons
  have hprod : 0 < (m.map fun j => j.factorial).prod := by simp [Nat.factorial_pos]
  have hrest : 0 < ∏ j ∈ s.erase a, (m.count j).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos a) hprod)
    (Nat.mul_pos (Nat.factorial_pos (m.count a)) hrest))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hcons

private theorem cons_eq_iff {a : ℕ} {s t : Multiset ℕ} : a ::ₘ s = t ↔ a ∈ t ∧ s = t.erase a :=
  ⟨by rintro rfl; simp, fun ⟨h, hs⟩ => hs ▸ Multiset.cons_erase h⟩

-- Group the extensions of c with block sizes π by the size a of the block containing
-- the new element. Either it forms a singleton or it joins a block of size a - 1.
private theorem sum_extensions (c : OrderedFinpartition n) (π : Nat.Partition (n + 1)) :
    ∑ o : Option (Fin c.length), (if (toPartition (c.extend o)).parts = π.parts then 1 else 0) =
      ∑ a ∈ π.parts.toFinset,
        ((if a = 1 ∧ (toPartition c).parts = π.parts.erase a then 1 else 0) +
          if (toPartition c).parts = (a - 1) ::ₘ π.parts.erase a then
            (toPartition c).parts.count (a - 1) else 0) := by
  have hleft : ((if 1 ::ₘ (toPartition c).parts = π.parts then 1 else 0) : ℕ) =
      ∑ a ∈ π.parts.toFinset,
        if a = 1 ∧ (toPartition c).parts = π.parts.erase a then 1 else 0 := by
    simp only [cons_eq_iff, ite_and, sum_ite_eq', Multiset.mem_toFinset]
  have hmiddle (j : Fin c.length) : ((if (c.partSize j + 1) ::ₘ
      (toPartition c).parts.erase (c.partSize j) = π.parts then 1 else 0) : ℕ) =
      ∑ a ∈ π.parts.toFinset, if a = c.partSize j + 1 then
        (if (toPartition c).parts = (a - 1) ::ₘ π.parts.erase a then 1 else 0) else 0 := by
    have hj : c.partSize j ∈ (toPartition c).parts := by simp [toPartition]
    have hundo (s : Multiset ℕ) : (toPartition c).parts.erase (c.partSize j) = s ↔
        (toPartition c).parts = c.partSize j ::ₘ s := by
      rw [← Multiset.cons_inj_right (c.partSize j), Multiset.cons_erase hj]
    simp only [sum_ite_eq', cons_eq_iff, hundo, ite_and, Multiset.mem_toFinset, Nat.add_sub_cancel]
  rw [Fintype.sum_option, sum_add_distrib]
  simp only [extend_none, extend_some, toPartition_extendLeft_parts, toPartition_extendMiddle_parts]
  rw [hleft, sum_congr rfl fun j _ => hmiddle j, sum_comm]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  split_ifs with h
  · have ha := π.parts_pos (Multiset.mem_toFinset.1 ha)
    rw [← card_filter, toPartition, Multiset.count_map]
    exact congrArg card (filter_congr fun j _ => by omega)
  · simp

/-- The number of ordered finpartitions with a given underlying integer
partition is the Bell number of its parts. -/
private theorem fiber_card_eq_bell (π : Nat.Partition n) :
    #{c : OrderedFinpartition n | (toPartition c).parts = π.parts} = π.parts.bell := by
  induction n with
  | zero =>
    simp only [Nat.Partition.partition_zero_parts, Multiset.bell_zero, filter_true, card_univ]
    exact Fintype.card_eq_one_iff.2 ⟨default, fun x => Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [Nat.bell_eq_sum_erase, card_filter, ← (extendEquiv n).sum_comp
      fun c => if (toPartition c).parts = π.parts then 1 else 0, Fintype.sum_sigma]
    simp only [extendEquiv_apply, sum_extensions]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have ha := Multiset.mem_toFinset.1 ha
    have hsum := Multiset.sum_erase ha
    rw [π.parts_sum] at hsum
    have hpos {i : ℕ} (hi : i ∈ π.parts.erase a) : 0 < i :=
      π.parts_pos (Multiset.mem_of_mem_erase hi)
    rw [sum_add_distrib]
    rcases (show 1 ≤ a from π.parts_pos ha).eq_or_lt with rfl | ha1
    · have h0 (c : OrderedFinpartition n) : (toPartition c).parts.count 0 = 0 :=
        Multiset.count_eq_zero_of_notMem fun h => ((toPartition c).parts_pos h).ne' rfl
      rw [← ih ⟨π.parts.erase 1, hpos, by omega⟩]
      simp [h0]
    · have hcard := ih ⟨(a - 1) ::ₘ π.parts.erase a, fun hi => by
        rcases Multiset.mem_cons.1 hi with rfl | hi
        · omega
        · exact hpos hi, by rw [Multiset.sum_cons]; omega⟩
      have hb := bell_cons_mul_count' (π.parts.erase a) (a := a - 1) (by omega)
      rw [show (π.parts.erase a).sum + (a - 1) = n by omega] at hb
      simp only [ha1.ne', false_and, ite_false, sum_const_zero, zero_add]
      rw [← hb, ← hcard, card_filter, sum_mul]
      refine sum_congr rfl fun c _ => ?_
      split_ifs with hc <;> simp [hc]

/-- For a partition `π` of `n` and a function `F` into a commutative monoid with
`F i = 1` whenever `1 ≤ i ≤ n` does not occur in `π`, the product of `F` over the distinct
parts of `π` equals the product of `F` over `1 ≤ i ≤ n`. -/
private theorem prod_toFinset_eq_prod_Icc {n : ℕ} (π : Nat.Partition n) {M : Type*}
    [CommMonoid M] (F : ℕ → M) (h : ∀ i ∈ Finset.Icc 1 n, π.parts.count i = 0 → F i = 1) :
    ∏ j ∈ π.parts.toFinset, F j = ∏ i ∈ Finset.Icc 1 n, F i := by
  apply Finset.prod_subset
  · intro j hj
    rw [Finset.mem_Icc]
    have hmem : j ∈ π.parts := Multiset.mem_toFinset.mp hj
    exact ⟨π.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩
  · intro j hj hjnot
    exact h j hj
      (Multiset.count_eq_zero_of_notMem fun hmem => hjnot (Multiset.mem_toFinset.mpr hmem))

private theorem prod_map_eq_prod_Icc (π : Nat.Partition n) {M : Type*} [CommMonoid M]
    (B : ℕ → M) : (π.parts.map B).prod = ∏ i ∈ Icc 1 n, B i ^ π.parts.count i := by
  rw [prod_multiset_map_count]
  exact prod_toFinset_eq_prod_Icc π (fun i => B i ^ π.parts.count i)
    (fun i _ hi => by rw [hi, pow_zero])

/-- Grouping the ordered-partition sum by the underlying integer partition. -/
private theorem ordered_sum_eq_bell_sum (A B : ℕ → ℝ) :
    ∑ c : OrderedFinpartition n, A c.length * ∏ j, B (c.partSize j)
      = ∑ π : Nat.Partition n, (π.parts.bell : ℝ) * A π.parts.card
          * ∏ i ∈ Finset.Icc 1 n, B i ^ π.parts.count i := by
  rw [← sum_fiberwise_of_maps_to (g := toPartition) (t := univ) fun c _ => mem_univ _]
  refine sum_congr rfl fun π _ => ?_
  rw [← fiber_card_eq_bell, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  simp only [← Nat.Partition.ext_iff]
  refine sum_congr rfl fun c hc => ?_
  rw [← (mem_filter.1 hc).2, ← prod_map_eq_prod_Icc, toPartition, Multiset.card_map,
    card_val, card_univ, Fintype.card_fin, Multiset.map_map]
  rfl

private theorem bell_mul_prod_Icc (π : Nat.Partition n) :
    π.parts.bell * (∏ i ∈ Icc 1 n, i.factorial ^ π.parts.count i) *
      ∏ i ∈ Icc 1 n, (π.parts.count i).factorial = n.factorial := by
  have h := Multiset.bell_mul_eq π.parts
  rwa [erase_eq_of_notMem fun h0 => (π.parts_pos (Multiset.mem_toFinset.1 h0)).ne' rfl,
    prod_map_eq_prod_Icc, prod_toFinset_eq_prod_Icc π (fun i => (π.parts.count i).factorial)
      fun i _ hi => by rw [hi, Nat.factorial_zero], π.parts_sum] at h

end taylorCoeff_comp_eq_sum_partitions

/-- **Faà di Bruno's formula for Taylor coefficients.** Let $f, g : \mathbb{R} \to \mathbb{R}$,
let $a \in \mathbb{R}$ and let $n$ be a natural number. Suppose that $g$ is $n$ times continuously
differentiable on a neighbourhood of $a$ and that $f$ is $n$ times continuously differentiable on a
neighbourhood of $g(a)$. For a partition $\pi$ of $n$, let $m_i(\pi)$ be the number of parts of
$\pi$ equal to $i$, and let $\ell(\pi) = m_1(\pi) + \cdots + m_n(\pi)$ be its number of parts. Then
$$\frac{(f \circ g)^{(n)}(a)}{n!} = \sum_{\pi} \frac{\ell(\pi)!}{\prod_{i=1}^{n} m_i(\pi)!} \cdot
\frac{f^{(\ell(\pi))}(g(a))}{\ell(\pi)!} \cdot
\prod_{i=1}^{n} \Bigl(\frac{g^{(i)}(a)}{i!}\Bigr)^{m_i(\pi)},$$
where the sum runs over all partitions $\pi$ of $n$.

Source: Serge Iovleff, *About Some Nested Sums of Reciprocal Squared Numbers*, INTEGERS 26
(2026), Article A114, Corollary 1 (quoted as Corollary 4 from the paper's reference [8]). -/
public theorem taylorCoeff_comp_eq_sum_partitions (f g : ℝ → ℝ) (a : ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ n f (g a)) (hg : ContDiffAt ℝ n g a) :
    iteratedDeriv n (f ∘ g) a / n.factorial =
      ∑ π : Nat.Partition n,
        ((π.parts.card.factorial : ℝ) /
            ∏ i ∈ Finset.Icc 1 n, ((π.parts.count i).factorial : ℝ)) *
          (iteratedDeriv π.parts.card f (g a) / π.parts.card.factorial) *
          ∏ i ∈ Finset.Icc 1 n, (iteratedDeriv i g a / i.factorial) ^ π.parts.count i := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hf hg le_rfl,
    taylorCoeff_comp_eq_sum_partitions.ordered_sum_eq_bell_sum
      (fun k => iteratedDeriv k f (g a)) (fun i => iteratedDeriv i g a), Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hbell : (_ : ℝ) = _ :=
    congrArg Nat.cast (taylorCoeff_comp_eq_sum_partitions.bell_mul_prod_Icc π)
  push_cast at hbell
  simp only [div_pow, Finset.prod_div_distrib]
  field_simp
  rw [← hbell]
  ring

end MetaMathlibExt
