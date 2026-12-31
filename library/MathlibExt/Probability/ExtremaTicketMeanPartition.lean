/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Partition-valued mean gaps behind extrema tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan repeats independent randomized decisions. At every cutoff this model
takes both extreme outcomes of two independent but not necessarily identical sources.
-/

@[expose] public section
namespace MathlibExt.Probability.ExtremaTicketMeanPartition
open Finset

/-- **Minimum and maximum cumulative readings for two unnamed independent donors.**
At a cut with donor probabilities $p,q$ the chance both observations are
below the cut is $pq$, and the chance at least one is below is $p+q-pq$.
For donor laws on the nonnegative integers with finite means, of bounded support or not,
the difference of donor means is the sum over consecutive cuts of the cumulative
differences in the opposite donor order; this is `mean_gap` below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan combines independent randomized trials. At each threshold we use two
possibly different trials and observe both extreme order statistics. -/
noncomputable def ticket (p q : ℝ) := (p*q,p+q-p*q)

-- Exchange the two nonnegative summations over `k < n`: the mean is the sum of the tails.
private theorem hasSum_tail {p : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ p n) (unit : HasSum p 1)
    (mean : Summable fun n : ℕ ↦ n * p n) :
    HasSum (fun k ↦ 1 - ∑ n ∈ range (k + 1), p n) (∑' n : ℕ, n * p n) := by
  let cell : ℕ × ℕ → ℝ := fun z ↦ if z.2 < z.1 then p z.1 else 0
  have row (n : ℕ) : HasSum (fun k ↦ cell (n, k)) (n * p n) := by
    have h : HasSum (fun k ↦ cell (n, k)) (∑ k ∈ range n, cell (n, k)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right (mem_range.not.mp hk)
    have e : ∑ k ∈ range n, cell (n, k) = n * p n := calc
      _ = ∑ k ∈ range n, p n := sum_congr rfl fun k hk ↦ ite_eq_left (mem_range.mp hk)
      _ = _ := by simp
    rwa [e] at h
  have column (k : ℕ) : HasSum (fun n ↦ cell (n, k)) (1 - ∑ n ∈ range (k + 1), p n) := by
    have h : HasSum (fun n ↦ if n < k + 1 then p n else 0)
        (∑ n ∈ range (k + 1), if n < k + 1 then p n else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ ite_eq_right (mem_range.not.mp hn)
    have e : ∑ n ∈ range (k + 1), (if n < k + 1 then p n else 0) = ∑ n ∈ range (k + 1), p n :=
      sum_congr rfl fun n hn ↦ ite_eq_left (mem_range.mp hn)
    have split : (fun n ↦ cell (n, k)) = fun n ↦ p n - if n < k + 1 then p n else 0 := by
      funext n; dsimp only [cell]; split_ifs <;> first | omega | simp
    rw [split, ← e]; exact unit.sub h
  have low (z : ℕ × ℕ) : 0 ≤ cell z := by dsimp only [cell]; split_ifs <;> simp [nonneg]
  have cells : Summable cell := (summable_prod_of_nonneg low).mpr
    ⟨fun n ↦ (row n).summable, by simpa only [fun n ↦ (row n).tsum_eq] using mean⟩
  have total : HasSum cell (∑' n : ℕ, n * p n) := by
    rw [(cells.hasSum.prod_fiberwise row).tsum_eq]; exact cells.hasSum
  have swapped : HasSum (fun z : ℕ × ℕ ↦ cell z.swap) (∑' n : ℕ, n * p n) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr total
  exact swapped.prod_fiberwise column

/-- **The mean gap of two laws with finite means is the sum of their cumulative gaps.**
Let $u$ and $v$ be probability laws on the nonnegative integers with finite means; their
supports may be unbounded. Write $F_u(k)$ and $F_v(k)$ for the masses they give to
$0,\ldots,k$. Then the mean of $u$ minus the mean of $v$ is
$\sum_{k\ge0}(F_v(k)-F_u(k))$, and this series converges absolutely.

Each mean is the sum of the tails $1-F(k)$, by exchanging two nonnegative summations, and the
two tail sums dominate the series of gaps. Both means have to be finite: two copies of the
law with mass $1/((k+1)(k+2))$ at each $k\ge0$ have no cumulative gap at any cut, but both means are
infinite and their difference is undefined.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan combines independent randomized trials. The identity for the mean gap
is proved here. -/
theorem mean_gap (u v : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ u n ∧ 0 ≤ v n)
    (unit : HasSum u 1 ∧ HasSum v 1)
    (mean : (Summable fun n : ℕ ↦ n * u n) ∧ Summable fun n : ℕ ↦ n * v n) :
    let F := fun (r : ℕ → ℝ) (k : ℕ) ↦ ∑ n ∈ range (k + 1), r n
    (Summable fun k ↦ |F v k - F u k|) ∧
      (∑' n : ℕ, n * u n) - ∑' n : ℕ, n * v n = ∑' k, (F v k - F u k) := by
  intro F
  have gap : HasSum (fun k ↦ F v k - F u k) ((∑' n : ℕ, n * u n) - ∑' n : ℕ, n * v n) := by
    simpa only [sub_sub_sub_cancel_left] using
      (hasSum_tail (fun n ↦ (nonneg n).1) unit.1 mean.1).sub
        (hasSum_tail (fun n ↦ (nonneg n).2) unit.2 mean.2)
  exact ⟨gap.summable.abs, gap.tsum_eq.symm⟩

/-- **Extremum data can encode arbitrary signed subset sums in donor mean differences.**
Give a positive integer weight at every one of $n+1$ ordered cutpoints.
There exist strictly interior reference CDFs and a positive scale such that
the attainable sums of first-minus-second cumulative differences are exactly
the signed weight sums times that scale. All four donor CDFs on these cuts
are strictly increasing; extending from zero to one outside the cuts gives
strictly positive laws on $0,\ldots,n+1$. In particular, two equal means are
compatible exactly when the integer weights split into equal totals. Both
extreme CDFs, not just a single extreme statistic, agree at every cut.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan treats independent repetitions. The transcribed extreme readings in
this construction conceal a prescribed partition problem about the donor means. -/
theorem realize (n : ℕ) (w : Fin (n + 1) → ℕ) (pos : ∀ i, 0 < w i) :
    ∃ l h : Fin (n+1) → ℝ,∃ δ>0,(∀ i,l i∈Set.Ioo (0:ℝ) (h i) ∧ h i<1) ∧
      StrictMono l ∧ StrictMono h ∧ ∀ z : ℝ,
        (∃ p q : Fin (n+1) → ℝ,StrictMono p ∧ StrictMono q ∧
          (∀ i,p i∈Set.Ioo (0:ℝ) 1 ∧ q i∈Set.Ioo (0:ℝ) 1 ∧ ticket (p i) (q i)=ticket (l i) (h i)) ∧
          (∑ i,(p i-q i))=δ*z) ↔ ∃ S : Finset (Fin (n+1)),z=∑ i,if i∈S then (w i:ℝ) else -(w
              i:ℝ) := by
  classical
  let M : ℝ := ∑ i,(w i:ℝ); let B := M+1; let D := ((n:ℝ)+1)*B+1
  have m0 : 0≤M := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have bp : 0<B := by dsimp [B]; linarith only [m0]
  have dp : 0<D := by dsimp [D]; positivity
  have wb i : (w i:ℝ)<B := by
    have h := single_le_sum (f:=fun i ↦ (w i:ℝ)) (fun i _ ↦ Nat.cast_nonneg _) (mem_univ i)
    dsimp [B,M]; linarith only [h]
  let l := fun i : Fin (n+1) ↦ (i.val*B+1)/D; let h := fun i : Fin (n+1) ↦ (i.val*B+1+w i)/D
  have interior i : 0<l i ∧ l i<h i ∧ h i<1 := by
    have pi : (0:ℝ)<w i := by exact_mod_cast pos i
    have bound : (i.val:ℝ)≤n := by exact_mod_cast (show i.val≤n by omega)
    refine ⟨div_pos (by positivity) dp,(div_lt_div_iff_of_pos_right dp).mpr (by linarith only
        [pi]),?_⟩
    apply (div_lt_one dp).mpr
    dsimp only [D]
    nlinarith only [wb i,mul_le_mul_of_nonneg_right bound bp.le]
  have sep {i j : Fin (n+1)} (ij : i<j) : h i<l j := by
    have gap : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val by omega)
    apply (div_lt_div_iff_of_pos_right dp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right gap bp.le,wb i]
  have gap i : h i-l i=D⁻¹*(w i:ℝ) := by dsimp [l,h]; ring
  refine ⟨l,h,1/D,one_div_pos.mpr dp,fun i ↦ ⟨⟨(interior i).1,(interior i).2.1⟩,(interior i).2.2⟩,
    fun i j ij ↦ (interior i).2.1.trans (sep ij),fun i j ij ↦ (sep ij).trans (interior j).2.1,?_⟩
  intro z; constructor
  · rintro ⟨p,q,_,_,obs,mean⟩; let S := univ.filter (fun i ↦ p i=h i)
    refine ⟨S,?_⟩; apply mul_left_cancel₀ (one_div_pos.mpr dp).ne'; rw [←mean,mul_sum]
    apply sum_congr rfl; intro i _; have t := (obs i).2.2
    have prod : p i*q i=l i*h i := congrArg Prod.fst t
    have s : p i+q i-p i*q i=l i+h i-l i*h i := congrArg Prod.snd t
    have root : (p i-l i)*(p i-h i)=0 := by linear_combination p i*(s+prod)-prod
    by_cases eq : p i=h i
    · simp [S,eq]; linarith only [prod,s,eq,gap i]
    · have low := sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_right (sub_ne_zero.mpr eq))
      simp [S,eq]; linarith only [prod,s,low,gap i]
  · rintro ⟨S,rfl⟩; let p := fun i ↦ if i∈S then h i else l i
    let q := fun i ↦ if i∈S then l i else h i
    have bounds i : (l i≤p i ∧ p i≤h i) ∧ (l i≤q i ∧ q i≤h i) := by
      by_cases t : i∈S <;> simp [p,q,t,(interior i).2.1.le]
    refine ⟨p,q,fun i j ij ↦ (bounds i).1.2.trans_lt ((sep ij).trans_le (bounds j).1.1),
      fun i j ij ↦ (bounds i).2.2.trans_lt ((sep ij).trans_le (bounds j).2.1),?_,?_⟩
    · intro i
      refine ⟨⟨(interior i).1.trans_le (bounds i).1.1,(bounds i).1.2.trans_lt (interior i).2.2⟩,
        ⟨(interior i).1.trans_le (bounds i).2.1,(bounds i).2.2.trans_lt (interior i).2.2⟩,?_⟩
      by_cases t : i∈S <;> simp [p,q,t,ticket,add_comm,mul_comm]
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases t : i∈S <;> simp [p,q,t] <;> linarith only [gap i]

end MathlibExt.Probability.ExtremaTicketMeanPartition
