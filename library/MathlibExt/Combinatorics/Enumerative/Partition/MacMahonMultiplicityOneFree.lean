/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.Lemmas

@[expose] public section

namespace MetaMathlibExt

open scoped PowerSeries.WithPiTopology

private theorem multiplicityOneFree_genFun :
    PowerSeries.mk (fun n => ((Finset.univ.filter (fun p : Nat.Partition n =>
      ∀ m ∈ p.parts, Multiset.count m p.parts ≠ 1)).card : ℤ)) =
    Nat.Partition.genFun (fun _ c => if c ≠ 1 then (1 : ℤ) else 0) := by
  ext n
  simp_rw [Nat.Partition.genFun, Finset.card_filter, Finsupp.prod, Finset.prod_boole]
  simp

private theorem multiplicityOneFree_factor (i : ℕ) :
    (1 + ∑' j, (if j + 1 ≠ 1 then (1 : ℤ) else 0) •
      (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
    (∑' j, (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1) * j)) *
      (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (i + 1))) := by
  have hgeom : Summable fun j => (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1) * j) := by
    simpa only [pow_mul] using PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
      (by simp : ((PowerSeries.X ^ 2) ^ (i + 1) : PowerSeries ℤ).constantCoeff = 0)
  let f : ℕ → PowerSeries ℤ := fun j =>
    (if j + 1 ≠ 1 then (1 : ℤ) else 0) • PowerSeries.X ^ ((i + 1) * (j + 1))
  have hsum : Summable f :=
    Nat.Partition.summable_genFun_term (fun _ c => if c ≠ 1 then (1 : ℤ) else 0) i
  have heven : Summable fun k => f (2 * k) :=
    hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable fun k => f (2 * k + 1) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  change 1 + ∑' j, f j = _
  rw [← tsum_even_add_odd heven hodd, heven.tsum_eq_zero_add, mul_one_add, ← hgeom.tsum_mul_right,
    hgeom.tsum_eq_zero_add, add_left_comm, add_comm]
  simp [f, ← pow_add]
  ring_nf

/-- For `k : ℕ` with `0 < k` and a decidable predicate `P : ℕ → Prop`, in formal power series
over `ℤ`, the product over the indices `i` with `P (i + 1)` of the geometric series
`∑' j, X ^ (k * (i + 1) * j)` converges to the product over the indices `i` with
`k ∣ i + 1` and `P ((i + 1) / k)` of `∑' j, X ^ ((i + 1) * j)`: the first family is the second
one composed with `i ↦ k * (i + 1) - 1`, and the second one equals `1` off the range of this map. -/
private theorem hasProd_geometric_mul_index (k : ℕ) (hk : 0 < k) (P : ℕ → Prop)
    [DecidablePred P] :
    HasProd (fun i => if P (i + 1) then
        ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ (k * (i + 1) * j) else 1)
      (∏' i, if k ∣ i + 1 ∧ P ((i + 1) / k) then
        ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1) := by
  have hg : Function.Injective (fun i : ℕ => k * (i + 1) - 1) := by
    intro a b h
    rw [tsub_left_inj (by nlinarith) (by nlinarith),
      mul_right_inj' hk.ne', add_left_inj] at h
    exact h
  have hrange : ∀ n ∉ Set.range (fun i : ℕ => k * (i + 1) - 1),
      (if k ∣ n + 1 ∧ P ((n + 1) / k) then
        ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((n + 1) * j) else 1) = 1 := by
    intro n hn
    rw [ite_eq_right_iff]
    rintro ⟨⟨j, hj⟩, -⟩
    have hjpos : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
    refine (hn ⟨j - 1, ?_⟩).elim
    dsimp only
    rw [Nat.sub_add_cancel hjpos, ← hj, Nat.add_sub_cancel]
  convert (hg.hasProd_iff hrange).mpr (Nat.Partition.multipliable_powerSeriesMk_card_restricted
    ℤ (fun n => k ∣ n ∧ P (n / k))).hasProd using 1
  funext i
  have hidx : k * (i + 1) - 1 + 1 = k * (i + 1) := Nat.sub_add_cancel (Nat.mul_pos hk i.succ_pos)
  simp [hidx, Nat.mul_div_cancel_left _ hk]

private theorem multipliable_geometric_mul_index (k : ℕ) (hk : k ≠ 0) :
    Multipliable (fun i => ∑' j,
      (PowerSeries.X : PowerSeries ℤ) ^ (k * (i + 1) * j)) := by
  simpa using (hasProd_geometric_mul_index k (Nat.pos_of_ne_zero hk) (fun _ => True)).multipliable

/-- In formal power series over `ℤ`, the product over all `i : ℕ` of `1 + X ^ (3 * (i + 1))`
converges to the product over the `i` with `¬2 ∣ i + 1` of the geometric series
`∑' j, X ^ (3 * (i + 1) * j)`: this is the generating function form of Glaisher's theorem for
`m = 2`, with `X ^ 3` substituted for `X`. -/
private theorem hasProd_one_add_X_pow_three_mul :
    HasProd (fun i => 1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (i + 1)))
      (∏' i, if ¬2 ∣ i + 1 then
        ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ (3 * (i + 1) * j) else 1) := by
  have hx : PowerSeries.HasSubst ((PowerSeries.X : PowerSeries ℤ) ^ 3) :=
    PowerSeries.HasSubst.X_pow three_ne_zero
  have hcont : Continuous ⇑(PowerSeries.substAlgHom (R := ℤ) (S := ℤ) hx) := by
    rw [PowerSeries.coe_substAlgHom]
    exact MvPowerSeries.continuous_subst hx.const
  have hodd := (Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (¬2 ∣ ·)).map _ hcont
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_powerSeriesMk_card_countRestricted ℤ
    Nat.two_pos] at hodd
  convert (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ Nat.two_pos).map _ hcont
    using 1
  · ext1 i
    simp [Finset.sum_range_succ, PowerSeries.substAlgHom_X, ← pow_mul]
  · refine (tprod_congr fun i => ?_).trans hodd.tprod_eq
    have hsum : Summable fun j => (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) := by
      simpa only [pow_mul] using PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
        (by simp : (PowerSeries.X ^ (i + 1) : PowerSeries ℤ).constantCoeff = 0)
    rw [Function.comp_apply, apply_ite (PowerSeries.substAlgHom hx), map_one,
      hsum.map_tsum _ hcont]
    simp [PowerSeries.substAlgHom_X, ← pow_mul, mul_assoc]

private theorem tprod_geometric_mul_index (k : ℕ) (hk : 0 < k) :
    (∏' i, ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ (k * (i + 1) * j)) =
    ∏' i, if k ∣ i + 1 then
      ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1 := by
  simpa using (hasProd_geometric_mul_index k hk (fun _ => True)).tprod_eq

private theorem tprod_odd_triples :
    (∏' i, if ¬2 ∣ i + 1 then
      ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ (3 * (i + 1) * j) else 1) =
    ∏' i, if (i + 1) % 6 = 3 then
      ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1 := by
  rw [(hasProd_geometric_mul_index 3 (by norm_num) (¬2 ∣ ·)).tprod_eq]
  apply tprod_congr
  intro i
  exact if_congr (by omega : 3 ∣ i + 1 ∧ ¬2 ∣ (i + 1) / 3 ↔ (i + 1) % 6 = 3) rfl rfl

/-- **MacMahon's partition theorem.** For every natural number $n$, the number of partitions of
$n$ in which no part occurs exactly once equals the number of partitions of $n$ all of whose parts
are even or congruent to $3$ modulo $6$.

The source states the theorem for $n \ge 1$; for $n = 0$ both counts are $1$, counting the empty
partition.

Proves `Wanted` entry `macmahon_multiplicity_one_free`.

Source: Beaullah Mugwangwavari and Darlison Nyirenda, "A Note on the
Andrews-Ericksson-Petrov-Romick Bijection for MacMahon's Partition Theorem",
Journal of Integer Sequences 24 (2021), Article 21.5.6, Theorem `MacMahon`,
source lines 88–97 with the displayed statement at lines 91–93,
<https://cs.uwaterloo.ca/journals/JIS/VOL24/Nyirenda/nyir26.tex>.
The paper attributes the theorem to P. A. MacMahon, *Combinatory Analysis*,
Vol. 2 (1916).
-/
theorem macmahon_multiplicity_one_free (n : ℕ) :
    (Finset.univ.filter (fun p : Nat.Partition n =>
      ∀ m ∈ p.parts, Multiset.count m p.parts ≠ 1)).card =
    (Nat.Partition.restricted n (fun m => m % 2 = 0 ∨ m % 6 = 3)).card := by
  have hEven := multipliable_geometric_mul_index 2 (by norm_num)
  have hTripleDistinct := hasProd_one_add_X_pow_three_mul.multipliable
  have hEvenRestricted :=
    Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (2 ∣ ·)
  have hOddTripleRestricted :=
    Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun m => m % 6 = 3)
  have hseries :
      PowerSeries.mk (fun n => ((Finset.univ.filter (fun p : Nat.Partition n =>
        ∀ m ∈ p.parts, Multiset.count m p.parts ≠ 1)).card : ℤ)) =
      PowerSeries.mk (fun n =>
        ((Nat.Partition.restricted n (fun m => m % 2 = 0 ∨ m % 6 = 3)).card : ℤ)) := by
    calc
      _ = Nat.Partition.genFun (fun _ c => if c ≠ 1 then (1 : ℤ) else 0) :=
        multiplicityOneFree_genFun
      _ = ∏' i, (1 + ∑' j, (if j + 1 ≠ 1 then (1 : ℤ) else 0) •
          (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) :=
        Nat.Partition.genFun_eq_tprod _
      _ = ∏' i, (∑' j, (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1) * j)) *
          (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (i + 1))) := by
        apply tprod_congr
        exact multiplicityOneFree_factor
      _ = (∏' i, ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1) * j)) *
          ∏' i, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (3 * (i + 1))) :=
        hEven.tprod_mul hTripleDistinct
      _ = (∏' i, if 2 ∣ i + 1 then
            ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1) *
          ∏' i, if ¬2 ∣ i + 1 then
            ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ (3 * (i + 1) * j) else 1 := by
        rw [tprod_geometric_mul_index 2 (by norm_num), hasProd_one_add_X_pow_three_mul.tprod_eq]
      _ = (∏' i, if 2 ∣ i + 1 then
            ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1) *
          ∏' i, if (i + 1) % 6 = 3 then
            ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1 := by
        rw [tprod_odd_triples]
      _ = ∏' i, (if 2 ∣ i + 1 then
            ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1) *
          (if (i + 1) % 6 = 3 then
            ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1) :=
        (hEvenRestricted.tprod_mul hOddTripleRestricted).symm
      _ = ∏' i, if (i + 1) % 2 = 0 ∨ (i + 1) % 6 = 3 then
          ∑' j, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1 := by
        apply tprod_congr
        intro i
        by_cases he : 2 ∣ i + 1
        · have hemod : (i + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp he
          by_cases ho : (i + 1) % 6 = 3
          · rw [Nat.dvd_iff_mod_eq_zero] at he
            omega
          · simp [he, hemod, ho]
        · have hemod : (i + 1) % 2 ≠ 0 := by
            simpa [Nat.dvd_iff_mod_eq_zero] using he
          by_cases ho : (i + 1) % 6 = 3 <;> simp [he, hemod, ho]
      _ = PowerSeries.mk (fun n =>
          ((Nat.Partition.restricted n (fun m => m % 2 = 0 ∨ m % 6 = 3)).card : ℤ)) :=
        (Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ
          (fun m => m % 2 = 0 ∨ m % 6 = 3)).symm
  have hc := PowerSeries.ext_iff.mp hseries n
  have hc' :
      ((Finset.univ.filter (fun p : Nat.Partition n =>
        ∀ m ∈ p.parts, Multiset.count m p.parts ≠ 1)).card : ℤ) =
      ((Nat.Partition.restricted n (fun m => m % 2 = 0 ∨ m % 6 = 3)).card : ℤ) := by
    simpa using hc
  exact_mod_cast hc'

end MetaMathlibExt
