/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.Zuker
public import Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Average number of external points in RNA secondary structures

`externals` counts unpaired points outside every pair. For each minimum hairpin size `m`,
`tendsto_externals` proves that the average of this count tends to two.

If `Y` generates the structure counts `S_n`, splitting at a marked external point gives
`X Y²` for the totals `E_n`. Waterman's recurrence gives `B Y = (1 + X Y)²`, where
`B = 1 + X + ⋯ + X^(m+1)`. Differentiating gives a bound on the coefficients of
`B (X R' + 3 R)` for `R = X Y² - 2 Y`. Since the counts at least double every `m + 2`
steps, we can remove the factor `B` and bound `(n + 3) |E_n - 2 S_n|` by a constant
multiple of `S_n`.

I. L. Hofacker, P. Schuster and P. F. Stadler, "Combinatorics of RNA secondary structures",
Discrete Applied Mathematics 88 (1998) 207–237, Theorem 4.16.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted

open Filter Topology
open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics (S total)

open Classical in
/-- The number of **external points** of `P` on `n` points: unpaired points enclosed by no pair. -/
noncomputable def externals (n : ℕ) (P : Finset (ℕ × ℕ)) : ℕ :=
  ((Finset.range n).filter fun i =>
    (∀ p ∈ P, p.1 ≠ i ∧ p.2 ≠ i) ∧ ¬ ∃ p ∈ P, p.1 < i ∧ i < p.2).card

open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics (structs S_pos)
open Cslib.Bioinformatics.RNA.PartitionFunction
open PowerSeries

private abbrev Pairs := Finset (ℕ × ℕ)

-- Each pair lies in the interval and is compatible with every other pair.
private def segment (m a b : ℕ) (P : Pairs) : Prop :=
  ∀ p ∈ P, a ≤ p.1 ∧ p.1 + m < p.2 ∧ p.2 < b ∧
    ∀ q ∈ P, p = q ∨ p.2 < q.1 ∨ q.2 < p.1 ∨
      (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)

private theorem mem_iff {m n : ℕ} {P : Pairs} : P ∈ structs m n ↔ segment m 0 n P := by
  rw [structs, mem_structures]
  constructor
  · intro h p hp
    obtain ⟨_, _, -, he, -⟩ := h.compl p hp
    have hb := (List.getElem?_eq_some_iff.mp he).1
    rw [List.length_replicate] at hb
    refine ⟨Nat.zero_le _, h.loop p hp, hb, fun q hq => ?_⟩
    by_cases heq : p = q
    · exact Or.inl heq
    have := h.disjoint p hp q hq heq
    have := h.noncrossing p hp q hq
    have := h.noncrossing q hq p hp
    omega
  · intro h
    refine ⟨fun p hp => (h p hp).2.1, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨-, hl, hr, -⟩ := h p hp
      refine ⟨(), (), ?_, ?_, trivial⟩ <;> rw [List.getElem?_replicate, ite_eq_left (by omega)]
    · intro p hp q hq hne
      obtain ⟨-, hl, -, hc⟩ := h p hp
      have := (h q hq).2.1
      have := (hc q hq).resolve_left hne
      omega
    · intro p hp q hq
      rcases (h p hp).2.2.2 q hq with rfl | h'
      · omega
      · omega

private def shift (a : ℕ) (P : Pairs) : Pairs :=
  P.image fun p => (a + p.1, a + p.2)

private theorem shift_iff (m a n : ℕ) (P : Pairs) :
    segment m a (a + n) (shift a P) ↔ P ∈ structs m n := by
  simp only [mem_iff, segment, shift, Finset.forall_mem_image]
  simp [Nat.add_assoc, Prod.ext_iff]

private def exposedAt (P : Pairs) (i : ℕ) : Prop :=
  (∀ p ∈ P, p.1 ≠ i ∧ p.2 ≠ i) ∧ ¬ ∃ p ∈ P, p.1 < i ∧ i < p.2

private theorem join_segments {m n i : ℕ} (hi : i < n) {P Q : Pairs}
    (hP : segment m 0 i P) (hQ : segment m (i + 1) n Q) :
    P ∪ Q ∈ structs m n ∧ exposedAt (P ∪ Q) i := by
  have side (p) (hp : p ∈ P ∪ Q) : p.2 < i ∧ p.1 < i ∨ i < p.1 ∧ i < p.2 := by
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨-, hl, hr, -⟩ := hP p hp
      omega
    · obtain ⟨ha, hl, -, -⟩ := hQ p hp
      omega
  refine ⟨mem_iff.mpr ?_, fun p hp => ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨ha, hl, hr, hc⟩ := hP p hp
      refine ⟨ha, hl, hr.trans hi, fun q hq => ?_⟩
      rcases Finset.mem_union.mp hq with hq | hq
      · exact hc q hq
      · exact Or.inr (Or.inl (hr.trans_le (Nat.le_of_succ_le (hQ q hq).1)))
    · obtain ⟨ha, hl, hr, hc⟩ := hQ p hp
      refine ⟨Nat.zero_le _, hl, hr, fun q hq => ?_⟩
      rcases Finset.mem_union.mp hq with hq | hq
      · have := (hP q hq).2.2.1
        omega
      · exact hc q hq
  · have := side p hp
    omega
  · rintro ⟨p, hp, h⟩
    have := side p hp
    omega

private def lower (a : ℕ) (Q : Pairs) : Pairs :=
  Q.image fun p => (p.1 - a, p.2 - a)

-- The inverse cuts at i and translates the right part back to start at zero.
open Classical in
private theorem marked_card (m n i : ℕ) (hi : i < n) :
    ((structs m n).filter fun P =>
      (∀ p ∈ P, p.1 ≠ i ∧ p.2 ≠ i) ∧ ¬ ∃ p ∈ P, p.1 < i ∧ i < p.2).card =
      (structs m i).card * (structs m (n - 1 - i)).card := by
  let a := i + 1
  have hn : a + (n - 1 - i) = n := by unfold a; omega
  have right (Q) : segment m a n (shift a Q) ↔ Q ∈ structs m (n - 1 - i) := by
    simpa only [hn] using shift_iff m a (n - 1 - i) Q
  let L (P : Pairs) := P.filter fun p => p.2 < i
  let R (P : Pairs) := P.filter fun p => i < p.1
  have recover (P Q) (hp : P ∈ structs m i) (hq : Q ∈ structs m (n - 1 - i)) :
      (L (P ∪ shift a Q), lower a (R (P ∪ shift a Q))) = (P, Q) := by
    have left := mem_iff.mp hp
    have hr := (right Q).mpr hq
    have hL : L (P ∪ shift a Q) = P := by
      ext p
      simp only [L, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun h => h.1.resolve_right fun hq => ?_, fun h => ⟨Or.inl h, (left p h).2.2.1⟩⟩
      obtain ⟨ha, hl, -, -⟩ := hr p hq
      dsimp [a] at ha
      omega
    have hR : R (P ∪ shift a Q) = shift a Q := by
      ext p
      simp only [R, Finset.mem_filter, Finset.mem_union]
      refine ⟨fun h => h.1.resolve_left fun hp => ?_, fun h => ⟨Or.inr h, (hr p h).1⟩⟩
      obtain ⟨-, hl, hb, -⟩ := left p hp
      omega
    rw [hL, hR]
    simp [lower, shift, Finset.image_image, Function.comp_def]
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun z _ => z.1 ∪ shift a z.2) ?_ ?_ ?_
  · rintro ⟨P, Q⟩ h
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp h
    exact Finset.mem_filter.mpr (join_segments hi (mem_iff.mp hp) ((right Q).mpr hq))
  · rintro ⟨P, Q⟩ h ⟨U, V⟩ k he
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp h
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp k
    change P ∪ shift a Q = U ∪ shift a V at he
    rw [← recover P Q hp hq, he, recover U V hu hv]
  · intro P hp
    obtain ⟨h, he, hc⟩ := Finset.mem_filter.mp hp
    have hs := mem_iff.mp h
    have hr : segment m a n (R P) := by
      intro p hp
      obtain ⟨hp, ha⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hl, hb, hd⟩ := hs p hp
      exact ⟨ha, hl, hb, fun q hq => hd q (Finset.mem_filter.mp hq).1⟩
    have inv : shift a (lower a (R P)) = R P := by
      rw [shift, lower, Finset.image_image]
      refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
      intro p hp
      obtain ⟨ha, hl, -, -⟩ := hr p hp
      apply Prod.ext <;> dsimp <;> omega
    refine ⟨(L P, lower a (R P)), Finset.mem_product.mpr ⟨mem_iff.mpr ?_,
      (right _).mp (by rw [inv]; exact hr)⟩, ?_⟩
    · intro p hp
      obtain ⟨hp, hb⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hl, -, hd⟩ := hs p hp
      exact ⟨ha, hl, hb, fun q hq => hd q (Finset.mem_filter.mp hq).1⟩
    · change L P ∪ shift a (lower a (R P)) = P
      rw [inv]
      ext p
      simp only [L, R, Finset.mem_union, Finset.mem_filter]
      refine ⟨by tauto, fun hp => ?_⟩
      have := he p hp
      have : ¬ (p.1 < i ∧ i < p.2) := fun k => hc ⟨p, hp, k⟩
      by_cases h : p.2 < i
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩

private theorem convolution (m n : ℕ) :
    total m n (externals n) = ∑ i ∈ Finset.range n, S m i * S m (n - 1 - i) := by
  classical
  unfold total externals
  simp only [← Finset.sum_boole]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_boole, marked_card m n i (Finset.mem_range.mp hi), Nat.cast_mul]
  rfl

private theorem count_step (m n : ℕ) :
    S m (n + 1) = S m n + ∑ k ∈ Finset.range n,
      if m ≤ k then S m k * S m (n - 1 - k) else 0 := by
  simp only [S, structs, card_structures_eq_watermanNumber]
  rw [watermanNumber, Finset.sum_range]
  simp

private theorem initial (m n : ℕ) (h : n ≤ m) : S m n = 1 := by
  induction n with
  | zero => rw [S, structs, card_structures_eq_watermanNumber, watermanNumber, Nat.cast_one]
  | succ n ih =>
    rw [count_step, ih (by omega), Finset.sum_eq_zero, add_zero]
    intro k hk
    rw [ite_eq_right (by have := Finset.mem_range.mp hk; omega)]

private theorem growth (m n : ℕ) :
    S m n ≤ S m (n + 1) ∧ (m < n → S m n + S m (n - 1 - m) ≤ S m (n + 1)) := by
  rw [count_step]
  have hp (k : ℕ) (_ : k ∈ Finset.range n) :
      0 ≤ if m ≤ k then S m k * S m (n - 1 - k) else 0 :=
    ite_nonneg (mul_nonneg (S_pos _ _).le (S_pos _ _).le) le_rfl
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg hp), fun h => ?_⟩
  apply add_le_add_right
  simpa [initial m m le_rfl] using Finset.single_le_sum hp (Finset.mem_range.mpr h)

private noncomputable def series (m : ℕ) : PowerSeries ℝ := PowerSeries.mk (S m)

private noncomputable def geom (d : ℕ) : PowerSeries ℝ :=
  ∑ k ∈ Finset.range d, X ^ k

private theorem geom_step (d : ℕ) : geom (d + 1) = 1 + X * geom d := by
  simp only [geom, Finset.sum_range_succ', pow_zero, pow_succ', Finset.mul_sum, add_comm]

private theorem geom_coeff (m k : ℕ) :
    coeff k (geom m) = if m ≤ k then 0 else 1 := by
  by_cases h : m ≤ k
  · simp [geom, coeff_X_pow, h, Nat.not_lt.mpr h]
  · simp [geom, coeff_X_pow, h, Nat.lt_of_not_ge h]

private theorem shift_succ (f : PowerSeries ℝ) (n : ℕ) :
    coeff (n + 1) (X * f) = coeff n f := by
  simp

private theorem shift_zero (f : PowerSeries ℝ) : coeff 0 (X * f) = 0 := by
  simp

private theorem equation (m : ℕ) :
    geom (m + 2) * series m = (X * series m + 1) ^ 2 := by
  have h : series m = 1 + X * (series m + X * ((series m - geom m) * series m)) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [series, initial m 0 (Nat.zero_le _)]
    | succ n =>
      rw [map_add, coeff_one, shift_succ, map_add]
      simp only [series, coeff_mk, count_step m n, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      congr 1
      cases n with
      | zero => simp [shift_zero]
      | succ n =>
        rw [shift_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (PowerSeries.mk (S m) - geom m) * coeff j (PowerSeries.mk (S m)))]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [map_sub, geom_coeff, coeff_mk, Nat.succ_sub_one]
        split
        · simp
        · rename_i h
          simp [initial m k (by omega)]
  rw [geom_step, geom_step]
  linear_combination h

private noncomputable def discrepancy (Y : PowerSeries ℝ) :=
  X * (Y * Y) - (Y + Y)

private noncomputable def weighted (R : PowerSeries ℝ) :=
  X * derivative R + 3 * R

-- Eliminate the derivative of Y using the quadratic equation and its derivative.
private theorem differential (B Y : PowerSeries ℝ) (h : B * Y = (X * Y + 1) ^ 2) :
    B * weighted (discrepancy Y) =
      2 * (derivative B * (B * Y - X * Y - 1)) - 6 * (B * Y) := by
  have k := congrArg (fun f : PowerSeries ℝ => derivative f) h
  simp only [weighted, discrepancy, pow_two, map_sub, map_add, Derivation.leibniz,
    derivative_X, Derivation.map_one_eq_zero, smul_eq_mul] at k ⊢
  linear_combination (4 * X * (Y + X * derivative Y) - 2 * derivative B) * h -
    2 * X * (X * Y + 1) * k

private theorem discrepancy_coeff (m n : ℕ) :
    coeff n (discrepancy (series m)) = total m n (externals n) - 2 * S m n := by
  rw [convolution, discrepancy, map_sub, map_add, two_mul]
  simp only [series, coeff_mk]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    rw [shift_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (PowerSeries.mk (S m)) * coeff j (PowerSeries.mk (S m)))]
    simp

private theorem weighted_coeff (R : PowerSeries ℝ) (n : ℕ) :
    coeff n (weighted R) = (n + 3 : ℝ) * coeff n R := by
  rw [weighted, map_add, show (3 : PowerSeries ℝ) * R = R + R + R by ring, map_add, map_add]
  cases n with
  | zero => simp; ring
  | succ n => rw [shift_succ, coeff_derivative, Nat.cast_succ]; ring

private def controlled (m : ℕ) (F : PowerSeries ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n, |coeff n F| ≤ K * S m n

private theorem monotone_counts (m : ℕ) : Monotone (S m) :=
  monotone_nat_of_le_succ fun n => (growth m n).1

private theorem controlled_add {m : ℕ} {F G : PowerSeries ℝ}
    (hf : controlled m F) (hg : controlled m G) : controlled m (F + G) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨a + b, add_nonneg ha hb, fun n => ?_⟩
  rw [map_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf n) (hg n))

private theorem controlled_sub {m : ℕ} {F G : PowerSeries ℝ}
    (hf : controlled m F) (hg : controlled m G) : controlled m (F - G) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨a + b, add_nonneg ha hb, fun n => ?_⟩
  rw [map_sub, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf n) (hg n))

private theorem controlled_shift {m : ℕ} {F : PowerSeries ℝ}
    (hf : controlled m F) : controlled m (X * F) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨a, ha, fun n => ?_⟩
  cases n with
  | zero => rw [shift_zero, abs_zero]; exact mul_nonneg ha (S_pos _ _).le
  | succ n =>
    rw [shift_succ]
    exact (hf n).trans (mul_le_mul_of_nonneg_left (growth m n).1 ha)

private theorem controlled_nat {m : ℕ} {F : PowerSeries ℝ}
    (hf : controlled m F) (c : ℕ) : controlled m (c * F) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨c * a, by positivity, fun n => ?_⟩
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n) (Nat.cast_nonneg _)

private theorem controlled_geom {m : ℕ} {F : PowerSeries ℝ}
    (hf : controlled m F) (d : ℕ) :
    controlled m (geom d * F) ∧ controlled m (derivative (geom d) * F) := by
  induction d with
  | zero =>
    have hz : controlled m 0 := by
      exact ⟨0, le_rfl, fun n => by simp⟩
    simp [geom, hz]
  | succ d ih =>
    rw [geom_step, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz,
      derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_mul, add_mul, one_mul,
      mul_assoc, mul_assoc]
    exact ⟨controlled_add hf (controlled_shift ih.1),
      controlled_add (controlled_shift ih.2) ih.1⟩

-- Over m + 2 steps the count at least doubles, by the summand with k = m.
private theorem doubling (m n : ℕ) (h : m + 2 ≤ n) :
    2 * S m (n - (m + 2)) ≤ S m n := by
  cases n with
  | zero => omega
  | succ n =>
    have hg := (growth m n).2 (by omega)
    rw [show n + 1 - (m + 2) = n - 1 - m by omega, two_mul]
    have hle : S m (n - 1 - m) ≤ S m n := monotone_counts m (by omega)
    exact (add_le_add_left hle _).trans hg

-- Multiplying by 1 - X leaves the difference of coefficients spaced m + 2 apart.
-- Doubling ensures that the previous term uses at most half the new bound.
private theorem remove_geom {m : ℕ} {F : PowerSeries ℝ}
    (h : controlled m (geom (m + 2) * F)) : controlled m F := by
  have hs := controlled_sub h (controlled_shift h)
  rw [show geom (m + 2) * F - X * (geom (m + 2) * F) =
      F - X ^ (m + 2) * F by
    unfold geom
    linear_combination -F * geom_sum_mul (X : PowerSeries ℝ) (m + 2)] at hs
  obtain ⟨a, ha, hs⟩ := hs
  refine ⟨2 * a, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := hs n
    rw [map_sub, coeff_X_pow_mul'] at hn
    have hp := mul_nonneg ha (S_pos m n).le
    split at hn
    · rename_i hle
      have hi := ih (n - (m + 2)) (by omega)
      have hd := mul_le_mul_of_nonneg_left (doubling m n hle) ha
      linarith [abs_sub_abs_le_abs_sub (coeff n F) (coeff (n - (m + 2)) F)]
    · rw [sub_zero] at hn
      linarith

private theorem error_bound (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, (n + 3 : ℝ) * |total m n (externals n) - 2 * S m n| ≤
      K * S m n := by
  have hy : controlled m (series m) :=
    ⟨1, zero_le_one, fun n => by simp [series, abs_of_pos (S_pos m n)]⟩
  have ho : controlled m 1 := by
    refine ⟨1, zero_le_one, fun n => ?_⟩
    rw [one_mul, coeff_one]
    split
    · subst n
      rw [initial m 0 (Nat.zero_le _), abs_one]
    · rw [abs_zero]
      exact (S_pos m n).le
  have hb := (controlled_geom hy (m + 2)).1
  have hc := controlled_sub (controlled_sub hb (controlled_shift hy)) ho
  have hw : controlled m (weighted (discrepancy (series m))) := by
    apply remove_geom
    rw [differential _ _ (equation m)]
    have hd := (controlled_geom hc (m + 2)).2
    simpa using controlled_sub (controlled_nat hd 2) (controlled_nat hb 6)
  obtain ⟨K, hk, hw⟩ := hw
  refine ⟨K, hk, fun n => ?_⟩
  simpa only [weighted_coeff, discrepancy_coeff, abs_mul,
    abs_of_pos (show (0 : ℝ) < n + 3 by positivity)] using hw n

/-- **Average number of external points** (Hofacker, Schuster and Stadler 1998, Theorem 4.16): for
every minimum hairpin size `m`, `E_n / S_n → 2`.

Source: Hofacker, Schuster and Stadler (1998), Theorem 4.16. -/
public theorem tendsto_externals (m : ℕ) :
    Tendsto (fun n => total m n (externals n) / S m n) atTop (𝓝 2) := by
  obtain ⟨K, -, h⟩ := error_bound m
  have ht : Tendsto (fun n : ℕ => K / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => norm_nonneg _) (fun n => ?_)
  have hs := S_pos m n
  rw [Real.norm_eq_abs, div_sub' hs.ne', mul_comm (S m n) 2, abs_div, abs_of_pos hs,
    div_le_div_iff₀ hs (by positivity)]
  have hn := h n
  linarith [abs_nonneg (total m n (externals n) - 2 * S m n)]

end WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted
