/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.QuadraticEviction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Descending through the small prime powers

Quadratic-size denominators are used above the auxiliary threshold and the lcm
construction below it. Recording the disjoint lcm layers lets the cardinalities
and reciprocal costs be summed after the descent.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

/-- The rational reciprocal-cost bound for layer `q` with auxiliary cutoff `t`.
There is no cost unless `q` is a prime power. -/
@[expose] public noncomputable def layerCost (t q : ℕ) : ℚ :=
  if IsPrimePow q then
    if q ≤ t then ((q.minFac : ℚ) - 1) / q.lcmUpto else 10 / (q : ℚ) ^ 2
  else 0

/-- Bounds on one set of denominators at lcm layer `q` with auxiliary cutoff `t`. -/
public structure SmallLayer (t q : ℕ) (U : Finset ℕ) : Prop where
  /-- Each positive denominator first divides the initial-interval lcm at level `q`. -/
  levels : ∀ d ∈ U, 0 < d ∧ d ∣ q.lcmUpto ∧ ¬d ∣ (q - 1).lcmUpto
  /-- Only prime powers contribute, each at most twice. -/
  count : U.card ≤ if IsPrimePow q then 2 else 0
  /-- Upper odd prime-power layers contribute twice. -/
  count_odd : t < q → IsPrimePow q → Odd q → U.card = 2
  /-- Upper layers have quadratic-size denominators from below. -/
  lower : t < q → ∀ d ∈ U, q ^ 2 ≤ 5 * d
  /-- Every denominator respects either the lcm or the quadratic cutoff. -/
  upper : ∀ d ∈ U, d ≤ max t.lcmUpto (q ^ 2)
  /-- Sum of reciprocal costs in this layer. -/
  mass : (∑ d ∈ U, (1 : ℚ) / d) ≤ layerCost t q

private theorem empty_layer (t q : ℕ) (h : ¬IsPrimePow q ∨ q ≤ t) : SmallLayer t q ∅ := by
  refine ⟨by simp, by simp, ?_, by simp, by simp, ?_⟩
  · intro h₁ h₂; exact (h.elim (fun h ↦ h h₂) h₁.not_ge).elim
  · have hp : (1 : ℚ) ≤ q.minFac := by exact_mod_cast Nat.minFac_pos q
    simp only [sum_empty, layerCost]
    split_ifs <;> positivity

private theorem choose_layer {t j : ℕ} (ht : 3 ≤ t) (r : ℚ) (hr : r.den ∣ (j + 1).lcmUpto) :
    ∃ U : Finset ℕ, SmallLayer t (j + 1) U ∧ (r - ∑ d ∈ U, (1 : ℚ) / d).den ∣ j.lcmUpto := by
  by_cases hq : IsPrimePow (j + 1)
  · by_cases hj : j + 1 ≤ t
    · by_cases hprev : r.den ∣ j.lcmUpto
      · exact ⟨∅, empty_layer _ _ (Or.inr hj), by simpa using hprev⟩
      obtain ⟨n, hn, hd, hnd, hres, hcost⟩ := exists_lcm_eviction r hq hr hprev
      refine ⟨{n}, ⟨?_, by simp [hq], fun h ↦ (h.not_ge hj).elim, fun h ↦ (h.not_ge hj).elim,
        ?_, by simpa [layerCost, hq, hj] using hcost⟩, by simpa using hres⟩
      · simpa using And.intro hn (And.intro hd hnd)
      · have hnt := Nat.le_of_dvd (Nat.lcmUpto_pos t) (hd.trans (Nat.lcmUpto_dvd_lcmUpto hj))
        simpa using hnt.trans (le_max_left t.lcmUpto ((j + 1) ^ 2))
    · obtain ⟨U, hodd, heven, hu, hres⟩ := exists_quadratic_eviction (by omega) hq r hr
      have hc : U.card ≤ 2 := (Nat.even_or_odd (j + 1)).elim
        (fun h ↦ (heven h).trans (by decide)) (fun h ↦ (hodd h).le)
      have hq₀ : (0 : ℚ) < j + 1 := by positivity
      refine ⟨U, ⟨?_, by simpa [hq] using hc, fun _ _ ↦ hodd, fun _ d hd ↦ (hu d hd).1,
        fun d hd ↦ (hu d hd).2.1.trans (le_max_right ..), ?_⟩, hres⟩
      · intro d hd
        obtain ⟨hl, _, h₁, h₂⟩ := hu d hd
        exact ⟨by nlinarith [sq_pos_of_pos (Nat.succ_pos j)], h₁, by simpa using h₂⟩
      · simp only [layerCost, ite_eq_left hq, ite_eq_right hj, Nat.cast_add_one]
        calc
          _ ≤ ∑ _ ∈ U, (5 : ℚ) / (j + 1) ^ 2 := by
            apply sum_le_sum
            intro d hd
            obtain ⟨hl, _, hdvd, _⟩ := hu d hd
            have hd₀ : 0 < d := Nat.pos_of_ne_zero fun he ↦ (Nat.lcmUpto_ne_zero _) (by
              simpa [he] using hdvd)
            apply (div_le_div_iff₀ (Nat.cast_pos.mpr hd₀) (sq_pos_of_pos hq₀)).mpr
            simpa only [one_mul] using (show ((j : ℚ) + 1)^2 ≤ 5 * d by exact_mod_cast hl)
          _ = (U.card : ℚ) * (5 / (j + 1) ^ 2) := by simp
          _ ≤ 2 * (5 / (j + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ = _ := by ring
  · refine ⟨∅, empty_layer _ _ (Or.inl hq), ?_⟩
    simpa [lcmUpto_succ_ratio j, hq] using hr

/-- For `t ≥ 3`, descending through every layer up to `N` gives admissible blocks
whose subtraction from a rational with reduced denominator dividing `lcm(1,…,N)` leaves
an integer. -/
public theorem exists_small_layers {t : ℕ} (ht : 3 ≤ t) (N : ℕ) (r : ℚ) (hr : r.den ∣ N.lcmUpto) :
    ∃ F : ℕ → Finset ℕ, (∀ q ∈ Ioc 0 N, SmallLayer t q (F q)) ∧
      (r - ∑ q ∈ Ioc 0 N, ∑ d ∈ F q, (1 : ℚ) / d).den = 1 := by
  induction N generalizing r with
  | zero =>
    refine ⟨fun _ ↦ ∅, by simp, ?_⟩
    simpa [Nat.lcmUpto] using hr
  | succ j ih =>
    obtain ⟨U, hU, hres⟩ := choose_layer ht r hr
    obtain ⟨F, hF, hi⟩ := ih _ hres
    let G := Function.update F (j + 1) U
    have hlast : G (j + 1) = U := Function.update_self ..
    have hprev {q : ℕ} (hq : q ≤ j) : G q = F q := Function.update_of_ne (by omega) _ _
    refine ⟨G, ?_, ?_⟩
    · intro q hq
      obtain ⟨hq₁, hq₂⟩ := mem_Ioc.mp hq
      rcases lt_or_eq_of_le hq₂ with hl | rfl
      · rw [hprev (by omega)]
        exact hF q (mem_Ioc.mpr ⟨hq₁, by omega⟩)
      · rwa [hlast]
    · rw [sum_Ioc_succ_top (Nat.zero_le j), hlast, add_comm, ← sub_sub]
      convert hi using 3
      exact sum_congr rfl fun q hq ↦ by rw [hprev (mem_Ioc.mp hq).2]

/-- Blocks at different levels in a small-prime-power descent are disjoint: a
member first divides the initial-interval lcm at its own level. -/
public theorem small_layers_pairwise_disjoint {F : ℕ → Finset ℕ} {t N : ℕ}
    (hF : ∀ q ∈ Ioc 0 N, SmallLayer t q (F q)) : (↑(Ioc 0 N) : Set ℕ).PairwiseDisjoint F := by
  apply pairwiseDisjoint_iff.mpr
  intro i hi j hj hn
  obtain ⟨n, hni, hnj⟩ := hn.imp fun n h ↦ mem_inter.mp h
  have il := (hF i hi).levels n hni
  have jl := (hF j hj).levels n hnj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact jl.2.2 (il.2.1.trans (Nat.lcmUpto_dvd_lcmUpto (by omega)))
  · exact il.2.2 (jl.2.1.trans (Nat.lcmUpto_dvd_lcmUpto (by omega)))

end MathlibExt.NumberTheory.DenseEgyptian
