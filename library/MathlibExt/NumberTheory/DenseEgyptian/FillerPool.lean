/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.FillerDensity
public import MathlibExt.NumberTheory.DenseEgyptian.PrimePowerThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A disjoint supply of small-prime-power denominators

Deleting at most one endpoint from the dyadic block at `x/e` gives a positive-density
supply strictly below `x/e`. Its members divide the lcm through the fifth root of `x`.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Filter Topology Real

local notation "a₀" => exp (-1)

/-- The candidate fillers at scale `x`, omitting the upper endpoint to ensure disjointness
from the retained interval. -/
@[expose] public noncomputable def smallFillerPool (x : ℝ) : Finset ℕ :=
  (smoothSquarefreeBlock (a₀ * x) ((a₀ * x) ^ (1 / 5 : ℝ))).erase ⌊a₀ * x⌋₊

/-- Every member of the filler pool for `x ≥ 1` is in `(x/(2e),x/e)` and divides the lcm
through `⌊x^(1/5)⌋`. In particular no prime-power divisor exceeds `x^(1/5)`. -/
public theorem smallFillerPool_spec {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ smallFillerPool x) :
    (a₀ * x / 2 < n ∧ (n : ℝ) < a₀ * x) ∧ n ∣ (⌊x ^ (1 / 5 : ℝ)⌋₊).lcmUpto := by
  have hx₀ := zero_lt_one.trans_le hx
  have ha₀ := exp_pos (-1)
  have haz := mul_pos ha₀ hx₀
  obtain ⟨hne, hmem⟩ := mem_erase.mp hn
  obtain ⟨⟨hl, hu⟩, hsq, hmax⟩ := (mem_smoothSquarefreeBlock haz.le).mp hmem
  have hcut : (1 : ℝ) ≤ x ^ (1 / 5 : ℝ) := one_le_rpow hx (by norm_num)
  have hN : 0 < ⌊x ^ (1 / 5 : ℝ)⌋₊ := (Nat.le_floor (by simpa using hcut) : 1 ≤ _)
  refine ⟨⟨hl, lt_of_le_of_ne hu ?_⟩, (dvd_lcmUpto_iff hN).mpr ?_⟩
  · intro he
    exact hne (by rw [← he, Nat.floor_natCast])
  · intro q hq hqd
    have hprime := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq.squarefree_of_dvd hqd, hq⟩
    apply Nat.le_floor
    calc
      (q : ℝ) ≤ n.maxPrimeFac := Nat.cast_le.mpr (Nat.le_maxPrimeFac hsq.ne_zero hprime hqd)
      _ ≤ (a₀ * x) ^ (1 / 5 : ℝ) := hmax
      _ ≤ x ^ (1 / 5 : ℝ) := rpow_le_rpow haz.le
        (mul_le_of_le_one_left hx₀.le (exp_le_one_iff.mpr (by norm_num))) (by norm_num)

/-- For some fixed `δ > 0`, the disjoint filler pool has at least `δ x` members for every
sufficiently large real `x`. -/
public theorem smallFillerPool_density : ∃ δ > 0, ∀ᶠ x : ℝ in atTop,
    δ * x ≤ ((smallFillerPool x).card : ℝ) := by
  obtain ⟨c, hc, hcount⟩ := fifth_root_filler_density
  have ha := exp_pos (-1)
  have hca := mul_pos hc ha
  refine ⟨c * a₀ / 2, half_pos hca, ?_⟩
  have ht : Tendsto (fun x : ℝ ↦ a₀ * x) atTop atTop := Tendsto.const_mul_atTop ha tendsto_id
  filter_upwards [ht.eventually hcount, eventually_ge_atTop (2 / (c * a₀))] with x hx hlarge
  let B := smoothSquarefreeBlock (a₀ * x) ((a₀ * x) ^ (1 / 5 : ℝ))
  have hdiff : B.card ≤ (smallFillerPool x).card + 1 := by
    by_cases hm : ⌊a₀ * x⌋₊ ∈ B
    · exact (card_erase_add_one hm).symm.le
    · simp [smallFillerPool, B] at hm ⊢
      simp_all
  have hd : (B.card : ℝ) ≤ (smallFillerPool x).card + 1 := by exact_mod_cast hdiff
  change c * (a₀ * x) ≤ (B.card : ℝ) at hx
  have he := (div_le_iff₀ hca).mp hlarge
  linarith only [hx, hd, he]

end MathlibExt.NumberTheory.DenseEgyptian
