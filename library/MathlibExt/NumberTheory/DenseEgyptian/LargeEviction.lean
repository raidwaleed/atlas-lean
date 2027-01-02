/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.LocalToExpansion
import MathlibExt.NumberTheory.DenseEgyptian.CofactorSupply
import MathlibExt.NumberTheory.DenseEgyptian.FourPrimeCoverage
import MathlibExt.NumberTheory.DenseEgyptian.FullLengthCofactors
import MathlibExt.NumberTheory.DenseEgyptian.ResidueEviction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-prime-power deletion and the upper bound

Multiplication by the prime-power threshold embeds a selected set of cofactors
into the required interval of denominators. Coverage modulo the underlying prime
is sufficient to lower the reduced denominator by one lcm layer.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Filter Topology Real

/-- At all sufficiently large real scales, every prime power in the large range
admits the bounded local deletion specified by `LocalEvictionAt`.

Source: [G. Martin, *Denser Egyptian fractions* (p. 244, Lemma 12)][martin2000denser]. -/
public theorem eventually_local_eviction : ∀ᶠ x : ℝ in atTop, LocalEvictionAt x := by
  filter_upwards [eventually_cofactor_supply, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ), eventually_largePowerCutoff_bounds] with x hsup hl hx hcut
  intro j hmin hmax hq w hw _
  let q := j + 1
  let p := q.minFac
  let B := x / q
  have hp : p.Prime := Nat.minFac_prime hq.ne_one
  let nonzeroMod : NeZero p := ⟨hp.ne_zero⟩
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hB₀ : 0 < B := div_pos (zero_lt_one.trans hx) hq₀
  obtain ⟨M, hc, hwide, hmany, hM⟩ := hsup q p hmin hmax hp
  obtain ⟨a, ha⟩ := exists_eviction_residue hq w hw
  obtain ⟨K, hK, hsum⟩ : ∃ K ⊆ M, (∑ m ∈ K, (m : ZMod p)⁻¹) = a := by
    by_cases hfull : p ≤ M.card
    · exact exists_inverse_subset_of_card_ge p M hfull (fun m hm ↦ (hM m hm).2.1) a
    have hpm : M.card < p := lt_of_not_ge hfull
    have hpL : log (p : ℝ) ≤ log x := log_le_log (Nat.cast_pos.mpr hp.pos)
      ((Nat.cast_le.mpr (Nat.minFac_le (Nat.succ_pos j))).trans (hmax.trans hcut.2))
    have hpl : 1 ≤ log (p : ℝ) := by
      apply (le_log_iff_exp_le (Nat.cast_pos.mpr hp.pos)).mpr
      have hmc := (Nat.cast_lt (α := ℝ)).mpr hpm
      have h₁ := one_le_pow₀ (n := 4) hl
      linarith only [Real.exp_one_lt_d9, hmany, hmc, h₁]
    apply four_prime_inverse_subset hB₀ hpl M (fun m hm ↦
      ⟨(hM m hm).1, (hM m hm).2.1, (hM m hm).2.2.2.1⟩) hpm _ _ a
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hpl) hpL 4)
        (by norm_num : (0 : ℝ) ≤ 1000)).trans hmany
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hpl) hpL 3)
        (by positivity : 0 ≤ 100 * B ^ (2 / 3 : ℝ))).trans hwide
  let e : ℕ ↪ ℕ := ⟨fun m ↦ q * m, fun _ _ h ↦ Nat.mul_left_cancel (Nat.succ_pos j) h⟩
  have hD (m : ℕ) (hm : m ∈ K) : m ∣ q.lcmUpto ∧ ¬p ∣ m :=
    ⟨(hM m (hK hm)).2.2.2.2, hp.coprime_iff_not_dvd.mp (hM m (hK hm)).2.1.symm⟩
  refine ⟨K.map e, ?_, ?_, ?_⟩
  · rw [card_map]
    exact (Nat.cast_le.mpr (card_le_card hK)).trans hc
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    obtain ⟨_, _, hlo, hhi, _⟩ := hM m (hK hm)
    change exp (-1) * x < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ x ∧ _
    simp only [Nat.cast_mul]
    refine ⟨?_, ?_, cofactor_product_layer hq (hD m hm).1 (hD m hm).2⟩
    · have he : exp (-1) * x / q < m := by simpa only [mul_div_assoc] using hlo
      simpa only [mul_comm (q : ℝ) m] using (div_lt_iff₀ hq₀).mp he
    · simpa only [mul_comm (q : ℝ) m] using (le_div_iff₀ hq₀).mp hhi
  · rw [sum_map]
    exact ha K hD hsum

/-- For every sufficiently large `k`, the rational number one is the sum of `k`
distinct positive unit fractions with denominators at most `denominatorScale k`.

Source: [G. Martin, *Denser Egyptian fractions* (p. 236, (9) with `r = 1`)][martin2000denser]. -/
public theorem eventually_exact_expansion : ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ,
    E.card = k ∧ 0 ∉ E ∧ (∑ n ∈ E, (1 : ℚ) / n) = 1 ∧
    ∀ n ∈ E, (n : ℝ) ≤ denominatorScale k :=
  expansions_of_local_eviction eventually_local_eviction

end MathlibExt.NumberTheory.DenseEgyptian
