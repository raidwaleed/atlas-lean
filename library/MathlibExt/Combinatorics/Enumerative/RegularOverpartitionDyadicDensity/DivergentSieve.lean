/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.PeriodicSieve

/-!
# Simple prime factors from a set of primes with divergent reciprocal sum

The second-moment argument behind `simple_prime_density` uses only primes whose
reciprocals have a divergent sum. So for any such set of primes, almost every natural
number has many prime factors from the set occurring to exponent one.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open Filter Finset
open Internal (avg avg_mono avg_one centered once_apply rate variance)
open scoped Topology

/- The means `rate p` over finite subsets of a set of primes with divergent reciprocal sum
are unbounded. -/
private theorem large_mean_of {Q : Set ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hdiv : ¬Summable (Q.indicator fun n : ℕ => (1 : ℝ) / n)) (C : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ Q) ∧ C < ∑ p ∈ P, rate p := by
  classical
  by_contra! h
  apply hdiv
  refine summable_of_sum_le (c := 2 * C) (fun n => ?_) (fun u => ?_)
  · simp only [Pi.zero_apply, Set.indicator_apply]
    split <;> positivity
  let P := u.filter (· ∈ Q)
  have hp : ∀ p ∈ P, p ∈ Q := fun p hmem => (mem_filter.mp hmem).2
  have he : ∑ n ∈ u, Q.indicator (fun n : ℕ => (1 : ℝ) / n) n = ∑ p ∈ P, 1 / (p : ℝ) := by
    rw [sum_filter]
    exact sum_congr rfl fun n _ => Set.indicator_apply _ _ _
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h P hp) (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hmem => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ p (hp p hmem)).two_le
  have h0 : 0 < (p : ℝ) := by linarith
  rw [rate]
  field_simp
  linarith

/- An index without `k` simple prime factors from `Q` is far from the mean, for every finite
subset `P` of `Q` whose mean exceeds `k`. -/
private theorem exceptional_bound_of {Q : Set ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p ∈ Q)
    (k : ℕ) (hμ : (k : ℝ) < ∑ p ∈ P, rate p) (n : ℕ)
    (h : ¬∃ S : Finset ℕ, k ≤ S.card ∧ ∀ q ∈ S, q ∈ Q ∧ q ∣ n ∧ ¬q ^ 2 ∣ n) :
    ((∑ p ∈ P, rate p) - k) ^ 2 ≤ ((∑ p ∈ P, centered p) n) ^ 2 := by
  let S := P.filter fun p => p ∣ n ∧ ¬p ^ 2 ∣ n
  have hc : (S.card : ℝ) < k := by
    apply Nat.cast_lt.mpr
    by_contra! he
    apply h
    refine ⟨S, he, fun p hps => ?_⟩
    obtain ⟨h1, h2⟩ := mem_filter.mp hps
    exact ⟨hp _ h1, h2⟩
  have he : (∑ p ∈ P, centered p) n = S.card - ∑ p ∈ P, rate p := by
    rw [Finset.sum_apply]
    simp only [centered, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one, once_apply, sum_sub_distrib, sum_boole, S]
  rw [he, ← neg_sq ((S.card : ℝ) - _), neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hμ.le) (sub_le_sub_left hc.le _) _

/-- **Almost all naturals have many simple prime factors from a divergent set of primes.**
Let `Q` be a set of primes such that the reciprocals of its elements have a divergent sum, and
let `k` be a natural number. Suppose a decidable predicate on the naturals holds at every index
with at least `k` distinct prime divisors in `Q` occurring to exponent one. Then the count of
successes on `0,…,X` divided by `X` tends to one. -/
public theorem simple_prime_density_of_divergent (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hdiv : ¬Summable (Q.indicator fun n : ℕ => (1 : ℝ) / n)) (k : ℕ) (R : ℕ → Prop)
    [DecidablePred R]
    (hR : ∀ (n : ℕ) (P : Finset ℕ), k ≤ P.card → (∀ q ∈ P, q ∈ Q ∧ q ∣ n ∧ ¬q ^ 2 ∣ n) → R n) :
    Tendsto (fun X : ℕ => (((Finset.range (X + 1)).filter R).card : ℝ) / X) atTop (𝓝 1) := by
  let f (n : ℕ) : ℝ := if R n then 1 else 0
  suffices Tendsto (fun X => avg X f) atTop (𝓝 1) by
    simpa only [avg, LinearMap.coe_mk, AddHom.coe_mk, f, sum_boole] using this
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨P, hp, hP⟩ := large_mean_of hQ hdiv (max (2 * k : ℝ) (4 / (1 - a)))
    let μ := ∑ p ∈ P, rate p
    let V := ∑ p ∈ P, (rate p - rate p ^ 2)
    let D := (μ - k) ^ 2
    have hk : 2 * (k : ℝ) < μ := (le_max_left _ _).trans_lt hP
    have hε : 4 < μ * (1 - a) :=
      (div_lt_iff₀ (by linarith : 0 < 1 - a)).mp ((le_max_right _ _).trans_lt hP)
    have hk' : (k : ℝ) < μ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hD : 0 < D := pow_pos (sub_pos.mpr hk') _
    have hV : V ≤ μ := sum_le_sum fun p _ => sub_le_self _ (sq_nonneg _)
    have hb : a < 1 - D⁻¹ * V := by
      rw [inv_mul_eq_div, lt_sub_comm, div_lt_iff₀ hD]
      have hμ : 0 < μ := lt_of_le_of_lt (by positivity) hk'
      have hs : μ ^ 2 ≤ 4 * D := by
        dsimp [D]
        nlinarith [mul_nonneg (show 0 ≤ μ - 2 * k by linarith)
          (show 0 ≤ 3 * μ - 2 * k by linarith)]
      nlinarith [mul_lt_mul_of_pos_left hε hμ, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha.le)]
    have ht := avg_one.sub ((variance P (fun p h => hQ p (hp p h))).const_mul D⁻¹)
    filter_upwards [ht.eventually (lt_mem_nhds hb)] with X hX
    refine lt_of_lt_of_le hX ?_
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    refine avg_mono X (fun n => ?_)
    simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, f]
    by_cases h : R n
    · rw [ite_eq_left h]
      exact sub_le_self _ (by positivity)
    rw [ite_eq_right h, sub_nonpos, inv_mul_eq_div, le_div_iff₀ hD, one_mul]
    apply exceptional_bound_of hp k hk'
    rintro ⟨S, hc, hs⟩
    exact h (hR n S hc hs)
  · filter_upwards [avg_one.eventually (gt_mem_nhds hb)] with X hX
    exact lt_of_le_of_lt (avg_mono X (f := f) (g := 1) (fun n => by
      simp only [f, Pi.one_apply]; split <;> norm_num)) hX

end MetaMathlibExt.RegularOverpartitionDyadicDensity
