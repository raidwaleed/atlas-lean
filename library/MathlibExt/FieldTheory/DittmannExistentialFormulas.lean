/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.WithBot
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Existential ring formulas for the maximal ideal and the valuation ring

Let `M` be a complete field of characteristic zero with a valuation `v` whose values on the nonzero
elements are the numbers `k / 2`, with `v p = 1` for a prime `p`. Let `n > 2` be a natural number
that is not divisible by `p`.

* `existential_formula_for_maximal_ideal`: `x` has a positive value if and only if
  `p * y ^ n = p + x ^ n` for some `y`.
* `existential_formula_for_valuation_ring`: `x` has a nonnegative value if and only if
  `y ^ n = 1 + p * x ^ n` for some `y`.

Both proofs use that `1 + u` is an `n`-th power if `u` has a positive value
(`exists_pow_eq_one_add`). For `v u > 0` we iterate `f z = z - ((1 + z) ^ n - (1 + u)) / n`, using
the derivative at `z = 0`. This map preserves the ball `v z ≥ 1 / 2`, and for `z` and `w` in that
ball `v (f z - f w) ≥ v (z - w) + 1 / 2`. Thus the iterates of `0` converge by completeness. For the
converse directions, the values of `p * y ^ n` and `x ^ n` differ for `x ≠ 0`: otherwise
`2 = n * (k - l)` for integers `k` and `l` (`ne_of_two_lt`). The proofs do not need that every
`k / 2` is a value. The hypothesis `hv_onto` is part of the targets.

## References

* [P. Dittmann, *Two examples concerning existential undecidability in
  fields*][dittmann2022twoexamples] (not read; unverified)
-/

public section

namespace WantedExt.Logic.DittmannFormulas

variable {M : Type*} [Field M] {v : AddValuation M (WithTop ℚ)}

private theorem le_mul {a b : M} {c d : ℚ} (ha : (c : WithTop ℚ) ≤ v a)
    (hb : (d : WithTop ℚ) ≤ v b) : ((c + d : ℚ) : WithTop ℚ) ≤ v (a * b) := by
  rw [v.map_mul, WithTop.coe_add]
  exact add_le_add ha hb

private theorem le_add {a b : M} {c : WithTop ℚ} (ha : c ≤ v a) (hb : c ≤ v b) : c ≤ v (a + b) :=
  (le_min ha hb).trans (v.map_add a b)

private theorem le_sub {a b : M} {c : WithTop ℚ} (ha : c ≤ v a) (hb : c ≤ v b) : c ≤ v (a - b) :=
  (le_min ha hb).trans (v.map_sub a b)

private theorem le_natCast (n : ℕ) : ((0 : ℚ) : WithTop ℚ) ≤ v (n : M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_add ih (by simp)

/-- Let `p` be a prime with `v p = 1`. A natural number that is not divisible by `p` has the value
`0`. -/
private theorem natCast_eq_zero {p : ℕ} (hp : p.Prime) (hvp : v (p : M) = 1) {n : ℕ}
    (hpn : ¬p ∣ n) : v (n : M) = 0 := by
  refine le_antisymm (not_lt.1 fun hn => ?_) (by exact_mod_cast le_natCast (v := v) n)
  have hint (k : ℤ) : 0 ≤ v (k : M) := by
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact_mod_cast le_natCast (v := v) m
    · rw [Int.cast_neg, v.map_neg]
      exact_mod_cast le_natCast (v := v) m
  have hb := Nat.gcd_eq_gcd_ab n p
  rw [Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn).symm] at hb
  have hb' : (n : M) * (n.gcdA p : M) + (p : M) * (n.gcdB p : M) = 1 := by
    have := congrArg (Int.cast : ℤ → M) hb.symm
    push_cast at this
    exact this
  have h1 : 0 < v ((n : M) * (n.gcdA p : M)) := by
    rw [v.map_mul]
    exact add_pos_of_pos_of_nonneg hn (hint _)
  have h2 : 0 < v ((p : M) * (n.gcdB p : M)) := by
    rw [v.map_mul, hvp]
    exact add_pos_of_pos_of_nonneg one_pos (hint _)
  have h3 := (lt_min h1 h2).trans_le (v.map_add _ _)
  rw [hb', v.map_one] at h3
  exact lt_irrefl _ h3

/-- For `z` and `w` of value at least `1 / 2`, the difference of the `n`-th powers of `1 + z` and
`1 + w` is `z - w` times a number that differs from `n` by a number of value at least `1 / 2`. -/
private theorem exists_pow_sub_pow (n : ℕ) {z w : M} (hz : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v z)
    (hw : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v w) :
    ∃ r, ((1 / 2 : ℚ) : WithTop ℚ) ≤ v r ∧ (1 + z) ^ n - (1 + w) ^ n = (z - w) * (n + r) := by
  have key (n : ℕ) {z w : M} (hz : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v z)
      (hpow : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v ((1 + w) ^ n - 1))
      (h : ∃ r, ((1 / 2 : ℚ) : WithTop ℚ) ≤ v r ∧ (1 + z) ^ n - (1 + w) ^ n = (z - w) * (n + r)) :
      ∃ r, ((1 / 2 : ℚ) : WithTop ℚ) ≤ v r ∧
        (1 + z) ^ (n + 1) - (1 + w) ^ (n + 1) = (z - w) * ((n + 1 : ℕ) + r) := by
    obtain ⟨r, hr, h⟩ := h
    have hzn : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v (z * (n + r)) := by
      have h0 : ((0 : ℚ) : WithTop ℚ) ≤ v ((n : M) + r) :=
        le_add (le_natCast n) (le_trans (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1 / 2)) hr)
      simpa using le_mul hz h0
    refine ⟨r + z * (n + r) + ((1 + w) ^ n - 1), le_add (le_add hr hzn) hpow, ?_⟩
    push_cast
    linear_combination (1 + z) * h
  have hone (n : ℕ) : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v ((1 + w) ^ n - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : (1 + w) ^ (n + 1) - 1 = ((1 + w) ^ n - 1) + (((1 + w) ^ n - 1) * w + w) := by ring
      rw [h]
      refine le_add ih (le_add ?_ hw)
      refine le_trans ?_ (le_mul ih hw)
      exact_mod_cast (by norm_num : (1 / 2 : ℚ) ≤ 1 / 2 + 1 / 2)
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih => exact key n hz (hone n) ih

/-- **Hensel's lemma for roots.** In a complete field whose nonzero elements have the values
`k / 2`, let `n` have the value `0` and let `u` have a value of at least `1 / 2`. Then `1 + u` is an
`n`-th power. -/
private theorem exists_pow_eq_one_add
    (hv : ∀ x : M, x ≠ 0 → ∃ k : ℤ, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    (hcomplete : ∀ s : ℕ → M,
      (∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ∀ m' ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - s m')) →
        ∃ L : M, ∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - L))
    {n : ℕ} (hn : v (n : M) = 0) {u : M} (hu : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v u) :
    ∃ y : M, y ^ n = 1 + u := by
  have hn0 : (n : M) ≠ 0 := fun h => by simp [h] at hn
  -- Dividing by `n` does not change the value.
  have hdiv {a b : M} (h : (n : M) * a = b) : v a = v b := by rw [← h, v.map_mul, hn, zero_add]
  -- Modified Newton iteration, with the derivative frozen at `z = 0`.
  let f (z : M) : M := z - ((1 + z) ^ n - (1 + u)) / n
  have hf (z : M) : (n : M) * (z - f z) = (1 + z) ^ n - (1 + u) := by
    simp only [f]
    field_simp
    ring
  have hhalf {z : M} (hz : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v z) :
      ((1 / 2 : ℚ) : WithTop ℚ) ≤ v (f z) := by
    obtain ⟨r, hr, h⟩ := exists_pow_sub_pow n hz (w := 0) (by simp)
    have h' : (n : M) * f z = u - z * r := by
      have := hf z
      rw [add_zero, one_pow, sub_zero] at h
      linear_combination -h - this
    rw [hdiv h']
    refine le_sub hu (le_trans ?_ (le_mul hz hr))
    exact_mod_cast (by norm_num : (1 / 2 : ℚ) ≤ 1 / 2 + 1 / 2)
  have hcontr {z w : M} (hz : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v z)
      (hw : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v w) {c : ℚ} (hc : (c : WithTop ℚ) ≤ v (z - w)) :
      ((c + 1 / 2 : ℚ) : WithTop ℚ) ≤ v (f z - f w) := by
    obtain ⟨r, hr, h⟩ := exists_pow_sub_pow n hz hw
    have h' : (n : M) * (f z - f w) = -((z - w) * r) := by
      have h1 := hf z
      have h2 := hf w
      linear_combination h2 - h1 - h
    rw [hdiv h', v.map_neg]
    exact le_mul hc hr
  let s (k : ℕ) : M := f^[k] 0
  have hs (k : ℕ) : s (k + 1) = f (s k) := Function.iterate_succ_apply' f k 0
  have hs2 (k : ℕ) : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v (s k) := by
    induction k with
    | zero => simp [s]
    | succ k ih => rw [hs]; exact hhalf ih
  have hstep (k : ℕ) : ((((k : ℚ) + 1) / 2 : ℚ) : WithTop ℚ) ≤ v (s (k + 1) - s k) := by
    induction k with
    | zero =>
      have := hs2 1
      simpa [s] using this
    | succ k ih =>
      have h := hcontr (hs2 (k + 1)) (hs2 k) ih
      rw [← hs, ← hs] at h
      refine le_trans (le_of_eq ?_) h
      congr 1
      push_cast
      ring
  have hcauchy (k j : ℕ) : ((((k : ℚ) + 1) / 2 : ℚ) : WithTop ℚ) ≤ v (s (k + j) - s k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : s (k + (j + 1)) - s k = (s (k + j + 1) - s (k + j)) + (s (k + j) - s k) := by
        rw [← add_assoc]
        ring
      rw [h]
      refine le_add (le_trans ?_ (hstep (k + j))) ih
      have : ((k : ℚ) + 1) / 2 ≤ (((k + j : ℕ) : ℚ) + 1) / 2 := by
        push_cast
        have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
        linarith
      exact_mod_cast this
  have hbig (K : ℤ) {k : ℕ} (hk : (2 * K).toNat ≤ k) :
      ((K : ℚ) : WithTop ℚ) ≤ ((((k : ℚ) + 1) / 2 : ℚ) : WithTop ℚ) := by
    have h1 : 2 * K ≤ k := (Int.self_le_toNat _).trans (by exact_mod_cast hk)
    have h2 : (2 : ℚ) * K ≤ k := by exact_mod_cast h1
    exact_mod_cast (by linarith : (K : ℚ) ≤ ((k : ℚ) + 1) / 2)
  obtain ⟨L, hL⟩ := hcomplete s fun K => ⟨(2 * K).toNat, fun m hm m' hm' => by
    rcases le_total m m' with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [v.map_sub_swap]
      exact (hbig K hm).trans (hcauchy m j)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hbig K hm').trans (hcauchy m' j)⟩
  have hL2 : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v L := by
    obtain ⟨N, hN⟩ := hL 1
    have h : L = s N - (s N - L) := by ring
    rw [h]
    refine le_sub (hs2 N) (le_trans ?_ (hN N le_rfl))
    exact_mod_cast (by norm_num : (1 / 2 : ℚ) ≤ ((1 : ℤ) : ℚ))
  refine ⟨1 + L, sub_eq_zero.1 (by_contra fun hne => ?_)⟩
  -- The value of the difference is at least every integer.
  have hall (K : ℤ) : ((K : ℚ) : WithTop ℚ) ≤ v ((1 + L) ^ n - (1 + u)) := by
    obtain ⟨N, hN⟩ := hL K
    let m := max N (2 * K).toNat
    obtain ⟨r, hr, h⟩ := exists_pow_sub_pow n hL2 (hs2 m)
    have hsplit : (1 + L) ^ n - (1 + u) = (L - s m) * (n + r) + (n : M) * (s m - s (m + 1)) := by
      rw [hs, hf, ← h]
      ring
    rw [hsplit]
    refine le_add ?_ ?_
    · have h0 : ((0 : ℚ) : WithTop ℚ) ≤ v ((n : M) + r) :=
        le_add (le_natCast n) (le_trans (by exact_mod_cast (by norm_num : (0 : ℚ) ≤ 1 / 2)) hr)
      have h1 := hN m (le_max_left _ _)
      rw [v.map_sub_swap] at h1
      simpa using le_mul h1 h0
    · rw [v.map_mul, hn, zero_add, v.map_sub_swap]
      exact (hbig K (le_max_right _ _)).trans (hstep m)
  obtain ⟨k, hk⟩ := hv _ hne
  have h := hall (|k| + 1)
  rw [hk] at h
  have h' : (((|k| + 1 : ℤ)) : ℚ) ≤ (k : ℚ) / 2 := by exact_mod_cast h
  push_cast at h'
  have := le_abs_self (k : ℚ)
  have := abs_nonneg (k : ℚ)
  linarith

/-- If the nonzero elements have the values `k / 2`, then a positive value is at least `1 / 2`. -/
private theorem half_le (hv : ∀ x : M, x ≠ 0 → ∃ k : ℤ, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    {x : M} (hx : 0 < v x) : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v x := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨k, hk⟩ := hv x h0
  rw [hk] at hx ⊢
  have h1 : (0 : ℚ) < (k : ℚ) / 2 := by exact_mod_cast hx
  have h2 : (0 : ℚ) < k := by linarith
  have h3 : (1 : ℤ) ≤ k := by exact_mod_cast h2
  have h4 : (1 : ℚ) ≤ k := by exact_mod_cast h3
  exact_mod_cast (by linarith : (1 / 2 : ℚ) ≤ (k : ℚ) / 2)

/-- Let the nonzero elements have the values `k / 2`, and let `v p = 1`. For `n > 2` the values of
`p * y ^ n` and `x ^ n` differ, if `x` is not `0`. -/
private theorem ne_of_two_lt (hv : ∀ x : M, x ≠ 0 → ∃ k : ℤ, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    {p n : ℕ} (hvp : v (p : M) = 1) (hn : 2 < n) {x y : M} (hx : x ≠ 0) :
    v ((p : M) * y ^ n) ≠ v (x ^ n) := by
  intro h
  obtain ⟨k, hk⟩ := hv x hx
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero, v.map_zero, v.map_pow, hk] at h
    exact WithTop.coe_ne_top (h.symm.trans (by rfl) : ((n • ((k : ℚ) / 2) : ℚ) : WithTop ℚ) = ⊤)
  obtain ⟨l, hl⟩ := hv y hy
  rw [v.map_mul, v.map_pow, v.map_pow, hvp, hk, hl] at h
  have h' : 1 + (n : ℚ) * ((l : ℚ) / 2) = n * ((k : ℚ) / 2) := by
    have : ((1 + n • ((l : ℚ) / 2) : ℚ) : WithTop ℚ) = ((n • ((k : ℚ) / 2) : ℚ) : WithTop ℚ) := h
    simpa [nsmul_eq_mul] using WithTop.coe_injective this
  have h2 : (n : ℚ) * (k - l) = 2 := by linarith
  have h3 : (n : ℤ) * (k - l) = 2 := by exact_mod_cast h2
  have := Int.le_of_dvd two_pos ⟨_, h3.symm⟩
  omega

end WantedExt.Logic.DittmannFormulas

open WantedExt.Logic.DittmannFormulas

namespace WantedExt.Logic.DittmannMaximalIdealFormulaWanted

/-- **An existential ring formula for the maximal ideal in Dittmann's construction.** Let $p$ be
a prime and $M$ a field of characteristic zero with an additive valuation $v$ (`v`, with values in
`WithTop ℚ`, so that $v(0) = +\infty$ is `⊤`, $v(xy) = v(x) + v(y)$ and
$v(x + y) \ge \min(v(x), v(y))$) taking the nonzero elements of $M$ onto $\tfrac12\mathbb Z$,
with $v(p) = 1$. Assume that $M$ is complete for $d(x, y) = 2^{-v(x - y)}$: every sequence
$(s_m)$ with $v(s_m - s_{m'}) \to +\infty$ as $m, m' \to \infty$ has a limit $L \in M$ with
$v(s_m - L) \to +\infty$. Write $\mathfrak m_M = \{x \in M : v(x) > 0\}$ for the maximal ideal of
the valuation ring $\{x \in M : v(x) \ge 0\}$. Then for each integer $n > 2$ with $p \nmid n$ and
each $x \in M$,
$$x \in \mathfrak m_M \iff \exists y \in M\ (p y^n = p + x^n).$$
Here $p$ is the sum of $p$ copies of $1$ and the powers are repeated products, so for each such
$n$ the right-hand side is a parameter-free existential formula in the ring language
$\{+, -, \cdot, 0, 1\}$.

Source: [P. Dittmann, *Two examples concerning existential undecidability in fields* (§5, proof
of Theorem 5.1, p. 8)][dittmann2022twoexamples], where it is stated, in the equivalent form
$1 + x^n/p = y^n$, for the field of that proof and attributed to Hensel's lemma; published in
J. Symb. Log. 90(2) (2025), 552–563 (not read; unverified). -/
theorem existential_formula_for_maximal_ideal {M : Type*} [Field M] [CharZero M]
    (p : ℕ) (hp : p.Prime) (v : AddValuation M (WithTop ℚ))
    (hv : ∀ x : M, x ≠ 0 → ∃ k : ℤ, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    (hv_onto : ∀ k : ℤ, ∃ x : M, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    (hvp : v (p : M) = 1)
    (hcomplete : ∀ s : ℕ → M,
      (∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ∀ m' ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - s m')) →
        ∃ L : M, ∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - L))
    (n : ℕ) (hn : 2 < n) (hpn : ¬ p ∣ n) (x : M) :
    0 < v x ↔ ∃ y : M, (p : M) * y ^ n = (p : M) + x ^ n := by
  have _ := hv_onto
  have hp0 : (p : M) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  constructor
  · intro hx
    have hx2 := half_le hv hx
    -- The value of `x ^ n / p` is at least `n / 2 - 1`, so it is at least `1 / 2`.
    have hu : ((1 / 2 : ℚ) : WithTop ℚ) ≤ v (x ^ n / p) := by
      have hpow : (((n : ℚ) / 2 : ℚ) : WithTop ℚ) ≤ v (x ^ n) := by
        rw [v.map_pow]
        refine le_trans (le_of_eq ?_) (nsmul_le_nsmul_right hx2 n)
        have : (n : ℚ) / 2 = n • (1 / 2 : ℚ) := by rw [nsmul_eq_mul]; ring
        rw [this]
        rfl
      by_cases h0 : x ^ n / (p : M) = 0
      · simp [h0]
      obtain ⟨k, hk⟩ := hv _ h0
      have hmul : x ^ n = (p : M) * (x ^ n / p) := by field_simp
      rw [hmul, v.map_mul, hvp, hk] at hpow
      rw [hk]
      have h1 : (n : ℚ) / 2 ≤ 1 + (k : ℚ) / 2 := by exact_mod_cast hpow
      have h2 : (3 : ℚ) ≤ n := by exact_mod_cast hn
      exact_mod_cast (by linarith : (1 / 2 : ℚ) ≤ (k : ℚ) / 2)
    obtain ⟨y, hy⟩ := exists_pow_eq_one_add hv hcomplete (natCast_eq_zero hp hvp hpn) hu
    exact ⟨y, by rw [hy]; field_simp⟩
  · rintro ⟨y, hy⟩
    by_contra hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    -- Then `p + x ^ n` has the value of `x ^ n`.
    have hlt : v (x ^ n) < v (p : M) := by
      rw [v.map_pow, hvp]
      exact (nsmul_nonpos (not_lt.1 hx) n).trans_lt one_pos
    refine ne_of_two_lt hv hvp hn hx0 (y := y) ?_
    rw [hy]
    exact v.map_add_eq_of_lt_right hlt

end WantedExt.Logic.DittmannMaximalIdealFormulaWanted

namespace WantedExt.Logic.DittmannValuationRingFormulaWanted

/-- **An existential ring formula for the valuation ring in Dittmann's construction.** Let $p$ be
a prime and $M$ a field of characteristic zero with an additive valuation $v$ (`v`, with values in
`WithTop ℚ`, so that $v(0) = +\infty$ is `⊤`, $v(xy) = v(x) + v(y)$ and
$v(x + y) \ge \min(v(x), v(y))$) taking the nonzero elements of $M$ onto $\tfrac12\mathbb Z$,
with $v(p) = 1$. Assume that $M$ is complete for $d(x, y) = 2^{-v(x - y)}$: every sequence
$(s_m)$ with $v(s_m - s_{m'}) \to +\infty$ as $m, m' \to \infty$ has a limit $L \in M$ with
$v(s_m - L) \to +\infty$. Write $\mathcal O_M = \{x \in M : v(x) \ge 0\}$ for its valuation
ring. Then for each integer $n > 2$ with $p \nmid n$ and each $x \in M$,
$$x \in \mathcal O_M \iff \exists y \in M\ (y^n = 1 + p x^n).$$
Here $p$ is the sum of $p$ copies of $1$ and the powers are repeated products, so for each such
$n$ the right-hand side is a parameter-free existential formula in the ring language
$\{+, -, \cdot, 0, 1\}$.

Source: [P. Dittmann, *Two examples concerning existential undecidability in fields* (§5, proof
of Theorem 5.1, p. 8)][dittmann2022twoexamples], where it is stated for the field of that proof
and attributed to Hensel's lemma; published in J. Symb. Log. 90(2) (2025), 552–563 (not read;
unverified). -/
theorem existential_formula_for_valuation_ring {M : Type*} [Field M] [CharZero M]
    (p : ℕ) (hp : p.Prime) (v : AddValuation M (WithTop ℚ))
    (hv : ∀ x : M, x ≠ 0 → ∃ k : ℤ, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    (hv_onto : ∀ k : ℤ, ∃ x : M, v x = (((k : ℚ) / 2 : ℚ) : WithTop ℚ))
    (hvp : v (p : M) = 1)
    (hcomplete : ∀ s : ℕ → M,
      (∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ∀ m' ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - s m')) →
        ∃ L : M, ∀ k : ℤ, ∃ N : ℕ, ∀ m ≥ N, ((k : ℚ) : WithTop ℚ) ≤ v (s m - L))
    (n : ℕ) (hn : 2 < n) (hpn : ¬ p ∣ n) (x : M) :
    0 ≤ v x ↔ ∃ y : M, y ^ n = 1 + (p : M) * x ^ n := by
  have _ := hv_onto
  constructor
  · intro hx
    refine exists_pow_eq_one_add hv hcomplete (natCast_eq_zero hp hvp hpn) (half_le hv ?_)
    rw [v.map_mul, v.map_pow, hvp]
    exact add_pos_of_pos_of_nonneg one_pos (nsmul_nonneg hx n)
  · rintro ⟨y, hy⟩
    by_contra hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hp0 : (p : M) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    -- The value of `p * x ^ n` is negative, so it is the value of `1 + p * x ^ n`.
    have hneg : v ((p : M) * x ^ n) < v (1 : M) := by
      obtain ⟨k, hk⟩ := hv x hx0
      rw [hk] at hx
      have h1 : (k : ℚ) / 2 < 0 := by exact_mod_cast not_le.1 hx
      have h2 : (k : ℚ) < 0 := by linarith
      have h3 : k < 0 := by exact_mod_cast h2
      have h4 : (k : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h3
      have h5 : (3 : ℚ) ≤ n := by exact_mod_cast hn
      have h6 : 1 + n • ((k : ℚ) / 2) < 0 := by
        rw [nsmul_eq_mul]
        nlinarith
      rw [v.map_mul, v.map_pow, hvp, hk, v.map_one]
      exact WithTop.coe_lt_coe.2 h6
    -- So the value of `y ^ n` is the value of `p * x ^ n`, which is impossible for `n > 2`.
    have hval : v (y ^ n) = v ((p : M) * x ^ n) := by
      rw [hy]
      exact v.map_add_eq_of_lt_right hneg
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega), v.map_zero] at hval
      rw [← hval] at hneg
      exact not_top_lt hneg
    exact ne_of_two_lt hv hvp hn hy0 hval.symm

end WantedExt.Logic.DittmannValuationRingFormulaWanted
