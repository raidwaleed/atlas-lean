/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Rational structure of pseudo-greedy expansions

For a positive rational number `r = p / q`, the remainders `xₙ` and gaps `εₙ` of the
pseudo-greedy expansion `(aₙ)` admit integer numerators `cₙ > 0` and `eₙ` relative to
`dₙ = q * ∏ k < n, aₖ`. The sequence `(cₙ)` satisfies `cₙ₊₁ = cₙ - eₙ` with
`-cₙ / 2 ≤ eₙ < cₙ / 2`, yielding both `cₙ = O((∏ k < n, aₖ) / aₙ)` and the exponential
bound `cₙ = O(1.5 ^ n)`.

## References

* Junnosuke Koizumi, *Irrationality of the Reciprocal Sum of Doubly Exponential Sequences*,
  *INTEGERS* 26 (2026), Article A28, pp. 1–17, Lemma 4.
  <https://math.colgate.edu/~integers/aa28/aa28.pdf>
-/

open Filter

namespace MetaMathlibExt

@[expose] public section

/-- **Structure of the pseudo-greedy expansion of a rational.** Let $p$ and $q$ be positive
integers, let $r = p/q$, and let $(x_n)$, $(a_n)$ and $(\varepsilon_n)$ be the remainder
sequence, the pseudo-greedy expansion and the gap sequence of $r$. Put
$d_n = q a_0 a_1 \cdots a_{n-1}$ (so $d_0 = q$). Then there are positive integers $c_n$ and
integers $e_n$ ($n \ge 0$) such that for every $n$ we have $x_n = c_n / d_n$,
$\varepsilon_n = e_n / c_n$, $e_n \equiv d_n \pmod{c_n}$, $-c_n/2 \le e_n < c_n/2$,
$a_n = (d_n - e_n)/c_n + 1$, $c_{n+1} = c_n - e_n$ and $d_{n+1} = d_n a_n$. Moreover, as
$n \to \infty$, $c_n = O(a_0 \cdots a_{n-1} / a_n)$ and $c_n = O(1.5^n)$.

Source: Junnosuke Koizumi, *Irrationality of the Reciprocal Sum of Doubly Exponential
Sequences*, INTEGERS 26 (2026), Article A28, Lemma 4 (`integers-2026-A28-lem-4`). -/
theorem pseudoGreedyExpansion_rational_structure {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) :
    let r : ℝ := p / q
    let a : ℕ → ℤ := pseudoGreedyExpansion r
    let d : ℕ → ℤ := fun n => q * ∏ k ∈ Finset.range n, a k
    ∃ (c : ℕ → ℕ) (e : ℕ → ℤ),
      (∀ n, 0 < c n ∧ pseudoGreedyRemainder r n = (c n : ℝ) / d n ∧
        pseudoGreedyGap r n = (e n : ℝ) / c n) ∧
      (∀ n, e n ≡ d n [ZMOD c n] ∧ -(c n : ℝ) / 2 ≤ e n ∧ (e n : ℝ) < c n / 2 ∧
        (a n : ℝ) = (d n - e n : ℝ) / c n + 1 ∧ (c (n + 1) : ℤ) = c n - e n ∧
        d (n + 1) = d n * a n) ∧
      (fun n => (c n : ℝ)) =O[atTop] (fun n => (∏ k ∈ Finset.range n, (a k : ℝ)) / a n) ∧
      (fun n => (c n : ℝ)) =O[atTop] (fun n => (1.5 : ℝ) ^ n) := by
  dsimp only
  let r : ℝ := (p : ℝ) / q
  let a : ℕ → ℤ := pseudoGreedyExpansion r
  let d : ℕ → ℤ := fun n => (q : ℤ) * ∏ k ∈ Finset.range n, a k
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr : 0 < r := div_pos hp_pos hq_pos
  have hrem_pos (n : ℕ) : 0 < pseudoGreedyRemainder r n := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [pseudoGreedyRemainder_succ, sub_pos, one_div]
      refine inv_lt_of_inv_lt₀ ih ?_
      change (pseudoGreedyRemainder r n)⁻¹ < (pseudoGreedyExpansion r n : ℝ)
      unfold pseudoGreedyExpansion
      linarith [Int.lt_floor_add_one ((pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2)]
  have ha_pos (n : ℕ) : 0 < a n := pseudoGreedyExpansion_pos hr n
  have ha_real (n : ℕ) : (0 : ℝ) < a n := by exact_mod_cast ha_pos n
  have hd_pos (n : ℕ) : 0 < d n := by
    refine mul_pos (by exact_mod_cast hq) ?_
    exact Finset.prod_pos fun k _ => ha_pos k
  have hd_real (n : ℕ) : (0 : ℝ) < d n := by exact_mod_cast hd_pos n
  have hd_succ (n : ℕ) : d (n + 1) = d n * a n := by
    dsimp only [d]
    rw [Finset.prod_range_succ, mul_assoc]
  let cInt : ℕ → ℤ := fun n => Nat.rec (p : ℤ) (fun k t => t * a k - d k) n
  have hc_rem (n : ℕ) : pseudoGreedyRemainder r n = (Int.cast (cInt n) : ℝ) / (d n : ℝ) := by
    induction n with
    | zero =>
      dsimp only [pseudoGreedyRemainder, cInt, d]
      rw [Finset.range_zero, Finset.prod_empty, mul_one]
      change r = (Int.cast (p : ℤ) : ℝ) / ((q : ℤ) : ℝ)
      rw [Int.cast_natCast, Int.cast_natCast]
      rfl
    | succ n ih =>
      rw [pseudoGreedyRemainder_succ, ih, hd_succ]
      change (Int.cast (cInt n) : ℝ) / (d n : ℝ) - 1 / (a n : ℝ) =
        (Int.cast (cInt n * a n - d n) : ℝ) / (Int.cast (d n * a n) : ℝ)
      push_cast
      have hdne : (d n : ℝ) ≠ 0 := (hd_real n).ne'
      have hane : (a n : ℝ) ≠ 0 := (ha_real n).ne'
      rw [eq_div_iff (mul_ne_zero hdne hane)]
      calc
        ((Int.cast (cInt n) : ℝ) / (d n : ℝ) - 1 / (a n : ℝ)) * ((d n : ℝ) * (a n : ℝ))
            = ((Int.cast (cInt n) : ℝ) / (d n : ℝ) * (d n : ℝ)) * (a n : ℝ) -
              (d n : ℝ) * (1 / (a n : ℝ) * (a n : ℝ)) := by ring
        _ = (Int.cast (cInt n) : ℝ) * (a n : ℝ) - (d n : ℝ) := by
            rw [div_mul_cancel₀ _ hdne, div_mul_cancel₀ _ hane, mul_one]
  have hcInt_pos (n : ℕ) : 0 < cInt n := by
    have hpos := hrem_pos n
    rw [hc_rem n, div_pos_iff_of_pos_right (hd_real n)] at hpos
    exact_mod_cast hpos
  let c : ℕ → ℕ := fun n => (cInt n).toNat
  have hc_cast (n : ℕ) : (c n : ℤ) = cInt n := Int.toNat_of_nonneg (hcInt_pos n).le
  have hc_pos (n : ℕ) : 0 < c n := by
    have h := hcInt_pos n
    rw [← hc_cast n] at h
    exact_mod_cast h
  have hc_real (n : ℕ) : (0 : ℝ) < c n := by exact_mod_cast hc_pos n
  have hrem (n : ℕ) : pseudoGreedyRemainder r n = (c n : ℝ) / d n := by
    rw [hc_rem n, ← hc_cast n, Int.cast_natCast]
  let e : ℕ → ℤ := fun n => (c n : ℤ) - c (n + 1)
  have he_eq (n : ℕ) : e n = (c n : ℤ) + d n - (c n : ℤ) * a n := by
    have hstep : (c (n + 1) : ℤ) = (c n : ℤ) * a n - d n := by
      rw [hc_cast (n + 1), hc_cast n]
    dsimp only [e]
    omega
  have hgap (n : ℕ) : pseudoGreedyGap r n = (e n : ℝ) / c n := by
    rw [pseudoGreedyGap, hrem n, inv_div]
    have he' : (e n : ℝ) = (c n : ℝ) + d n - (c n : ℝ) * a n := by
      have h := congrArg (Int.cast (R := ℝ)) (he_eq n)
      push_cast at h
      exact h
    rw [he']
    have hcn : (c n : ℝ) ≠ 0 := (hc_real n).ne'
    change (d n : ℝ) / (c n : ℝ) + 1 - (a n : ℝ) =
      ((c n : ℝ) + (d n : ℝ) - (c n : ℝ) * (a n : ℝ)) / (c n : ℝ)
    rw [eq_div_iff hcn]
    calc
      ((d n : ℝ) / (c n : ℝ) + 1 - (a n : ℝ)) * (c n : ℝ)
          = (d n : ℝ) / (c n : ℝ) * (c n : ℝ) + (c n : ℝ) - (c n : ℝ) * (a n : ℝ) := by ring
      _ = (c n : ℝ) + (d n : ℝ) - (c n : ℝ) * (a n : ℝ) := by
          rw [div_mul_cancel₀ _ hcn]
          ring
  have hgap_lb (n : ℕ) : -(1 / 2 : ℝ) ≤ pseudoGreedyGap r n := by
    rw [pseudoGreedyGap]
    have hfl : (a n : ℝ) ≤ (pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2 :=
      Int.floor_le ((pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2)
    change -(1 / 2 : ℝ) ≤ (pseudoGreedyRemainder r n)⁻¹ + 1 - (a n : ℝ)
    linarith
  have hgap_ub (n : ℕ) : pseudoGreedyGap r n < 1 / 2 := by
    rw [pseudoGreedyGap]
    have hfl : (pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2 < (a n : ℝ) + 1 :=
      Int.lt_floor_add_one ((pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2)
    change (pseudoGreedyRemainder r n)⁻¹ + 1 - (a n : ℝ) < 1 / 2
    linarith
  refine ⟨c, e, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨hc_pos n, hrem n, hgap n⟩
  · intro n
    refine ⟨?_, ?_, ?_, ?_, ?_, hd_succ n⟩
    · rw [Int.modEq_iff_dvd]
      refine ⟨a n - 1, ?_⟩
      have h := he_eq n
      calc
        d n - e n = (c n : ℤ) * a n - c n := by omega
        _ = (c n : ℤ) * (a n - 1) := by ring
    · have hlb := hgap_lb n
      rw [hgap n, le_div_iff₀ (hc_real n)] at hlb
      linarith
    · have hub := hgap_ub n
      rw [hgap n, div_lt_iff₀ (hc_real n)] at hub
      linarith
    · have h := congrArg (Int.cast (R := ℝ)) (he_eq n)
      push_cast at h
      have hcn : (c n : ℝ) ≠ 0 := (hc_real n).ne'
      calc
        (a n : ℝ) = ((c n : ℝ) * (a n : ℝ)) / (c n : ℝ) :=
          (mul_div_cancel_left₀ (a n : ℝ) hcn).symm
        _ = ((d n : ℝ) - (e n : ℝ) + (c n : ℝ)) / (c n : ℝ) := by
          congr 1
          linarith
        _ = (d n - e n : ℝ) / c n + 1 := by
          rw [add_div, div_self hcn, ← Int.cast_sub]
    · dsimp only [e]
      ring
  · have hsum := hasSum_one_div_pseudoGreedyExpansion hr
    have hlarge : ∀ᶠ n in atTop, (3 : ℝ) ≤ (a n : ℝ) := by
      have h0 := hsum.summable.tendsto_atTop_zero.eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 3))
      filter_upwards [h0] with n hn
      exact ((one_div_lt_one_div (ha_real n) (by norm_num)).mp hn).le
    refine Asymptotics.IsBigO.of_bound (2 * (q : ℝ)) ?_
    filter_upwards [hlarge] with n hn
    have hinv : (a n : ℝ) / 2 ≤ (pseudoGreedyRemainder r n)⁻¹ := by
      have hfl : (a n : ℝ) ≤ (pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2 :=
        Int.floor_le ((pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2)
      linarith
    have hrem_le : pseudoGreedyRemainder r n ≤ 2 / (a n : ℝ) := by
      have h2 : ((pseudoGreedyRemainder r n)⁻¹)⁻¹ ≤ ((a n : ℝ) / 2)⁻¹ :=
        (inv_le_inv₀ (inv_pos.mpr (hrem_pos n)) (by linarith)).mpr hinv
      rw [inv_inv, inv_div] at h2
      exact h2
    rw [hrem n, div_le_iff₀ (hd_real n)] at hrem_le
    have hd_eq : (d n : ℝ) = (q : ℝ) * ∏ k ∈ Finset.range n, (a k : ℝ) := by
      dsimp only [d]
      push_cast
      rfl
    have hprod_nn : 0 ≤ (∏ k ∈ Finset.range n, (a k : ℝ)) / (a n : ℝ) :=
      div_nonneg (Finset.prod_nonneg fun k _ => (ha_real k).le) (ha_real n).le
    rw [Real.norm_of_nonneg (hc_real n).le, Real.norm_of_nonneg hprod_nn]
    calc
      (c n : ℝ) ≤ 2 / (a n : ℝ) * (d n : ℝ) := hrem_le
      _ = 2 * (q : ℝ) * ((∏ k ∈ Finset.range n, (a k : ℝ)) / (a n : ℝ)) := by
          rw [hd_eq]
          ring
  · have h15 : (1.5 : ℝ) = 3 / 2 := by norm_num
    have hc_step (n : ℕ) : (c (n + 1) : ℝ) ≤ (3 / 2 : ℝ) * (c n : ℝ) := by
      have hlb := hgap_lb n
      rw [hgap n, le_div_iff₀ (hc_real n)] at hlb
      have hce : (c (n + 1) : ℝ) = (c n : ℝ) - (e n : ℝ) := by
        have h : (c (n + 1) : ℤ) = (c n : ℤ) - e n := by
          dsimp only [e]
          ring
        have h' := congrArg (Int.cast (R := ℝ)) h
        push_cast at h'
        exact h'
      linarith
    have hc_exp (n : ℕ) : (c n : ℝ) ≤ (p : ℝ) * (3 / 2 : ℝ) ^ n := by
      induction n with
      | zero =>
        have hc0 : (c 0 : ℤ) = (p : ℤ) := hc_cast 0
        have hc0' : (c 0 : ℝ) = (p : ℝ) := by exact_mod_cast hc0
        rw [hc0', pow_zero, mul_one]
      | succ n ih =>
        calc
          (c (n + 1) : ℝ) ≤ (3 / 2 : ℝ) * (c n : ℝ) := hc_step n
          _ ≤ (3 / 2 : ℝ) * ((p : ℝ) * (3 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (p : ℝ) * (3 / 2 : ℝ) ^ (n + 1) := by
              rw [pow_succ]
              ring
    refine Asymptotics.IsBigO.of_bound (p : ℝ) ?_
    filter_upwards with n
    rw [h15, Real.norm_of_nonneg (hc_real n).le, Real.norm_of_nonneg (by positivity)]
    exact hc_exp n

end

end MetaMathlibExt
