/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/-! # Degree and leading coefficient of a composition iterate -/

namespace MathlibExt

open Polynomial

/-- Let `p` be a polynomial over a field `K`, of degree `d ≥ 2` and leading coefficient `a`,
with `d` nonzero in `K`. For `n ≥ 1`, its `n`-fold composition has degree `d^n` and leading
coefficient `a^((d^n - 1)/(d - 1))`. The division is exact in `ℕ`, not division in `K`.
The assumption `(d : K) ≠ 0` is retained but not needed for these formulas. The composition
rule for leading coefficients uses `d^k ≠ 0` in `ℕ`, which follows from `d ≥ 2` alone. -/
public theorem leadingCoeff_iterate_degree {K : Type*} [Field K] (p : K[X]) (n : ℕ)
    (hd : 2 ≤ p.natDegree) (_hdK : (p.natDegree : K) ≠ 0) (hn : 1 ≤ n) :
    let d := p.natDegree
    let q := p.comp^[n] X
    q.natDegree = d ^ n ∧ q.leadingCoeff = p.leadingCoeff ^ ((d ^ n - 1) / (d - 1) : ℕ) ∧
      d - 1 ∣ d ^ n - 1 := by
  intro d q
  have hd' : 1 < d := hd
  have hdeg (k : ℕ) : (p.comp^[k] X).natDegree = d ^ k := by
    rw [natDegree_iterate_comp, natDegree_X, mul_one]
  -- Substitution multiplies the previous exponent by d and adds one.
  have hlc (k : ℕ) (hk : 1 ≤ k) :
      (p.comp^[k] X).leadingCoeff = p.leadingCoeff ^ (∑ i ∈ Finset.range k, d ^ i) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have hne : (p.comp^[k] X).natDegree ≠ 0 := by
        rw [hdeg]
        exact pow_ne_zero k (Nat.ne_of_gt (zero_lt_one.trans hd'))
      rw [Function.iterate_succ_apply', leadingCoeff_comp hne, ih, geom_sum_succ,
        pow_succ', Nat.mul_comm d, pow_mul]
  have hmul := geom_sum_mul_of_one_le hd'.le n
  refine ⟨hdeg n, ?_, ⟨_, hmul.symm.trans (Nat.mul_comm ..)⟩⟩
  rw [Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hd') hmul.symm]
  exact hlc n hn

end MathlibExt
