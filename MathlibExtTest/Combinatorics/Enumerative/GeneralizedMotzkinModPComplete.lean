/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPComplete
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt

-- Positive test for `symmetricConstantTerm_zero_density_one`:
-- For `(α, β) = (1, 1)` and `p = 3`, `T_2 = 3 ≡ 0 [ZMOD 3]`, so `T_r + T_{r+1}` vanishes mod 3
-- with natural density 1.
example :
    let b := fun r : ℕ =>
      ∑ i ∈ Finset.range 2, (1 : ℤ) * centralTrinomial 1 1 (r + i)
    ({r | b r ≡ 0 [ZMOD (3 : ℕ)]} : Set ℕ).HasDensity 1 := by
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  exact symmetricConstantTerm_zero_density_one 1 1 one_ne_zero (fun _ => 1) 1 3
    (by decide) (by decide) ⟨2, by rw [h2]; decide⟩

-- Positive test for `generalizedMotzkin_zero_density_formula`:
-- For `(a, b) = (1, 1)` and `p = 5`, all `T_r` for `r < 5` are nonzero mod 5 (`1, 1, 3, 7, 19`).
example :
    let D₀ :=
      ((((Finset.range (5 - 2)).filter
          (fun r => generalizedMotzkin 1 1 r ≡ 0 [ZMOD (5 : ℕ)])).card : ℝ) /
          (5 : ℝ) +
        2 * (((Finset.range (5 - 1)).filter (fun m =>
          1 * centralTrinomial 1 1 m ≡
            centralTrinomial 1 1 (5 - 1) * centralTrinomial 1 1 (m + 1)
            [ZMOD (5 : ℕ)])).card : ℝ) /
          (((5 - 1 : ℕ) : ℝ) * (5 + 1 : ℝ)) +
        2 * (((Finset.range (5 - 1)).filter (fun m =>
          1 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
            [ZMOD (5 : ℕ)])).card : ℝ) /
          (((5 - 1 : ℕ) : ℝ) * (5 : ℝ) * (5 + 1 : ℝ)))
    ({n | generalizedMotzkin 1 1 n ≡ 0 [ZMOD (5 : ℕ)]} : Set ℕ).HasDensity D₀ := by
  have hv := centralTrinomial_one_one_values
  have h0 : centralTrinomial 1 1 0 = 1 := by simpa using congrArg (fun l : List ℤ => l[0]!) hv
  have h1 : centralTrinomial 1 1 1 = 1 := by simpa using congrArg (fun l : List ℤ => l[1]!) hv
  have h2 : centralTrinomial 1 1 2 = 3 := by simpa using congrArg (fun l : List ℤ => l[2]!) hv
  have h3 : centralTrinomial 1 1 3 = 7 := by simpa using congrArg (fun l : List ℤ => l[3]!) hv
  have h4 : centralTrinomial 1 1 4 = 19 := by simpa using congrArg (fun l : List ℤ => l[4]!) hv
  refine generalizedMotzkin_zero_density_formula 1 1 5 (by decide) (by decide) (by decide) ?_
  intro r hr
  interval_cases r <;> simp [h0, h1, h2, h3, h4] <;> decide

-- Positive test for `generalizedMotzkin_nonzero_density`:
-- For `(a, b) = (1, 1)` and `p = 5`, `T_2 = 3` generates `(ZMod 5)ˣ`, so residue `1` has
-- density `(1 - D₀) / 4`.
example :
    let D₀ :=
      ((((Finset.range (5 - 2)).filter
          (fun r => generalizedMotzkin 1 1 r ≡ 0 [ZMOD (5 : ℕ)])).card : ℝ) /
          (5 : ℝ) +
        2 * (((Finset.range (5 - 1)).filter (fun m =>
          1 * centralTrinomial 1 1 m ≡
            centralTrinomial 1 1 (5 - 1) * centralTrinomial 1 1 (m + 1)
            [ZMOD (5 : ℕ)])).card : ℝ) /
          (((5 - 1 : ℕ) : ℝ) * (5 + 1 : ℝ)) +
        2 * (((Finset.range (5 - 1)).filter (fun m =>
          1 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
            [ZMOD (5 : ℕ)])).card : ℝ) /
          (((5 - 1 : ℕ) : ℝ) * (5 : ℝ) * (5 + 1 : ℝ)))
    ({n | (generalizedMotzkin 1 1 n : ZMod 5) = 1} : Set ℕ).HasDensity
      ((1 - D₀) / ((5 - 1 : ℕ) : ℝ)) := by
  have hv := centralTrinomial_one_one_values
  have h0 : centralTrinomial 1 1 0 = 1 := by simpa using congrArg (fun l : List ℤ => l[0]!) hv
  have h1 : centralTrinomial 1 1 1 = 1 := by simpa using congrArg (fun l : List ℤ => l[1]!) hv
  have h2 : centralTrinomial 1 1 2 = 3 := by simpa using congrArg (fun l : List ℤ => l[2]!) hv
  have h3 : centralTrinomial 1 1 3 = 7 := by simpa using congrArg (fun l : List ℤ => l[3]!) hv
  have h4 : centralTrinomial 1 1 4 = 19 := by simpa using congrArg (fun l : List ℤ => l[4]!) hv
  have hnz : ∀ r < 5, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD (5 : ℕ)]) := by
    intro r hr
    interval_cases r <;> simp [h0, h1, h2, h3, h4] <;> decide
  have hgen : Subgroup.closure
      {u : (ZMod 5)ˣ | ∃ r < 5, (u : ZMod 5) = (centralTrinomial 1 1 r : ZMod 5)} = ⊤ := by
    let u3 : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
    have hu3 : u3 ∈ Subgroup.closure
        {u : (ZMod 5)ˣ | ∃ r < 5, (u : ZMod 5) = (centralTrinomial 1 1 r : ZMod 5)} :=
      Subgroup.subset_closure ⟨2, by decide, by simp [u3, h2]⟩
    rw [eq_top_iff]
    intro u _
    have hval :
        (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 2 ∨ (u : ZMod 5) = 3 ∨ (u : ZMod 5) = 4 := by
      fin_cases u <;> decide
    rcases hval with h | h | h | h
    · have : u = 1 := Units.ext h; rw [this]; exact Subgroup.one_mem _
    · have : u = u3 ^ 3 := Units.ext (by simp [u3, h]; decide)
      rw [this]; exact Subgroup.pow_mem _ hu3 3
    · have : u = u3 := Units.ext (by simp [u3, h])
      rw [this]; exact hu3
    · have : u = u3 ^ 2 := Units.ext (by simp [u3, h]; decide)
      rw [this]; exact Subgroup.pow_mem _ hu3 2
  exact generalizedMotzkin_nonzero_density 1 1 5 (by decide) (by decide) (by decide) hnz hgen
    1 (by decide)

-- Positive tests for both clauses of `riordan_zero_density`:
-- `p = 3` gives density 1, and `p = 5` gives the formula with lower bound `1 / 4 ≤ D₀`.
example : ({n | riordanNumber n ≡ 0 [ZMOD (3 : ℕ)]} : Set ℕ).HasDensity 1 := by
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  exact (riordan_zero_density 3 (by decide)).1 ⟨2, by decide, by rw [h2]; decide⟩

example :
    let D₀ :=
      ((((Finset.range (5 - 1)).filter (fun m =>
          3 * centralTrinomial 1 1 m ≡
            centralTrinomial 1 1 (5 - 1) * centralTrinomial 1 1 (m + 1)
            [ZMOD (5 : ℕ)])).card : ℝ) +
        5 * (((Finset.range (5 - 1)).filter (fun m =>
          3 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
            [ZMOD (5 : ℕ)])).card : ℝ)) /
        (((5 - 1 : ℕ) : ℝ) * (5 + 1 : ℝ))
    ({n | riordanNumber n ≡ 0 [ZMOD (5 : ℕ)]} : Set ℕ).HasDensity D₀ ∧
      1 / ((5 - 1 : ℕ) : ℝ) ≤ D₀ := by
  have hv := centralTrinomial_one_one_values
  have h0 : centralTrinomial 1 1 0 = 1 := by simpa using congrArg (fun l : List ℤ => l[0]!) hv
  have h1 : centralTrinomial 1 1 1 = 1 := by simpa using congrArg (fun l : List ℤ => l[1]!) hv
  have h2 : centralTrinomial 1 1 2 = 3 := by simpa using congrArg (fun l : List ℤ => l[2]!) hv
  have h3 : centralTrinomial 1 1 3 = 7 := by simpa using congrArg (fun l : List ℤ => l[3]!) hv
  have h4 : centralTrinomial 1 1 4 = 19 := by simpa using congrArg (fun l : List ℤ => l[4]!) hv
  refine (riordan_zero_density 5 (by decide)).2 ?_ (by decide)
  intro r hr
  interval_cases r <;> simp [h0, h1, h2, h3, h4] <;> decide

-- Negative boundary test for `generalizedMotzkin_zero_density_formula`:
-- Dropping `ha : ¬(a ≡ 0 [ZMOD p])` at `(a, b) = (0, 1)`, `p = 5` keeps every other hypothesis
-- (`p` prime, `2 < p`, and `T_r = 1 ≢ 0 [ZMOD 5]` for all `r < 5`), yet `M_n = 1` for all `n`
-- so the zero set is empty (density `0`), while the stated formula evaluates to `2 / 5 ≠ 0`.
example :
    let D₀ :=
      ((((Finset.range (5 - 2)).filter
          (fun r => generalizedMotzkin 0 1 r ≡ 0 [ZMOD (5 : ℕ)])).card : ℝ) /
          (5 : ℝ) +
        2 * (((Finset.range (5 - 1)).filter (fun m =>
          1 * centralTrinomial 0 1 m ≡
            centralTrinomial 0 1 (5 - 1) * centralTrinomial 0 1 (m + 1)
            [ZMOD (5 : ℕ)])).card : ℝ) /
          (((5 - 1 : ℕ) : ℝ) * (5 + 1 : ℝ)) +
        2 * (((Finset.range (5 - 1)).filter (fun m =>
          1 * centralTrinomial 0 1 m ≡ centralTrinomial 0 1 (m + 1)
            [ZMOD (5 : ℕ)])).card : ℝ) /
          (((5 - 1 : ℕ) : ℝ) * (5 : ℝ) * (5 + 1 : ℝ)))
    ¬({n | generalizedMotzkin 0 1 n ≡ 0 [ZMOD (5 : ℕ)]} : Set ℕ).HasDensity D₀ := by
  intro D₀ hdens
  have htr : trinomialLaurent 0 1 = 1 := by simp [trinomialLaurent]
  have hT (r : ℕ) : centralTrinomial 0 1 r = 1 := by simp [centralTrinomial, htr]
  have hM (n : ℕ) : generalizedMotzkin 0 1 n = 1 := by
    rw [generalizedMotzkin, htr, one_pow, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    change (1 : LaurentPolynomial ℤ).coeff 0 -
      (AddMonoidAlgebra.single (2 : ℤ) (1 : ℤ)).coeff 0 = 1
    simp
  have hempty : ({n | generalizedMotzkin 0 1 n ≡ 0 [ZMOD (5 : ℕ)]} : Set ℕ) = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hM]; decide
  have hzero : ({n | generalizedMotzkin 0 1 n ≡ 0 [ZMOD (5 : ℕ)]} : Set ℕ).HasDensity 0 := by
    rw [hempty, Set.hasDensity_nat_iff]; simp
  have hD0_eq : D₀ = 0 := tendsto_nhds_unique hdens hzero
  have hD0_val : D₀ = 2 / 5 := by
    dsimp only [D₀]
    simp only [hT, hM, one_mul, Int.ModEq.refl, Finset.filter_true, Finset.card_range]
    have hA :
        ((Finset.range (5 - 2)).filter (fun _ => (1 : ℤ) ≡ 0 [ZMOD (5 : ℕ)])).card = 0 := by
      decide
    rw [hA]
    norm_num
  linarith

end MetaMathlibExt
