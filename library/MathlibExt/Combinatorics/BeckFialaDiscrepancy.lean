/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Combinatorics.KomlosConstantBound

/-!
# The Beck–Fiala discrepancy conjecture

The Beck–Fiala conjecture concerns finite set systems of bounded degree. If each ground element
belongs to at most `t` sets, it predicts signs on the ground elements for which the signed sum on
every set is bounded by one universal constant times `√t`. The cardinality in the hypothesis is the
degree of a ground element, and the final absolute-value inequalities express the discrepancy of
every set.

This module proves the conjecture (`conjecture_holds`) from the constant bound for the Komlós
problem, `KomlosDiscrepancyWanted.uniformRectangularBound_holds`. Dividing the incidence vector of
each ground element by `√t` gives a vector of Euclidean norm at most `1`, and multiplying the
resulting signed sums by `√t` gives the bound for the set system, with the same constant.

The Komlós conjecture was first proved by Shengtao Guo, Ethan X. Fang and Junwei Lu,
arXiv:2609.11189 (2026). The reduction of the Beck–Fiala conjecture to it that is used here is the
classical one. This proof makes no claim of independence or priority.

## References

- J. Beck and T. Fiala, *"Integer-making" theorems*, Discrete Applied Mathematics 3 (1981), 1–8:
  the source of the problem.
- [Shengtao Guo, Ethan X. Fang and Junwei Lu, *Vector Balancing via Directional Total Variation*,
  arXiv:2609.11189 (2026)][guo2026vector]: the bound `3√(2πt)` (not read for this module; cited as
  the docstring of `conjecture_holds` reports it).
- [Sankeerth Rao Karingula and Shachar Lovett, *An elementary proof of the Komlós conjecture*,
  arXiv:2609.20979 (2026)][karingula2026elementary]: the proof that
  `MathlibExt.Combinatorics.KomlosConstantBound` follows for the Komlós bound used here.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Combinatorics.BeckFialaDiscrepancyWanted

/-- The Beck--Fiala conjecture: there is a constant `C > 0` such that, for every set system
`S : Fin m → Finset (Fin n)` in which each element lies in at most `t` sets, some signing
`chi : Fin n → ℝ` with values `±1` has `|∑ j ∈ S i, chi j| ≤ C * √t` for every set `S i`. -/
def conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n m t : ℕ) (S : Fin m → Finset (Fin n)),
      (∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ t) →
        ∃ chi : Fin n → ℝ,
          (∀ j, chi j = 1 ∨ chi j = -1) ∧
          ∀ i, |∑ j ∈ S i, chi j| ≤ C * Real.sqrt t

/--
`conjecture` in full, as a statement: there is a constant `C > 0` such that every finite set system
in which each element lies in at most `t` sets has a `±1` signing whose sum on every set is at most
`C * √t` in absolute value.

Ezra and Lovett (2016, Section 1) call it "a long standing open problem in discrepancy theory". Beck
and Fiala proved a bound that depends only on `t`, and Bukh improved it to `2t - log* t` for all
sufficiently large `t` (his Theorem: "For all sufficiently large d we have f(d) ≤ 2d − log* d"). The
preprint of Guo, Fang and Lu (arXiv:2609.11189, September 2026, unrefereed) claims the bound
`3√(2πt)`, and the preprint of Karingula and Lovett (arXiv:2609.20979, September 2026, unrefereed)
claims an elementary proof of the Komlós conjecture.

Source: E. Ezra and S. Lovett, On the Beck-Fiala conjecture for random set systems, APPROX/RANDOM
2016, LIPIcs 60, 29:1–29:10, https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.29, Section 1; J.
Beck and T. Fiala, "Integer-making" theorems, Discrete Appl. Math. 3 (1981), no. 1, 1–8,
https://doi.org/10.1016/0166-218X(81)90022-6; B. Bukh, An improvement of the Beck–Fiala theorem,
Combin. Probab. Comput. 25 (2016), no. 3, 380–398, https://doi.org/10.1017/S0963548315000140,
Theorem (quoted from arXiv:1306.6081v3); S. Guo, E. X. Fang and J. Lu, Vector balancing via
directional total variation, arXiv:2609.11189 (2026), abstract; S. R. Karingula and S. Lovett, An
elementary proof of the Komlós conjecture, arXiv:2609.20979v2 (2026), abstract.
-/
public theorem conjecture_holds : conjecture := by
  obtain ⟨C, hC, hsign⟩ := KomlosDiscrepancyWanted.uniformRectangularBound_holds
  refine ⟨C, hC, fun n m t S hS => ?_⟩
  obtain ⟨chi, hchi, hbound⟩ :=
    hsign n m (fun j i => if j ∈ S i then (Real.sqrt t)⁻¹ else 0) fun j => by
      calc
        ∑ i, (if j ∈ S i then (Real.sqrt t)⁻¹ else 0) ^ 2
            = (Finset.univ.filter fun i => j ∈ S i).card * (t : ℝ)⁻¹ := by
          simp [ite_pow, Finset.sum_ite, inv_pow]
        _ ≤ t * (t : ℝ)⁻¹ := by gcongr; exact hS j
        _ ≤ 1 := mul_inv_le_one
  refine ⟨chi, hchi, fun i => ?_⟩
  have hsum : ∑ j ∈ S i, chi j =
      (∑ j, chi j * if j ∈ S i then (Real.sqrt t)⁻¹ else 0) * Real.sqrt t := by
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ (S i))
      fun j _ hj => by simp [hj]]
    refine Finset.sum_congr rfl fun j hj => ?_
    have ht : 0 < t := (Finset.card_pos.mpr ⟨i, by simpa using hj⟩).trans_le (hS j)
    have hroot : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast ht)).ne'
    simp [hj, hroot]
  rw [hsum, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hbound i) (Real.sqrt_nonneg _)

end MathlibExt.Combinatorics.BeckFialaDiscrepancyWanted
