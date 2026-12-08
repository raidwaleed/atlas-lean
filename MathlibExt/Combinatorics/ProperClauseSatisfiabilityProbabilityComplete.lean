/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomKSat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp

/-! # The support-then-signs law of a random proper-clause formula -/

@[expose] public section

namespace MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted

open scoped BigOperators
open Cslib.Combinatorics.RandomKSat

open Classical in
/-- For natural numbers `n, k, m` and an event on ordered `m`-tuples of proper `k`-clauses on
`n` variables, the counting probability of the event: the number of formulas in it divided by
the number of all such formulas, with totalized division (`x / 0 = 0`). -/
noncomputable def formulaProbability (n k m : ℕ) (event : Formula n k m → Prop) : ℝ :=
  (Fintype.card { F : Formula n k m // event F } : ℝ) / (Fintype.card (Formula n k m) : ℝ)

open Classical in
/-- **Support-then-signs law of a random proper-clause formula.** If `k ≤ n`, then for every
event on ordered `m`-tuples of proper `k`-clauses on `n` variables, its counting probability is
the sum, over the `m`-tuples of signed supports whose clauses, decoded by `clauseEquiv n k`, form
a formula in the event, of the product over the `m` clauses of `1 / C(n, k)` for the support and
`1 / 2` for each of its signs.

Source: OpenAI, [FixedClauseThreshold.lean, lines 5–8](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FixedClauseThreshold.lean#L5-L8):
proper clauses choose distinct variables uniformly with independent fair signs, and formulas
are independent uniform clause draws with replacement. -/
theorem formulaProbability_eq_support_sign_product (n k m : ℕ) (hk : k ≤ n)
    (event : Formula n k m → Prop) :
    formulaProbability n k m event =
      ∑ F : Fin m → (Σ s : {s : Finset (Fin n) // s.card = k}, ↥s.val → Bool),
        if event (fun j => (clauseEquiv n k).symm (F j)) then
          ∏ j : Fin m, ((1 / (n.choose k : ℝ)) * ∏ _i : (F j).1.val, (1 / 2 : ℝ))
        else 0 := by
  let S := Σ s : {s : Finset (Fin n) // s.card = k}, ↥s.val → Bool
  let e : (Fin m → S) ≃ Formula n k m :=
    Equiv.piCongrRight fun _ => (clauseEquiv n k).symm
  have hcard_S : Fintype.card S = n.choose k * 2 ^ k := by
    rw [Fintype.card_sigma]
    have hfun : ∀ s : {s : Finset (Fin n) // s.card = k},
        Fintype.card (↥s.val → Bool) = 2 ^ k := by
      intro s
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, s.property]
    simp only [hfun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    have heq : Fintype.card {s : Finset (Fin n) // s.card = k} =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext s
      simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard_F : Fintype.card (Formula n k m) = (n.choose k * 2 ^ k) ^ m := by
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hcard_S]
  have hterm : ∀ F : Fin m → S,
      (∏ j : Fin m, ((1 / (n.choose k : ℝ)) * ∏ _i : (F j).1.val, (1 / 2 : ℝ))) =
        ((Fintype.card (Formula n k m) : ℝ))⁻¹ := by
    intro F
    have hinner : ∀ j : Fin m,
        (∏ _i : (F j).1.val, (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ k := by
      intro j
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, (F j).1.property]
    simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard_F]
    have hpos_ch : (n.choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    rw [← inv_pow]
    congr 1
    rw [div_pow, one_pow]
    field_simp
  have hcard_sub : Fintype.card { F : Formula n k m // event F } =
      Fintype.card { F : Fin m → S // event (e F) } :=
    Fintype.card_congr (Equiv.subtypeEquiv e.symm fun F => by simp)
  unfold formulaProbability
  rw [hcard_sub, div_eq_mul_inv]
  have hsum :
      (∑ F : Fin m → S,
        if event (e F) then
          ∏ j : Fin m, ((1 / (n.choose k : ℝ)) * ∏ _i : (F j).1.val, (1 / 2 : ℝ))
        else 0) =
      (Fintype.card { F : Fin m → S // event (e F) } : ℝ) *
        ((Fintype.card (Formula n k m) : ℝ))⁻¹ := by
    simp only [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    exact_mod_cast (Fintype.card_subtype fun F : Fin m → S => event (e F)).symm
  exact hsum.symm

end MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted
