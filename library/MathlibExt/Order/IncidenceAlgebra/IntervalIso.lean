/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Order.LatticeIntervals

/-! # Möbius values on isomorphic intervals -/

open Finset IncidenceAlgebra

namespace MathlibExt

/-- **Möbius values on isomorphic intervals.** Let `P` and `Q` be locally finite partial orders
with decidable equality, `a ≤ b` in `P` and `c ≤ d` in `Q`. An order isomorphism `F` from
`[a, b]` to `[c, d]` preserves the integer-valued Möbius functions of the ambient orders at every
pair `x ≤ y` in `[a, b]`. In particular, `μ_P(a, b) = μ_Q(c, d)`, even for singleton intervals.
No isomorphism of the ambient orders is required. -/
public theorem mu_ambient_interval_orderIso {P Q : Type*} [PartialOrder P] [LocallyFiniteOrder P]
    [PartialOrder Q] [LocallyFiniteOrder Q] [DecidableEq P] [DecidableEq Q]
    (a b : P) (c d : Q) (hab : a ≤ b) (hcd : c ≤ d) (F : Set.Icc a b ≃o Set.Icc c d) :
    (∀ x y : Set.Icc a b, x ≤ y → mu ℤ x.val y.val = mu ℤ (F x).val (F y).val) ∧
      mu ℤ a b = mu ℤ c d := by
  classical
  suffices h : ∀ x y : Set.Icc a b, x ≤ y → mu ℤ x.val y.val = mu ℤ (F x).val (F y).val by
    have : Fact (a ≤ b) := ⟨hab⟩
    have : Fact (c ≤ d) := ⟨hcd⟩
    refine ⟨h, ?_⟩
    simpa only [F.map_bot, F.map_top, Set.Icc.coe_bot, Set.Icc.coe_top] using h ⊥ ⊤ bot_le
  intro x y hxy
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    rw [mu_eq_neg_sum_Ico_of_ne (show x.val < y.val from hlt).ne,
      mu_eq_neg_sum_Ico_of_ne (show (F x).val < (F y).val from F.strictMono hlt).ne,
      ← map_subtype_embedding_Ico (· ∈ Set.Icc a b) x y
        (fun _ _ _ h₁ h₂ hx hy => ⟨hx.1.trans h₁, h₂.trans hy.2⟩),
      ← map_subtype_embedding_Ico (· ∈ Set.Icc c d) (F x) (F y)
        (fun _ _ _ h₁ h₂ hx hy => ⟨hx.1.trans h₁, h₂.trans hy.2⟩), sum_map, sum_map]
    refine congrArg Neg.neg (sum_equiv F.toEquiv ?_ ?_)
    · intro z
      simp only [mem_Ico, OrderIso.coe_toEquiv, F.le_iff_le, F.lt_iff_lt]
    · intro z hz
      exact ih z (mem_Ico.mp hz).2 (mem_Ico.mp hz).1

end MathlibExt
