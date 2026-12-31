/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Relators
import Mathlib.Tactic

/-!
# The turn system of semicanonical words

Two words are related if turns of rank `r` connect them through words that are only slightly longer.
A turn does not change the class of a word modulo the relators of ranks at most `r`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- `B` is the result of turning a maximal occurrence of rank `r` and measure at least `m` in
`A`. -/
def TurnStep (D : Data) (n r : ℕ) (m : ℚ) (A B : Word) : Prop :=
  ∃ a ∈ D.Root r, ∃ L u R, A = L ++ u ++ R ∧ D.MaxOcc r L u R ∧ IsFracPowOf u a ∧
    m * a.length ≤ u.length ∧ B = D.turn n r a L u R

/- `B` arises from `A` by a sequence of turns of rank `r` and measure at least `τ` through words of
`Scan r κ` (Definition 6.1 of the source). -/
def TurnRel (D : Data) (n r : ℕ) (κ : ℚ) : Word → Word → Prop :=
  Relation.ReflTransGen fun A B => D.TurnStep n r τ A B ∧ A ∈ D.Scan r κ ∧ B ∈ D.Scan r κ

/- The complement `a⁻ⁿ · u` is `u` modulo the relators of rank `r`, so a turn of rank `r` does not
change the class modulo the relators of ranks at most `r`. -/
theorem equiv_of_turnStep (hr : 1 ≤ r)
    (hc : ∀ A, D.Equiv n (r - 1) (D.can (r - 1) A) A) {m : ℚ} {A B : Word}
    (h : D.TurnStep n r m A B) : D.Equiv n r A B := by
  obtain ⟨a, ha, L, u, R, rfl, -, -, -, rfl⟩ := h
  refine equiv_trans ?_ (equiv_mono (Nat.sub_le r 1) (equiv_symm (hc _)))
  have h1 : FreeGroup.mk (complement n a u) = (FreeGroup.mk (wpow a n))⁻¹ * FreeGroup.mk u := by
    rw [complement, wmul, FreeGroup.inv_mk, FreeGroup.mul_mk]
    exact FreeGroup.reduce.self
  have h2 : FreeGroup.mk (wpow a n) ∈ D.N n r :=
    Subgroup.subset_normalClosure ⟨r, hr, le_rfl, a, ha, rfl⟩
  unfold Equiv
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, h1]
  convert (N_normal r).conj_mem _ h2 (FreeGroup.mk L) using 1
  group

/- Words connected by turns of rank `r` are equivalent modulo the relators of ranks at most `r`. -/
theorem equiv_of_turnRel (hr : 1 ≤ r) (hc : ∀ A, D.Equiv n (r - 1) (D.can (r - 1) A) A) {κ : ℚ}
    {A B : Word} (h : D.TurnRel n r κ A B) : D.Equiv n r A B := by
  induction h with
  | refl => exact equiv_of_mk_eq rfl
  | tail _ h ih => exact equiv_trans ih (equiv_of_turnStep hr hc h.1)

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
