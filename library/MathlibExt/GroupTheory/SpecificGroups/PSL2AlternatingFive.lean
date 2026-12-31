/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import MathlibExt.GroupTheory.SimpleGroupOrderSixty
import MathlibExt.GroupTheory.ProjectiveSpecialLinearGroupOrder

/-!
# `PSL₂(𝔽₄)` and `PSL₂(𝔽₅)` are isomorphic to `A₅`

For fields `F₄` and `F₅` with four and five elements, the projective special linear groups
`PSL₂(F₄)` and `PSL₂(F₅)` are both isomorphic to the alternating group `A₅`, and hence to each
other.

Both groups are simple (Mathlib's `Matrix.ProjectiveSpecialLinearGroup.rank_two_simple`, for fields
with at least four elements) and have order `60`: for a field `F` with `q` elements,
`|SL₂(F)| = q(q² - 1)` (`Matrix.card_SL_field`) and `|PSL₂(F)| = |SL₂(F)| / gcd(2, q - 1)`
(`Matrix.ProjectiveSpecialLinearGroup.natCard`), where the gcd is `1` for `q = 4` and `2` for
`q = 5`. A simple group of order `60` is isomorphic to `A₅`
(`IsSimpleGroup.nonempty_mulEquiv_alternatingGroup_of_card_eq_sixty`).

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.nonempty_fin_two_mulEquiv_alternatingGroup_five`

## References

* P. J. Cameron, *Classical Groups*, Chapter 2, §2.5, Theorem 2.11(a), p. 22, and
  Exercise 2.7(b), p. 24 (not read; unverified).
* P. J. Cameron, *Notes on finite group theory*, October 2013, §2.3.2, p. 59, cases `q = 4` and
  `q = 5`, https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf.
-/

@[expose] public section

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **$\mathrm{PSL}_2(\mathbb F_4)$ and $\mathrm{PSL}_2(\mathbb F_5)$ are isomorphic to $A_5$.**
For a field $\mathbb F_4$ with four elements and a field $\mathbb F_5$ with five elements, the
projective special linear groups $\mathrm{PSL}_2(\mathbb F_4)$ and $\mathrm{PSL}_2(\mathbb F_5)$
(the quotients of $\mathrm{SL}_2$ by its center) are both isomorphic to the alternating group $A_5$
on five letters.

Source: P. J. Cameron, *Classical Groups*, Chapter 2, §2.5, Theorem 2.11(a), p. 22, and
Exercise 2.7(b), p. 24 (not read; unverified); P. J. Cameron, *Notes on finite group theory*,
October 2013, §2.3.2, p. 59, cases $q = 4$ and $q = 5$,
https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf. -/
theorem nonempty_fin_two_mulEquiv_alternatingGroup_five
    (F₄ F₅ : Type*) [Field F₄] [Finite F₄] [Field F₅] [Finite F₅]
    (h₄ : Nat.card F₄ = 4) (h₅ : Nat.card F₅ = 5) :
    Nonempty (ProjectiveSpecialLinearGroup (Fin 2) F₄ ≃* alternatingGroup (Fin 5)) ∧
      Nonempty (ProjectiveSpecialLinearGroup (Fin 2) F₅ ≃* alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) F₄) :=
    rank_two_simple (by omega)
  have : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) F₅) :=
    rank_two_simple (by omega)
  let _ : Fintype F₄ := Fintype.ofFinite F₄
  let _ : Fintype F₅ := Fintype.ofFinite F₅
  constructor <;> apply IsSimpleGroup.nonempty_mulEquiv_alternatingGroup_of_card_eq_sixty
  · rw [natCard le_rfl, card_SL_field, Fintype.card_eq_nat_card, h₄]
    decide
  · rw [natCard le_rfl, card_SL_field, Fintype.card_eq_nat_card, h₅]
    decide

end Matrix.ProjectiveSpecialLinearGroup
