/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.FiniteUnrestrictedCoincidence
import Mathlib.Logic.Equiv.Nat

/-!
# Tests for finite and unrestricted implication of pure sets of dependencies

On the schema of Theorem 9.2.2 of *Foundations of Databases*, a single relation with attributes
$A$ and $B$, the infinite instances of Figure 9.1 satisfy $A \to B$ and $R[A] \subseteq R[B]$
but violate $R[B] \subseteq R[A]$ and $B \to A$ respectively. Taking only the hypothesis of the
same kind as the conclusion, the theorem turns each infinite counter-model into the existence of
a finite one. With both hypotheses together there is no finite counter-model, so the equivalence
fails for the mixed set.

On a relation with three attributes and integer values, the theorem carries a transitivity
argument for finite instances over to all instances.
-/

namespace CSLibExtTest.ComputerScience.FiniteUnrestrictedCoincidence

open Cslib.Databases Cslib.Databases.FiniteImplication

/-! ### Infinite counter-models give finite ones -/

private theorem not_finitelyImplies_fdBA :
    ¬ Dependency.FinitelyImplies ℕ {fdAB} fdBA := by
  intro h
  refine not_holdsIn_fdBA_descendingWithLoop
    (((finitelyImplies_iff_implies_fd_ind schema ℕ ⟨Equiv.refl ℕ⟩).1 {fdAB} ()
      (⟨{1}, {0}⟩ : FD (Fin 2)) ?_).1 h descendingWithLoop ?_)
  · rintro _ rfl
    exact ⟨(), _, rfl⟩
  · rintro _ rfl
    exact descendingWithLoop_holdsIn_deps _ (Or.inl rfl)

private theorem not_finitelyImplies_indBA :
    ¬ Dependency.FinitelyImplies ℕ {.inclusion indAB} (.inclusion indBA) := by
  intro h
  refine not_holdsIn_indBA_descending
    (((finitelyImplies_iff_implies_fd_ind schema ℕ ⟨Equiv.refl ℕ⟩).2 _ indBA ?_).1 h
      descending ?_)
  · rintro _ rfl
    exact ⟨_, rfl⟩
  · rintro _ rfl
    exact descending_holdsIn_deps _ (Or.inr rfl)

-- Some finite instance satisfies `A → B` and violates `B → A`.
example : ∃ I : schema.Instance ℕ, I.IsFinite ∧ fdAB.HoldsIn I ∧ ¬ fdBA.HoldsIn I := by
  by_contra! hne
  exact not_finitelyImplies_fdBA fun I hI hF => hne I hI (hF _ rfl)

-- Some finite instance satisfies `R[A] ⊆ R[B]` and violates `R[B] ⊆ R[A]`.
example : ∃ I : schema.Instance ℕ, I.IsFinite ∧ indAB.HoldsIn I ∧ ¬ indBA.HoldsIn I := by
  by_contra! hne
  exact not_finitelyImplies_indBA fun I hI hF => hne I hI (hF _ rfl)

/-! ### The equivalence fails for mixed hypotheses -/

example : ¬ (Dependency.FinitelyImplies ℕ deps (.inclusion indBA) ↔
    Dependency.Implies ℕ deps (.inclusion indBA)) :=
  fun h => not_implies_indBA (h.1 (finitelyImplies_indBA ℕ))

example : ¬ (Dependency.FinitelyImplies ℕ deps fdBA ↔ Dependency.Implies ℕ deps fdBA) :=
  fun h => not_implies_fdBA (h.1 (finitelyImplies_fdBA ℕ))

/-! ### From finite instances to all instances, over the integers -/

/-- One relation with three attributes. -/
private def ternary : RelationalSchema.{0, 0} where
  Name := Unit
  Attr _ := Fin 3

/-- The functional dependency from attribute `i` to attribute `j`. -/
private def arrow (i j : Fin 3) : Dependency ternary := .functional () (⟨{i}, {j}⟩ : FD (Fin 3))

/-- The column sequence consisting of attribute `i` alone. -/
private def col (i : Fin 3) : Fin 1 ↪ ternary.Attr () :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The inclusion of the column of attribute `i` in the column of attribute `j`. -/
private def incl (i j : Fin 3) : IND ternary := ⟨(), (), 1, col i, col j⟩

private theorem arrow_trans_finite :
    Dependency.FinitelyImplies ℤ {arrow 0 1, arrow 1 2} (arrow 0 2) := by
  intro I _ hF t ht w hw h a ha
  refine hF _ (Or.inr rfl) t ht w hw (fun b hb => ?_) a ha
  exact hF _ (Or.inl rfl) t ht w hw h b hb

example : Dependency.Implies ℤ {arrow 0 1, arrow 1 2} (arrow 0 2) := by
  refine ((finitelyImplies_iff_implies_fd_ind ternary ℤ ⟨Equiv.intEquivNat.symm⟩).1
    _ () _ ?_).1 arrow_trans_finite
  rintro _ (rfl | rfl)
  · exact ⟨(), _, rfl⟩
  · exact ⟨(), _, rfl⟩

private theorem incl_trans_finite : Dependency.FinitelyImplies ℤ
    {.inclusion (incl 0 1), .inclusion (incl 1 2)} (.inclusion (incl 0 2)) :=
  fun _ _ hF => IND.holdsIn_trans (hF _ (Or.inl rfl)) (hF _ (Or.inr rfl))

example : Dependency.Implies ℤ
    {.inclusion (incl 0 1), .inclusion (incl 1 2)} (.inclusion (incl 0 2)) := by
  refine ((finitelyImplies_iff_implies_fd_ind ternary ℤ ⟨Equiv.intEquivNat.symm⟩).2
    _ _ ?_).1 incl_trans_finite
  rintro _ (rfl | rfl)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end CSLibExtTest.ComputerScience.FiniteUnrestrictedCoincidence
