/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
import Mathlib.Tactic.Ring

/-!
# Four-clause gadget from 3-variable XOR constraints to exact 3-CNF: general counts

The XOR constraints, their four-clause gadgets, satisfaction counts and optimum counts are
defined in `CSLibExt.Computability.Complexity.KeyTheorems.ThreeXorToExactThreeCNF`, which also
proves the gadget theorem. Clause structure, satisfaction equivalence, count and optimum transfer
hold more generally than that theorem states them: for every constraint, also with repeated
indices, and for every system and assignment, without a bound on the indices or the length.

Source: J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4),
2001, proof of Theorem 6.1.
-/

public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

theorem gadget_structure (c : XorConstraint) :
    ∀ C ∈ xorGadget c,
      C.length = 3 ∧ ∀ l ∈ C, l.1 = c.x1 ∨ l.1 = c.x2 ∨ l.1 = c.x3 := by
  intro C hC
  simp only [xorGadget, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;>
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, true_and] <;>
    intro l hl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp

theorem gadget_sat (c : XorConstraint) (v : ℕ → Bool) :
    xorConstraintSat v c ↔
      ∀ C ∈ xorGadget c, Cslib.Logic.LegacyPL.CNFClause.Satisfies v C := by
  simp only [xorGadget, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Cslib.Logic.LegacyPL.CNFClause.satisfies_cons,
    Cslib.Logic.LegacyPL.CNFClause.satisfies_nil,
    Cslib.Logic.LegacyPL.CNFLiteral.satisfies_def, or_false]
  cases h1 : v c.x1 <;> cases h2 : v c.x2 <;>
    cases h3 : v c.x3 <;> cases hb : c.rhs <;>
    simp [xorConstraintSat, h1, h2, h3, hb]

open scoped Classical in
theorem gadget_count (c : XorConstraint) (v : ℕ → Bool) :
    ((xorGadget c).filter (fun C => C.any (fun l => v l.1 == l.2))).length =
      3 + if xorConstraintSat v c then 1 else 0 := by
  cases h1 : v c.x1 <;> cases h2 : v c.x2 <;>
    cases h3 : v c.x3 <;> cases hb : c.rhs <;>
    simp [xorConstraintSat, xorGadget, h1, h2, h3, hb]

theorem system_length (S : List XorConstraint) :
    (xorSysCNF S).length = 4 * S.length := by
  induction S with
  | nil => simp [xorSysCNF]
  | cons c S ih =>
    simp [xorSysCNF, List.flatMap_cons, xorGadget] at ih ⊢
    omega

theorem system_count (S : List XorConstraint) (a : List Bool) :
    (satisfiedCount (xorSysCNF S) a : ℚ) =
      3 * (S.length : ℚ) + (xorSysSatCount S a : ℚ) := by
  classical
  induction S with
  | nil => simp [satisfiedCount, xorSysCNF, xorSysSatCount]
  | cons c S ih =>
    have hg : satisfiedCount (xorGadget c) a =
        3 + if xorConstraintSat (fun i => a.getD i false) c then 1 else 0 := by
      simpa only [satisfiedCount, Bool.beq_eq_decide_eq] using
        gadget_count c (fun i => a.getD i false)
    have happ : satisfiedCount (xorSysCNF (c :: S)) a =
        satisfiedCount (xorGadget c) a + satisfiedCount (xorSysCNF S) a := by
      simp [satisfiedCount, xorSysCNF, List.filter_append]
    rw [happ, Nat.cast_add, hg, ih]
    simp only [xorSysSatCount, List.filter_cons, List.length_cons]
    unfold xorConstraintSat
    split_ifs <;> simp_all <;> ring

theorem optimum_transfer (S : List XorConstraint) (n : ℕ) :
    cnfOptVal (xorSysCNF S) n = 3 * (S.length : ℚ) + xorSysOpt S n := by
  classical
  unfold cnfOptVal xorSysOpt
  apply le_antisymm
  · apply Finset.max'_le
    intro q hq
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hq
    rw [system_count]
    exact add_le_add_right (Finset.le_max' (Finset.univ.image
      (fun σ : Fin n → Bool => (xorSysSatCount S (List.ofFn σ) : ℚ))) _
      (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)) _
  · obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp
      (Finset.max'_mem (Finset.univ.image
        (fun σ : Fin n → Bool => (xorSysSatCount S (List.ofFn σ) : ℚ)))
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    rw [← hσ, ← system_count]
    exact Finset.le_max' (Finset.univ.image
      (fun σ : Fin n → Bool => (satisfiedCount (xorSysCNF S) (List.ofFn σ) : ℚ))) _
      (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)

end MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
