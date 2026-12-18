/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PermutationCentralizer
import Mathlib.Tactic.FinCases

/-!
# Tests for `Equiv.Perm.centralizer_mulEquiv_cycleWreathProducts`
-/

namespace MathlibExtTest.GroupTheory.PermutationCentralizer

open Equiv Equiv.Perm

/-- Positive nonzero test: for the double transposition `g = (0 1)(2 3)` in `S₄`,
`centralizer_mulEquiv_cycleWreathProducts` exhibits an isomorphism between `C_{S₄}(g)` and
`((Fin 2 → Multiplicative (ZMod 2)) ⋊ Perm (Fin 2))`, giving `|C_{S₄}(g)| = 8`. -/
theorem centralizer_double_transposition_card :
    let g : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin 4)))) = 8 := by
  classical
  intro g
  obtain ⟨e⟩ := centralizer_mulEquiv_cycleWreathProducts g
  rw [Nat.card_congr e.toEquiv]
  have : ∀ j : g.partition.parts.toFinset, NeZero j.val := fun j =>
    ⟨(g.partition.parts_pos (Multiset.mem_toFinset.mp j.property)).ne'⟩
  have hct : g.cycleType = {2, 2} := by
    have hdisj : Perm.Disjoint (Equiv.swap (0 : Fin 4) 1) (Equiv.swap 2 3) := by
      intro i; fin_cases i <;> decide
    have hc1 : (Equiv.swap (0 : Fin 4) 1).cycleType = {2} := by
      rw [(Equiv.Perm.isCycle_swap (by decide)).cycleType, Equiv.Perm.card_support_swap (by decide)]
    have hc2 : (Equiv.swap (2 : Fin 4) 3).cycleType = {2} := by
      rw [(Equiv.Perm.isCycle_swap (by decide)).cycleType, Equiv.Perm.card_support_swap (by decide)]
    rw [hdisj.cycleType_mul, hc1, hc2]
    rfl
  have hsupp : g.support.card = 4 := by
    have hsum := g.sum_cycleType
    rw [hct] at hsum
    simpa using hsum.symm
  have hparts : g.partition.parts = {2, 2} := by
    rw [Perm.parts_partition, hct, hsupp]
    simp
  have hfin : g.partition.parts.toFinset = {2} := by
    rw [hparts]; decide
  have hcnt : g.partition.parts.count 2 = 2 := by
    rw [hparts]; decide
  have hmem : (2 : ℕ) ∈ g.partition.parts.toFinset := by rw [hfin]; simp
  let e1 : ((j : g.partition.parts.toFinset) →
      (Fin (g.partition.parts.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
        Perm (Fin (g.partition.parts.count j.val))) ≃
      ((Fin (g.partition.parts.count 2) → Multiplicative (ZMod 2)) ⋊[mulAutArrow]
        Perm (Fin (g.partition.parts.count 2))) :=
    { toFun := fun f => f ⟨2, hmem⟩
      invFun := fun x j => by
        have hj : j = ⟨2, hmem⟩ := Subtype.ext (Finset.mem_singleton.mp (hfin ▸ j.property))
        exact hj ▸ x
      left_inv := fun f => by
        funext j
        have hj : j = ⟨2, hmem⟩ := Subtype.ext (Finset.mem_singleton.mp (hfin ▸ j.property))
        subst hj
        rfl
      right_inv := fun x => rfl }
  let e2 : ((Fin (g.partition.parts.count 2) → Multiplicative (ZMod 2)) ⋊[mulAutArrow]
      Perm (Fin (g.partition.parts.count 2))) ≃
      (Fin (g.partition.parts.count 2) → Multiplicative (ZMod 2)) ×
        Perm (Fin (g.partition.parts.count 2)) :=
    { toFun := fun x => (x.left, x.right)
      invFun := fun p => SemidirectProduct.mk p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (e1.trans e2), hcnt, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simp [ZMod.card, Fintype.card_perm]

/-- Negative boundary test: replacing the semidirect product `⋊[mulAutArrow]` with a direct
product fails for `g = (0 1)(2 3)` in `S₄`, because
`(Fin 2 → Multiplicative (ZMod 2)) × Perm (Fin 2)` is abelian whereas `C_{S₄}(g)` is
non-abelian (the commuting elements `(0 1)` and `(0 2)(1 3)` do not commute). -/
theorem centralizer_double_transposition_not_direct_prod :
    let g : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    ¬ Nonempty (Subgroup.centralizer ({g} : Set (Perm (Fin 4))) ≃*
      ((Fin 2 → Multiplicative (ZMod 2)) × Perm (Fin 2))) := by
  intro g
  rintro ⟨e⟩
  let σ₁ : Perm (Fin 4) := Equiv.swap 0 1
  let σ₂ : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have h1 : σ₁ ∈ Subgroup.centralizer ({g} : Set (Perm (Fin 4))) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    refine Equiv.ext fun i => ?_
    fin_cases i <;> decide
  have h2 : σ₂ ∈ Subgroup.centralizer ({g} : Set (Perm (Fin 4))) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    refine Equiv.ext fun i => ?_
    fin_cases i <;> decide
  let a : Subgroup.centralizer ({g} : Set (Perm (Fin 4))) := ⟨σ₁, h1⟩
  let b : Subgroup.centralizer ({g} : Set (Perm (Fin 4))) := ⟨σ₂, h2⟩
  have hcomm_target : e a * e b = e b * e a := by
    apply Prod.ext
    · funext i
      exact mul_comm _ _
    · have hPerm2 : ∀ x y : Perm (Fin 2), x * y = y * x := by decide
      exact hPerm2 _ _
  have hcomm : a * b = b * a := e.injective (by rw [map_mul, map_mul, hcomm_target])
  have hval := congrArg (fun x : Subgroup.centralizer ({g} : Set (Perm (Fin 4))) => x.val 0) hcomm
  have hne : (σ₁ * σ₂) 0 ≠ (σ₂ * σ₁) 0 := by decide
  exact hne hval

end MathlibExtTest.GroupTheory.PermutationCentralizer
