/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.SpecificGroups.ThompsonGroupF
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The action of the two generators of Thompson's group on the real line

The first generator translates to the left by one. The second fixes the negative half-line
and interpolates linearly to the same translation on the positive tail.
-/

@[expose] public noncomputable section

namespace ThompsonSpreadOne

/-- A homeomorphism with branches `t`, `t / 2`, and `t - 1`, joined at `0` and `2`. -/
def bend : ℝ ≃ₜ ℝ where
  toFun t := if t ≤ 0 then t else if t ≤ 2 then t / 2 else t - 1
  invFun t := if t ≤ 0 then t else if t ≤ 1 then 2 * t else t + 1
  left_inv t := by dsimp; split_ifs <;> linarith
  right_inv t := by dsimp; split_ifs <;> linarith
  continuous_toFun := by
    refine Continuous.if_le continuous_id ?_ continuous_id continuous_const ?_
    · exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        (by rintro t ht; change t = _ at ht; rw [ht]; norm_num)
    · intro t ht; change t = 0 at ht; rw [ht]; norm_num
  continuous_invFun := by
    refine Continuous.if_le continuous_id ?_ continuous_id continuous_const ?_
    · exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        (by rintro t ht; change t = _ at ht; rw [ht]; norm_num)
    · intro t ht; change t = 0 at ht; rw [ht]; norm_num

open MathlibExt.GroupTheory.ThompsonGroupHowsonKourovka19Problem40Wanted
open CannonFloydParry
open scoped commutatorElement

/-- Extend a pair satisfying the two defining commutations of the presentation. -/
def liftPair {K : Type*} [Group K] (s b : K)
    (h₁ : Commute (s * b⁻¹) (s⁻¹ * b * s))
    (h₂ : Commute (s * b⁻¹) (s⁻¹ ^ 2 * b * s ^ 2)) : ThompsonGroupF →* K :=
  PresentedGroup.toGroup (f := fun i => if i = 0 then s else b) (by
    intro r hr
    rcases hr with rfl | hr
    · simpa [commutatorElement_def] using h₁.commutator_eq
    · obtain rfl := Set.mem_singleton_iff.mp hr
      simpa [commutatorElement_def] using h₂.commutator_eq)

/-- Values of the extension on the two generators. -/
theorem liftPair_of {K : Type*} [Group K] (s b : K) (h₁ h₂) (i : Fin 2) :
    liftPair s b h₁ h₂ (PresentedGroup.of i) = if i = 0 then s else b :=
  PresentedGroup.toGroup.of _

private theorem commute_of_separate (a b : ℝ ≃ₜ ℝ) (h : ∀ t, a t = t ∨ b t = t) :
    Commute a b :=
  Homeomorph.toEquiv_injective
    (Equiv.Perm.Disjoint.commute (f := a.toEquiv) (g := b.toEquiv) h).eq

private theorem left_fixed {t : ℝ} (ht : 1 ≤ t) :
    (Homeomorph.subRight (1 : ℝ) * bend⁻¹) t = t := by
  change (if t ≤ 0 then t else if t ≤ 1 then 2 * t else t + 1) - 1 = t
  split_ifs <;> linarith

/-- The real-line representation of the presented group. -/
def lineAction : ThompsonGroupF →* (ℝ ≃ₜ ℝ) := liftPair (Homeomorph.subRight (1 : ℝ)) bend (by
  apply commute_of_separate
  intro t
  rcases le_total 1 t with ht | ht
  · exact Or.inl (left_fixed ht)
  · right
    change bend (t - 1) + 1 = t
    rw [show bend (t - 1) = t - 1 from ite_eq_left (by linarith)]
    ring) (by
  apply commute_of_separate
  intro t
  rcases le_total 1 t with ht | ht
  · exact Or.inl (left_fixed ht)
  · right
    change bend (t - 1 - 1) + 1 + 1 = t
    rw [show bend (t - 1 - 1) = t - 1 - 1 from ite_eq_left (by linarith)]
    ring)

/-- The real-line action on the defining generators. -/
theorem lineAction_of (i : Fin 2) :
    lineAction (PresentedGroup.of i) = if i = 0 then Homeomorph.subRight (1 : ℝ) else bend :=
  liftPair_of ..

end ThompsonSpreadOne
