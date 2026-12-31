/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeProductKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for free kernels of maps from free products

With one factor the identity map gives a trivial kernel, even for an infinite group. For finite
families of finite groups we also check the index, including the empty family and a trivial factor.
-/

namespace Monoid.CoprodI

example (A : Type*) [Group A] :
    let π := lift (fun _ : Unit => MonoidHom.id A)
    IsFreeGroup π.ker ∧ π.ker = ⊥ := by
  intro π
  refine ⟨isFreeGroup_ker_lift _ (fun _ => Function.injective_id), (π.ker_eq_bot_iff).mpr ?_⟩
  have h : Function.LeftInverse (of (M := fun _ : Unit => A) (i := ())) π := by
    intro x
    induction x using induction_on with
    | one => simp
    | of i a => cases i; simp [π]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  exact h.injective

example :
    let G := fun _ : Empty => Multiplicative (ZMod 2)
    (lift (MonoidHom.mulSingle G)).ker.index = 1 := by
  intro G
  rw [(isFreeGroup_ker_lift_mulSingle G).2.2.2, Nat.card_pi]
  simp

example :
    let G := fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))
    let π := lift (MonoidHom.mulSingle G)
    IsFreeGroup π.ker ∧ π.ker.index = 6 := by
  intro G π
  obtain ⟨hf, -, -, hi⟩ := isFreeGroup_ker_lift_mulSingle G
  refine ⟨hf, hi.trans ?_⟩
  rw [Nat.card_pi]
  change (∏ i : Fin 2, Nat.card (ZMod (i.val + 2))) = 6
  simp only [Nat.card_zmod, Fin.prod_univ_two]
  decide

example :
    let G := fun i : Fin 2 => Multiplicative (ZMod (i.val + 1))
    (lift (MonoidHom.mulSingle G)).ker.index = 2 := by
  intro G
  rw [(isFreeGroup_ker_lift_mulSingle G).2.2.2, Nat.card_pi]
  change (∏ i : Fin 2, Nat.card (ZMod (i.val + 1))) = 2
  simp only [Nat.card_zmod, Fin.prod_univ_two]
  decide

end Monoid.CoprodI
