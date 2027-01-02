/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Cardinal.Cofinality.FinitaryClosure
import Mathlib.Data.Fin.VecNotation

/-! # Tests for clubs of closure points below the first uncountable ordinal -/

open Cardinal Set Ordinal

local notation "A" => (Ordinal.ToType (Cardinal.ord ℵ₁) : Type)
local notation "Op" => Σ m : ℕ+, {f : (Fin m → A) →. A // Set.Nonempty (PFun.Dom f)}

-- No operations: only the prescribed countable set, possibly empty, matters.
example {X : Set A} (hX : X.Countable) : IsClub {a : A | X ⊆ Iio a} := by
  simpa only [Set.notMem_empty, false_implies, implies_true, and_true] using
    isClub_closedUnder_finitary isRegular_aleph_one aleph0_lt_aleph_one
      (hX.le_aleph0.trans_lt aleph0_lt_aleph_one) (F := ∅)
      (finite_empty.lt_aleph0.trans aleph0_lt_aleph_one)

-- With no prescribed points, an operation defined only at (b,c) imposes exactly one implication.
example (b c d : A) : IsClub {a : A | b < a → c < a → d < a} := by
  let f : (Fin 2 → A) →. A := fun v => ⟨v 0 = b ∧ v 1 = c, fun _ => d⟩
  let g : Op := ⟨2, f, ![b, c], rfl, rfl⟩
  have hc := isClub_closedUnder_finitary isRegular_aleph_one aleph0_lt_aleph_one
    (X := ∅) (finite_empty.lt_aleph0.trans aleph0_lt_aleph_one)
    ((finite_singleton g).lt_aleph0.trans aleph0_lt_aleph_one)
  convert hc using 1
  ext a
  simp only [mem_ofPred_eq, empty_subset, true_and, forall_mem_singleton]
  constructor
  · rintro h v hv y ⟨⟨hb, hc⟩, rfl⟩
    exact h (hb ▸ hv 0) (hc ▸ hv 1)
  · intro h hb hc
    have hv : ∀ j : Fin 2, ![b, c] j < a := by simp [Fin.forall_fin_succ, hb, hc]
    exact h ![b, c] hv d ⟨⟨rfl, rfl⟩, rfl⟩

-- Mix two arities and feed the unary output back into both slots of the binary operation.
example (p q : A) (s : A → A) (t : A → A → A) :
    ∃ a : A, q ≤ a ∧ p < a ∧ s p < a ∧ t (s p) (s p) < a := by
  let g : Op := ⟨1, PFun.lift (fun v => s (v 0)), ![p], trivial⟩
  let h : Op := ⟨2, PFun.lift (fun v => t (v 0) (v 1)), ![p, p], trivial⟩
  have hc := isClub_closedUnder_finitary isRegular_aleph_one aleph0_lt_aleph_one
    ((finite_singleton p).lt_aleph0.trans aleph0_lt_aleph_one)
    ((finite_singleton h).insert g |>.lt_aleph0.trans aleph0_lt_aleph_one)
  obtain ⟨a, ⟨hX, hF⟩, hqa⟩ := hc.isCofinal q
  have hp : p < a := hX (mem_singleton p)
  have hs : s p < a := hF g (mem_insert _ _) (fun _ => p) (fun _ => hp) _ (Part.mem_some _)
  exact ⟨a, hqa, hp, hs, hF h (mem_insert_of_mem _ (mem_singleton h))
    (fun _ => s p) (fun _ => hs) _ (Part.mem_some _)⟩
