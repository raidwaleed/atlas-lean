/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Action
import Mathlib.Tactic.Group

/-!
# A peak-reduction criterion for edge potentials
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.ActionComplex

open MulAction

universe u v

variable {A : Type u} [Group A] {X : Type v} [MulAction A X]
  (C : ActionComplex A X)

/- A rank function on a graph. The lower neighbours of each vertex are connected in its lower
link. Each nontrivial horizontal edge admits a common lower neighbour. -/
structure Descent where
  rank : X → ℕ
  horizontal : ∀ x y, C.R x y → rank x = rank y → x ≠ y →
    ∃ z, C.R z x ∧ C.R z y ∧ rank z < rank x
  link : ∀ x y z, C.R y x → rank y < rank x → C.R z x → rank z < rank x →
    Relation.ReflTransGen (fun a b => C.R a b ∧ C.R b x ∧ rank b < rank x) y z

namespace Descent

variable {C} (D : C.Descent) {B : Type u} [Group B] (w : X → X → B)

/- The potential obtained by descending along lower neighbours. -/
private noncomputable def potential (x : X) : B := by
  classical
  exact if h : ∃ y, C.R y x ∧ D.rank y < D.rank x then
    potential h.choose * w h.choose x else 1
termination_by D.rank x
decreasing_by exact h.choose_spec.2

/- The potential integrates every flat labelling along the edges. -/
private theorem consistent (hw : ∀ x y z, C.R x y → C.R y z → C.R x z → w x y * w y z = w x z)
    (x y : X) (hxy : C.R x y) : D.potential w x * w x y = D.potential w y := by
  let v := D.potential w
  have loop (a : X) : w a a = 1 := by
    have eq := hw a a a (C.refl a) (C.refl a) (C.refl a)
    exact mul_left_cancel (show w a a * w a a = w a a * 1 by rw [eq, mul_one])
  have swap (a b : X) (hab : C.R a b) (h : v a * w a b = v b) : v b * w b a = v a := by
    rw [← h, mul_assoc, hw _ _ _ hab (C.symm _ _ hab) (C.refl a), loop, mul_one]
  have oriented (a b : X) (hab : C.R a b) (hle : D.rank a ≤ D.rank b)
      (lower : ∀ z, D.rank z < D.rank b → C.R z b → v z * w z b = v b)
      (lower' : ∀ z, D.rank z < D.rank a → C.R z a → v z * w z a = v a) :
      v a * w a b = v b := by
    rcases hle.eq_or_lt with h | h
    · by_cases he : a = b
      · rw [he, loop, mul_one]
      obtain ⟨z, hza, hzb, hz⟩ := D.horizontal a b hab h he
      rw [← lower' z hz hza, mul_assoc, hw _ _ _ hza hab hzb]
      exact lower z (by omega) hzb
    · exact lower a h hab
  have down (b : X) : ∀ z, D.rank z < D.rank b → C.R z b → v z * w z b = v b := by
    induction b using (measure D.rank).wf.induction with
    | h b ih =>
      intro z hz hzb
      have h : ∃ y, C.R y b ∧ D.rank y < D.rank b := ⟨z, hzb, hz⟩
      have hstart : v h.choose * w h.choose b = v b := by
        change _ = D.potential w b
        rw [potential, dite_eq_left h]
      have path := D.link b h.choose z h.choose_spec.1 h.choose_spec.2 hzb hz
      clear hz hzb
      induction path with
      | refl => exact hstart
      | @tail s t path hst ihpath =>
        have hs : D.rank s < D.rank b := by
          cases path with
          | refl => exact h.choose_spec.2
          | tail _ hs => exact hs.2.2
        have hsb : C.R s b := by
          cases path with
          | refl => exact h.choose_spec.1
          | tail _ hs => exact hs.2.1
        obtain ⟨h₁, h₂, ht⟩ := hst
        have eq : v s * w s t = v t := by
          rcases le_total (D.rank s) (D.rank t) with hle | hle
          · exact oriented _ _ h₁ hle (ih t ht) (ih s hs)
          exact swap _ _ (C.symm _ _ h₁) (oriented _ _ (C.symm _ _ h₁) hle (ih s hs) (ih t ht))
        rw [← eq, mul_assoc, hw _ _ _ h₁ h₂ hsb]
        exact ihpath
  rcases le_total (D.rank x) (D.rank y) with hle | hle
  · exact oriented x y hxy hle (down y) (down x)
  exact swap y x (C.symm _ _ hxy) (oriented y x (C.symm _ _ hxy) hle (down x) (down y))

/- A complex with a peak-reduction rank is integrable. -/
theorem integrable (D : C.Descent) : C.Integrable := by
  intro B _ w hw
  exact ⟨D.potential w, D.consistent w hw⟩

end Descent

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.ActionComplex
