/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Action

/-!
# Peak reduction for a well-founded comparison of vertices

Peak reduction was applied to automorphism groups of free products by N. D. Gilbert, *Presentations
of the automorphism group of a free product*, Proc. London Math. Soc. 54 (1987).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {X : Type v} {R : X → X → Prop} {lt : X → X → Prop}

/- The potential obtained by moving to related lower points as long as possible. -/
private noncomputable def lowerPotential (R : X → X → Prop) (hwf : WellFounded lt) {B : Type*}
    [Group B]
    (w : X → X → B) : X → B := by
  classical
  exact hwf.fix (C := fun _ => B) fun x rec =>
    if h : ∃ y, R y x ∧ lt y x then rec h.choose h.choose_spec.2 * w h.choose x else 1

/- A flat labelling of a graph has a potential if related points are comparable, equal or have a
common related point below both, and the related points below any given point are connected among
themselves. -/
private theorem exists_potential_of_wellFounded (hwf : WellFounded lt) (hrefl : ∀ x, R x x)
    (hsymm : ∀ x y, R x y → R y x)
    (comparable : ∀ x y, R x y → x = y ∨ lt x y ∨ lt y x ∨
      ∃ z, R z x ∧ R z y ∧ lt z x ∧ lt z y)
    (link : ∀ x y z, R y x → lt y x → R z x → lt z x →
      Relation.ReflTransGen (fun a b => R a b ∧ R b x ∧ lt b x) y z)
    {B : Type*} [Group B] (w : X → X → B)
    (hw : ∀ x y z, R x y → R y z → R x z → w x y * w y z = w x z) :
    ∃ v : X → B, ∀ x y, R x y → v x * w x y = v y := by
  let v := lowerPotential R hwf w
  have loop (a : X) : w a a = 1 := by simpa using hw a a a (hrefl a) (hrefl a) (hrefl a)
  have flip {a b : X} (hab : R a b) (h : v b * w b a = v a) : v a * w a b = v b := by
    rw [← h, mul_assoc, hw b a b (hsymm _ _ hab) hab (hrefl b), loop, mul_one]
  have pair (a b : X) (hab : R a b) (ha : ∀ z, lt z a → R z a → v z * w z a = v a)
      (hb : ∀ z, lt z b → R z b → v z * w z b = v b) : v a * w a b = v b := by
    rcases comparable a b hab with rfl | h | h | ⟨z, hza, hzb, h₁, h₂⟩
    · rw [loop, mul_one]
    · exact hb a h hab
    · exact flip hab (ha b h (hsymm _ _ hab))
    · rw [← ha z h₁ hza, mul_assoc, hw z a b hza hab hzb]
      exact hb z h₂ hzb
  have down (b : X) : ∀ z, lt z b → R z b → v z * w z b = v b := by
    induction b using hwf.induction with
    | h b ih =>
      intro z hz hzb
      have h : ∃ y, R y b ∧ lt y b := ⟨z, hzb, hz⟩
      have start : v h.choose * w h.choose b = v b := by
        change _ = lowerPotential R hwf w b
        rw [lowerPotential, WellFounded.fix_eq, dite_eq_left h]
        rfl
      have walk (s : X) (hs : Relation.ReflTransGen (fun a c => R a c ∧ R c b ∧ lt c b)
          h.choose s) : R s b ∧ lt s b ∧ v s * w s b = v b := by
        induction hs with
        | refl => exact ⟨h.choose_spec.1, h.choose_spec.2, start⟩
        | tail _ hst ihs =>
          obtain ⟨h₁, h₂, h₃⟩ := ihs
          refine ⟨hst.2.1, hst.2.2, ?_⟩
          rw [← pair _ _ hst.1 (ih _ h₂) (ih _ hst.2.2), mul_assoc,
            hw _ _ _ hst.1 hst.2.1 h₁, h₃]
      exact (walk z (link b _ z h.choose_spec.1 h.choose_spec.2 hzb hz)).2.2
  exact ⟨v, fun x y hxy => pair x y hxy (down x) (down y)⟩

/- An action complex admitting a well-founded comparison of vertices as above is integrable. -/
theorem ActionComplex.integrable_of_wellFounded {A : Type u} [Group A] [MulAction A X]
    (C : ActionComplex A X) (hwf : WellFounded lt)
    (comparable : ∀ x y, C.R x y → x = y ∨ lt x y ∨ lt y x ∨
      ∃ z, C.R z x ∧ C.R z y ∧ lt z x ∧ lt z y)
    (link : ∀ x y z, C.R y x → lt y x → C.R z x → lt z x →
      Relation.ReflTransGen (fun a b => C.R a b ∧ C.R b x ∧ lt b x) y z) : C.Integrable :=
  fun _ _ w hw => exists_potential_of_wellFounded hwf C.refl C.symm comparable link w hw

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
