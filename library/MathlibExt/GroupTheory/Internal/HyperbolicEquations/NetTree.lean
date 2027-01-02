/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TreeSection

/-!
# Assembly on a tree with finitely many edge orbits
-/

@[expose] public section

open MathlibExt.GroupTheory.Shortening.Internal

open Set Filter MulAction

namespace MathlibExt.GroupTheory.TreeAction.Internal

open Approx

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X] {T : SimpleGraph X}

namespace SectionOf

variable (s : SectionOf A X) {N : Approx G} (a : ∀ C : s.marks, N.Lift C.val)

private theorem on_edge (hd : Detects G) (ha : ∀ C D, Compatible (a C) (a D)) (x y : X)
    (he : RelativeFG (vertex A x ⊓ vertex A y)) :
    ∀ᶠ i in N.l, ∀ g : A, g • x = x → g • y = y → s.localRep a g x i = s.localRep a g y i := by
  have h := (ha (s.ix x) (s.ix y)).edge hd he
    (s.conj_le x inf_le_left) (s.conj_le y inf_le_right)
  filter_upwards [h] with i hi g hx hy
  rw [s.at_stabilizer a g x hx, s.at_stabilizer a g y hy]
  exact hi g ⟨mem_vertex.mpr hx, mem_vertex.mpr hy⟩

-- Assemble compatible lifts on the representative vertex stabilizers.
theorem assembles (hd : Detects G) (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hf : FiniteEdges A T) (he : ∀ x y, T.Adj x y → RelativeFG (vertex A x ⊓ vertex A y)) :
    AssemblesAt A s.marks := by
  intro N a ha
  obtain ⟨ψ, hψ, h⟩ := (s.cocycle a).glue_eventual hT hact hni (s.converges a) hf
    (fun x y hxy => s.on_edge a hd ha x y (he x y hxy))
  refine ⟨liftOfHom ψ hψ, ?_⟩
  rintro ⟨B, x, rfl⟩
  filter_upwards [h (s.r x), s.at_rep a x] with i hi hh g hg
  obtain ⟨k, hk, rfl⟩ := hg
  change (liftOfHom ψ hψ).val k i = (a (s.ix x)).val k i
  rw [liftOfHom_apply]
  exact (hi k hk).trans (hh k hk)

end SectionOf

end MathlibExt.GroupTheory.TreeAction.Internal
