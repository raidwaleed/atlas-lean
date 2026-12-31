/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.FiveLemma
public import Mathlib.Topology.NoetherianSpace

/-!
# Two formal tools for gluing

`Ladder.middle` is the five lemma for a ladder of abelian groups. `finite_gluing`: let `P` be a
property of the opens of a compact space that holds for the empty open and for all small enough
opens around each point, and that passes from `U`, `V` and `U ⊓ V` to `U ⊔ V`. Then it holds for the
whole space.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal

/- An exact ladder from the two preceding terms to the two following terms. -/
structure Ladder {A B C D E A' B' C' D' E' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [AddCommGroup D'] [AddCommGroup E']
    (a : A →+ A') (b : B →+ B') (c : C →+ C') (d : D →+ D') (e : E →+ E') where
  f : A →+ B
  g : B →+ C
  h : C →+ D
  i : D →+ E
  f' : A' →+ B'
  g' : B' →+ C'
  h' : C' →+ D'
  i' : D' →+ E'
  sq₁ : f'.comp a = b.comp f
  sq₂ : g'.comp b = c.comp g
  sq₃ : h'.comp c = d.comp h
  sq₄ : i'.comp d = e.comp i
  ex₁ : Function.Exact f g
  ex₂ : Function.Exact g h
  ex₃ : Function.Exact h i
  ex₁' : Function.Exact f' g'
  ex₂' : Function.Exact g' h'
  ex₃' : Function.Exact h' i'

theorem Ladder.middle {A B C D E A' B' C' D' E' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [AddCommGroup D'] [AddCommGroup E']
    {a : A →+ A'} {b : B →+ B'} {c : C →+ C'} {d : D →+ D'} {e : E →+ E'}
    (L : Ladder a b c d e) (ha : Function.Bijective a) (hb : Function.Bijective b)
    (hd : Function.Bijective d) (he : Function.Bijective e) : Function.Bijective c :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    L.f L.g L.h L.i L.f' L.g' L.h' L.i' a b c d e L.sq₁ L.sq₂ L.sq₃ L.sq₄
    L.ex₁ L.ex₂ L.ex₃ L.ex₁' L.ex₂' L.ex₃' ha.2 hb hd he.1

open TopologicalSpace

/- Finite gluing, keeping the intersection inside a single trivializing chart. -/
theorem finite_gluing {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : Opens X → Prop)
    (empty : P ⊥)
    (locality : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ ∀ U : Opens X, U ≤ V → P U)
    (union : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V)) : P ⊤ := by
  classical
  choose V hx hV using locality
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  have heq : (⨆ x ∈ s, V x) = ⊤ := by
    apply top_unique
    intro y _
    simpa only [Opens.mem_iSup, Set.mem_iUnion] using! hs (Set.mem_univ y)
  rw [← heq]
  clear hs heq
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | @insert x s _ ih =>
    rw [Finset.iSup_insert]
    exact union _ _ (hV x _ le_rfl) ih (hV x _ inf_le_left)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
