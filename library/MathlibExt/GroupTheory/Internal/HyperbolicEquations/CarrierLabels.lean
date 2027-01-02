/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TreeAction.Internal.Cocycle
import Mathlib.Tactic.Group

/-!
# Labels carried by subgroups and their fixed subtrees
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction SimpleGraph

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G U Z X : Type*} [Group G] [Group U] [MulAction G Z] [MulAction G X]
  {f : G →* U} {A : SimpleGraph X}

-- Equivariant carrier and transport data for a representation.
structure Labels (f : G →* U) (Z : Type*) [MulAction G Z] where
  -- The value of a label in `U`.
  val : Z → U
  -- Whether a subgroup carries a label.
  carries : Subgroup G → Z → Prop
  equiv : ∀ g : G, ∀ z, val (g • z) = f g * val z * (f g)⁻¹
  conj : ∀ g : G, ∀ L z, carries (L.map (MulAut.conj g).toMonoidHom) (g • z) ↔ carries L z
  mono : ∀ {L H : Subgroup G}, L ≤ H → ∀ {z}, carries L z → carries H z
  meet : ∀ {L H z}, carries L z → carries H z → carries (L ⊓ H) z
  witness : ∀ {L z}, carries L z → ∃ a ∈ L, ¬ IsOfFinOrder (f a) ∧ Commute (val z) (f a)

namespace Labels

variable (l : Labels f Z)

-- Restriction of the label data to a subgroup.
def restrict (L : Subgroup G) : Labels (f.comp L.subtype) Z where
  val := l.val
  carries A := l.carries (A.map L.subtype)
  equiv g := l.equiv g
  conj g A z := by
    rw [Subgroup.map_map, ← l.conj (g : G) (A.map L.subtype) z, Subgroup.map_map]
    rfl
  mono h _ hz := l.mono (Subgroup.map_mono h) hz
  meet := by
    intro A B z ha hb
    rw [Subgroup.map_inf _ _ _ L.subtype_injective]
    exact l.meet ha hb
  witness := by
    intro A z ha
    obtain ⟨_, ⟨a, hm, rfl⟩, ht, hc⟩ := l.witness ha
    exact ⟨a, hm, ht, hc⟩

-- A deformation into the designated subgroup respecting the marked pieces.
def Deforms (S : Subgroup U) (M : Set (Subgroup G)) : Prop :=
  ∃ (ψ : G →* S) (v : Z → U), (∀ g : G, ∀ z, v (g • z) = (ψ g : U) * v z * (ψ g : U)⁻¹) ∧
    ∀ A ∈ M, ∃ c : U, (∀ g ∈ A, (ψ g : U) = c * f g * c⁻¹) ∧
      ∀ z, l.carries A z → v z = c * l.val z * c⁻¹

-- A single conjugation into the target subgroup gives a deformation.
theorem deforms_fixed {S : Subgroup U} {c : U} (h : ∀ g, c * f g * c⁻¹ ∈ S)
    (M : Set (Subgroup G)) : l.Deforms S M := by
  let ψ := ((MulAut.conj c).toMonoidHom.comp f).codRestrict S h
  refine ⟨ψ, fun z => c * l.val z * c⁻¹, fun g z => ?_, fun A _ => ⟨c, fun _ _ => rfl,
    fun _ _ => rfl⟩⟩
  change c * l.val (g • z) * c⁻¹ = c * f g * c⁻¹ * (c * l.val z * c⁻¹) * (c * f g * c⁻¹)⁻¹
  rw [l.equiv]; group

-- The carrier condition at a vertex.
def here (x : X) (z : Z) : Prop := l.carries (stabilizer G x) z

-- The carrier condition is invariant under simultaneous translation.
theorem here_smul (g : G) (x : X) (z : Z) : l.here (g • x) (g • z) ↔ l.here x z := by
  unfold here
  rw [stabilizer_smul_eq_stabilizer_map_conj, l.conj]

omit [Group U] [MulAction G Z] in
-- Stabilizers of the endpoints also fix the intervening tree path.
theorem stabilizer_path (hA : A.IsTree)
    (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    {x y : X} {w : A.Walk x y} (hw : w.IsPath) {z : X} (hz : z ∈ w.support) :
    stabilizer G x ⊓ stabilizer G y ≤ stabilizer G z := by
  intro g hg
  let u : A →g A := ⟨fun t => g • t, fun {a b} => hact g a b⟩
  let v := (w.map u).copy (show u x = x from hg.1) (show u y = y from hg.2)
  have hv : v.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, Walk.support_map, List.nodup_map_iff]
    · rwa [Walk.isPath_def] at hw
    · exact MulAction.injective g
  have he := congrArg Walk.support ((hA.existsUnique_path x y).unique hv hw)
  rw [Walk.support_copy, Walk.support_map] at he
  exact List.map_eq_map_iff.mp (he.trans (List.map_id _).symm) z hz

-- For an action on a tree, if `v` agrees at adjacent vertices whose stabilizers both carry `z`, it
-- agrees at any two vertices whose stabilizers carry `z`.
theorem along (hA : A.IsTree) (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    {z : Z} {v : X → U} (hv : ∀ x y, A.Adj x y → l.here x z → l.here y z → v x = v y)
    {x y : X} (hx : l.here x z) (hy : l.here y z) : v x = v y := by
  obtain ⟨w, hw⟩ := (hA.existsUnique_path x y).exists
  have hn : ∀ t ∈ w.support, l.here t z := fun _ ht =>
    l.mono (stabilizer_path hA hact hw ht) (l.meet hx hy)
  clear hw hx hy
  induction w with
  | nil => rfl
  | @cons a b c hab w ih =>
    rw [Walk.support_cons, List.forall_mem_cons] at hn
    exact (hv a b hab hn.1 (hn.2 _ w.start_mem_support)).trans (ih hn.2)

end Labels

end MathlibExt.GroupTheory.Shortening.Internal
