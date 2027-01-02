/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Inverse translates and twists of a normal subgroup representation

We use the convention that `g` twists the action of `n` by `g * n * g⁻¹`. Thus the
corresponding translate in the ambient representation is the image under `g⁻¹`.
-/

@[expose] public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Group G]

/-- Let `G` act linearly on `V` over a commutative semiring `k`. For a normal subgroup `N`
and an `N`-subrepresentation `W` of the restriction, twist the action on `W` by letting `n`
act as `g * n * g⁻¹`. The image of `W` under `g⁻¹` is an `N`-subrepresentation of `V`, and
`w ↦ g⁻¹ • w` is a `k[N]`-linear equivalence from the twist onto that image.

Source: derived here in this generality. -/
theorem translate_intertwiner [CommSemiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) (N : Subgroup G) [N.Normal]
    (W : Subrepresentation (ρ.comp N.subtype)) (g : G) :
    let τ : Representation k N W.toSubmodule :=
      W.toRepresentation.comp (MulAut.conjNormal (H := N) g).toMonoidHom
    ∃ U : Subrepresentation (ρ.comp N.subtype), U.toSubmodule = W.toSubmodule.map (ρ g⁻¹) ∧
      ∃ e : τ.asModule ≃ₗ[k[N]] U.asSubmodule, ∀ w : W.toSubmodule,
        asModuleEquiv (ρ.comp N.subtype) (e (τ.asModuleEquiv.symm w)).val = ρ g⁻¹ w := by
  intro τ
  let f : τ.IntertwiningMap (ρ.comp N.subtype) :=
    ((ρ g⁻¹).comp W.toSubmodule.subtype).intertwiningMap_of_isIntertwiningMap _ _ (by
      intro n w
      change ρ g⁻¹ (ρ (g * n.val * g⁻¹) w.val) = ρ n.val (ρ g⁻¹ w.val)
      simp only [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul])
  let F := IntertwiningMap.equivLinearMapAsModule τ (ρ.comp N.subtype) f
  have hinj : Function.Injective F := fun _ _ h =>
    Subtype.ext ((ρ.apply_bijective g⁻¹).injective h)
  refine ⟨f.range, ?_, LinearEquiv.ofInjective F hinj, fun _ => rfl⟩
  change LinearMap.range ((ρ g⁻¹).comp W.toSubmodule.subtype) = _
  rw [LinearMap.range_comp, Submodule.range_subtype]

/-- Let `k` be a field, `N` a normal subgroup of a group `G`, `V` a simple `k[G]`-module
and `W` a simple `k[N]`-submodule of its restriction. For every `g : G`, the translate `g⁻¹W`
with the inherited action is isomorphic over `k[N]` to `W` with `n` acting as `g * n * g⁻¹`.
The two simplicity assumptions describe the setting of Clifford theory. The isomorphism
itself only needs stability of `W` under `N`.

Source: [F. Szechtman, *Clifford theory for infinite dimensional modules* (arXiv:1504.07319v3,
§3, Lemma 3.1 and the proof of Theorem 3.2(c), p. 5)][szechtman2017clifford]
(not read; unverified). -/
theorem translate_isomorphic_to_twist [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (N : Subgroup G) [N.Normal]
    (W : Subrepresentation (ρ.comp N.subtype)) (_hV : IsSimpleModule k[G] ρ.asModule)
    (_hW : IsSimpleModule k[N] W.toRepresentation.asModule) (g : G) :
    ∃ U : Subrepresentation (ρ.comp N.subtype), U.toSubmodule = W.toSubmodule.map (ρ g⁻¹) ∧
      Nonempty (U.asSubmodule ≃ₗ[k[N]]
        asModule (W.toRepresentation.comp (MulAut.conjNormal (H := N) g).toMonoidHom)) := by
  obtain ⟨U, hU, e, _⟩ := translate_intertwiner ρ N W g
  exact ⟨U, hU, ⟨e.symm⟩⟩

end Representation
