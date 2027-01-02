/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.TranslateTwist

/-! # Tests for the conjugation and translation conventions -/

namespace MathlibExtTest.RepresentationTheory.TranslateTwist

open scoped MonoidAlgebra
open Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (N : Subgroup G) [N.Normal]
  (W : Subrepresentation (ρ.comp N.subtype))

-- The twist uses g n g⁻¹, whereas the map into the ambient space uses g⁻¹.
example (g : G) :
    let τ : Representation k N W.toSubmodule :=
      W.toRepresentation.comp (MulAut.conjNormal (H := N) g).toMonoidHom
    ∃ U : Subrepresentation (ρ.comp N.subtype), ∃ e : τ.asModule ≃ₗ[k[N]] U.asSubmodule,
      ∀ (n : N) (w : W.toSubmodule),
        asModuleEquiv (ρ.comp N.subtype) (e (τ.asModuleEquiv.symm (τ n w))).val =
          ρ g⁻¹ (ρ (g * n.val * g⁻¹) w.val) := by
  intro τ
  obtain ⟨U, _, e, he⟩ := translate_intertwiner ρ N W g
  exact ⟨U, e, fun n w => he (τ n w)⟩

-- At the identity the translated subrepresentation is W itself.
example (hV : IsSimpleModule k[G] ρ.asModule)
    (hW : IsSimpleModule k[N] W.toRepresentation.asModule) :
    Nonempty (W.asSubmodule ≃ₗ[k[N]]
      asModule (W.toRepresentation.comp (MulAut.conjNormal (H := N) 1).toMonoidHom)) := by
  obtain ⟨U, hU, h⟩ := translate_isomorphic_to_twist ρ N W hV hW 1
  rw [inv_one, map_one, Module.End.one_eq_id, Submodule.map_id] at hU
  rwa [Subrepresentation.toSubmodule_injective hU] at h

end MathlibExtTest.RepresentationTheory.TranslateTwist
