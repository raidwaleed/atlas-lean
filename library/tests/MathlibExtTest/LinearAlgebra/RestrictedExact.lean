/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.RestrictedExact

/-! # Restriction of a quotient sequence and of a pair ending in the zero map -/

open RestrictedExact

-- A lift through the restricted inclusion must still lie over the chosen submodule.
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q S : Submodule R M) (x : S) (hx : Q.mkQ x = 0) :
    ∃ y : S.comap Q.subtype, (y.val : M) = x.val := by
  obtain ⟨f, g, hf, hg, _, he, _⟩ := restriction_short_exact Q.subtype Q.mkQ
    Q.subtype_injective (LinearMap.exact_subtype_mkQ Q) Q.mkQ_surjective S
  have hzero : g x = 0 := Subtype.ext ((hg x).trans hx)
  obtain ⟨y, rfl⟩ := (he x).mp hzero
  exact ⟨y, (hf y).symm⟩

-- The zero map to ℕ is not surjective. Restriction to its image still gives exactness.
example (S : Submodule ℕ ℕ) :
    Function.Bijective ((LinearMap.id : ℕ →ₗ[ℕ] ℕ).submoduleComap S) := by
  let i : ℕ →ₗ[ℕ] ℕ := LinearMap.id
  let p : ℕ →ₗ[ℕ] ℕ := 0
  have he : Function.Exact i p := fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  obtain ⟨hi, h, _⟩ := restriction_short_exact_of_exact i p Function.injective_id he S
  exact ⟨hi, fun x => (h x).mp (Subtype.ext rfl)⟩
