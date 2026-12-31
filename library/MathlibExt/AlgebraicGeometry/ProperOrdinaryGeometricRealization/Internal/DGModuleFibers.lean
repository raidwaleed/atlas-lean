/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGModuleDetection

/-!
# Quasi-isomorphisms and the fibers of degreewise surjections

Whether a degreewise surjective map of complexes of modules is a quasi-isomorphism depends
only on its source and its fibers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts

universe u

/- If `f` and `g` are surjective in each degree with the same fibers, and `f` is a
quasi-isomorphism, then so is `g`. -/
theorem quasiIso_of_same_fibers {k : Type u} [CommRing k] {X Y Z : Cochains k}
    (f : X ⟶ Y) (g : X ⟶ Z) (hf : QuasiIso f)
    (cf : ∀ n, Function.Surjective ((f.f n).hom))
    (cg : ∀ n, Function.Surjective ((g.f n).hom))
    (he : ∀ (n : ℤ) (a b : X.X n), (f.f n).hom a = (f.f n).hom b ↔
      (g.f n).hom a = (g.f n).hom b) : QuasiIso g := by
  have comm {T : Cochains k} (h : X ⟶ T) (n : ℤ) (a : X.X n) :
      (T.d n (n + 1)).hom ((h.f n).hom a) = (h.f (n + 1)).hom ((X.d n (n + 1)).hom a) :=
    congrArg (fun φ => φ.hom a) (h.comm n (n + 1))
  apply quasiIso_of_elements
  · intro n z hz w hw
    obtain ⟨a, rfl⟩ := cg n w
    rw [comm] at hw
    exact elements_injective_of_quasiIso f hf n z hz ((f.f n).hom a)
      ((comm f n a).trans ((he _ _ _).2 hw))
  · intro n w hw
    obtain ⟨a, rfl⟩ := cg (n + 1) w
    rw [comm, ← (g.f _).hom.map_zero, ← he, map_zero] at hw
    obtain ⟨z, b, hz, hb⟩ := elements_surjective_of_quasiIso f hf n ((f.f _).hom a)
      ((comm f _ a).trans hw)
    obtain ⟨d, rfl⟩ := cf n b
    rw [comm, ← map_add, he, map_add, ← comm] at hb
    exact ⟨z, (g.f n).hom d, hz, hb⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
