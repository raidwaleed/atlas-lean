/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CameralSymbolSheafMaps

/-!
# Pulled-back symbol sections under the sheaf map of ramification symbols

The sheaf map sends the pullback of the section of a sum of two symbols to the section of the
sum of their images under the coefficient map.
-/

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CameralRamificationSymbols
open MathlibExt.AlgebraicGeometry.CameralSymbolReindexModels
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open WantedExt.AlgebraicGeometry.CameralFoundationModelsWanted

/-- For symbols `e` and `e'`, the sheaf map sends the pullback of the section of `e + e'` to
the section of `C e + C e'`. -/
example {k B B' : Type} [Field k] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    (s : B ≃ₐ[k] B) (s' : B' ≃ₐ[k] B') (f : B →ₐ[k] B')
    (C : CoefficientMap (s := s) (s' := s') f) (e e' : symbols B s) :
    pullbackSection (Spec.map (CommRingCat.ofHom f.toRingHom)) (symbolSection (e + e')) ≫
        (nativeSymbolSheafMap s s' f C).map = symbolSection (C.map e + C.map e') := by
  rw [(nativeSymbolSheafMap s s' f C).normalized, map_add]
