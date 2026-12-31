/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Spectrum.Prime.FiberDimension
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Tests for the semicontinuity of the fibre dimension

For a finitely generated module over a commutative ring, the primes at which the fibre is zero form
an open set. Over a local ring, the fibre dimension of a finitely generated module is largest at the
closed point.
-/

@[expose] public section

open TensorProduct

universe u v

namespace Module

variable {A : Type u} [CommRing A] {W : Type v} [AddCommGroup W] [Module A W] [Module.Finite A W]

-- The primes at which the fibre is zero form an open set.
example : IsOpen {y : PrimeSpectrum A |
    Module.finrank y.asIdeal.ResidueField (y.asIdeal.ResidueField ⊗[A] W) = 0} := by
  simpa only [Set.preimage, Set.mem_Iio, Nat.lt_one_iff] using
    upperSemicontinuous_iff_isOpen_preimage.1 (upperSemicontinuous_finrank_fiber A W) 1

-- Over a local ring, the fibre dimension is largest at the closed point.
example [IsLocalRing A] (y : PrimeSpectrum A) :
    Module.finrank y.asIdeal.ResidueField (y.asIdeal.ResidueField ⊗[A] W) ≤
      Module.finrank (IsLocalRing.closedPoint A).asIdeal.ResidueField
        ((IsLocalRing.closedPoint A).asIdeal.ResidueField ⊗[A] W) := by
  have h := upperSemicontinuous_iff_isOpen_preimage.1 (upperSemicontinuous_finrank_fiber A W)
    (Module.finrank (IsLocalRing.closedPoint A).asIdeal.ResidueField
      ((IsLocalRing.closedPoint A).asIdeal.ResidueField ⊗[A] W) + 1)
  exact Nat.lt_succ_iff.1 ((IsLocalRing.specializes_closedPoint y).mem_open h (Nat.lt_succ_self _))

end Module
