/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.Normalized
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricCoefficients.Raw
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Opposite
public import MathlibExt.Algebra.Module.CommutingOpposite

/-!
# Symmetric Hochschild coefficients and their canonical right action

For a semiring A and an A-module M whose scalar operators commute, an element of Aᵐᵒᵖ acts
through its image in A. The resulting left and right actions commute. If k is a commutative
ring and A a commutative k-algebra, any compatible A-module M therefore gives symmetric
Hochschild chains M ⊗[k] A⊗n, their coefficient-bar simplicial model, and normalization with
tails A/(k·1). The degree-one boundary is zero because its two endpoint actions coincide.

See J.-L. Loday, Cyclic Homology, 2nd ed., §4.2.10, for symmetric Hochschild coefficients.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct Simplicial

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric


section GroundCompatibility

variable (k : Type u) (A : Type v) (M : Type w) [CommRing k] [CommRing A]
  [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

/-- The normalized Hochschild complex of symmetric coefficients.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, degree n is M
⊗[k] (A/(k·1))⊗n, with the differential induced by the raw Hochschild boundary. -/
def normalizedChainComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ := by
  letI := Module.oppositeOfCommutingAction A M
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := A)
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := k)
  letI : IsScalarTower k Aᵐᵒᵖ M := by
    constructor
    intro r a m
    change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
    exact smul_assoc r (MulOpposite.unop a) m
  exact ModuleCat.Algebra.Hochschild.normalizedChainComplex k A M

/-- The chain projection from raw to normalized symmetric Hochschild tensors.

For a commutative ring k, a commutative k-algebra A and a compatible A-module M, quotient each
A-tail by k·1 while retaining M, giving chainComplex → normalizedChainComplex. -/
def normalizationProjection :
    chainComplex k A M ⟶ normalizedChainComplex k A M := by
  letI := Module.oppositeOfCommutingAction A M
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := A)
  letI := Module.oppositeOfCommutingAction_smulComm A M (R := k)
  letI : IsScalarTower k Aᵐᵒᵖ M := by
    constructor
    intro r a m
    change (r • MulOpposite.unop a) • m = r • (MulOpposite.unop a • m)
    exact smul_assoc r (MulOpposite.unop a) m
  exact ModuleCat.Algebra.Hochschild.normalizationProjection k A M

end GroundCompatibility

end ModuleCat.Algebra.Hochschild.Symmetric
