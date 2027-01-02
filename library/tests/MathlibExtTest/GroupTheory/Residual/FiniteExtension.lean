/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Residual.FiniteExtension

open MathlibExt

variable {G : Type*} [Group G]

-- A map to a finite group need not be surjective.
example {Q : Type*} [Group Q] [Finite Q] (f : G →* Q) [Group.ResiduallyFinite f.ker] :
    Group.ResiduallyFinite G :=
  residuallyFinite_of_finite_quotient f.ker

-- In a tower the smaller subgroup need only be normal in the intermediate one.
example (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (H : Subgroup N) [H.Normal]
    [Finite (N ⧸ H)] [Group.ResiduallyFinite H] : Group.ResiduallyFinite G := by
  have : Group.ResiduallyFinite N := residuallyFinite_of_finite_quotient H
  exact residuallyFinite_of_finite_quotient N
