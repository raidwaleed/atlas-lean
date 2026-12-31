/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.SimpleAlgebras

/-! A simple algebra has at least two elements. -/

open FirstOrder FirstOrder.Language WantedExt.Algebra.SimpleAlgebrasWanted

example (L : Language) (A : Type) [L.Structure A] [L.IsFiniteTypeAlgebra A]
    (h : (IsSimpleAlgebra L A).1) : Nontrivial A :=
  ((IsSimpleAlgebra L A).2.1 h).1
