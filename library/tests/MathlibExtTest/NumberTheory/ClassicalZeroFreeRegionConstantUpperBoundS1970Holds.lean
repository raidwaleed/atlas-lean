/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundS1970Holds

/-! # Test for `MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundS1970Holds` -/

open MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

example : classicalZeroFreeRegionConstant ≤ 9.64591 := upperBound_S1970_holds
