/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.CZPLPSubsetZPP
import CSLibExtTest.Computability.Complexity.CatalyticLogspaceTests

/-!
# Tests for the inclusion of CZPLP in ZPP

The decision problem `startsWithTrue` is in `CZPLP` by the machine `coinTM`, whose output is empty
on exactly half of the random strings. So it is in `ZPP`: it and its complement are in `RP`.
-/

open Cslib.Complexity.Classes Cslib.CatalyticLogspaceWanted
open CSLibExtTest.Computability.Complexity.CatalyticLogspace

example : startsWithTrue ∈ ZPP := czplp_subset_zpp startsWithTrue_mem_CZPLP

example : startsWithTrue ∈ RP ∧ startsWithTrueᶜ ∈ RP := czplp_subset_zpp startsWithTrue_mem_CZPLP
