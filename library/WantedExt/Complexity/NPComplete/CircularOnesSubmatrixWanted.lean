/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP
public import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrix
public import CSLibExt.Computability.CookLevin

/-!
# SAT reduction to CIRCULAR ONES SUBMATRIX

The decision problem and its NP membership are in
`CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP`. The polynomial-time many-one
reduction from SAT, `satDec_polyManyOneRed_circularOnesSubmatrix`, is proved in
`CSLibExt.Complexity.NPComplete.CircularOnesSubmatrix`. This module re-exports both.
-/
