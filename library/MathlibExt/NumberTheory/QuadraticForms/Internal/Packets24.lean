/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets24From0
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets24From846
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets24From1689
public import MathlibExt.NumberTheory.QuadraticForms.Internal.Packets24From2520

/-!
# Joining the pairing families at ternary step 24
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open LocalBlock Neighbour

theorem packet24 : ClassData.Covers dir24 block24 plan24 37 0 3186 :=
  (ClassData.Covers.append
    (ClassData.Covers.append
    packet24From0
    packet24From846)
    (ClassData.Covers.append
    packet24From1689
    packet24From2520))

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
