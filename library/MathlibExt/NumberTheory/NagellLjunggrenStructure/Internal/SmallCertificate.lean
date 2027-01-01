/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCount
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSievePacket

open MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSieve
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

-- Clearing denominators lets the kernel check the inequalities on natural numbers.
@[expose] public def packTest (r l T s : ℕ) : Bool :=
  decide (2 * s * (r - 1) < 2 * l ∧
    2 ^ (2 * s) * ((42 * s) ^ 2 * 2 ^ (r - 3)) ^ l <
      (10 * l) ^ (2 * l) * T ^ (2 * l - 2 * s * (r - 1)))

@[expose] public def distinctTest (r l T : ℕ) : Bool :=
  decide (r < l ∧ (r * 2 ^ (l - r + 1)) ^ l < l ^ l * T ^ (r - 1)) && packTest r l T 1

@[expose] public def certified (r l : ℕ) : Prop :=
  ∃ (T : ℕ) (rows : List Row),
    (T ≤ 256 ∨ (packet r l rows = true ∧ strong r l rows = true ∧ T ^ 2 + T < product rows)) ∧
    (countTest r l T = true ∨ (l < 1 + 2 * (r / 2) * (r / 2 + 1) ∧ packTest r l T 2 = true) ∨
      distinctTest r l T = true)

@[expose] public def diagCertified (r m : ℕ) : Prop :=
  ∃ rows : List Row, packetTwist r r m rows = true ∧ phase r rows = true ∧
    (2 * (3 * (r / 2 + 1).factorial) ^ r + 1) ^ 2 < product rows

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
