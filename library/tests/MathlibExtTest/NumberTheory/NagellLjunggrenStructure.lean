/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NagellLjunggrenStructure
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FermatCheck
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCertificate

open MetaMathlibExt MetaMathlibExt.NagellLjunggrenStructure.Internal

-- The divisibility implication applies also when q is composite.
example {x y n q : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n) (hq : 4 ≤ q)
    (h : (x ^ n - 1) / (x - 1) = y ^ q) (hd : q ∣ n) : n = q := by
  have hf : (x, y, n, q) ≠ (3, 11, 5, 2) ∧ (x, y, n, q) ≠ (7, 20, 4, 2) ∧
      (x, y, n, q) ≠ (18, 7, 3, 3) := by simp only [ne_eq, Prod.mk.injEq]; omega
  exact (nagell_ljunggren_exponent_structure x y n q hx hy hn (by omega) h hf).2.2.2 hd

-- This index has no small prime factor but is not itself prime.
example {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : (x ^ 841 - 1) / (x - 1) ≠ y ^ 3 := by
  intro he
  have hf : (x, y, 841, 3) ≠ (3, 11, 5, 2) ∧ (x, y, 841, 3) ≠ (7, 20, 4, 2) ∧
      (x, y, 841, 3) ≠ (18, 7, 3, 3) := by simp
  have hcomp : ¬Nat.Prime 841 := fun hp => by
    have hm := hp.minFac_eq
    exact (by decide +kernel : Nat.minFac 841 ≠ 841) hm
  exact hcomp
    ((nagell_ljunggren_exponent_structure x y 841 3 hx hy (by decide) (by decide) he hf).2.2.1 rfl)

-- The local check must not exclude the known square at base 3.
example : FermatCheck.check 5 2 1 3 [3, 7, 11] = false := by decide
example : FermatCheck.check 5 2 1 2 [3, 7, 11] = true := by decide

-- A valid packet, a false generator and a duplicated modulus.
example : SmallSieve.packet 7 13 [(547, 81, 534)] = true := by decide +kernel
example : SmallSieve.packet 7 13 [(547, 81, 1)] = false := by decide +kernel
example : SmallSieve.packet 7 13 [(547, 81, 534), (547, 81, 534)] = false := by decide +kernel
example : SmallSieve.checkTwist 7 7 29 16 12 6 = true := by decide +kernel
example : SmallSieve.checkTwist 7 7 29 1 12 6 = false := by decide +kernel

-- The same threshold need not pass every numerical exclusion.
example : Small.countTest 7 5 256 = true := by decide +kernel
example : Small.countTest 11 5 256 = false := by decide +kernel
example : Small.packTest 7 17 256 2 = true := by decide +kernel
example : Small.packTest 7 11 256 2 = false := by decide +kernel
example : Small.distinctTest 7 11 256 = true := by decide +kernel
example : Small.distinctTest 7 5 256 = false := by decide +kernel
