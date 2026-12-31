/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.DistinguisherBasedSecretRecovery

/-!
# Tests for distinguisher-based secret recovery

* The selected support has exactly the requested weight; weight `0` selects nothing.
* The SALSA PICANTE law is the generic law with uniform test vectors.
-/

open Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

namespace CSLibExtTest.ComputerScience.DistinguisherBasedSecretRecovery

variable {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (hq : 2 ≤ q) (M : (Fin n → ZMod q) → Fin q)
  (priority : Equiv.Perm (Fin n))

example {T : ℕ} (a : Fin T → Fin n → ZMod q) (K : Fin T → ZMod q) (h : Fin (n + 1)) :
    ((distinguisherBasedSecretRecovery hn hq M priority).val.choose T a K h).1.card = h.val :=
  ((distinguisherBasedSecretRecovery hn hq M priority).property.1 T a K h).1

example {T : ℕ} (a : Fin T → Fin n → ZMod q) (K : Fin T → ZMod q) :
    ((distinguisherBasedSecretRecovery hn hq M priority).val.choose T a K 0).1 = ∅ :=
  Finset.card_eq_zero.mp ((distinguisherBasedSecretRecovery hn hq M priority).property.1 T a K 0).1

example (T : ℕ) (μK : PMF (Fin T → ZMod q)) (H : Finset (Fin (n + 1))) :
    (distinguisherBasedSecretRecovery hn hq M priority).val.picante T μK H =
      (distinguisherBasedSecretRecovery hn hq M priority).val.sample T
        (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin n → ZMod q)) μK H :=
  (distinguisherBasedSecretRecovery hn hq M priority).property.2.2.2 T μK H

end CSLibExtTest.ComputerScience.DistinguisherBasedSecretRecovery
