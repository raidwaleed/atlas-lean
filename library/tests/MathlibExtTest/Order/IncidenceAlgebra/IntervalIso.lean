/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.IncidenceAlgebra.IntervalIso
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Nat

open IncidenceAlgebra MathlibExt

-- Swapping the coordinates moves both endpoints of this nonsingleton interval.
example : mu ℤ ((0, 1) : ℕ × ℕ) (1, 2) = mu ℤ ((1, 0) : ℕ × ℕ) (2, 1) :=
  (mu_ambient_interval_orderIso (0, 1) (1, 2) (1, 0) (2, 1) (by decide) (by decide)
    (OrderIso.prodComm.Icc (0, 1) (1, 2))).2

-- A pair strictly inside the two intervals, with no ambient order isomorphism supplied.
example (F : Set.Icc (1 : ℕ) 5 ≃o Set.Icc (2 : ℕ) 6) :
    mu ℤ (2 : ℕ) 3 = mu ℤ (F ⟨2, by decide⟩).val (F ⟨3, by decide⟩).val :=
  (mu_ambient_interval_orderIso 1 5 2 6 (by decide) (by decide) F).1
    ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)

-- The endpoint conclusion also applies to a singleton in a different ambient order.
example (F : Set.Icc (4 : ℕ) 4 ≃o Set.Icc (0 : ℕ × ℕ) 0) :
    mu ℤ (4 : ℕ) 4 = mu ℤ (0 : ℕ × ℕ) 0 :=
  (mu_ambient_interval_orderIso 4 4 0 0 le_rfl le_rfl F).2
