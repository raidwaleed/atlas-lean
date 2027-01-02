/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.IncidenceAlgebra.Semimodular
import Mathlib.Data.Finset.Interval

open Finset IncidenceAlgebra Order MathlibExt.Order.IncidenceAlgebra.Lattice

namespace MathlibExtTest.Order.IncidenceAlgebra.Lattice

private lemma height_card (s : Finset (Fin 4)) : (height s).toNat = s.card := by
  have h : ∀ t : Finset (Fin 4), ∀ n < t.card, ∃ u < t, u.card = n := by
    intro t n hn
    obtain ⟨u, hut, hu⟩ := exists_subset_card_eq hn.le
    exact ⟨u, lt_of_le_of_ne hut (fun e => hn.ne (hu.symm.trans (congrArg card e))), hu⟩
  rw [height_eq_of_strictMono card card_strictMono h, height_nat, ENat.toNat_natCast]

-- Both intervals start above the bottom of the Boolean lattice.
example : mu ℤ ({0} : Finset (Fin 4)) {0, 1} ≤ 0 := by
  simpa [height_card] using mu_sign_of_upper_semimodular_lattice
    (show ({0} : Finset (Fin 4)) ≤ {0, 1} by decide)

example : 0 ≤ mu ℤ ({0} : Finset (Fin 4)) {0, 1, 2} := by
  simpa [height_card] using mu_sign_of_upper_semimodular_lattice
    (show ({0} : Finset (Fin 4)) ≤ {0, 1, 2} by decide)

end MathlibExtTest.Order.IncidenceAlgebra.Lattice
