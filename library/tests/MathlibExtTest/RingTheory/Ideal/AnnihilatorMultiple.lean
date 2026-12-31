/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Finiteness.Basic
import MathlibExt.RingTheory.Ideal.AnnihilatorMultiple

/-!
# Tests for the annihilator criterion
-/

open AnnihilatorMultiple

variable {R : Type*} [CommRing R]

-- On the regular module the annihilator must kill one, so a proper ideal cannot suffice.
example (I : Ideal R) (hI : I ≠ ⊤) : I • (⊤ : Submodule R R) ≠ ⊤ := by
  intro h
  obtain ⟨u, hu, hz⟩ := (eq_top_iff_annihilator I).mp h
  have hu0 : u = 0 := by simpa using hz 1
  apply hI
  exact (Ideal.eq_top_iff_one I).mpr (by simpa [hu0] using I.neg_mem hu)

-- In the zero module even a proper ideal works, with witness one.
example {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Subsingleton M]
    (I : Ideal R) : I • (⊤ : Submodule R M) = ⊤ :=
  (eq_top_iff_annihilator I).mpr ⟨1, by simp, fun _ => Subsingleton.elim _ _⟩
