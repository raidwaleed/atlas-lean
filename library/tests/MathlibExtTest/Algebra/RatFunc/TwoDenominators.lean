/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.RatFunc.TwoDenominators

/-! # Constant denominators and uniqueness of the two remainders -/

open MathlibExt Polynomial

variable {K : Type*} [Field K]

-- A nonzero constant factor forces its own remainder to vanish, even for large N.
example (c : K) (hc : c ≠ 0) (N E : K[X]) (hE : E ≠ 0) :
    let e := algebraMap K[X] (RatFunc K)
    ∃ P V : K[X], e N / e (C c * E) = e P + e V / e E ∧ (V = 0 ∨ V.degree < E.degree) := by
  intro e
  have hu : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have h : IsCoprime (C c) E := by
    simpa using (isCoprime_mul_unit_left_left hu 1 E).mpr isCoprime_one_left
  obtain ⟨⟨P, U, V⟩, ⟨heq, hU, hV⟩, _⟩ := partial_fractions_coprime_pair N (C c) E hu.ne_zero hE h
  have hz : U = 0 := hU.elim id (eq_zero_of_dvd_of_degree_lt hu.dvd)
  exact ⟨P, V, by simpa [hz] using heq, hV⟩

-- Both proper fractions are needed for (D + E) / (D E).
example (D E P U V : K[X]) (hD : 0 < D.degree) (hE : 0 < E.degree) (h : IsCoprime D E)
    (hU : U.degree < D.degree) (hV : V.degree < E.degree) :
    let e := algebraMap K[X] (RatFunc K)
    e (D + E) / e (D * E) = e P + e U / e D + e V / e E → (P, U, V) = (0, 1, 1) := by
  intro e heq
  have hd := ne_zero_of_degree_gt hD
  have he := ne_zero_of_degree_gt hE
  have hd' := (map_ne_zero_iff e (RatFunc.algebraMap_injective K)).mpr hd
  have he' := (map_ne_zero_iff e (RatFunc.algebraMap_injective K)).mpr he
  refine (partial_fractions_coprime_pair (D + E) D E hd he h).unique
    ⟨heq, Or.inr hU, Or.inr hV⟩ ⟨?_, Or.inr ?_, Or.inr ?_⟩
  · dsimp only
    rw [map_add, map_mul, map_zero, zero_add, map_one, one_div_add_one_div hd' he']
  · simpa using hD
  · simpa using hE
