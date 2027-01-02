/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation of an inverse modulo a split polynomial

The derivative at each root gives the denominator of the corresponding Lagrange term.
-/

open Finset

namespace Polynomial

variable {L : Type*} [Field L] {h : ℕ} {s : Fin h → L} {G H U : L[X]}

private theorem inverse_nodal_expansion (hs : Function.Injective s) (hm : H.Monic)
    (hd : H.natDegree = h) (hr : ∀ i, H.eval (s i) = 0) (hu : U.degree < (h : WithBot ℕ))
    (hdiv : H ∣ U * G - 1) :
    (∀ i, (derivative H).eval (s i) = ∏ j ∈ univ.erase i, (s i - s j)) ∧
      U = ∑ i, C ((G.eval (s i) * (derivative H).eval (s i))⁻¹) *
        ∏ j ∈ univ.erase i, (X - C (s j)) := by
  have hdeg : H.degree = (univ : Finset (Fin h)).card := by
    rw [degree_eq_natDegree hm.ne_zero, hd, card_univ, Fintype.card_fin]
  have hnodal : H = Lagrange.nodal univ s := by
    refine eq_of_degree_le_of_eval_index_eq univ hs.injOn hdeg.le
      (hdeg.trans Lagrange.degree_nodal.symm) (hm.trans Lagrange.nodal_monic.symm) ?_
    exact fun i hi => (hr i).trans (Lagrange.eval_nodal_at_node hi).symm
  have hder (i : Fin h) : (derivative H).eval (s i) = ∏ j ∈ univ.erase i, (s i - s j) := by
    rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
  have hinv (i : Fin h) : U.eval (s i) = (G.eval (s i))⁻¹ := by
    have he := eval_eq_zero_of_dvd_of_eval_eq_zero hdiv (hr i)
    rw [eval_sub, eval_mul, eval_one, sub_eq_zero] at he
    exact eq_inv_of_mul_eq_one_left he
  refine ⟨hder, ?_⟩
  have hu' : U.degree < (univ : Finset (Fin h)).card := by simpa using hu
  rw [Lagrange.eq_interpolate_of_eval_eq (fun i => (G.eval (s i))⁻¹) hs.injOn hu'
    (fun i _ => hinv i), Lagrange.interpolate_eq_sum]
  exact sum_congr rfl fun i _ => by rw [hder, div_eq_mul_inv, mul_inv]

/-- **Interpolation of an inverse modulo a separable factor.** Over a field, let `H` be
monic of degree `h ≥ 1` with `h` distinct roots `s i` in the field. If `G` is nonzero at
every root and `U` has degree below `h` with `H ∣ U * G - 1`, then `U` is the sum of the
products of the linear factors omitting one root, each divided by the derivative of `G * H`
at the omitted root. This denominator is nonzero and equals the value of `G` there times
the derivative of `H` there, the product of the corresponding root differences. The
positive-degree assumption is unnecessary: for `h = 0` the sum is empty and `U = 0`.

Source: Adrien Poteaux and Martin Weimann, *Computing Puiseux series: a fast divide and
conquer algorithm*, *Annales Henri Lebesgue* **4** (2021), 1061–1102,
<https://doi.org/10.5802/ahl.97>; in arXiv:1708.09067v2, §4.2, proof of Proposition 8,
p. 18 (not read; unverified). Background on cofactor interpolation. The formula is derived
here using `Lagrange.interpolate_eq_sum` and `Lagrange.eval_nodal_derivative_eval_node_eq`. -/
public theorem simple_root_interpolation (_hh : 0 < h) (hs : Function.Injective s) (hm : H.Monic)
    (hd : H.natDegree = h) (hr : ∀ i, H.eval (s i) = 0) (hg : ∀ i, G.eval (s i) ≠ 0)
    (hu : U.degree < (h : WithBot ℕ)) (hdiv : H ∣ U * G - 1) :
    (∀ i, (derivative (G * H)).eval (s i) = G.eval (s i) * (derivative H).eval (s i) ∧
      (derivative H).eval (s i) = ∏ j ∈ univ.erase i, (s i - s j) ∧
      (derivative (G * H)).eval (s i) ≠ 0) ∧
    U = (∑ i, C ((G.eval (s i) * (derivative H).eval (s i))⁻¹) *
      ∏ j ∈ univ.erase i, (X - C (s j))) ∧
    U = ∑ i, C (((derivative (G * H)).eval (s i))⁻¹) * ∏ j ∈ univ.erase i, (X - C (s j)) := by
  obtain ⟨hder, hsum⟩ := inverse_nodal_expansion hs hm hd hr hu hdiv
  have hmul (i) : (derivative (G * H)).eval (s i) = G.eval (s i) * (derivative H).eval (s i) := by
    rw [derivative_mul, eval_add, eval_mul, hr, mul_zero, zero_add, eval_mul]
  refine ⟨fun i => ⟨hmul i, hder i, ?_⟩, hsum, hsum.trans ?_⟩
  · rw [hmul, hder]
    exact mul_ne_zero (hg i) (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hs.ne (mem_erase.mp hj).1.symm))
  · exact sum_congr rfl fun i _ => by rw [hmul]

end Polynomial
