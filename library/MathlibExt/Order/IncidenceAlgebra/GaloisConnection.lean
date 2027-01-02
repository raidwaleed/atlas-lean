/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Möbius functions along a Galois connection

Sum `μ_P(a, x) μ_Q(y, b)` over the pairs with `a ≤ x`, `f x ≤ y` and `y ≤ b`.
The adjunction turns the middle inequality into `x ≤ g y`. In either order of summation,
each inner Möbius sum is a Kronecker delta once the constant factor is pulled out.
-/

public section

open Finset

namespace IncidenceAlgebra

/-- **Rota's Galois connection theorem for Möbius functions.** Let $P$ and $Q$ be locally
finite posets with decidable equality and Möbius functions $\mu_P$ and $\mu_Q$ taking values
in a ring $R$. Suppose $f : P \to Q$ and $g : Q \to P$ satisfy $f(x) \le y$ if and only if
$x \le g(y)$ for all $x \in P$ and $y \in Q$. Then for every $a \in P$ and $b \in Q$,

$$\sum_{a \le x,\ f(x) = b} \mu_P(a,x) = \sum_{y \le b,\ g(y) = a} \mu_Q(y,b).$$

The adjunction bounds the left fibre by $x \le g(b)$ and the right fibre by $f(a) \le y$.
Thus both sums are finite, with empty sums equal to zero. Neither poset needs a least or
greatest element.

Source: R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge Studies in
Advanced Mathematics 49, Cambridge University Press, 2012 (Chapter 3); G.-C. Rota,
*On the foundations of combinatorial theory I. Theory of Möbius functions*,
*Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 2 (1964), 340–368. -/
theorem sum_mu_eq_sum_mu_of_galoisConnection (R : Type*) [Ring R] {P Q : Type*}
    [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
    [PartialOrder Q] [LocallyFiniteOrder Q] [DecidableEq Q]
    {f : P → Q} {g : Q → P} (h : GaloisConnection f g) (a : P) (b : Q) :
    ∑ x ∈ Icc a (g b) with f x = b, mu R a x =
      ∑ y ∈ Icc (f a) b with g y = a, mu R y b := by
  calc
    _ = ∑ x ∈ Icc a (g b), ∑ y ∈ Icc (f x) b, mu R a x * mu R y b := by
      simp [sum_filter, ← mul_sum, sum_Icc_mu_left]
    _ = ∑ y ∈ Icc (f a) b, ∑ x ∈ Icc a (g y), mu R a x * mu R y b := by
      refine sum_comm' fun x y => ?_
      simp only [mem_Icc]
      constructor
      · rintro ⟨⟨hax, -⟩, hxy, hyb⟩
        exact ⟨⟨hax, (h x y).mp hxy⟩, (h.monotone_l hax).trans hxy, hyb⟩
      · rintro ⟨⟨hax, hxy⟩, -, hyb⟩
        exact ⟨⟨hax, hxy.trans (h.monotone_u hyb)⟩, (h x y).mpr hxy, hyb⟩
    _ = _ := by simp [sum_filter, ← sum_mul, sum_Icc_mu_right, eq_comm]

end IncidenceAlgebra
