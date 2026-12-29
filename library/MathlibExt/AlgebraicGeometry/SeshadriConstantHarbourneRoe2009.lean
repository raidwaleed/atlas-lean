/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SeshadriConstant
import MathlibExt.AlgebraicGeometry.InterpolationCertificate
import MathlibExt.AlgebraicGeometry.SeshadriConstantEckl2008
import MathlibExt.AlgebraicGeometry.SeshadriOrderBounds
import MathlibExt.AlgebraicGeometry.SeshadriPossibleOrders

/-!
# The lower bound 177/560 at ten points

Take ten complex plane points with algebraically independent coordinates. If some
nonzero polynomial gives a ratio below `177/560`, an irreducible one does. The
bounds from varying and swapping points restrict its total degree and orders to
nine cases. A nonzero solution would specialize to a nonzero solution at the
specified points over the field of sixteen elements, contrary to the interpolation
calculations.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.SeshadriConstantWanted

open MathlibExt.AlgebraicGeometry.SeshadriConstant

private theorem exclude_orders {x : Fin 10 → AffinePoint} (hx : PlaneInterpolation.Independent x)
    {f : PlanePolynomial} (hf : f ≠ 0) {D m e : ℕ} {k : Fin 10}
    (hd : f.totalDegree ≤ D) (hc : (D, m, e) ∈ PlaneInterpolation.possibilities)
    (hp : ∀ i, multiplicity f (x i) = if i = k then e else m) : False := by
  let q := LinearAlgebra.PackedElimination.Jets.points
  -- Place the exceptional order at the tenth point.
  let σ := Equiv.swap k (9 : Fin 10)
  obtain ⟨g, hg, hdg, hpg⟩ := hx.specialize (m := fun i => if i = k then e else m)
    hf (degreeBelow_succ.mpr hd) (fun i => (vanishesTo_iff hf _ _).mpr (hp i).ge) (q ∘ σ)
  have hq (i : Fin 10) : VanishesTo (q i) (if i.val < 9 then m else e) g := by
    have he : σ i = k ↔ i = 9 := by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have hi : i.val < 9 ↔ i ≠ 9 := by omega
    simpa only [Function.comp_apply, he, hi, ite_not, show σ (σ i) = i by simp [σ]]
      using hpg (σ i)
  simp only [PlaneInterpolation.possibilities, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hc
  apply hg
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact LinearAlgebra.PackedElimination.Jets.exceptional hdg hq
  all_goals
    simp only [ite_self] at hq
    exact LinearAlgebra.PackedElimination.Jets.uniform (by decide) hdg hq

private theorem tuple_bound {x : Fin 10 → AffinePoint} (hx : PlaneInterpolation.Independent x)
    (f : PlanePolynomial) (hf : f ≠ 0) :
    177 * ∑ i, multiplicity f (x i) ≤ 560 * f.totalDegree := by
  by_contra! h
  obtain ⟨g, hg, hd, hr⟩ := exists_irreducible_violation x 560 177 hf h
  obtain ⟨D, m, e, k, hD, hc, hp⟩ :=
    PlaneInterpolation.possible_orders (x := fun i => multiplicity g (x i)) hd hr
      (fun _ hk => squares_le_of_motion hx hg hk) (fun _ _ hij => sum_swap_le hx hg hij)
  exact exclude_orders hx hg.ne_zero hD hc hp

/-- **Harbourne–Roé lower bound for the ten-point Seshadri constant.**
The generic ten-point Seshadri constant of $\mathbb{P}^2$, in the affine-chart model, is at least
$177/560$.

Source: Harbourne--Roé (2009), nef divisor bound `177/560`. -/
theorem harbourneRoe2009LowerBound_wanted :
    (177 / 560 : ℝ) ≤ seshadriConstant10 := by
  obtain ⟨x, hx⟩ := PlaneInterpolation.exists_independent
  have hi : Function.Injective x := fun _ _ h => hx.coordinate 1 (congrFun h 1)
  exact lowerFromTuple (a := 177) (b := 560) hi (by decide) (tuple_bound hx)

end MathlibExt.AlgebraicGeometry.SeshadriConstantWanted
