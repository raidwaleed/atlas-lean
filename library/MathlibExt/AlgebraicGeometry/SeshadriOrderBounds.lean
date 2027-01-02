/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SeshadriPlaneOrders
public import MathlibExt.AlgebraicGeometry.PlaneJetMotion
import MathlibExt.AlgebraicGeometry.SeshadriConstantEckl2008

/-!
# Order bounds from moving and interchanging points

For ten plane points with algebraically independent complex coordinates, compare an
irreducible curve with a second polynomial of at most the same degree. If the sum of
squares bound fails at a positive order, the order cannot be increased while
retaining the other bounds. Differentiation then gives a comparison polynomial
with this order lowered by one. Interchanging unequal orders gives a second comparison.
In each application we rule out divisibility before using the intersection bound.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.SeshadriConstant

variable {x : Fin 10 → AffinePoint} {f : PlanePolynomial}

private theorem intersection (hx : PlaneInterpolation.Independent x) (hf : Irreducible f)
    {g : PlanePolynomial} (hg : g ≠ 0) (hd : DegreeBelow (f.totalDegree + 1) g)
    (h : ¬f ∣ g) {n : Fin 10 → ℕ} (hn : ∀ i, VanishesTo (x i) (n i) g) :
    ∑ i, multiplicity f (x i) * n i ≤ f.totalDegree ^ 2 := by
  rw [sq]
  exact (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ ((vanishesTo_iff hg _ _).mp (hn i))).trans
    ((SeshadriConstantWanted.plane_bezout (hx.coordinate 1) hf hg h).trans
      (Nat.mul_le_mul_left _ (degreeBelow_succ.mp hd)))

/-- At ten points with independent complex coordinates, the sum of squared multiplicities
of an irreducible plane polynomial is at most its squared degree plus the multiplicity
at any one point of positive multiplicity. -/
theorem squares_le_of_motion (hx : PlaneInterpolation.Independent x) (hf : Irreducible f)
    {k : Fin 10} (hk : 0 < multiplicity f (x k)) :
    ∑ i, multiplicity f (x i) ^ 2 ≤ f.totalDegree ^ 2 + multiplicity f (x k) := by
  let m (i : Fin 10) := multiplicity f (x i)
  have hm (i : Fin 10) : VanishesTo (x i) (m i) f := (vanishesTo_iff hf.ne_zero _ _).mpr le_rfl
  by_contra! he
  have hu (g : PlanePolynomial) (hg : g ≠ 0) (hd : DegreeBelow (f.totalDegree + 1) g)
      (h : ∀ i, VanishesTo (x i) (m i) g) : ¬VanishesTo (x k) (m k + 1) g := by
    intro h'
    by_cases hfg : f ∣ g
    · have hle := (vanishesTo_iff hg _ _).mp h'
      rw [multiplicity_of_dvd hf.ne_zero hg hfg (degreeBelow_succ.mp hd)] at hle
      exact Nat.not_succ_le_self _ hle
    · have hle := intersection hx hf hg hd hfg h
      simp only [m, ← sq] at hle
      omega
  obtain ⟨g, hd, h, hn⟩ := hx.motion hf.ne_zero (degreeBelow_succ.mpr le_rfl) hm hk hu
  have hg : g ≠ 0 := by
    rintro rfl
    exact hn fun _ _ _ => map_zero _
  have hfg : ¬f ∣ g := fun hfg => hn ((vanishesTo_iff hg _ _).mpr
    (multiplicity_of_dvd hf.ne_zero hg hfg (degreeBelow_succ.mp hd) _).ge)
  have hi := intersection hx hf hg hd hfg h
  let n (i : Fin 10) := if i = k then m i - 1 else m i
  have ht : ∑ i, m i ^ 2 ≤ ∑ i, (m i * n i + if i = k then m k else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hik : i = k
    · subst i
      simp only [n, ite_true, sq]
      have hl : 0 < m k := hk
      rw [← Nat.mul_succ, show (m k - 1).succ = m k by omega]
    · simp [n, hik, sq]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ k] at ht
  simp only [Finset.mem_univ, ite_true] at ht
  exact he.not_ge (ht.trans (Nat.add_le_add_right hi _))

/-- Interchanging two unequal multiplicities of an irreducible plane polynomial at
ten points with independent complex coordinates gives a vector whose dot product
with the original multiplicities is at most the squared total degree. -/
theorem sum_swap_le (hx : PlaneInterpolation.Independent x) (hf : Irreducible f)
    {i j : Fin 10} (hij : multiplicity f (x i) ≠ multiplicity f (x j)) :
    ∑ a, multiplicity f (x a) * multiplicity f (x (Equiv.swap i j a)) ≤
      f.totalDegree ^ 2 := by
  let m (a : Fin 10) := multiplicity f (x a)
  have hm (a : Fin 10) : VanishesTo (x a) (m a) f := (vanishesTo_iff hf.ne_zero _ _).mpr le_rfl
  obtain ⟨g, hg, hd, h⟩ := hx.specialize hf.ne_zero (degreeBelow_succ.mpr le_rfl)
    hm (x ∘ Equiv.swap i j)
  have hn (a : Fin 10) : VanishesTo (x a) (m (Equiv.swap i j a)) g := by
    simpa using h (Equiv.swap i j a)
  refine intersection hx hf hg hd ?_ hn
  intro hfg
  have hle (a : Fin 10) : m (Equiv.swap i j a) ≤ m a := by
    have hl := (vanishesTo_iff hg _ _).mp (hn a)
    rwa [multiplicity_of_dvd hf.ne_zero hg hfg (degreeBelow_succ.mp hd)] at hl
  exact hij (le_antisymm (by simpa using hle j) (by simpa using hle i))

end MathlibExt.AlgebraicGeometry.SeshadriConstant
