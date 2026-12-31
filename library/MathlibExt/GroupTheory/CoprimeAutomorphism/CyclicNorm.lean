/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Hom.Instances

/-!
# The cyclic norm of a coprime automorphism
-/

open Set

namespace MathlibExt

/-- Let `α` be an automorphism of a finite abelian group `A` with a positive period `m`
coprime to the order of `A`. The product of the first `m` iterates is a homomorphism onto
the fixed points `C`, where it acts bijectively by raising to the `m`th power. Each fiber
over `C` has size `|A| / |C|`, and the kernel consists exactly of the elements `x⁻¹ * α x`.
The period is taken positive by convention; it need only be a multiple of the order of `α`. -/
public theorem cyclic_norm_surjective_kernel {A : Type*} [CommGroup A] [Finite A]
    (m : ℕ) (α : MulAut A) (_hm : 1 ≤ m) (hc : Nat.Coprime m (Nat.card A)) (hα : α ^ m = 1) :
    let C := {x : A | α x = x}
    let N := fun x : A => ∏ i ∈ Finset.range m, (α ^ i) x
    (∀ x y, N (x * y) = N x * N y) ∧ (∀ x, N x ∈ C) ∧ (∀ x ∈ C, N x = x ^ m) ∧
      N '' univ = C ∧ BijOn N C C ∧
      (∀ y ∈ C, Nat.card {x : A // N x = y} = Nat.card A / Nat.card C) ∧
      {x | N x = 1} = Set.range (fun x : A => x⁻¹ * α x) ∧ orderOf α ∣ m := by
  intro C N
  have hmul (x y : A) : N (x * y) = N x * N y := by
    simp only [N, map_mul, Finset.prod_mul_distrib]
  let φ : A →* A := MonoidHom.mk' N hmul
  -- Removing the first or last factor from the same product gives the same result.
  have hrotate (x : A) : (∏ i ∈ Finset.range m, (α ^ (i + 1)) x) = N x := by
    have h := (Finset.prod_range_succ' (fun i => (α ^ i) x) m).symm.trans
      (Finset.prod_range_succ (fun i => (α ^ i) x) m)
    simp only [pow_zero, hα, MulAut.one_apply] at h
    exact mul_right_cancel h
  have hfixed (x : A) : N x ∈ C := by
    change α (∏ i ∈ Finset.range m, (α ^ i) x) = N x
    rw [map_prod]
    simpa only [pow_succ', MulAut.mul_apply] using hrotate x
  have hpow (x : A) (hx : x ∈ C) : N x = x ^ m := by
    have hi (i : ℕ) : (α ^ i) x = x := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', MulAut.mul_apply, ih]; exact hx
    simp [N, hi]
  -- Coprimality makes the power map injective, hence bijective on the finite fixed set.
  have hbij : BijOn N C C := by
    refine ((Set.toFinite C).injOn_iff_bijOn_of_mapsTo (fun x _ => hfixed x)).mp ?_
    intro x hx y hy hxy
    rw [hpow x hx, hpow y hy] at hxy
    exact hc.symm.pow_left_bijective.injective hxy
  have hrange : Set.range N = C :=
    Subset.antisymm (range_subset_iff.mpr hfixed) hbij.surjOn.subset_range
  have hpos : 0 < Nat.card C := by
    rw [← hrange]
    exact Nat.card_pos (α := φ.range)
  have hcard : Nat.card φ.ker * Nat.card C = Nat.card A := by
    rw [← hrange]
    exact Subgroup.card_ker_mul_card_range φ
  refine ⟨hmul, hfixed, hpow, image_univ.trans hrange, hbij, ?_, ?_,
    orderOf_dvd_of_pow_eq_one hα⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hbij.surjOn.subset_range hy
    rw [← hcard, Nat.mul_div_cancel _ hpos]
    exact Nat.card_congr (φ.fiberEquivKer x)
  · let D : A →* A := invMonoidHom * α.toMonoidHom
    have hker : (D.ker : Set A) = C := by
      ext x
      change x⁻¹ * α x = 1 ↔ α x = x
      rw [inv_mul_eq_one, eq_comm]
    have hsub : D.range ≤ φ.ker := by
      rintro _ ⟨x, rfl⟩
      have hx : φ (α x) = φ x := by
        change (∏ i ∈ Finset.range m, (α ^ i) (α x)) = N x
        simpa only [pow_succ, MulAut.mul_apply] using hrotate x
      change φ (x⁻¹ * α x) = 1
      rw [map_mul, map_inv, hx, inv_mul_cancel]
    have hsize : Nat.card D.range * Nat.card C = Nat.card A := by
      rw [mul_comm, ← hker]
      exact Subgroup.card_ker_mul_card_range D
    have heq : D.range = φ.ker := Subgroup.eq_of_le_of_card_ge hsub
      (Nat.le_of_mul_le_mul_right (hcard.trans hsize.symm).le hpos)
    change (φ.ker : Set A) = (D.range : Set A)
    rw [heq]

end MathlibExt
