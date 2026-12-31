/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueOrbitLimit
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Order of polynomial combinations of algebraic power series

Scale a finite family into a finite free algebra. The determinant of multiplication by a
nonzero combination bounds its order of vanishing linearly in the coefficient degrees.
-/

open Polynomial Matrix Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {E ι κ : Type*} [Field E] [Fintype ι] [Fintype κ]

private lemma degree_det [DecidableEq κ] (M : Matrix κ κ E[X]) (n : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ n) : M.det.natDegree ≤ Fintype.card κ * n := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => h (σ i) i).trans
    (by rw [sum_const, card_univ, smul_eq_mul]))

omit [Fintype κ] in
private lemma norm_multiple {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Finite κ] (b : Module.Basis κ R S) (x : S) :
    x ∣ algebraMap R S (Algebra.norm R x) := by
  classical
  let := Fintype.ofFinite κ
  let M := Algebra.leftMulMatrix b x
  let v := M.adjugate *ᵥ b.equivFun 1
  refine ⟨b.equivFun.symm v, ?_⟩
  apply b.equivFun.injective
  rw [Algebra.norm_eq_matrix_det b, Algebra.algebraMap_eq_smul_one, map_smul]
  change M.det • b.equivFun 1 = ⇑(b.repr (x * b.equivFun.symm v))
  rw [← Algebra.leftMulMatrix_mulVec_repr]
  change M.det • b.equivFun 1 = M *ᵥ b.equivFun (b.equivFun.symm v)
  rw [b.equivFun.apply_symm_apply]
  unfold v
  rw [mulVec_mulVec, mul_adjugate,
    smul_mulVec, one_mulVec]

omit [Fintype κ] in
private lemma degree_norm {S : Type*} [CommRing S] [Algebra E[X] S] [Finite κ]
    (b : Module.Basis κ E[X] S) (w : ι → S) :
    ∃ K : ℕ, ∀ A : ℕ, ∀ p : ι → E[X], (∀ i, (p i).natDegree ≤ A) →
      (Algebra.norm E[X] (∑ i, p i • w i)).natDegree ≤ K * (A + 1) := by
  classical
  let := Fintype.ofFinite κ
  let M := Algebra.leftMulMatrix b
  let D := univ.sup fun i => univ.sup fun j => univ.sup fun k => (M (w i) j k).natDegree
  refine ⟨Fintype.card κ * (D + 1), fun A p hp => ?_⟩
  rw [Algebra.norm_eq_matrix_det b, map_sum]
  apply (degree_det _ (A + D) ?_).trans
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [add_mul, mul_add]; omega)
  intro j k
  rw [Matrix.sum_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (hp i)
    ((le_sup (f := fun k => (M (w i) j k).natDegree) (mem_univ k)).trans
      ((le_sup (f := fun j => univ.sup fun k => (M (w i) j k).natDegree) (mem_univ j)).trans
        (le_sup (f := fun i => univ.sup fun j => univ.sup fun k => (M (w i) j k).natDegree)
          (mem_univ i)))))

private lemma integral_order (w : ι → PowerSeries E) (hw : ∀ i, IsIntegral E[X] (w i)) :
    ∃ K : ℕ, ∀ A Q : ℕ, K * (A + 1) < Q → ∀ p : ι → E[X], (∀ i, (p i).natDegree ≤ A) →
      jetMap E Q (∑ i, p i • w i) = 0 → ∑ i, p i • w i = 0 := by
  classical
  let S := Algebra.adjoin E[X] (Set.range w)
  let y : ι → S := fun i => ⟨w i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  let : Module.Finite E[X] S := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range w) (by rintro _ ⟨i, rfl⟩; exact hw i)
  let : Module.IsTorsionFree E[X] S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun _ _ h => Polynomial.coe_injective E (congrArg Subtype.val h))
  let b := Module.Free.chooseBasis E[X] S
  obtain ⟨K, hK⟩ := degree_norm b y
  refine ⟨K, fun A Q hQ p hp hz => ?_⟩
  let z : S := ∑ i, p i • y i
  have he : S.val z = ∑ i, p i • w i := by simp [z, y]
  let N := Algebra.norm E[X] z
  have hd : N.natDegree < Q := (hK A p hp).trans_lt hQ
  have hn : jetMap E Q (N : PowerSeries E) = 0 := by
    obtain ⟨t, ht⟩ := norm_multiple b z
    change jetMap E Q (S.val (algebraMap E[X] S N)) = 0
    rw [show algebraMap E[X] S N = z * t from ht, map_mul, map_mul, he, hz, zero_mul]
  have hzero : N = 0 := by
    have h := jetMap_eq.mp (hn.trans (map_zero _).symm)
    ext j
    by_cases hj : j < Q
    · simpa using h j hj
    · rw [coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  have hz' : z = 0 := (Algebra.norm_eq_zero_iff_of_basis b).mp hzero
  rw [← he, hz', map_zero]

/-- For a finite family of algebraic power series over a field, a single constant `K`
suffices for all polynomials of degree at most `A`: a linear combination with these
coefficients vanishing modulo `X^Q` vanishes identically if `Q > K (A+1)`. -/
public theorem algebraic_order (w : ι → PowerSeries E) (hw : ∀ i, IsAlgebraic E[X] (w i)) :
    ∃ K : ℕ, ∀ A Q : ℕ, K * (A + 1) < Q → ∀ p : ι → E[X], (∀ i, (p i).natDegree ≤ A) →
      jetMap E Q (∑ i, p i • w i) = 0 → ∑ i, p i • w i = 0 := by
  classical
  choose r hr hi using fun i => (hw i).exists_integral_multiple
  let D := ∏ i, r i
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hr i
  have hD (i : ι) : IsIntegral E[X] (D • w i) := by
    unfold D
    rw [← prod_erase_mul _ r (mem_univ i), mul_smul]
    exact (hi i).smul _
  obtain ⟨K, hK⟩ := integral_order _ hD
  refine ⟨K, fun A Q hQ p hp hz => ?_⟩
  have he : ∑ i, p i • D • w i = (D : PowerSeries E) * ∑ i, p i • w i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => smul_comm (p i) D (w i)
  have h := hK A Q hQ p hp (by rw [he, map_mul, hz, mul_zero])
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (mt Polynomial.coe_eq_zero_iff.mp hd)

end MetaMathlibExt.PolynomialCharacter
