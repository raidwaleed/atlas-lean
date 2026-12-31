/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.RationalCoordinates
import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.LocalGlobal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rational points on the ternary quadric

Let `d` be the ternary determinant and `g` the signed residual. We look for a rational
vector of value `-d g`, which is positive when `d` is positive and `g` negative. At primes
dividing `d` the local hypothesis prescribes an integral shifted coordinate. At the other
primes unimodularity suffices. The rational point is obtained from the Hasse–Minkowski
theorem over the rationals.
-/

open Matrix
open MathlibExt.NumberTheory.TernaryGenus (castQ castP det_castQ qform_apply qform_eq_dotProduct
  exists_padic_rat)

namespace NumberTheory.QuadraticForms.Internal.Extension

variable {A : Extension} {m : ℕ} {w : ℤ}

/- Completing the square in the polar coordinates, over any commutative ring. -/
public theorem eval_shift {K : Type*} [CommRing K] (hT : A.T.IsSymm) (x : Fin 3 → K)
    (hx : x ⬝ᵥ (A.T.map fun n => (n : K)) *ᵥ x +
      2 * (w : K) * ((fun i => (A.b i : K)) ⬝ᵥ x) + 2 * (A.t : K) * (w : K) ^ 2 = 2 * (m : K)) :
    let y := (A.T.det : K) • x + fun i => (A.shift w i : K)
    y ⬝ᵥ (A.T.map fun n => (n : K)) *ᵥ y = ((-A.T.det * A.residual m w : ℤ) : K) := by
  let T := A.T.map fun n => (n : K)
  let u := A.T.adjugate *ᵥ A.b
  let U : Fin 3 → K := fun i => (u i : K)
  let b : Fin 3 → K := fun i => (A.b i : K)
  have hsym : T.IsSymm := hT.map fun z => (z : K)
  have h1 : A.T *ᵥ u = A.T.det • A.b := mulVec_adjugate_mulVec _ _
  have h2 : T *ᵥ U = (A.T.det : K) • b := by
    ext i
    have hi := congrArg (fun z : ℤ => (z : K)) (congrFun h1 i)
    simpa only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Pi.smul_apply, smul_eq_mul,
      T, Matrix.map_apply, b, U] using hi
  have h3 : (fun i => (A.shift w i : K)) = (w : K) • U := by
    ext i
    simp only [shift, Pi.smul_apply, smul_eq_mul, Int.cast_mul, U, u]
  have h4 : ((A.b ⬝ᵥ A.T.adjugate *ᵥ A.b : ℤ) : K) = b ⬝ᵥ U := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, b, U, u]
  have h5 : U ⬝ᵥ T *ᵥ x = (A.T.det : K) * (b ⬝ᵥ x) := by
    rw [hsym.dotProduct_mulVec_comm, h2, dotProduct_smul, dotProduct_comm, smul_eq_mul]
  dsimp only
  rw [h3]
  change ((A.T.det : K) • x + (w : K) • U) ⬝ᵥ T *ᵥ _ = _
  change x ⬝ᵥ T *ᵥ x + 2 * (w : K) * (b ⬝ᵥ x) + 2 * (A.t : K) * (w : K) ^ 2 = _ at hx
  simp only [mulVec_add, mulVec_smul, h2, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h5, dotProduct_comm x b, dotProduct_comm U b,
    residual, discriminant, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg,
    Int.cast_sub, Int.cast_natCast, h4]
  linear_combination (A.T.det : K) ^ 2 * hx

/- A local solution at a determinant prime yields a point in the desired coset. -/
public theorem shifted_local (hs : A.T.IsSymm) (h : A.locallySoluble m w)
    (p : ℕ) [Fact p.Prime] (hp : (p : ℤ) ∣ A.T.det) :
    ∃ x : Fin 3 → ℚ_[p], (∀ i, ‖x i‖ ≤ 1) ∧
      let y := (A.T.det : ℚ_[p]) • x + fun i => (A.shift w i : ℚ_[p])
      y ⬝ᵥ (A.T.map fun n => (n : ℚ_[p])) *ᵥ y = ((-A.T.det * A.residual m w : ℤ) : ℚ_[p]) := by
  obtain ⟨x, hx⟩ := h p hp
  refine ⟨fun i => (x i : ℚ_[p]), fun i => (x i).2, eval_shift hs _ ?_⟩
  have hh := congrArg (fun a : ℤ_[p] => (a : ℚ_[p])) hx
  have ht : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by
    rw [← one_add_one_eq_two, PadicInt.coe_add, PadicInt.coe_one, one_add_one_eq_two]
  simpa only [dotProduct, mulVec, Matrix.map_apply, PadicInt.coe_sum, PadicInt.coe_mul,
    PadicInt.coe_add, PadicInt.coe_pow, ht, PadicInt.coe_natCast, PadicInt.coe_intCast] using hh

private theorem real_representation {T : Matrix (Fin 3) (Fin 3) ℤ} (ht : T.PosDef)
    {s : ℤ} (hs : 0 < s) :
    ∃ x : Fin 3 → ℝ, x ⬝ᵥ (T.map fun n => (n : ℝ)) *ᵥ x = (s : ℝ) := by
  have hpos : (0 : ℝ) < T 0 0 := by exact_mod_cast ht.diag_pos (i := 0)
  let r := Real.sqrt ((s : ℝ) / T 0 0)
  have hr : r ^ 2 = (s : ℝ) / T 0 0 := Real.sq_sqrt (div_nonneg (by exact_mod_cast hs.le) hpos.le)
  refine ⟨![r,0,0], ?_⟩
  simp only [dotProduct, mulVec, Fin.sum_univ_three, map_apply, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons, mul_zero, zero_mul, add_zero]
  have hmul := (eq_div_iff hpos.ne').mp hr
  linear_combination hmul

/- A positive definite ternary part of even determinant, a negative residual and integral
local solutions at the determinant primes give a rational point on the ternary quadric. -/
public theorem initialPoint (ht : A.T.PosDef) (he : 2 ∣ A.T.det) (hneg : A.residual m w < 0)
    (h : A.locallySoluble m w) :
    ∃ x : Fin 3 → ℚ, x ⬝ᵥ (A.T.map fun n => (n : ℚ)) *ᵥ x =
      ((-A.T.det * A.residual m w : ℤ) : ℚ) := by
  have hs : 0 < -A.T.det * A.residual m w :=
    mul_pos_of_neg_of_neg (neg_neg_of_pos ht.det_pos) hneg
  have hsT := ht.isHermitian.isSymm
  have hd : (castQ A.T).det ≠ 0 := by rw [det_castQ]; exact_mod_cast ht.det_pos.ne'
  have hloc (p : ℕ) [hp : Fact p.Prime] (hdvd : (p : ℤ) ∣ 2 * A.T.det) :
      ∃ y : Fin 3 → ℤ_[p], (castP p A.T).toQuadraticForm' y =
        ((-A.T.det * A.residual m w : ℤ) : ℤ_[p]) := by
    have hbad : (p : ℤ) ∣ A.T.det :=
      ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd hdvd).elim (fun h => h.trans he) id
    obtain ⟨x, hx⟩ := h p hbad
    exact ⟨_, (qform_eq_dotProduct _ _).trans (eval_shift hsT x hx)⟩
  obtain ⟨u, hu⟩ := real_representation ht hs
  obtain ⟨x, hx⟩ := (Rat.exists_quadratic_eq_iff_forall_local (castQ A.T) (hsT.map _) hd
    ((-A.T.det * A.residual m w : ℤ) : ℚ)).mpr
    ⟨⟨u, by
      rw [← qform_eq_dotProduct, qform_apply] at hu
      simpa using hu⟩, fun p _ => exists_padic_rat hsT hloc p⟩
  exact ⟨x, (qform_eq_dotProduct _ _).symm.trans ((qform_apply _ _).trans hx)⟩

end NumberTheory.QuadraticForms.Internal.Extension
