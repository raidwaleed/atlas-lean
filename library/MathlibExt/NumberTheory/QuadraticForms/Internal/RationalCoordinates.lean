/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ClearDenominator
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Clearing denominators in a prescribed rational coset
-/

open Matrix

namespace NumberTheory.QuadraticForms.Internal.Extension

private theorem denominator {d : ℤ} {x : ℚ}
    (h : ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ d → ‖(x : ℚ_[p])‖ ≤ 1) :
    IsCoprime (x.den : ℤ) d := by
  have hc : Nat.Coprime x.den d.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hden hd => ?_
    let _ : Fact p.Prime := ⟨hp⟩
    have hu := PadicInt.isUnit_den x (h p (Int.natCast_dvd.mpr hd))
    have h1 := PadicInt.isUnit_iff.mp hu
    have h2 := (PadicInt.norm_natCast_lt_one_iff (p := p)).mpr hden
    exact (ne_of_lt h2) h1
  simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast] using hc.gcd_eq_one

/- A rational solution with the shifted coordinates integral at all bad primes. -/
@[expose] public def approximated (A : Extension) (m : ℕ) (w : ℤ) : Prop :=
  ∃ x : Fin 3 → ℚ,
    (∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ A.T.det → ∀ i, ‖(x i : ℚ_[p])‖ ≤ 1) ∧
    let y := (A.T.det : ℚ) • x + fun i => (A.shift w i : ℚ)
    y ⬝ᵥ (A.T.map (fun z => (z : ℚ))) *ᵥ y = ((-A.T.det * A.residual m w : ℤ) : ℚ)

/- An approximated extension has a rational point with a denominator coprime to the determinant. -/
public theorem rationalPoint_of_approximated {A : Extension} {m : ℕ} {w : ℤ}
    (h : A.approximated m w) : A.rationalPoint m w := by
  obtain ⟨x, hx, hq⟩ := h
  let a : ℤ := ∏ i, ((x i).den : ℤ)
  have ha : 0 < a := Finset.prod_pos fun i _ => by exact_mod_cast (x i).den_pos
  have hc : IsCoprime a A.T.det := IsCoprime.prod_left fun i _ =>
    denominator fun p _ hd => hx p hd i
  have hd (i : Fin 3) : ((x i).den : ℤ) ∣ a :=
    Finset.dvd_prod_of_mem (fun j => ((x j).den : ℤ)) (Finset.mem_univ i)
  choose b hb using hd
  let v : Fin 3 → ℤ := fun i => A.T.det * ((x i).num * b i) + a * A.shift w i
  let y := (A.T.det : ℚ) • x + fun i => (A.shift w i : ℚ)
  have hy : (fun i => (v i : ℚ)) = (a : ℚ) • y := by
    ext i
    have hi : ((x i).num : ℚ) * b i = (a : ℚ) * x i := by
      rw [hb i, ← Rat.mul_den_eq_num]
      push_cast
      ring
    simp only [v, y, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, hi]
    ring
  refine ⟨a, v, ha, hc, ?_, ?_⟩
  · have hcast : ((v ⬝ᵥ A.T *ᵥ v : ℤ) : ℚ) =
        (fun i => (v i : ℚ)) ⬝ᵥ (A.T.map (fun z => (z : ℚ))) *ᵥ (fun i => (v i : ℚ)) := by
      simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Matrix.map_apply]
    apply Int.cast_injective (α := ℚ)
    rw [hcast, hy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have eq : y ⬝ᵥ (A.T.map (fun z => (z : ℚ))) *ᵥ y =
        ((-A.T.det * A.residual m w : ℤ) : ℚ) := hq
    rw [eq]
    push_cast
    ring
  · intro i
    refine ⟨(x i).num * b i, ?_⟩
    simp only [v, add_sub_cancel_right]

end NumberTheory.QuadraticForms.Internal.Extension
