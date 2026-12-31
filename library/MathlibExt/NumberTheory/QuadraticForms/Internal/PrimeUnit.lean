/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.FoldedKeys
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiveFour
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local solutions at an odd prime dividing the ternary determinant

The adjugate sends the vector of pairings to the radical. If the bordered
determinant and fourth coordinate are units at the prime, the linear term in this
radical direction is a unit. No target-dependent residue table is needed.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

variable {A : Extension} {p m : ℕ} {w : ℤ}

private theorem prime_soluble [Fact p.Prime] (hs : A.T.IsSymm) (he : ∀ i, 2 ∣ A.T i i)
    (hd : A.T.det = 2 * (p : ℤ)) (hunit : ¬(p : ℤ) ∣ A.discriminant * w) :
    A.solubleAt p m w := by
  let u := A.T.adjugate *ᵥ A.b
  let b := A.b ⬝ᵥ u
  have hu : A.T *ᵥ u = (2 * (p : ℤ)) • A.b := by
    unfold u
    rw [mulVec_adjugate_mulVec, hd]
  have hy : u ⬝ᵥ A.T *ᵥ u = 2 * (p : ℤ) * b := by
    rw [hu, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hne : ¬(p : ℤ) ∣ w * b := by
    intro h
    apply hunit
    rw [Extension.discriminant, hd, sub_mul]
    exact dvd_sub (((dvd_mul_left (p : ℤ) 2).mul_left _).mul_right _) (by rw [mul_comm]; exact h)
  have hc : IsCoprime (p : ℤ) (w * b) :=
    (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).coprime_iff_not_dvd.mpr hne
  obtain ⟨a,c,hac⟩ := hc
  let k := c * ((m : ℤ) - A.t*w^2)
  apply Extension.solubleAt_of_scaled_slope hs (k • u) u 1 1
  · simpa using even_value hs he u
  · exact one_dvd _
  · rw [Extension.slope, mulVec_smul, dotProduct_smul, smul_eq_mul, hy, one_mul]
    intro h
    apply hne
    exact (dvd_add_right (show (p : ℤ) ∣ k * (2 * (p : ℤ) * b) by
      exact ((dvd_mul_left _ _).mul_right _).mul_left _)).mp h
  · simp only [Extension.value, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hy]
    refine ⟨k^2*b - a*((m : ℤ)-A.t*w^2), ?_⟩
    change k * (k * (2 * (p : ℤ) * b)) + 2*w*(k*b) + 2*A.t*w^2 - 2*m = _
    unfold k
    linear_combination 2*((m : ℤ)-A.t*w^2)*hac

private theorem unique_of_scalar {G : MarkGrid} (ht : A.T.PosDef) (he : ∀ i, 2 ∣ A.T i i)
    (hg : G.spans A.T = true) (hs : Folded.Separates G A.T [] 1) (w : ℤ) :
    A.uniqueMark w := by
  intro y hy hn _
  obtain ⟨b,rfl⟩ := MarkGrid.preimage ht.det_pos.ne' hy
  have hv (v : Vec) : (A.T.adjugate *ᵥ v) ⬝ᵥ A.T *ᵥ (A.T.adjugate *ᵥ v) =
      A.T.det * (v ⬝ᵥ A.T.adjugate *ᵥ v) := by
    rw [mulVec_adjugate_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have hshift : A.shift w = A.T.adjugate *ᵥ (w • A.b) := by
    rw [Extension.shift, mulVec_smul]
  rw [hshift, hv, hv] at hn
  have hd : 2 * A.T.det ∣ (w • A.b) ⬝ᵥ A.T.adjugate *ᵥ (w • A.b) -
      b ⬝ᵥ A.T.adjugate *ᵥ b := by
    obtain ⟨k,hk⟩ := hn
    refine ⟨-k, mul_left_cancel₀ ht.det_pos.ne' ?_⟩
    linear_combination -hk
  obtain ⟨e,he',hx⟩ := Folded.separate ht he hg (by simp) hs hd (by simp [Folded.tag])
  refine ⟨e • (1 : Gram), ?_, ?_⟩
  · rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← sq, he', one_smul]
  · rw [smul_mulVec, one_mulVec, hshift]
    exact hx

theorem prime_unit [Fact p.Prime] {G : MarkGrid} (ht : Form A.T (p : ℤ))
    (hg : G.spans A.T = true) (hs : Folded.Separates G A.T [] 1) (seeds : Seeds A.T)
    (hu : ¬ (p : ℤ) ∣ A.discriminant * w) : A.locallySoluble m w ∧ A.uniqueMark w := by
  refine ⟨?_, unique_of_scalar ht.1 ht.2.1 hg hs w⟩
  intro l inst hd
  rw [ht.2.2.1] at hd
  rcases (Nat.prime_iff_prime_int.mp inst.out).dvd_or_dvd hd with h | h
  · have hl : l = 2 := ((Nat.dvd_prime Nat.prime_two).mp
      (Int.natCast_dvd_natCast.mp (by simpa using h : (l : ℤ) ∣ ((2 : ℕ) : ℤ)))).resolve_left
        inst.out.ne_one
    subst l
    exact soluble_two ht seeds m w
  · have hl : l = p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp
      (Int.natCast_dvd_natCast.mp h)).resolve_left inst.out.ne_one
    subst l
    exact prime_soluble ht.1.isHermitian.isSymm ht.2.1 ht.2.2.1 hu

end NumberTheory.QuadraticForms.Internal.Dyadic
