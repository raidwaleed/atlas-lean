/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ParityMark
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A halving substitution for ternary residuals

When the residual is zero or four modulo sixteen, the substitution `x = 2z - p`
can be chosen so that the transformed polynomial can be divided by four. This lets
one impose an extra factor of two on the pairings without changing the denominator
reduction. We assume that the determinant is twice an odd integer and that the ternary form
has a seed: a vector with even pairings whose value is minus the determinant modulo eight.
The seed does not depend on the target integer.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def Three (g : ℤ) : Prop := (16 : ℤ) ∣ g ∨ (16 : ℤ) ∣ g - 4

def Seed (T : Gram) : Prop := ∃ u : Vec, Parity T u ∧ (8 : ℤ) ∣ u ⬝ᵥ T *ᵥ u + T.det

def Half (A : Extension) (m : ℕ) (w : ℤ) (C : Extension) (p : Vec) : Prop :=
  C.T = A.T ∧ (2 : ℤ) • C.b = w • A.b - A.T *ᵥ p ∧
    8 * C.t = A.value (-p) w - 2 * m

variable {A C : Extension} {m : ℕ} {w q : ℤ} {p : Vec}

private theorem half_shift (hT : Form A.T q) (hg : Three (A.residual m w)) :
    ∃ x : Vec, A.shift w = (2 : ℤ) • x ∧ A.T *ᵥ x = q • w • A.b := by
  have hs : A.T *ᵥ A.shift w = (2 : ℤ) • q • w • A.b := by
    rw [Extension.shift, mulVec_smul, mulVec_adjugate_mulVec, hT.2.2.1, mul_smul, smul_comm w,
      smul_comm w q]
  have hp : Parity A.T (A.shift w) := fun i => by rw [hs]; exact dvd_mul_right _ _
  have he : (4 : ℤ) ∣ A.shift w ⬝ᵥ A.T *ᵥ A.shift w := by
    have hn : A.shift w ⬝ᵥ A.T *ᵥ A.shift w =
        2 * A.T.det ^ 2 * (A.t*w^2 - m) - A.T.det * A.residual m w := by
      rw [hs, Extension.shift, Extension.residual, Extension.discriminant, hT.2.2.1]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm A.b]
      ring
    rw [hn, hT.2.2.1]
    have h4 : (4 : ℤ) ∣ A.residual m w := by unfold Three at hg; omega
    exact dvd_sub ((show (4 : ℤ) ∣ 2 * (2 * q)^2 from ⟨2*q^2, by ring⟩).mul_right _)
      (h4.mul_left _)
  choose x hx using even_of_norm hT hp he
  have H : A.shift w = (2 : ℤ) • x := funext hx
  rw [H, mulVec_smul] at hs
  refine ⟨x,H,?_⟩
  ext i
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (congrFun hs i)

private theorem translate (hT : Form A.T q) (hg : Three (A.residual m w)) (seed : Seed A.T) :
    ∃ p : Vec, (∀ i, 2 ∣ (w • A.b - A.T *ᵥ p) i) ∧ (8 : ℤ) ∣ A.value (-p) w - 2 * m := by
  obtain ⟨x,hx,ht⟩ := half_shift hT hg
  have hc := hT.2.2.2
  have hq : (2 : ℤ) ∣ q - 1 := by
    have hne : ¬ (2 : ℤ) ∣ q := fun h => by
      have hh : (2 : ℤ) ∣ 1 := hc.dvd_of_dvd_mul_left (by rw [mul_one]; exact h)
      norm_num at hh
    omega
  have hb (i : Fin 3) : 2 ∣ (w • A.b - A.T *ᵥ x) i := by
    rw [ht, Pi.sub_apply]
    change (2 : ℤ) ∣ (w • A.b) i - q * (w • A.b) i
    convert (hq.mul_right ((w • A.b) i)).neg_right using 1
    ring
  let b := w * (A.b ⬝ᵥ x)
  have he : (2 : ℤ) ∣ b := by
    apply hc.dvd_of_dvd_mul_left
    have hh := even_value hT.1.isHermitian.isSymm hT.2.1 x
    rwa [ht, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm] at hh
  have ha : 2 * b = w ^ 2 * (A.b ⬝ᵥ A.T.adjugate *ᵥ A.b) := by
    have H := congrArg (fun z => A.b ⬝ᵥ z) hx
    simp only [Extension.shift, dotProduct_smul, smul_eq_mul] at H
    unfold b
    linear_combination -w * H
  have hv : 2*q * (A.value (-x) w - 2*m) = A.residual m w + 2*(q-1)^2*b := by
    simp only [Extension.value, mulVec_neg, ht, neg_dotProduct, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, dotProduct_comm x A.b, Extension.residual, Extension.discriminant, hT.2.2.1]
    unfold b at ha ⊢
    linear_combination -ha
  have h16 : (16 : ℤ) ∣ 2*(q-1)^2*b := by
    obtain ⟨a,ha'⟩ := hq
    obtain ⟨c,hc'⟩ := he
    rw [ha',hc']; exact ⟨a^2*c, by ring⟩
  have cancel (n : ℤ) (h : (16 : ℤ) ∣ 2*q*n) : (8 : ℤ) ∣ n := by
    apply (show IsCoprime 8 q by simpa using (hc.pow_left (m := 3))).dvd_of_dvd_mul_left
    rw [mul_assoc] at h
    omega
  rcases hg with hg | hg
  · exact ⟨x,hb,cancel _ (hv.symm ▸ dvd_add hg h16)⟩
  obtain ⟨u,hu,hn⟩ := seed
  have hodd : (2 : ℤ) ∣ w * (A.b ⬝ᵥ u) := by
    apply hc.dvd_of_dvd_mul_left
    have hh := pair_even hu x
    rwa [hT.1.isHermitian.isSymm.dotProduct_mulVec_comm, ht, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm] at hh
  have hd : (8 : ℤ) ∣ 2 * (q - 1) * (w * (A.b ⬝ᵥ u)) := by
    obtain ⟨a,h⟩ := hq
    obtain ⟨c,h'⟩ := hodd
    rw [h,h']; exact ⟨a*c, by ring⟩
  have hx' : (8 : ℤ) ∣ A.value (-x) w - 2*m - 2*q := by
    apply cancel
    have hq2 : (4 : ℤ) ∣ q^2 - 1 := by
      obtain ⟨t,ht'⟩ := hq
      exact ⟨t*(t+1), by rw [show q = 2*t+1 by omega]; ring⟩
    rw [mul_sub, hv, show 2*q*(2*q) = 4*(q^2-1)+4 by ring]
    omega
  refine ⟨x+u, ?_, ?_⟩
  · intro i
    rw [mulVec_add, ← sub_sub, Pi.sub_apply]
    exact dvd_sub (hb i) (hu i)
  · have heq : A.value (-(x+u)) w - 2*m = (A.value (-x) w - 2*m - 2*q) +
        (u ⬝ᵥ A.T *ᵥ u + A.T.det) + 2*(q-1)*(w*(A.b ⬝ᵥ u)) := by
      simp only [Extension.value, mulVec_neg, neg_dotProduct, dotProduct_neg, mulVec_add,
        add_dotProduct, dotProduct_add, hT.1.isHermitian.isSymm.dotProduct_mulVec_comm
          (x := x) (y := u), hT.2.2.1]
      rw [ht]
      simp only [dotProduct_smul, smul_eq_mul, dotProduct_comm u A.b]
      ring
    rw [heq]; exact dvd_add (dvd_add hx' hn) hd

theorem exists_half (hT : Form A.T q) (hg : Three (A.residual m w)) (seed : Seed A.T) :
    ∃ C p, Half A m w C p := by
  obtain ⟨p,hp,ht⟩ := translate hT hg seed
  choose b hb using hp
  obtain ⟨t,ht⟩ := ht
  exact ⟨⟨A.T,b,t⟩, p, rfl, (funext hb).symm, ht.symm⟩

end NumberTheory.QuadraticForms.Internal.Dyadic
