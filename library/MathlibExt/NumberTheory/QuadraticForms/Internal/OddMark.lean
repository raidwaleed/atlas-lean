/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ParityMark
import Mathlib.Tactic.Ring

/-!
# Transport modulo the odd part of the determinant

A neighbour at two does not act invertibly on the entire discriminant group. It
preserves the order of the mark at the odd part. At two, even pairings and the exact
represented norm recover the required order when the vector returns.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def OddPoint (A : Extension) (m : ℕ) (w q : ℤ) (B : Gram) (y : Vec) : Prop :=
  Parity B y ∧ (∀ i, q ∣ (B *ᵥ y) i) ∧
    y ⬝ᵥ B *ᵥ y = -A.T.det * A.residual m w ∧
    ∀ r : ℤ, (∀ i, q ∣ r * y i) ↔ (∀ i, q ∣ r * A.shift w i)

variable {A : Extension} {m : ℕ} {w q : ℤ} {B : Gram} {y z : Vec}

theorem odd_point_start (ht : Form A.T q) (hb : B.det = A.T.det)
    (h : Neighbour.Point A m w B y) : OddPoint A m w q B y := by
  obtain ⟨⟨P,a,_,hc,he,hm⟩,hn⟩ := h
  have hrad := A.shift_radical w
  have hh := transport_modulus ht.1.det_pos.ne' hb hc he hm hrad
  have htwo : (2 : ℤ) ∣ A.T.det := ht.2.2.1 ▸ dvd_mul_right _ q
  have hq : q ∣ A.T.det := ht.2.2.1 ▸ dvd_mul_left _ _
  refine ⟨fun i => htwo.trans (hh.1 i), fun i => hq.trans (hh.1 i), hn, ?_⟩
  exact (transport_modulus ht.1.det_pos.ne' hb (hc.of_isCoprime_of_dvd_right hq) he
    (fun i => hq.trans (hm i)) (fun i => hq.trans (hrad i))).2

theorem odd_point_step {ι : Type} {C : ι → Gram} {e : Neighbour.Arrow ι}
    (hb : B.det ≠ 0) (hc : (C e.dst).det = B.det)
    (he : e.valid C B q) (hy : OddPoint A m w q B y)
    (hz : e.mat *ᵥ y = e.p • z) (hp : Parity (C e.dst) z) :
    OddPoint A m w q (C e.dst) z := by
  have hm : ∀ i, q ∣ e.p * z i - (e.mat *ᵥ y) i := by
    intro i
    rw [hz, Pi.smul_apply, smul_eq_mul, sub_self]
    exact dvd_zero _
  obtain ⟨hr,ho⟩ := transport_modulus hb hc he.2.1 he.2.2 hm hy.2.1
  exact ⟨hp, hr, (scaled_value he.1.ne' he.2.2 hz).trans hy.2.2.1,
    fun r => (ho r).trans (hy.2.2.2 r)⟩

private theorem order_two (hB : Form B q) (hy : Parity B y) (hz : Parity B z)
    (hn : (4 : ℤ) ∣ y ⬝ᵥ B *ᵥ y - z ⬝ᵥ B *ᵥ z) :
    ∀ r : ℤ, (∀ i, 2 ∣ r * y i) ↔ (∀ i, 2 ∣ r * z i) := by
  have he : ∀ i, (2 : ℤ) ∣ (y - z) i := by
    apply even_of_norm hB
    · intro i
      rw [mulVec_sub, Pi.sub_apply]
      exact dvd_sub (hy i) (hz i)
    have h1 := pair_even hz y
    have h2 := pair_even hz z
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub,
      hB.1.isHermitian.isSymm.dotProduct_mulVec_comm (x := z) (y := y)]
    omega
  intro r
  apply forall_congr'
  intro i
  have hi := (he i).mul_left r
  rw [Pi.sub_apply, mul_sub] at hi
  omega

theorem odd_point_return (ht : Form A.T q) (hu : A.uniqueMark w)
    (hy : OddPoint A m w q A.T y) : A.marked m w := by
  have hd := ht.2.2.1
  have hc := ht.2.2.2
  have he : (2 : ℤ) ∣ A.T.det := by rw [hd]; exact dvd_mul_right _ _
  have hf : q ∣ A.T.det := by rw [hd]; exact dvd_mul_left _ _
  have hr (i) : A.T.det ∣ (A.T *ᵥ y) i := by
    rw [hd]; exact hc.mul_dvd (hy.1 i) (hy.2.1 i)
  have hn := Extension.shift_norm hy.2.2.1
  have h4 : (4 : ℤ) ∣ 2 * A.T.det ^ 2 := by rw [hd]; exact ⟨2*q^2, by ring⟩
  have hp := order_two ht hy.1 (fun i => he.trans (A.shift_radical w i)) (h4.trans hn)
  have ho (a : ℤ) : (∀ i, A.T.det ∣ a * y i) ↔ (∀ i, A.T.det ∣ a * A.shift w i) := by
    constructor
    · intro h i
      rw [hd]
      exact hc.mul_dvd ((hp a).mp (fun j => he.trans (h j)) i)
        ((hy.2.2.2 a).mp (fun j => hf.trans (h j)) i)
    · intro h i
      rw [hd]
      exact hc.mul_dvd ((hp a).mpr (fun j => he.trans (h j)) i)
        ((hy.2.2.2 a).mpr (fun j => hf.trans (h j)) i)
  exact Extension.marked_of_orbit hu hy.2.2.1 hr ho

end NumberTheory.QuadraticForms.Internal.Dyadic
