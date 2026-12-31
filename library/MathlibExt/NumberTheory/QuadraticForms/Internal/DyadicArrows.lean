/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.DyadicIncidence
import Mathlib.Tactic.LinearCombination

/-!
# Transport of the additional incidence condition at two

For a move of denominator two, the forward integrality, parity and reverse incidence
checks involve moduli two, four and eight respectively. An odd move instead transports
the selected lines by its invertible numerator modulo two.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

variable {ι : Type} {e : Neighbour.Arrow ι} {B C : Gram} {v back y : Vec}

def EdgeTest (e : Neighbour.Arrow ι) (C : Gram) (back x : Vec) : Prop :=
  e.usable x ∧ (∀ i, (4 : ℤ) ∣ (C *ᵥ (e.mat *ᵥ x)) i) ∧
    (8 : ℤ) ∣ back ⬝ᵥ C *ᵥ (e.mat *ᵥ x)

private theorem test_add (hp : e.p = 2) (h : EdgeTest e C back y) (t : Vec) :
    EdgeTest e C back (y + (8 : ℤ) • t) := by
  unfold EdgeTest Neighbour.Arrow.usable at h ⊢
  rw [hp] at h ⊢
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact ⟨fun i => dvd_add (h.1 i) ((by decide : (2 : ℤ) ∣ 8).mul_right _),
    fun i => dvd_add (h.2.1 i) ((by decide : (4 : ℤ) ∣ 8).mul_right _),
    dvd_add h.2.2 (dvd_mul_right _ _)⟩

theorem two_arrow_of_box (hp : e.p = 2)
    (cert : ∀ x, Box 8 x → Parity B x → Incident B x v → EdgeTest e C back x)
    (hy : Parity B y) (hi : Incident B y v) :
    ∃ z : Vec, e.mat *ᵥ y = e.p • z ∧ Parity C z ∧ Incident C z back := by
  have h : EdgeTest e C back y := by
    obtain ⟨x,t,hx,rfl⟩ := representative y (by decide : (0 : ℤ) < 8)
    exact test_add hp (cert x hx ((parity_add (by decide : (2 : ℤ) ∣ 8) t).mp hy)
      ((incident_add (by decide : (4 : ℤ) ∣ 8) t).mp hi)) t
  choose z hz using h.1
  have he : e.mat *ᵥ y = e.p • z := funext hz
  refine ⟨z, he, ?_, ?_⟩
  · intro i
    have hd := h.2.1 i
    rw [he, hp, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hd
    omega
  · have hd := h.2.2
    rw [he, hp, mulVec_smul, dotProduct_smul, smul_eq_mul] at hd
    unfold Incident
    omega

theorem push_two_line {R : Gram} {l : ℤ} {z u : Vec}
    (hl : IsCoprime 2 l) (hR : Rᵀ * C * R = l ^ 2 • B)
    (hz : R *ᵥ y = l • z) (hu : ∀ i, (2 : ℤ) ∣ (R *ᵥ v) i - u i)
    (hp : Parity C z) (hi : Incident B y v) : Incident C z u := by
  have he : l * ((R *ᵥ v) ⬝ᵥ C *ᵥ z) = l ^ 2 * (v ⬝ᵥ B *ᵥ y) := by
    have h := pull_pairing C R v y
    rwa [hR, hz, mulVec_smul, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at h
  have hc : IsCoprime 4 l := by simpa using (hl.pow_left (m := 2))
  have hd : (4 : ℤ) ∣ (R *ᵥ v) ⬝ᵥ C *ᵥ z := by
    apply hc.dvd_of_dvd_mul_left
    rw [he]
    exact hi.mul_left _
  choose t ht using hu
  have hv : R *ᵥ v = u + (2 : ℤ) • t := by
    ext i
    change (R *ᵥ v) i = u i + 2 * t i
    have := ht i
    omega
  rw [hv, add_dotProduct, smul_dotProduct, smul_eq_mul] at hd
  have hh := pair_even hp t
  unfold Incident
  omega

end NumberTheory.QuadraticForms.Internal.Dyadic
