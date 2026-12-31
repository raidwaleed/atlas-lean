/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.NeighbourMoves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Incidence at the prime two

The transported vector must pair evenly with the new lattice, not just belong to it.
The extra condition on a line is therefore a congruence modulo four. A residue test on
one ternary form and its three labels suffices for every integral vector with even
pairings.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def Parity (B : Gram) (y : Vec) : Prop := ∀ i, 2 ∣ (B *ᵥ y) i

def Incident (B : Gram) (y v : Vec) : Prop := (4 : ℤ) ∣ v ⬝ᵥ B *ᵥ y

def Box (n : ℤ) (x : Vec) : Prop := ∀ i, 0 ≤ x i ∧ x i < n

theorem representative (y : Vec) {n : ℤ} (hn : 0 < n) :
    ∃ x z : Vec, Box n x ∧ y = x + n • z := by
  refine ⟨fun i => y i % n, fun i => y i / n,
    fun i => ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.emod_def]
  ring

theorem pair_even {B : Gram} {y : Vec} (h : Parity B y) (x : Vec) : 2 ∣ x ⬝ᵥ B *ᵥ y :=
  Finset.dvd_sum fun i _ => (h i).mul_left _

theorem parity_add {B : Gram} {x : Vec} {n : ℤ} (h : (2 : ℤ) ∣ n) (z : Vec) :
    Parity B (x + n • z) ↔ Parity B x := by
  simp only [Parity, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun i => dvd_add_left (h.mul_right _)

theorem incident_add {B : Gram} {x v : Vec} {n : ℤ} (h : (4 : ℤ) ∣ n) (z : Vec) :
    Incident B (x + n • z) v ↔ Incident B x v := by
  rw [Incident, Incident, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact dvd_add_left (h.mul_right _)

private theorem norm_mod_sixteen {B : Gram} (hs : B.IsSymm) {x : Vec}
    (hp : Parity B x) (z : Vec) :
    (16 : ℤ) ∣ (x + (4 : ℤ) • z) ⬝ᵥ B *ᵥ (x + (4 : ℤ) • z) - x ⬝ᵥ B *ᵥ x := by
  obtain ⟨t, ht⟩ := pair_even hp z
  refine ⟨t + z ⬝ᵥ B *ᵥ z, ?_⟩
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hs.dotProduct_mulVec_comm (x := x) (y := z), ht]
  ring

/- Conditions on the three line labels for a single parity class modulo four. -/
def Counts (B : Gram) (v : Fin 3 → Vec) (x : Vec) : Prop :=
  ((8 : ℤ) ∣ x ⬝ᵥ B *ᵥ x → ∃ i, Incident B x (v i)) ∧
  ((16 : ℤ) ∣ x ⬝ᵥ B *ᵥ x + B.det →
    ∃ i j, i ≠ j ∧ Incident B x (v i) ∧ Incident B x (v j))

theorem incident_two_lines {B : Gram} {q g : ℤ} {y : Vec} {v : Fin 3 → Vec}
    (hs : B.IsSymm) (hd : B.det = 2 * q) (hy : Parity B y)
    (hn : y ⬝ᵥ B *ᵥ y = -B.det * g)
    (cert : ∀ x, Box 4 x → Parity B x → Counts B v x) :
    ((4 : ℤ) ∣ g → ∃ i, Incident B y (v i)) ∧
    ((8 : ℤ) ∣ g - 1 → ∃ i j, i ≠ j ∧ Incident B y (v i) ∧ Incident B y (v j)) ∧
    ((∀ i, (4 : ℤ) ∣ (B *ᵥ y) i) → ∀ j, Incident B y (v j)) := by
  refine ⟨?_, ?_, fun h j => Finset.dvd_sum fun i _ => (h i).mul_left _⟩
  · obtain ⟨x,z,hx,rfl⟩ := representative y (by decide : (0 : ℤ) < 4)
    have hp := (parity_add (by decide : (2 : ℤ) ∣ 4) z).mp hy
    have hv := norm_mod_sixteen hs hp z
    rintro ⟨a, rfl⟩
    have ht : (8 : ℤ) ∣ (x + (4 : ℤ) • z) ⬝ᵥ B *ᵥ (x + (4 : ℤ) • z) := by
      rw [hn, hd]; exact ⟨-q*a, by ring⟩
    obtain ⟨i,hi⟩ := (cert x hx hp).1 (by omega)
    exact ⟨i, (incident_add (dvd_refl 4) z).mpr hi⟩
  · obtain ⟨x,z,hx,rfl⟩ := representative y (by decide : (0 : ℤ) < 4)
    have hp := (parity_add (by decide : (2 : ℤ) ∣ 4) z).mp hy
    have hv := norm_mod_sixteen hs hp z
    rintro ⟨a, ha⟩
    have ht : (16 : ℤ) ∣ (x + (4 : ℤ) • z) ⬝ᵥ B *ᵥ (x + (4 : ℤ) • z) + B.det := by
      rw [hn, hd]; exact ⟨-q*a, by linear_combination -2*q*ha⟩
    obtain ⟨i,j,hij,hi,hj⟩ := (cert x hx hp).2 (by omega)
    exact ⟨i,j,hij,(incident_add (dvd_refl 4) z).mpr hi,(incident_add (dvd_refl 4) z).mpr hj⟩

end NumberTheory.QuadraticForms.Internal.Dyadic
