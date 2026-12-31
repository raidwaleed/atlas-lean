/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.HalfEquation
public import MathlibExt.NumberTheory.QuadraticForms.Internal.OddMark
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ApproximateCoset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Receiving a vector with pairings divisible by four

At the prime two, supply nonsingular seeds for the two targets and the eight
possible triples of linear coefficients modulo two. At each odd determinant prime
use the halving substitution. Doubling a point of the halved equation restores the
required norm and the lifted mark.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def Seeds (T : Gram) : Prop := ∀ b, Box 2 b → ∀ t : ℤ, 0 ≤ t → t < 2 →
  ∃ (x : Vec) (i : Fin 3), ¬ (2 : ℤ) ∣ (T *ᵥ x) i + b i ∧
    (4 : ℤ) ∣ x ⬝ᵥ T *ᵥ x + 2 * (b ⬝ᵥ x) + 2*t

variable {A C : Extension} {m : ℕ} {w q : ℤ} {p : Vec}

theorem soluble_two (hT : Form A.T q) (seeds : Seeds A.T) (m : ℕ) (w : ℤ) :
    A.solubleAt 2 m w := by
  obtain ⟨b,z,hb,hz⟩ := representative (w • A.b) (by decide : (0 : ℤ) < 2)
  let n := A.t*w^2 - m
  obtain ⟨x,i,hi,hx⟩ := seeds b hb (n%2) (Int.emod_nonneg _ (by decide))
    (Int.emod_lt_of_pos _ (by decide))
  refine Extension.solubleAt_of_coordinate hT.1.isHermitian.isSymm hT.2.1 x i 1 (one_dvd _) ?_ ?_
  · have hv := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hv
    norm_num
    omega
  · have hv := congrArg (fun b : Vec => b ⬝ᵥ x) hz
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hv
    have he : A.value x w - 2 * (m : ℤ) =
        x ⬝ᵥ A.T *ᵥ x + 2 * (b ⬝ᵥ x) + 2*n + 4 * (z ⬝ᵥ x) := by
      unfold Extension.value n
      linear_combination 2 * hv
    rw [he]
    norm_num
    omega

theorem Half.local (h : Half A m w C p) (ht : Form A.T q) (seeds : Seeds A.T)
    (hl : A.locallySoluble m w) : C.locallySoluble 0 1 := by
  intro l inst hd
  by_cases he : l = 2
  · subst l
    exact soluble_two (q := q) (by rw [h.1]; exact ht) (by rw [h.1]; exact seeds) 0 1
  · rw [h.1] at hd
    exact h.odd_local ht.1.isHermitian.isSymm l he (hl l hd)

theorem Half.point (h : Half A m w C p) (ht : Form A.T q) {B : Gram} {y : Vec}
    (hy : Neighbour.Point C 0 1 B y) : Neighbour.Point A m w B ((2 : ℤ) • y) := by
  obtain ⟨⟨P,a,ha,hc,he,hm⟩,hn⟩ := hy
  have hr := h.residual ht.1.isHermitian.isSymm
  rw [h.1] at hc he hm hn
  refine ⟨⟨P,a,ha,hc,he,?_⟩,?_⟩
  · intro i
    have hv := congrArg (fun x => (P *ᵥ x) i) h.shift
    simp only [mulVec_sub, mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hv ⊢
    obtain ⟨k,hk⟩ := hm i
    refine ⟨2*k - (P *ᵥ p) i, ?_⟩
    linear_combination 2*hk + hv
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hn, ← hr]
    ring

end NumberTheory.QuadraticForms.Internal.Dyadic
