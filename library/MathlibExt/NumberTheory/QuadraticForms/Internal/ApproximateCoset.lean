/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialPoint
public import MathlibExt.NumberTheory.QuadraticForms.Internal.QuadricApproximation
import Mathlib.Tactic.Ring

/-!
# Approximation in the prescribed discriminant coset

`TernaryGenus.reps_of_forall_padic` also passes from local solutions to an integral vector, but
keeps only its norm. Here the residue modulo the determinant is needed as well.
-/

open Matrix Rat Rat.Place

namespace NumberTheory.QuadraticForms.Internal.Extension

variable {A : Extension} {m : ℕ} {w : ℤ}

private def places (d : ℤ) : Finset Place :=
  (d.natAbs.primeFactors.subtype Nat.Prime).image Place.finite

private theorem local_targets (ht : A.T.PosDef) (h : A.locallySoluble m w)
    (v : Place) (hv : v ∈ places A.T.det) :
    ∃ y : Fin 3 → CompletedField v,
      Quadric.product A.T y y = embedding v ((-A.T.det * A.residual m w : ℤ) : ℚ) ∧
      ∀ i, ‖y i - (A.shift w i : CompletedField v)‖ ≤ ‖(A.T.det : CompletedField v)‖ := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  let _ : Fact p.1.Prime := ⟨p.2⟩
  have hd : (p.1 : ℤ) ∣ A.T.det :=
    Int.natCast_dvd.mpr (Nat.mem_primeFactors.mp (Finset.mem_subtype.mp hp)).2.1
  obtain ⟨x, hx, hq⟩ := shifted_local ht.isHermitian.isSymm h p.1 hd
  let y := (A.T.det : ℚ_[p.1]) • x + fun i => (A.shift w i : ℚ_[p.1])
  refine ⟨y, ?_, ?_⟩
  · change Quadric.product A.T y y = (((-A.T.det * A.residual m w : ℤ) : ℚ) : ℚ_[p.1])
    rw [Rat.cast_intCast]
    exact hq
  · intro i
    change ‖y i - (A.shift w i : ℚ_[p.1])‖ ≤ ‖(A.T.det : ℚ_[p.1])‖
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hx i)

private theorem near_integral {p : ℕ} [Fact p.Prime] {d t : ℤ} (hd : d ≠ 0)
    (a : ℚ) (b : ℚ_[p]) (h : dist (a : ℚ_[p]) b < ‖(d : ℚ_[p])‖)
    (hb : ‖b - (t : ℚ_[p])‖ ≤ ‖(d : ℚ_[p])‖) :
    ‖(((a - t) / d : ℚ) : ℚ_[p])‖ ≤ 1 := by
  rw [Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast, norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (by exact_mod_cast hd : (d : ℚ_[p]) ≠ 0)), one_mul]
  rw [dist_eq_norm] at h
  calc
    _ = ‖((a : ℚ_[p]) - b) + (b - t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (Padic.nonarchimedean _ _).trans (max_le h.le hb)

/- For a positive definite ternary part of even determinant and a negative residual, local
solubility yields a rational point in all the prescribed local cosets. -/
public theorem approximate (ht : A.T.PosDef) (he : 2 ∣ A.T.det) (hneg : A.residual m w < 0)
    (h : A.locallySoluble m w) : A.approximated m w := by
  let S := places A.T.det
  let s : ℚ := ((-A.T.det * A.residual m w : ℤ) : ℚ)
  have hs : s ≠ 0 := by
    dsimp only [s]
    exact_mod_cast (mul_ne_zero (neg_ne_zero.mpr ht.det_pos.ne') hneg.ne)
  obtain ⟨a, ha⟩ := initialPoint ht he hneg h
  choose b hq hb using fun v : S => local_targets ht h v.1 v.2
  let ε := fun v : S => ‖(A.T.det : CompletedField v.1)‖
  have hε (v : S) : 0 < ε v := by
    have h0 : (A.T.det : ℚ) ≠ 0 := by exact_mod_cast ht.det_pos.ne'
    have hd := (map_ne_zero (embedding v.1)).mpr h0
    rw [map_intCast] at hd
    exact norm_pos_iff.mpr hd
  obtain ⟨y, hy, hclose⟩ := Quadric.weakApproximation ht hs (a := a) ha S b hq ε hε
  let x := fun i => (y i - A.shift w i) / (A.T.det : ℚ)
  refine ⟨x, ?_, ?_⟩
  · intro p inst hp i
    have hsp : Place.finite ⟨p, inst.out⟩ ∈ S := by
      apply Finset.mem_image_of_mem
      exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr
        ⟨inst.out, Int.natCast_dvd.mp hp, Int.natAbs_ne_zero.mpr ht.det_pos.ne'⟩)
    let v : S := ⟨Place.finite ⟨p, inst.out⟩, hsp⟩
    have hdi := lt_of_le_of_lt (dist_le_pi_dist _ _ i) (hclose v)
    exact near_integral ht.det_pos.ne' (y i) (b v i) hdi (hb v i)
  · have hx : (A.T.det : ℚ) • x + (fun i => (A.shift w i : ℚ)) = y := by
      have h0 : (A.T.det : ℚ) ≠ 0 := by exact_mod_cast ht.det_pos.ne'
      ext i
      simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ h0,
        sub_add_cancel]
    dsimp only
    rw [hx]
    exact hy

end NumberTheory.QuadraticForms.Internal.Extension
