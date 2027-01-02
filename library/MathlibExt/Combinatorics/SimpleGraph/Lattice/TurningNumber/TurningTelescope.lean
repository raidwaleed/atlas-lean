/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.KacWardMatrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-!
# Turning numbers of lattice walks

Dart reversal, integer turning exponents, and the telescoping of turns along a non-backtracking
walk.

Along a walk in the square lattice, each step turns by a multiple of `π/2`: the exponent
`ons_turnPow μ ν ∈ {-1, 0, 1}` records a right turn, no turn or a left turn. The product of turn
weights along a non-backtracking walk is `ω ^ (∑ turns)`, and modulo `4` the sum of turns telescopes
to the difference between the last and first directions. When the walk ends in the direction
opposite to its start and `ω ^ 2 = i`, the product is `± i`.

## Main definitions

* `ons_dartRev`: reversal of a dart

## Main results

* `ons_walk_prod_eq`: the product of turn weights is `ω ^ (∑ turns)`
* `ons_walk_turnPow_mod`: total turning modulo `4` telescopes
* `ons_walk_prod_antipodal`: a walk ending in the opposite direction has turning product `± i`

## References

* M. Kac and J. C. Ward, *A combinatorial solution of the two-dimensional Ising model*, Phys. Rev.
  88 (1952) 1332-1337
* H. Whitney, *On regular closed curves in the plane*, Compositio Math. 4 (1937) 276-284
-/

@[expose] public section

namespace StatMech.Onsager

/-! ### Dart reversal -/

/-- The reverse of a dart: it starts at the head of `d` and points in the opposite direction. -/
def ons_dartRev (L : ℕ) (d : ons_Dart L) : ons_Dart L :=
  (ons_dirStep L d.2 d.1, d.2 + 2)

theorem ons_dirStep_opposite (L : ℕ) (μ : Fin 4) (p : ZMod L × ZMod L) :
    ons_dirStep L (μ + 2) (ons_dirStep L μ p) = p := by
  fin_cases μ <;> simp [ons_dirStep]

theorem ons_dartRev_involutive (L : ℕ) : Function.Involutive (ons_dartRev L) := by
  intro d
  obtain ⟨p, μ⟩ := d
  simp only [ons_dartRev]
  rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · exact ons_dirStep_opposite L μ p
  · fin_cases μ <;> decide

theorem ons_dartRev_ne (L : ℕ) (d : ons_Dart L) :
    ons_dartRev L d ≠ d := by
  obtain ⟨p, μ⟩ := d
  intro hcontra
  have h2 : (ons_dartRev L (p, μ)).2 = μ := congrArg Prod.snd hcontra
  simp only [ons_dartRev] at h2
  revert h2
  fin_cases μ <;> decide

/-! ### Turn exponents -/

/-- The turn from direction `μ` to `ν` as an element of `ZMod 4`. -/
def ons_turnZ (μ ν : Fin 4) : ZMod 4 := (ν : ZMod 4) - (μ : ZMod 4)

theorem ons_turnZ_telescope (n : ℕ) (d : Fin (n + 1) → Fin 4) :
    (∑ k : Fin n, ((d k.succ : ZMod 4) - (d k.castSucc : ZMod 4)))
      = (d (Fin.last n) : ZMod 4) - (d 0 : ZMod 4) := by
  -- Splitting the same sum at its first and last terms cancels all interior directions.
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm,
    add_comm (d (Fin.last n) : ZMod 4)]
  exact (Fin.sum_univ_succ fun i => (d i : ZMod 4)).symm.trans (Fin.sum_univ_castSucc _)

/-- The integer turn exponent from `μ` to `ν`: `1` for a left turn, `-1` for a right turn, `0` for
going straight (and, by convention, for a U-turn). -/
def ons_turnPow (μ ν : Fin 4) : ℤ :=
  if ν = μ then 0 else if ν = μ + 1 then 1 else if ν = μ + 2 then 0 else -1

/-! ### Products of turn weights -/

theorem ons_turnW_eq_zpow (ω : ℂ) (μ ν : Fin 4) (h : ν ≠ μ + 2) :
    ons_turnW ω μ ν = ω ^ (ons_turnPow μ ν) := by
  unfold ons_turnW ons_turnPow
  by_cases h0 : ν = μ
  · simp [h0]
  · by_cases h1 : ν = μ + 1
    · simp [h1]
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h, ite_eq_right h0, ite_eq_right h1,
        ite_eq_right h]
      simp

theorem ons_prod_zpow (ω : ℂ) (hω : ω ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, ω ^ (f i) = ω ^ (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ hω]

theorem ons_turnPow_cast (μ ν : Fin 4) (h : ν ≠ μ + 2) :
    ((ons_turnPow μ ν : ℤ) : ZMod 4) = ons_turnZ μ ν := by
  revert h
  fin_cases μ <;> fin_cases ν <;> decide

theorem ons_walk_prod_eq (ω : ℂ) (hω : ω ≠ 0) (n : ℕ) (d : Fin (n + 1) → Fin 4)
    (hnu : ∀ k : Fin n, d k.succ ≠ d k.castSucc + 2) :
    ∏ k : Fin n, ons_turnW ω (d k.castSucc) (d k.succ)
      = ω ^ (∑ k : Fin n, ons_turnPow (d k.castSucc) (d k.succ)) := by
  rw [← ons_prod_zpow ω hω]
  apply Finset.prod_congr rfl
  intro k _
  exact ons_turnW_eq_zpow ω (d k.castSucc) (d k.succ) (hnu k)

theorem ons_walk_turnPow_mod (n : ℕ) (d : Fin (n + 1) → Fin 4)
    (hnu : ∀ k : Fin n, d k.succ ≠ d k.castSucc + 2) :
    ((∑ k : Fin n, ons_turnPow (d k.castSucc) (d k.succ) : ℤ) : ZMod 4)
      = (d (Fin.last n) : ZMod 4) - (d 0 : ZMod 4) := by
  rw [Int.cast_sum, ← ons_turnZ_telescope n d]
  apply Finset.sum_congr rfl
  intro k _
  rw [ons_turnPow_cast (d k.castSucc) (d k.succ) (hnu k)]
  rfl

theorem ons_omega_pow_four (ω : ℂ) (h : ω ^ 2 = Complex.I) : ω ^ 4 = -1 := by
  have h4 : ω ^ 4 = (ω ^ 2) ^ 2 := by ring
  rw [h4, h, Complex.I_sq]

theorem ons_walk_prod_antipodal (ω : ℂ) (hω : ω ≠ 0) (hI : ω ^ 2 = Complex.I)
    (n : ℕ) (d : Fin (n + 1) → Fin 4)
    (hnu : ∀ k : Fin n, d k.succ ≠ d k.castSucc + 2)
    (hend : d (Fin.last n) = d 0 + 2) :
    ∃ m : ℤ, ∏ k : Fin n, ons_turnW ω (d k.castSucc) (d k.succ)
      = (-1) ^ m * Complex.I := by
  have hmod : ((∑ k : Fin n, ons_turnPow (d k.castSucc) (d k.succ) : ℤ) : ZMod 4) = 2 := by
    rw [ons_walk_turnPow_mod n d hnu, hend]
    generalize d 0 = a
    fin_cases a <;> rfl
  have hzero : (((∑ k : Fin n, ons_turnPow (d k.castSucc) (d k.succ)) - 2 : ℤ)
      : ZMod 4) = 0 := by
    rw [Int.cast_sub, hmod]
    decide
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  refine ⟨m, ?_⟩
  rw [ons_walk_prod_eq ω hω n d hnu, sub_eq_iff_eq_add.mp hm, zpow_add₀ hω, zpow_mul,
    zpow_natCast, ons_omega_pow_four ω hI, zpow_ofNat, hI]

end StatMech.Onsager
