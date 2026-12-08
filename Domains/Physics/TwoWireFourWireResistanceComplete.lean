/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.LinearMNAStamping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WantedExt.Physics

open PhyslibExt.Circuits.LinearMNAStamping
open scoped Matrix

private lemma physicalIncidence_transpose_mulVec_apply {nN nB : ℕ}
    (tail head : Fin nB → Fin nN) (u : Fin nN → ℝ) (e : Fin nB) :
    ((physicalIncidence tail head)ᵀ *ᵥ u) e = u (tail e) - u (head e) := by
  simp only [physicalIncidence, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.neg_apply, MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  have hterm : ∀ x : Fin nN,
      -((if head e = x then (1 : ℝ) else 0) - (if tail e = x then 1 else 0)) * u x =
        (if tail e = x then u x else 0) - (if head e = x then u x else 0) := by
    intro x
    split_ifs <;> ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Two-wire and ideal four-wire resistance readings for a signed nonzero DC current.

The force path is `0 → 1 → 2 → 3`, with resistances `r₁, Rx, r₂`; the specimen lies
between nodes `1` and `2`. Separate sense leads `4 → 1` and `2 → 5` have arbitrary
finite real resistances `s₁, s₂` and carry zero current. All five branches obey the
existing ohmic branch equations, with no offsets and no internal current injection.
Voltages are entry-side potential minus return-side potential.

For `I ≠ 0`, `Rx > 0` and finite nonnegative force-lead resistances, the outer-terminal
voltage is `V₂ = I * r₁ + I * Rx + I * r₂`. Both sense-lead drops vanish, and the ideal
meter voltage is `V₄ = I * Rx`. Thus `V₂ / I = Rx + r₁ + r₂` and `V₄ / I = Rx`;
the two-wire excess is strictly positive exactly when `r₁ + r₂ > 0`.
More generally, dividing the drop between any ordered pair of force-path terminals
by `I` gives the sum of the intervening resistances. This includes a force-lead drop
when a voltage contact is moved across that lead. A finite-input meter that draws
current is outside the zero-sense-current hypotheses.

Kuphaldt describes the two-wire loop and separate Kelvin potential leads. The exact identities here
assume zero sense current; the source does not prove the strict-excess equivalence or the formula
for all force-terminal pairs in path order.

Source: Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8,
“Kelvin (4-wire) Resistance Measurement”,
https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/kelvin-resistance-measurement/. -/
public theorem twoWireFourWire_resistance
    (I Rx r₁ r₂ s₁ s₂ : ℝ)
    (hI : I ≠ 0) (hRx : 0 < Rx) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (v : ℝ → Fin 6 → ℝ) (vb : ℝ → Fin 5 → ℝ)
    (hCircuit : satisfiesBranchEquations
      (physicalIncidence
        (![0, 1, 2, 4, 2] : Fin 5 → Fin 6)
        (![1, 2, 3, 1, 5] : Fin 5 → Fin 6))
      Finset.univ ∅ ∅ ∅ ![r₁, Rx, r₂, s₁, s₂] 0 0 0 3
      (fun _ => ![I, 0, 0, -I, 0, 0])
      v vb (fun _ => ![I, I, I, 0, 0])) :
    ∀ t : ℝ,
      let V₂ := v t 0 - v t 3
      let V₄ := v t 4 - v t 5
      let Rforce : Fin 3 → ℝ := ![r₁, Rx, r₂]
      V₂ = I * r₁ + I * Rx + I * r₂ ∧
      (vb t 3 = 0 ∧ vb t 4 = 0) ∧
      V₄ = I * Rx ∧
      V₂ / I = Rx + r₁ + r₂ ∧
      V₄ / I = Rx ∧
      (Rx < V₂ / I ↔ 0 < r₁ + r₂) ∧
      ∀ a b : Fin 4, a ≤ b →
        (v t (Fin.castLE (by decide) a) - v t (Fin.castLE (by decide) b)) / I =
          ∑ e ∈ (Finset.univ : Finset (Fin 3)).filter
            (fun e => a.val ≤ e.val ∧ e.val < b.val), Rforce e := by
  have _ : 0 < Rx ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ := ⟨hRx, hr₁, hr₂⟩
  rcases hCircuit with ⟨_, hvb, _, hres, _, _, _⟩
  intro t
  dsimp only
  have hbranch : ∀ e : Fin 5,
      vb t e = v t ((![0, 1, 2, 4, 2] : Fin 5 → Fin 6) e) -
        v t ((![1, 2, 3, 1, 5] : Fin 5 → Fin 6) e) := by
    intro e
    rw [hvb t, physicalIncidence_transpose_mulVec_apply]
  have hb0 : v t 0 - v t 1 = r₁ * I := by
    have h1 := hbranch 0
    have h2 := hres t 0 (Finset.mem_univ _)
    simp only [Matrix.cons_val_zero] at h1 h2
    linarith
  have hb1 : v t 1 - v t 2 = Rx * I := by
    have h1 := hbranch 1
    have h2 := hres t 1 (Finset.mem_univ _)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h2
    linarith
  have hb2 : v t 2 - v t 3 = r₂ * I := by
    have h1 := hbranch 2
    have h2 := hres t 2 (Finset.mem_univ _)
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2
    linarith
  have hvb3 : vb t 3 = 0 := by
    have h := hres t 3 (Finset.mem_univ _)
    simpa [Matrix.cons_val] using h
  have hvb4 : vb t 4 = 0 := by
    have h := hres t 4 (Finset.mem_univ _)
    simpa [Matrix.cons_val] using h
  have hb3 : v t 4 - v t 1 = 0 := by
    have h1 := hbranch 3
    simp only [Matrix.cons_val] at h1
    linarith
  have hb4 : v t 2 - v t 5 = 0 := by
    have h1 := hbranch 4
    simp only [Matrix.cons_val] at h1
    linarith
  have hV2 : v t 0 - v t 3 = I * r₁ + I * Rx + I * r₂ := by linarith
  have hV4 : v t 4 - v t 5 = I * Rx := by linarith
  have hV2div : (v t 0 - v t 3) / I = Rx + r₁ + r₂ := by
    rw [hV2]
    field_simp [hI]
    ring
  have hV4div : (v t 4 - v t 5) / I = Rx := by
    rw [hV4]
    field_simp [hI]
  have hlt : Rx < (v t 0 - v t 3) / I ↔ 0 < r₁ + r₂ := by
    rw [hV2div]
    constructor <;> intro h <;> linarith
  have hfilter : ∀ (a b : Fin 4),
      (∑ e ∈ (Finset.univ : Finset (Fin 3)).filter
        (fun e => a.val ≤ e.val ∧ e.val < b.val), (![r₁, Rx, r₂] : Fin 3 → ℝ) e) =
      (if a.val ≤ 0 ∧ 0 < b.val then r₁ else 0) +
      (if a.val ≤ 1 ∧ 1 < b.val then Rx else 0) +
      (if a.val ≤ 2 ∧ 2 < b.val then r₂ else 0) := by
    intro a b
    rw [Finset.sum_filter, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hpair : ∀ a b : Fin 4, a ≤ b →
      (v t (Fin.castLE (by decide) a) - v t (Fin.castLE (by decide) b)) / I =
        ∑ e ∈ (Finset.univ : Finset (Fin 3)).filter
          (fun e => a.val ≤ e.val ∧ e.val < b.val), (![r₁, Rx, r₂] : Fin 3 → ℝ) e := by
    intro a b hab
    rw [hfilter, div_eq_iff hI]
    fin_cases a <;> fin_cases b <;>
      first
      | (exfalso; exact absurd hab (by decide))
      | (dsimp only [Fin.isValue, Fin.reduceCastLE, Fin.reduceFinMk]
         split_ifs <;> first | omega | linarith)
  exact ⟨hV2, ⟨hvb3, hvb4⟩, hV4, hV2div, hV4div, hlt, hpair⟩

end WantedExt.Physics
