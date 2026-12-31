/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.RNA.Nussinov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.GSaturatedAsymptoticCountWanted

open Cslib.Bioinformatics.RNA.Nussinov
open scoped Topology

open Classical in
/-- **Asymptotic count of G-saturated structures.** Fix nonnegative integer thresholds
$\theta,\tau$ and a real link weight $p>0$. In a homopolymer secondary structure each
hairpin encloses at least $\theta$ unpaired bases, and each maximal stack contains at
least $\tau+1$ links. A G-saturated structure admits no valid new link that stacks with
an existing link; a saturated structure admits no valid new link at all.

For each of the general, G-saturated and saturated classes, let
$a_n=\sum_S p^{|S|}$, summing over structures of length $n\ge 1$ in that class, with
$|S|$ the number of links. There are $c>0$ and $\gamma>0$ such that
$a_n\sim c\,\gamma^n\,n^{-3/2}$. For the general and G-saturated classes, $\gamma>1$.
Both constants are computable from the thresholds, class and weight: for each precision
$2^{-k}$ one can enumerate rational open intervals covering the positive weights, with
dyadic approximations to both constants accurate to $2^{-k}$ throughout each interval.

Source: É. Fusy and P. Clote, “Combinatorics of locally optimal RNA secondary
structures”, arXiv:1112.4610 (2011), §5, Proposition 1. -/
theorem_wanted weightedCount_asymptotic :
    let «stacks» (a b : ℕ × ℕ) : Prop :=
      b.1 = a.1 + 1 ∧ a.2 = b.2 + 1
    let valid (θ τ n : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
      IsStructure (fun (_ _ : Unit) => True) θ (List.replicate n ()) P ∧
        ∀ a ∈ P, (¬ ∃ b ∈ P, «stacks» b a) →
          ∀ k : ℕ, k ≤ τ → (a.1 + k, a.2 - k) ∈ P
    -- The indices 0, 1, 2 denote general, G-saturated and saturated structures.
    let coeff (θ τ : ℕ) (family : Fin 3) (p : ℝ) (n : ℕ) : ℝ :=
      let positions := Finset.range n
      let candidates := (positions.product positions).powerset
      let members := candidates.filter fun P =>
        valid θ τ n P ∧
          ¬ ∃ a : ℕ × ℕ, a ∉ P ∧ valid θ τ n (insert a P) ∧
            (family = 2 ∨ (family = 1 ∧ ∃ b ∈ P, «stacks» a b ∨ «stacks» b a))
      members.sum (fun P => p ^ P.card)
    -- A row ((l,r,d),(u,v)) labels (l/(d+1),r/(d+1)) by (u/2^k,v/2^k).
    ∃ table : ℕ × ℕ × ℕ × ℕ × ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ),
      Computable table ∧
      ∀ (θ τ : ℕ) (family : Fin 3) (p : ℝ), 0 < p →
        ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ (family ≠ 2 → 1 < γ) ∧
          Filter.Tendsto
            (fun n : ℕ =>
              let m := n + 1
              coeff θ τ family p m / (c * γ ^ m * (m : ℝ) ^ (-(3 / 2 : ℝ))))
            Filter.atTop (𝓝 (1 : ℝ)) ∧
          ∀ k : ℕ,
            let row (i : ℕ) := table (θ, τ, family.val, k, i)
            let hit (i : ℕ) : Prop :=
              let (lo, hi, d) := (row i).1
              let x := ((d : ℝ) + 1) * p
              (lo : ℝ) < x ∧ x < (hi : ℝ)
            (∃ i : ℕ, hit i) ∧
              ∀ i : ℕ, hit i →
                |(2 : ℝ) ^ k * c - ((row i).2.1 : ℝ)| ≤ 1 ∧
                |(2 : ℝ) ^ k * γ - ((row i).2.2 : ℝ)| ≤ 1

end WantedExt.Biology.GSaturatedAsymptoticCountWanted
