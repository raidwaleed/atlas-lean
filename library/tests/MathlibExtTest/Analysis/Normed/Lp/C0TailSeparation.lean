/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Lp.C0TailSeparation

/-!
# Tests for the tail separation of null sequences

* The constant sequence `c` is at distance `‖c‖` from the null sequences.
* A sequence whose terms are `c` at even places and `0` at odd places is at distance `‖c‖` too,
  although it has infinitely many zero terms.
* The limit superior of the moduli of a null sequence is `0`: by the formula it is the distance to
  `c₀(ℕ)`.
* A bounded sequence at distance `0` from the null sequences is a null sequence.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Normed.Lp.C0TailSeparation

open scoped ENNReal Topology
open Filter MathlibExt.Analysis.Normed.Lp.DualC0
open MathlibExt.Analysis.Normed.Lp.C0TailSeparationWanted

/-- A constant sequence is bounded. -/
lemma memℓp_const (c : ℂ) : Memℓp (fun _ : ℕ => c) ∞ :=
  memℓp_infty ⟨‖c‖, by rintro _ ⟨j, rfl⟩; exact le_rfl⟩

/-- The constant sequence `c` is at distance `‖c‖` from `c₀(ℕ)`. -/
example (c : ℂ) : Metric.infDist (⟨_, memℓp_const c⟩ : lp (fun _ : ℕ => ℂ) ∞)
    (c0Submodule ℂ ℕ : Set (lp (fun _ : ℕ => ℂ) ∞)) = ‖c‖ := by
  rw [infDist_c0Submodule_eq_limsup]
  exact limsup_const (f := (atTop : Filter ℕ)) ‖c‖

/-- The sequence `c, 0, c, 0, …` is bounded. -/
lemma memℓp_even (c : ℂ) : Memℓp (fun j : ℕ => if Even j then c else 0) ∞ := by
  refine memℓp_infty ⟨‖c‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  dsimp only
  split_ifs <;> simp

/-- The sequence `c, 0, c, 0, …` is at distance `‖c‖` from `c₀(ℕ)`. -/
example (c : ℂ) : Metric.infDist (⟨_, memℓp_even c⟩ : lp (fun _ : ℕ => ℂ) ∞)
    (c0Submodule ℂ ℕ : Set (lp (fun _ : ℕ => ℂ) ∞)) = ‖c‖ := by
  rw [infDist_c0Submodule_eq_limsup]
  change limsup (fun j : ℕ => ‖if Even j then c else 0‖) atTop = ‖c‖
  have hle (j : ℕ) : ‖if Even j then c else 0‖ ≤ ‖c‖ := by split_ifs <;> simp
  have hb : IsBoundedUnder (· ≤ ·) atTop fun j : ℕ => ‖if Even j then c else 0‖ :=
    isBoundedUnder_of ⟨‖c‖, hle⟩
  have hc : IsCoboundedUnder (· ≤ ·) atTop fun j : ℕ => ‖if Even j then c else 0‖ :=
    (isBoundedUnder_of ⟨0, fun _ => norm_nonneg _⟩ :
      IsBoundedUnder (· ≥ ·) atTop fun j : ℕ => ‖if Even j then c else 0‖).isCoboundedUnder_le
  refine le_antisymm (limsup_le_of_le hc (Eventually.of_forall hle)) ?_
  refine le_limsup_of_frequently_le (frequently_atTop.mpr fun n => ⟨2 * n, by omega, ?_⟩) hb
  rw [ite_eq_left (even_two_mul n)]

/-- The limit superior of the moduli of a null sequence is `0`: by the formula it is the distance to
`c₀(ℕ)`. -/
example (a : lp (fun _ : ℕ => ℂ) ∞) (ha : a ∈ c0Submodule ℂ ℕ) :
    limsup (fun j => ‖(a : ℕ → ℂ) j‖) atTop = 0 := by
  rw [← infDist_c0Submodule_eq_limsup]
  exact Metric.infDist_zero_of_mem ha

/-- A bounded sequence at distance `0` from `c₀(ℕ)` is a null sequence. -/
example (a : lp (fun _ : ℕ => ℂ) ∞)
    (ha : Metric.infDist a (c0Submodule ℂ ℕ : Set (lp (fun _ : ℕ => ℂ) ∞)) = 0) :
    a ∈ c0Submodule ℂ ℕ :=
  (isClosed_c0Submodule.mem_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩).mpr ha

end MathlibExtTest.Analysis.Normed.Lp.C0TailSeparation
