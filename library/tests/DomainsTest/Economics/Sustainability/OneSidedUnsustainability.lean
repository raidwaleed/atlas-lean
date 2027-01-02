/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Sustainability.OneSidedUnsustainability
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Tests for the one-sided unsustainability tests

The economy with no consumption goods and no stocks (`m = n = 0`), production sets
`S(k) = univ`, utility `U = 0`, the zero path, initial stock `K₀ = 0`, zero prices
`Ψ = Q = P = 0` with `Ṗ = 0`, positive functions `λ = π = 1` with zero derivatives, discount
rate `ρ = 1`, real interest rate `R = 1`, `Ẏ = 0`, `t = 0` and `Um = 0`.

* In this economy every hypothesis of `utility_gt_maximum_sustainable_of_nonpositive` holds
  except the nonconstancy of utility on `[0, ∞)` (uniqueness holds, since utility is always
  `0`), and the conclusion `Um < U(c(0))` reads `0 < 0`, which is false. The example applies
  the theorem to this economy and derives `False` from nonconstancy, so the nonconstancy
  hypothesis cannot be dropped.
-/

@[expose] public noncomputable section

namespace DomainsTest.Economics.Sustainability.OneSidedUnsustainability

open Set Filter MeasureTheory MathlibExt.Economics.OneSidedUnsustainability
open scoped Topology

/-- Production sets `S(k) = univ` with no consumption goods and no stocks. -/
def S₀ : (Fin 0 → ℝ) → Set ((Fin 0 → ℝ) × (Fin 0 → ℝ)) := fun _ => univ

/-- The zero utility. -/
def U₀ : (Fin 0 → ℝ) → ℝ := fun _ => 0

/-- The zero path. -/
def x₀ : EconomicPath 0 0 := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- For `S₀`, `U₀` and `ρ = 1`, the zero path is feasible from its own stock at every time. -/
lemma feasible_x₀ (a : ℝ) : Feasible S₀ U₀ 1 a (x₀.stocks a) x₀ :=
  ⟨rfl, continuousOn_const, by simp [U₀], fun s _ =>
    ⟨hasDerivWithinAt_const s (Ici a) (0 : Fin 0 → ℝ), mem_univ _⟩⟩

/-- With utility `U₀` and zero investment prices, the zero path's current-value Hamiltonian is
zero. -/
lemma hamiltonian_x₀ :
    hamiltonian U₀ x₀ (fun _ => 0) = fun _ => 0 := by
  funext s
  simp [hamiltonian, U₀, x₀]

/-- With zero real prices, the zero path's green NNP is zero. -/
lemma greenNNP_x₀ :
    greenNNP x₀ (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext s
  simp [greenNNP, netInvestment, x₀]

/-- **The nonconstancy hypothesis of `utility_gt_maximum_sustainable_of_nonpositive` cannot be
dropped.** In the zero economy every other hypothesis of the theorem holds and its conclusion
reads `0 < 0`; so applying it derives `False` from nonconstancy. -/
example (h_nonconstant : ∃ s₁ ∈ Ici (0 : ℝ), ∃ s₂ ∈ Ici (0 : ℝ),
    U₀ (x₀.consumption s₁) ≠ U₀ (x₀.consumption s₂)) : False := by
  refine lt_irrefl (0 : ℝ) (utility_gt_maximum_sustainable_of_nonpositive (Um := 0)
    S₀ U₀ 1 0 x₀ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 le_rfl one_pos
    (concaveOn_const 0 convex_univ) monotone_const contDiff_const (fun _ => convex_univ)
    (fun k z hz => by simp [S₀] at hz) rfl (fun a _ => feasible_x₀ a)
    (fun a _ y _ => by simp [welfare, U₀]) ⟨fun y _ _ s _ => rfl, h_nonconstant⟩
    (fun s _ => by rw [hamiltonian_x₀]; simpa using hasDerivWithinAt_const s (Ici 0) (0 : ℝ))
    (fun _ _ => ⟨one_pos, one_pos⟩) (fun _ _ j => j.elim0) (fun _ _ j => j.elim0)
    (fun s _ => ⟨hasDerivWithinAt_const s _ _, hasDerivWithinAt_const s _ _,
      hasDerivWithinAt_const s _ _⟩)
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun s _ => by rw [greenNNP_x₀]; exact hasDerivWithinAt_const s _ _)
    (fun _ _ => by simp [netInvestment, x₀])
    ⟨⟨x₀, feasible_x₀ 0, fun _ _ => le_rfl⟩, fun _ ⟨y, _, hy⟩ => hy 0 self_mem_Ici⟩ one_pos
    (by simp only [hamiltonian_x₀, zero_mul]; exact tendsto_const_nhds)
    (Or.inl (by simp [netInvestment, x₀])))

end DomainsTest.Economics.Sustainability.OneSidedUnsustainability
