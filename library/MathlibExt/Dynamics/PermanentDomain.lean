/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Permanence on a forward invariant set

The system is specified by its family of forward trajectories. Time and all coordinates are
nonnegative reals. Taking limits in the extended reals allows unbounded trajectories without
assuming any bounds in advance.
-/

@[expose] public section

namespace PermanentDomain

open Filter
open scoped NNReal

variable {d : ℕ} (D : Set (Fin d → ℝ≥0)) (X : Set (ℝ≥0 → Fin d → ℝ≥0))

/-- **Permanence on a forward invariant set.** Let $X$ be the family of forward trajectories
$x:[0,\infty)\to\mathbb R_{\ge 0}^d$ of a dynamical system. A set $D$ is forward invariant
if each trajectory starting in $D$ stays in $D$ at all forward times. The system is permanent
on $D$ if one $\varepsilon>0$ works for every trajectory starting at a strictly positive
point of $D$ and every coordinate $i$:
$\varepsilon<\liminf_{t\to\infty}x_i(t)$ and $\limsup_{t\to\infty}x_i(t)<1/\varepsilon$.
The invariance argument records the domain of the definition; only the initial point and
the limiting bounds enter the test. If there is no such starting point, the test is vacuous.

Source: [G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action and
power-law dynamical systems* (arXiv:1010.3050, §2.3, Definition 2.9 and the following
paragraph, PDF p. 5)][craciun2013persistence] (not read; unverified). -/
def permanent (_hD : ∀ x ∈ X, x 0 ∈ D → ∀ t, x t ∈ D) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ X, x 0 ∈ D ∩ {v | ∀ i, 0 < v i} → ∀ i,
    (ε : EReal) < liminf (fun t => ((x t i : ℝ) : EReal)) atTop ∧
      limsup (fun t => ((x t i : ℝ) : EReal)) atTop < ((ε⁻¹ : ℝ) : EReal)

/-- For a forward invariant set $D$, permanence is equivalent to separate positive lower and
upper bounds, both uniform over trajectories starting at strictly positive points of $D$ and
all coordinates. The lower bound is strictly below every coordinate liminf and the upper
bound strictly above every coordinate limsup. Permanence holds when $D$ contains no strictly
positive point.

Source: derived here. -/
theorem permanent_iff_two_margins (hD : ∀ x ∈ X, x 0 ∈ D → ∀ t, x t ∈ D) :
    (permanent D X hD ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x ∈ X, x 0 ∈ D ∩ {v | ∀ i, 0 < v i} → ∀ i,
        (a : EReal) < liminf (fun t => ((x t i : ℝ) : EReal)) atTop ∧
          limsup (fun t => ((x t i : ℝ) : EReal)) atTop < (b : EReal)) ∧
    (D ∩ {v | ∀ i, 0 < v i} = ∅ → permanent D X hD) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, ε⁻¹, hε, inv_pos.mpr hε, h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    have hε := lt_min ha (inv_pos.mpr hb)
    have hub : b ≤ (min a b⁻¹)⁻¹ := le_inv_of_le_inv₀ hε (min_le_right _ _)
    refine ⟨min a b⁻¹, hε, ?_⟩
    intro x hx hstart i
    obtain ⟨hl, hu⟩ := h x hx hstart i
    exact ⟨lt_of_le_of_lt (EReal.coe_le_coe (min_le_left _ _)) hl,
      lt_of_lt_of_le hu (EReal.coe_le_coe hub)⟩
  · intro hempty
    refine ⟨1, one_pos, ?_⟩
    intro x _ hstart
    exact (Set.eq_empty_iff_forall_notMem.mp hempty (x 0) hstart).elim

end PermanentDomain
