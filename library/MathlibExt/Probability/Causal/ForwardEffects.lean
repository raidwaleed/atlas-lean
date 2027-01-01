/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Forward natural effects

For a change from `a` to `b`, the indirect effect varies the mediator while holding the
treatment at `a`. These are identities for given potential outcomes, not identification
results for observed data.
-/

open MeasureTheory Set

namespace MathlibExt

/-- **Forward additivity and direct contrasts.** For any reference `a` and destination `b`
on a probability space of units, write `N r s ω = R r (Z s ω) ω`. At these two levels assume
integrability of the outcomes and all four nested responses, with `N r r = Y r`. The
probability law gives the means their interpretation. Only the nested responses need
integrability in the proof, since composition supplies the outcomes on the diagonal.
The total effect minus the forward direct and indirect effects is `-D b a - D a b`, the
change `C b - C a` in the mean contrast of `b` against `a` as the mediator source changes.
Thus the two forward effects add to the total exactly when the direct effects are negatives
of each other, equivalently when the mean contrasts agree. -/
public theorem natural_effect_additivity_iff {Ω T M : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : T) (Z : T → Ω → M) (Y : T → Ω → ℝ)
    (R : T → M → Ω → ℝ) :
    let N := fun r s ω => R r (Z s ω) ω
    (∀ r ∈ ({a, b} : Set T), Integrable (Y r) μ ∧ N r r = Y r ∧
      ∀ s ∈ ({a, b} : Set T), Integrable (N r s) μ) →
    let E := fun f : Ω → ℝ => ∫ ω, f ω ∂μ
    let D := fun r s => E (N r s) - E (Y s)
    let I := E (N a b) - E (Y a)
    let C := fun s => E (fun ω => N b s ω - N a s ω)
    let T₀ := E (Y b) - E (Y a)
    T₀ - D b a - I = -D b a - D a b ∧ -D b a - D a b = C b - C a ∧
      (T₀ = D b a + I ↔ D b a = -D a b) ∧ (T₀ = D b a + I ↔ C b = C a) := by
  intro N h E D I C T₀
  obtain ⟨-, haa, hNa⟩ := h a (by simp)
  obtain ⟨-, hbb, hNb⟩ := h b (by simp)
  have defect : T₀ - D b a - I = -D b a - D a b := by
    unfold T₀ D I
    abel
  have contrast (s : T) (hs : s ∈ ({a, b} : Set T)) : C s = E (N b s) - E (N a s) :=
    integral_sub (hNb s hs) (hNa s hs)
  have change : -D b a - D a b = C b - C a := by
    rw [contrast b (by simp), contrast a (by simp), hbb, haa]
    unfold D
    abel
  have add : T₀ = D b a + I ↔ -D b a - D a b = 0 := by
    rw [← defect, sub_sub, sub_eq_zero]
  exact ⟨defect, change, add.trans (sub_eq_zero.trans neg_eq_iff_eq_neg),
    add.trans (by rw [change, sub_eq_zero])⟩

/-- **Interaction correction to forward additivity.** On a probability space take any
reference `a` and destination `b`, with integrable outcomes and nested responses at these
levels. Each unit supplies its own mediator value, composition holds at both levels, and the
error `ε ω` is the same at every setting for that unit. For all mediator settings at the two
treatments, an additive response `g r + h z + ε ω` gives forward additivity for any mediator
type. For real levels and integrable real mediators, adding `β * r * z` makes the discrepancy
`β * (b - a) * E[Z b - Z a]`, zero for equal mediator means. Neither case assumes separate
integrability of the transformed mediator or the error. -/
public theorem mediation_interaction_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∀ {T M : Type*} (a b : T) (Z : T → Ω → M) (Y : T → Ω → ℝ) (R : T → M → Ω → ℝ)
        (g : T → ℝ) (h : M → ℝ) (ε : Ω → ℝ),
      let N := fun r s ω => R r (Z s ω) ω
      (∀ r ∈ ({a, b} : Set T), Integrable (Y r) μ ∧ N r r = Y r ∧
        (∀ s ∈ ({a, b} : Set T), Integrable (N r s) μ) ∧ ∀ z ω, R r z ω = g r + h z + ε ω) →
      let E := fun f : Ω → ℝ => ∫ ω, f ω ∂μ
      E (Y b) - E (Y a) = (E (N b a) - E (Y a)) + (E (N a b) - E (Y a))) ∧
    (∀ (a b β : ℝ) (Z Y : ℝ → Ω → ℝ) (R : ℝ → ℝ → Ω → ℝ) (g h : ℝ → ℝ) (ε : Ω → ℝ),
      let N := fun r s ω => R r (Z s ω) ω
      (∀ r ∈ ({a, b} : Set ℝ), Integrable (Y r) μ ∧ N r r = Y r ∧ Integrable (Z r) μ ∧
        (∀ s ∈ ({a, b} : Set ℝ), Integrable (N r s) μ) ∧
        ∀ z ω, R r z ω = g r + h z + β * r * z + ε ω) →
      let E := fun f : Ω → ℝ => ∫ ω, f ω ∂μ
      let d := E (Y b) - E (Y a) - (E (N b a) - E (Y a)) - (E (N a b) - E (Y a))
      d = β * (b - a) * E (fun ω => Z b ω - Z a ω) ∧ (E (Z b) = E (Z a) → d = 0)) := by
  constructor
  · intro T M a b Z Y R g h ε N H E
    have crit := natural_effect_additivity_iff μ a b Z Y R fun r hr =>
      ⟨(H r hr).1, (H r hr).2.1, (H r hr).2.2.1⟩
    apply crit.2.2.2.mpr
    apply integral_congr_ae
    refine ae_of_all μ fun ω => ?_
    simp only [(H a (by simp)).2.2.2, (H b (by simp)).2.2.2]
    abel
  · intro a b β Z Y R g h ε N H E d
    obtain ⟨-, -, hZa, hNa, modelA⟩ := H a (by simp)
    obtain ⟨-, -, hZb, hNb, modelB⟩ := H b (by simp)
    have crit := natural_effect_additivity_iff μ a b Z Y R fun r hr =>
      ⟨(H r hr).1, (H r hr).2.1, (H r hr).2.2.2.1⟩
    have hint (s : ℝ) (hs : s ∈ ({a, b} : Set ℝ)) :
        Integrable (fun ω => N b s ω - N a s ω) μ :=
      (hNb s hs).sub (hNa s hs)
    have correction : d = β * (b - a) * E (fun ω => Z b ω - Z a ω) := by
      calc
        d = E (fun ω => N b b ω - N a b ω) - E (fun ω => N b a ω - N a a ω) :=
          crit.1.trans crit.2.1
        _ = _ := by
          unfold E
          rw [← integral_sub (hint b (by simp)) (hint a (by simp)), ← integral_const_mul]
          apply integral_congr_ae
          refine ae_of_all μ fun ω => ?_
          simp only [N, modelA, modelB]
          ring
    refine ⟨correction, fun he => ?_⟩
    rw [correction]
    unfold E at he ⊢
    rw [integral_sub hZb hZa, he, sub_self, mul_zero]

end MathlibExt
