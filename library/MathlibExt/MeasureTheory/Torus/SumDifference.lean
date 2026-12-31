/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Sums and differences of torus angles

Each coordinate uses the probability measure `AddCircle.haarAddCircle` of period `2 * π`.
By `AddCircle.volume_eq_smul_haarAddCircle` this is the angular Lebesgue measure divided by
`2 * π`. The map on two independent copies preserves their joint law but need not be injective.
-/

open MeasureTheory Real
open scoped ENNReal

namespace SumDifference

/-- On two copies of the torus of angles indexed by a finite type `V`, taking the sum and
difference is a surjective continuous additive homomorphism. Its kernel consists of the
`2 ^ Fintype.card V` diagonal pairs whose coordinates are zero or a half-turn. It preserves
the product of the uniform probability measures. The iterated integral is unchanged for
every nonnegative extended-real Borel function and every integrable complex function, with
the first variable integrated first. If `V` is empty the common value is `F (0, 0)`. -/
public theorem angles_pushforward (V : Type*) [Fintype V] :
    let T := V → AddCircle (2 * π)
    let μ : Measure T := Measure.pi fun _ : V => @AddCircle.haarAddCircle (2 * π) ⟨two_pi_pos⟩
    let Φ : T × T → T × T := fun z => (z.1 + z.2, z.1 - z.2)
    Function.Surjective Φ ∧ Continuous Φ ∧ (∀ x y, Φ (x + y) = Φ x + Φ y) ∧
    (∀ z, Φ z = 0 ↔ z.1 = z.2 ∧ ∀ v, z.1 v = 0 ∨ z.1 v = ↑π) ∧
    Nat.card {z // Φ z = 0} = 2 ^ Fintype.card V ∧
    MeasurePreserving Φ (μ.prod μ) (μ.prod μ) ∧
    (∀ F : T × T → ℝ≥0∞, Measurable F →
      (∫⁻ ψ, ∫⁻ φ, F (φ + ψ, φ - ψ) ∂μ ∂μ) = (∫⁻ θ', ∫⁻ θ, F (θ, θ') ∂μ ∂μ) ∧
      (IsEmpty V → (∫⁻ θ', ∫⁻ θ, F (θ, θ') ∂μ ∂μ) = F (0, 0))) ∧
    ∀ F : T × T → ℂ, Integrable F (μ.prod μ) →
      (∫ ψ, ∫ φ, F (φ + ψ, φ - ψ) ∂μ ∂μ) = (∫ θ', ∫ θ, F (θ, θ') ∂μ ∂μ) ∧
      (IsEmpty V → (∫ θ', ∫ θ, F (θ, θ') ∂μ ∂μ) = F (0, 0)) := by
  intro T μ Φ
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hs : Function.Surjective Φ := by
    rintro ⟨x, y⟩
    obtain ⟨z, hz⟩ := DivisibleBy.surjective_smul T ℤ (n := 2) (by decide) (x + y)
    change (2 : ℤ) • z = x + y at hz
    rw [two_zsmul] at hz
    refine ⟨(z, x - z), Prod.ext (add_sub_cancel _ _) ?_⟩
    change z - (x - z) = y
    rw [sub_sub_eq_add_sub, hz, add_sub_cancel_left]
  have hc : Continuous Φ := (continuous_fst.add continuous_snd).prodMk
    (continuous_fst.sub continuous_snd)
  have ha (x y : T × T) : Φ (x + y) = Φ x + Φ y :=
    Prod.ext (add_add_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)
  have hk (z : T × T) : Φ z = 0 ↔ z.1 = z.2 ∧ ∀ v, z.1 v = 0 ∨ z.1 v = ↑π := by
    obtain ⟨x, y⟩ := z
    change (x + y, x - y) = ((0 : T), (0 : T)) ↔ x = y ∧ ∀ v, x v = 0 ∨ x v = ↑π
    rw [Prod.mk.injEq, sub_eq_zero, and_comm]
    refine and_congr_right fun h => ?_
    subst y
    rw [← two_nsmul, funext_iff]
    exact forall_congr' fun v => Real.Angle.two_nsmul_eq_zero_iff (θ := x v)
  have hcard : Nat.card {z // Φ z = 0} = 2 ^ Fintype.card V := by
    let S : Set (AddCircle (2 * π)) := {0, ↑π}
    let e : {z // Φ z = 0} ≃ (V → S) := {
      toFun := fun z v => ⟨z.val.1 v, ((hk z.val).mp z.property).2 v⟩
      invFun := fun f => ⟨(fun v => (f v).val, fun v => (f v).val),
        (hk _).mpr ⟨rfl, fun v => (f v).property⟩⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl ((hk z.val).mp z.property).1)
      right_inv := fun _ => rfl }
    have hπ : (0 : AddCircle (2 * π)) ≠ ↑π := Real.Angle.pi_ne_zero.symm
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_coe_set_eq, Set.ncard_pair hπ,
      Nat.card_eq_fintype_card]
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hp : MeasurePreserving Φ (μ.prod μ) (μ.prod μ) := by
    let L : T × T →+ T × T := { toFun := Φ, map_zero' := by simp [Φ], map_add' := ha }
    have : BorelSpace (T × T) := Prod.borelSpace
    have : μ.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    exact AddMonoidHom.measurePreserving (f := L) hc hs rfl
  refine ⟨hs, hc, ha, hk, hcard, hp, ?_, ?_⟩
  · intro F hF
    constructor
    · exact (lintegral_prod_symm' (μ := μ) (ν := μ) (F ∘ Φ) (hF.comp hp.measurable)).symm.trans
        ((hp.lintegral_comp hF).trans (lintegral_prod_symm' F hF))
    · intro hV
      rw [← lintegral_prod_symm' F hF]
      exact lintegral_eq_const (.of_forall fun z => congrArg F (Subsingleton.elim z _))
  · intro F hF
    constructor
    · have hm : AEStronglyMeasurable F ((μ.prod μ).map Φ) := by
        rw [hp.map_eq]
        exact hF.aestronglyMeasurable
      have h := integral_map hp.aemeasurable hm
      rw [hp.map_eq] at h
      exact (integral_prod_symm _ (hp.integrable_comp_of_integrable hF)).symm.trans
        (h.symm.trans (integral_prod_symm _ hF))
    · intro hV
      rw [← integral_prod_symm _ hF]
      exact integral_eq_const (.of_forall fun z => congrArg F (Subsingleton.elim z _))

end SumDifference
