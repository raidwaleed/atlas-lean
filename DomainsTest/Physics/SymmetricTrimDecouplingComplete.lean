/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.SymmetricTrimDecouplingComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.SymmetricTrimDecouplingComplete

open scoped Matrix
open Manifold WantedExt.Physics

/-- Concrete 8-point rigid body symmetric across the `y = 0` plane (`xz`-plane), with nonzero
cross-inertia `I_xz = -2 ≠ 0` from the pair `(1, 0, 1)` and `(-1, 0, -1)`. -/
private noncomputable def symBody : RigidBody 3 where
  ρ :=
    { toFun := fun a =>
        a ⟨![1, 0, 0]⟩ + a ⟨![-1, 0, 0]⟩ +
        a ⟨![0, 1, 0]⟩ + a ⟨![0, -1, 0]⟩ +
        a ⟨![0, 0, 1]⟩ + a ⟨![0, 0, -1]⟩ +
        a ⟨![1, 0, 1]⟩ + a ⟨![-1, 0, -1]⟩
      map_add' := fun a b => by
        simp only [ContMDiffMap.coe_add, Pi.add_apply]; ring
      map_smul' := fun c a => by
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma symBody_mass : symBody.mass = 8 := by
  show (1 : ℝ) + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8
  norm_num

private lemma symBody_hmass :
    ∀ a b : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y : Space 3, a y = b (⟨![y 0, -y 1, y 2]⟩ : Space 3)) → symBody.ρ a = symBody.ρ b := by
  intro a b hab
  have h1 := hab ⟨![1, 0, 0]⟩
  have h2 := hab ⟨![-1, 0, 0]⟩
  have h3 := hab ⟨![0, 1, 0]⟩
  have h4 := hab ⟨![0, -1, 0]⟩
  have h5 := hab ⟨![0, 0, 1]⟩
  have h6 := hab ⟨![0, 0, -1]⟩
  have h7 := hab ⟨![1, 0, 1]⟩
  have h8 := hab ⟨![-1, 0, -1]⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, neg_zero, neg_neg] at h1 h2 h3 h4 h5 h6 h7 h8
  show a ⟨![1, 0, 0]⟩ + a ⟨![-1, 0, 0]⟩ + a ⟨![0, 1, 0]⟩ + a ⟨![0, -1, 0]⟩ +
      a ⟨![0, 0, 1]⟩ + a ⟨![0, 0, -1]⟩ + a ⟨![1, 0, 1]⟩ + a ⟨![-1, 0, -1]⟩ =
    b ⟨![1, 0, 0]⟩ + b ⟨![-1, 0, 0]⟩ + b ⟨![0, 1, 0]⟩ + b ⟨![0, -1, 0]⟩ +
      b ⟨![0, 0, 1]⟩ + b ⟨![0, 0, -1]⟩ + b ⟨![1, 0, 1]⟩ + b ⟨![-1, 0, -1]⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma symBody_com : symBody.centerOfMass = 0 := by
  ext i
  fin_cases i <;>
    (show (1 / symBody.mass) • symBody.ρ _ = (0 : ℝ)
     simp only [symBody, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coeFn_mk]
     norm_num)

private lemma symBody_inertia_eq :
    symBody.inertiaTensorAbout symBody.centerOfMass = !![6, 0, -2; 0, 8, 0; -2, 0, 6] := by
  rw [symBody_com]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [RigidBody.inertiaTensorAbout_apply, symBody, LinearMap.coe_mk, AddHom.coe_mk,
      Space.cmap_apply, Fin.sum_univ_three]; norm_num)

private lemma symBody_inertia_posDef :
    (symBody.inertiaTensorAbout symBody.centerOfMass).PosDef := by
  rw [symBody_inertia_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    have hsum :
        v 0 * (6 * v 0 + 0 * v 1 + -2 * v 2) +
        v 1 * (0 * v 0 + 8 * v 1 + 0 * v 2) +
        v 2 * (-2 * v 0 + 0 * v 1 + 6 * v 2) =
        4 * (v 0 ^ 2 + v 2 ^ 2) + 2 * (v 0 - v 2) ^ 2 + 8 * v 1 ^ 2 := by ring
    rw [hsum]
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 - v 2), sq_nonneg (v 1), sq_nonneg (v 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 - v 2), sq_nonneg (v 0), sq_nonneg (v 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0 - v 2), sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Positive test of `flightSplitReflection` on a nonzero 8-vector. -/
theorem test_flightSplitReflection_nonzero :
    flightSplitReflection 4 (![1, 2, 3, 4, 5, 6, 7, 8] : Fin 8 → ℝ) =
      ![1, 2, 3, 4, -5, -6, -7, -8] := by
  ext i
  fin_cases i <;> simp [flightSplitReflection, Matrix.mulVec_diagonal]

/-- Positive nonzero test of `symmetricTrim_decoupling` for the concrete symmetric rigid body
`symBody` (mass `8 > 0`, nonzero `I_xz = -2`, nonzero forward trim speed `u₀ = 10`, nonzero
elevator/throttle `c₀ = (1, 2, 0, 0)`), verifying cross-block vanishing of `A`, `B`, force/moment
derivatives, and `I = !![6, 0, -2; 0, 8, 0; -2, 0, 6]`. -/
theorem test_symmetricTrim_decoupling_positive
    (U : Set ((Fin 8 → ℝ) × (Fin 4 → ℝ))) (hU : IsOpen U)
    (hreflect : ∀ z ∈ U, (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) ∈ U)
    (hchart : ∀ z ∈ U, Real.cos (z.1 3) ≠ 0)
    (F T : ((Fin 8 → ℝ) × (Fin 4 → ℝ)) → Fin 3 → ℝ)
    (hF : DifferentiableOn ℝ F U) (hT : DifferentiableOn ℝ T U)
    (hforce : ∀ z ∈ U,
      F (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) =
        ![(F z) 0, -(F z) 1, (F z) 2])
    (hmoment : ∀ z ∈ U,
      T (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) =
        ![-(T z) 0, (T z) 1, -(T z) 2])
    (f : ((Fin 8 → ℝ) × (Fin 4 → ℝ)) → Fin 8 → ℝ)
    (hbody : ∀ z ∈ U, ∃ N : RigidBodyMotion 3,
      N.toRigidBody = symBody ∧
      (∀ i j, ContDiffAt ℝ 2 (fun t => (N.orientation t).1 i j) (0 : Time)) ∧
      (∀ j, ContDiffAt ℝ 2 (fun t => N.comTrajectory t j) (0 : Time)) ∧
      Mechanics.FlightPlant.bodyVelocity N 0 = ![z.1 0, z.1 4, z.1 1] ∧
      N.bodyAngularVelocity 0 = ![z.1 5, z.1 2, z.1 6] ∧
      Units.EngineeringFrames.inertialToBodyVec (N.orientation 0) ![0, 0, (981 / 100 : ℝ)] =
        ![-(981 / 100 : ℝ) * Real.sin (z.1 3),
          (981 / 100 : ℝ) * Real.sin (z.1 7) * Real.cos (z.1 3),
          (981 / 100 : ℝ) * Real.cos (z.1 7) * Real.cos (z.1 3)] ∧
      HasDerivAt (fun t : ℝ => Mechanics.FlightPlant.bodyVelocity N ⟨t⟩)
        ![(f z) 0, (f z) 4, (f z) 1] 0 ∧
      HasDerivAt (fun t : ℝ => N.bodyAngularVelocity ⟨t⟩) ![(f z) 5, (f z) 2, (f z) 6] 0 ∧
      Mechanics.FlightPlant.SixDofBodyEquations N ![0, 0, (981 / 100 : ℝ)] (F z) (T z) 0)
    (hattitude : ∀ z ∈ U,
      (f z) 3 = z.1 2 * Real.cos (z.1 7) - z.1 6 * Real.sin (z.1 7) ∧
      (f z) 7 = z.1 5 +
        (z.1 2 * Real.sin (z.1 7) + z.1 6 * Real.cos (z.1 7)) * Real.tan (z.1 3))
    (hvalid : ((![10, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ), (![1, 2, 0, 0] : Fin 4 → ℝ)) ∈ U)
    (htrim : f (![10, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0]) = 0)
    (hf : DifferentiableAt ℝ f (![10, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0])) :
    let x₀ : Fin 8 → ℝ := ![10, 0, 0, 0, 0, 0, 0, 0]
    let c₀ : Fin 4 → ℝ := ![1, 2, 0, 0]
    let I := symBody.inertiaTensorAbout symBody.centerOfMass
    (fderiv ℝ f (x₀, c₀) (Pi.single 4 1, 0)) 0 = 0 ∧
    (fderiv ℝ f (x₀, c₀) (Pi.single 0 1, 0)) 4 = 0 ∧
    (fderiv ℝ f (x₀, c₀) (0, Pi.single 2 1)) 0 = 0 ∧
    (fderiv ℝ f (x₀, c₀) (0, Pi.single 0 1)) 4 = 0 ∧
    I 0 1 = 0 ∧ I 1 2 = 0 ∧ I 0 2 = -2 := by
  intro x₀ c₀ I
  have hm : 0 < symBody.mass := by rw [symBody_mass]; norm_num
  have hstate : ∀ i : Fin 8, 4 ≤ i.val → x₀ i = 0 := by
    intro i hi; fin_cases i <;> simp_all [x₀]
  have hcontrol : ∀ j : Fin 4, 2 ≤ j.val → c₀ j = 0 := by
    intro j hj; fin_cases j <;> simp_all [c₀]
  have hmain := symmetricTrim_decoupling symBody hm symBody_inertia_posDef symBody_hmass
    U hU hreflect hchart F T hF hT hforce hmoment (981 / 100 : ℝ) (by norm_num)
    f hbody hattitude x₀ c₀ hvalid hstate hcontrol htrim hf
  refine ⟨hmain.1 0 4 (Or.inl ⟨by decide, by decide⟩),
    hmain.1 4 0 (Or.inr ⟨by decide, by decide⟩),
    hmain.2.1 0 2 (Or.inl ⟨by decide, by decide⟩),
    hmain.2.1 4 0 (Or.inr ⟨by decide, by decide⟩),
    hmain.2.2.2.2.1, hmain.2.2.2.2.2.1, ?_⟩
  rw [show I = symBody.inertiaTensorAbout symBody.centerOfMass from rfl, symBody_inertia_eq]
  norm_num

/-- Concrete 8-point asymmetric rigid body (mass `8 > 0`, center of mass `0`, positive-definite
inertia `!![6, -2, 0; -2, 6, 0; 0, 0, 8]`) that breaks ONLY the plane-of-symmetry hypothesis
`hmass` via the asymmetric pair `(1, 1, 0)` and `(-1, -1, 0)`. -/
private noncomputable def asymBody : RigidBody 3 where
  ρ :=
    { toFun := fun a =>
        a ⟨![1, 0, 0]⟩ + a ⟨![-1, 0, 0]⟩ +
        a ⟨![0, 1, 0]⟩ + a ⟨![0, -1, 0]⟩ +
        a ⟨![0, 0, 1]⟩ + a ⟨![0, 0, -1]⟩ +
        a ⟨![1, 1, 0]⟩ + a ⟨![-1, -1, 0]⟩
      map_add' := fun a b => by
        simp only [ContMDiffMap.coe_add, Pi.add_apply]; ring
      map_smul' := fun c a => by
        simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- Genuine negative boundary test: dropping ONLY `hmass` (reflection invariance of the mass
distribution) with `asymBody` (still positive mass `8 > 0` and positive-definite inertia tensor)
gives `I 0 1 = -2 ≠ 0`, refuting `I 0 1 = 0`. -/
theorem test_asymmetric_body_violates_Ixy_zero :
    0 < asymBody.mass ∧
    (asymBody.inertiaTensorAbout asymBody.centerOfMass).PosDef ∧
    asymBody.inertiaTensorAbout asymBody.centerOfMass 0 1 ≠ 0 := by
  have hm : asymBody.mass = 8 := by
    show (1 : ℝ) + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 8
    norm_num
  have hcom : asymBody.centerOfMass = 0 := by
    ext i
    fin_cases i <;>
      (show (1 / asymBody.mass) • asymBody.ρ _ = (0 : ℝ)
       simp only [asymBody, LinearMap.coe_mk, AddHom.coe_mk, ContMDiffMap.coeFn_mk]
       norm_num)
  have hI : asymBody.inertiaTensorAbout asymBody.centerOfMass =
      !![6, -2, 0; -2, 6, 0; 0, 0, 8] := by
    rw [hcom]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [RigidBody.inertiaTensorAbout_apply, asymBody, LinearMap.coe_mk, AddHom.coe_mk,
        Space.cmap_apply, Fin.sum_univ_three]; norm_num)
  refine ⟨by rw [hm]; norm_num, ?_, ?_⟩
  · rw [hI, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.vecHead,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv
        ext i
        fin_cases i
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2
      have hsum :
          v 0 * (6 * v 0 + -2 * v 1 + 0 * v 2) +
          v 1 * (-2 * v 0 + 6 * v 1 + 0 * v 2) +
          v 2 * (0 * v 0 + 0 * v 1 + 8 * v 2) =
          4 * (v 0 ^ 2 + v 1 ^ 2) + 2 * (v 0 - v 1) ^ 2 + 8 * v 2 ^ 2 := by ring
      rw [hsum]
      rcases hne with h0 | h1 | h2
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 - v 1), sq_nonneg (v 1), sq_nonneg (v 2)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 2)]
      · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  · rw [hI]
    norm_num

end DomainsTest.Physics.SymmetricTrimDecouplingComplete
