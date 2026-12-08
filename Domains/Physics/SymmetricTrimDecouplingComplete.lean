/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Mechanics.FlightPlant
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Matrix
open Manifold

namespace WantedExt.Physics

/-- Reflection fixes the first `k` coordinates and negates the remaining coordinates. -/
@[expose] public def flightSplitReflection {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else -1) *ᵥ x

/-! ### Reflection helpers -/

private lemma flightSplitReflection_apply {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    flightSplitReflection k x i = if i.val < k then x i else -x i := by
  simp only [flightSplitReflection, Matrix.mulVec_diagonal]
  split_ifs <;> ring

private noncomputable def flightSplitReflectionCLM {n : ℕ} (k : ℕ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    (Matrix.mulVecLin (Matrix.diagonal (fun i : Fin n => if i.val < k then (1 : ℝ) else -1)))

private lemma flightSplitReflectionCLM_apply {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    flightSplitReflectionCLM k x = flightSplitReflection k x := rfl

private noncomputable def stateControlReflectionCLM :
    ((Fin 8 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] ((Fin 8 → ℝ) × (Fin 4 → ℝ)) :=
  (flightSplitReflectionCLM 4).prodMap (flightSplitReflectionCLM 2)

private lemma stateControlReflectionCLM_apply (z : (Fin 8 → ℝ) × (Fin 4 → ℝ)) :
    stateControlReflectionCLM z = (flightSplitReflection 4 z.1, flightSplitReflection 2 z.2) := rfl

private noncomputable def forceReflectionCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.diagonal ![(1 : ℝ), -1, 1]))

private lemma forceReflectionCLM_apply (v : Fin 3 → ℝ) :
    forceReflectionCLM v = ![v 0, -v 1, v 2] := by
  ext i
  fin_cases i <;> simp [forceReflectionCLM, Matrix.mulVec_diagonal]

private noncomputable def momentReflectionCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.diagonal ![(-1 : ℝ), 1, -1]))

private lemma momentReflectionCLM_apply (v : Fin 3 → ℝ) :
    momentReflectionCLM v = ![-v 0, v 1, -v 2] := by
  ext i
  fin_cases i <;> simp [momentReflectionCLM, Matrix.mulVec_diagonal]

/-! ### Plane-of-symmetry inertia tensor identities -/

private lemma centerOfMass_one_eq_zero (R : RigidBody 3)
    (hmass : ∀ a b : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y : Space 3, a y = b (⟨![y 0, -y 1, y 2]⟩ : Space 3)) → R.ρ a = R.ρ b) :
    R.centerOfMass 1 = 0 := by
  let a : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯ :=
    Space.cmap (fun y : Space 3 => y 1) (by fun_prop)
  have hneg : R.ρ a = R.ρ (-a) := by
    refine hmass a (-a) fun y => ?_
    simp [a, Space.cmap_apply]
  rw [map_neg] at hneg
  have hρ0 : R.ρ a = 0 := by linarith
  change (1 / R.mass) • R.ρ a = 0
  rw [hρ0, smul_zero]

private lemma inertiaTensorAbout_symm_entries (R : RigidBody 3)
    (hmass : ∀ a b : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y : Space 3, a y = b (⟨![y 0, -y 1, y 2]⟩ : Space 3)) → R.ρ a = R.ρ b) :
    let I := R.inertiaTensorAbout R.centerOfMass
    I 0 1 = 0 ∧ I 1 2 = 0 ∧
    I = !![I 0 0, 0, I 0 2; 0, I 1 1, 0; I 0 2, 0, I 2 2] := by
  intro I
  have hc1 : R.centerOfMass 1 = 0 := centerOfMass_one_eq_zero R hmass
  have h01 : I 0 1 = 0 := by
    let a : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯ :=
      Space.cmap (fun y : Space 3 =>
        (if (0 : Fin 3) = 1 then (1 : ℝ) else 0) *
          ∑ k : Fin 3, (y k - R.centerOfMass k) ^ 2 -
        (y 0 - R.centerOfMass 0) * (y 1 - R.centerOfMass 1)) (by fun_prop)
    have hneg : R.ρ a = R.ρ (-a) := by
      refine hmass a (-a) fun y => ?_
      simp [a, Space.cmap_apply, hc1]
    rw [map_neg] at hneg
    have h0 : R.ρ a = 0 := by linarith
    exact h0
  have h12 : I 1 2 = 0 := by
    let a : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯ :=
      Space.cmap (fun y : Space 3 =>
        (if (1 : Fin 3) = 2 then (1 : ℝ) else 0) *
          ∑ k : Fin 3, (y k - R.centerOfMass k) ^ 2 -
        (y 1 - R.centerOfMass 1) * (y 2 - R.centerOfMass 2)) (by fun_prop)
    have hneg : R.ρ a = R.ρ (-a) := by
      refine hmass a (-a) fun y => ?_
      simp [a, Space.cmap_apply, hc1]
    rw [map_neg] at hneg
    have h0 : R.ρ a = 0 := by linarith
    exact h0
  have hmat : I = !![I 0 0, 0, I 0 2; 0, I 1 1, 0; I 0 2, 0, I 2 2] := by
    have h10 : I 1 0 = 0 :=
      (RigidBody.inertiaTensorAbout_symmetric R R.centerOfMass 1 0).trans h01
    have h21 : I 2 1 = 0 :=
      (RigidBody.inertiaTensorAbout_symmetric R R.centerOfMass 2 1).trans h12
    have h20 : I 2 0 = I 0 2 := RigidBody.inertiaTensorAbout_symmetric R R.centerOfMass 2 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h12, h10, h21, h20]
  exact ⟨h01, h12, hmat⟩

/-! ### Equivariance of fderiv under continuous linear symmetries -/

private lemma fderiv_equivariant {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {z₀ : E} (hz₀ : z₀ ∈ U)
    (S : E →L[ℝ] E) (M : F →L[ℝ] F) (hS_fix : S z₀ = z₀)
    {φ : E → F} (hφ : DifferentiableAt ℝ φ z₀)
    (heq : ∀ z ∈ U, φ (S z) = M (φ z)) :
    (fderiv ℝ φ z₀).comp S = M.comp (fderiv ℝ φ z₀) := by
  have h1 : HasFDerivAt (fun z => φ (S z)) ((fderiv ℝ φ z₀).comp S) z₀ := by
    have hφ' : HasFDerivAt φ (fderiv ℝ φ z₀) (S z₀) := by
      rw [hS_fix]; exact hφ.hasFDerivAt
    exact hφ'.comp z₀ S.hasFDerivAt
  have h2 : HasFDerivAt (fun z => M (φ z)) (M.comp (fderiv ℝ φ z₀)) z₀ :=
    M.hasFDerivAt.comp z₀ hφ.hasFDerivAt
  have hev : (fun z => φ (S z)) =ᶠ[nhds z₀] (fun z => M (φ z)) :=
    Filter.eventually_of_mem (hU.mem_nhds hz₀) heq
  exact (h1.congr_of_eventuallyEq hev.symm).unique h2

/-! ### Main Theorem -/

/-- A symmetric trim of a rigid aircraft decouples its longitudinal and lateral-directional
linearized dynamics. The state order is `(u, w, q, θ, v, p, r, φ)` and the control order is
`(elevator, throttle, aileron, rudder)`, in body axes with `x` forward, `y` right and `z` down.
Force components are `(X, Y, Z)`; moment components are `(L, M, N)`, so reflection acts on
moments and angular velocity as axial vectors.

The body-fixed mass functional is reflection-invariant. On an open, reflection-invariant domain the
force and moment maps are differentiable and transform respectively as `(X,-Y,Z)` and `(-L,M,-N)`.
Mass and gravitational acceleration are positive, inertia about the centre of mass is positive
definite, and `cos θ ≠ 0` throughout the domain. At each domain point `hbody` supplies a motion of
the same body whose orientation and centre-of-mass coordinates are twice continuously differentiable
at time zero. There it satisfies the six-degree-of-freedom body equations with the specified body
velocity, angular velocity and body-frame gravity; the derivatives of the two velocities agree with
the corresponding components of `f`. The attitude components obey the roll/pitch kinematics in
`hattitude`. The trim lies in the domain, `v = p = r = φ = 0`, aileron and rudder are zero, `f = 0`,
and `f` is differentiable there.

The state Jacobian `A` and input Jacobian `B` have zero cross-subsystem blocks, and the first
force and moment derivatives have the same split. The inertia tensor has zero `xy` and `yz`
entries; its `xz` entry is unrestricted and enters only the roll/yaw block. These are first-order
claims and impose no independence on higher-order terms.

Source: D. A. Caughey, *Dynamical Equations for Flight Vehicles*, Cornell MAE 5070, Chapter 4,
§§4.1–4.3, equations (4.25)–(4.28) and (4.31)–(4.32), for the symmetry-plane inertia identities and
the longitudinal/lateral small-perturbation equations in stability axes. The notes do not state the
abstract field-realisation theorem. <https://courses.cit.cornell.edu/mae5070/DynamicEquations.pdf>

Source: J. How, *16.61 Aerospace Dynamics*, MIT OpenCourseWare (2003), Lecture AC-3, slides AC 3–2
and AC 3–3, for the lateral state, input matrices and modes, not a proof of the full reflection
theorem. <https://ocw.mit.edu/courses/16-61-aerospace-dynamics-spring-2003/1f0a14b69fb824f3892ddb008b037b80_lecture18.pdf> -/
public theorem symmetricTrim_decoupling
    (R : RigidBody 3) (hm : 0 < R.mass)
    (hI : (R.inertiaTensorAbout R.centerOfMass).PosDef)
    (hmass : ∀ a b : C^⊤⟮𝓘(ℝ, Space 3), Space 3; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ y : Space 3, a y = b (⟨![y 0, -y 1, y 2]⟩ : Space 3)) → R.ρ a = R.ρ b)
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
    (g : ℝ) (hg : 0 < g)
    (f : ((Fin 8 → ℝ) × (Fin 4 → ℝ)) → Fin 8 → ℝ)
    (hbody : ∀ z ∈ U, ∃ N : RigidBodyMotion 3,
      N.toRigidBody = R ∧
      (∀ i j, ContDiffAt ℝ 2 (fun t => (N.orientation t).1 i j) (0 : Time)) ∧
      (∀ j, ContDiffAt ℝ 2 (fun t => N.comTrajectory t j) (0 : Time)) ∧
      Mechanics.FlightPlant.bodyVelocity N 0 = ![z.1 0, z.1 4, z.1 1] ∧
      N.bodyAngularVelocity 0 = ![z.1 5, z.1 2, z.1 6] ∧
      Units.EngineeringFrames.inertialToBodyVec (N.orientation 0) ![0, 0, g] =
        ![-g * Real.sin (z.1 3),
          g * Real.sin (z.1 7) * Real.cos (z.1 3),
          g * Real.cos (z.1 7) * Real.cos (z.1 3)] ∧
      HasDerivAt (fun t : ℝ => Mechanics.FlightPlant.bodyVelocity N ⟨t⟩)
        ![(f z) 0, (f z) 4, (f z) 1] 0 ∧
      HasDerivAt (fun t : ℝ => N.bodyAngularVelocity ⟨t⟩) ![(f z) 5, (f z) 2, (f z) 6] 0 ∧
      Mechanics.FlightPlant.SixDofBodyEquations N ![0, 0, g] (F z) (T z) 0)
    (hattitude : ∀ z ∈ U,
      (f z) 3 = z.1 2 * Real.cos (z.1 7) - z.1 6 * Real.sin (z.1 7) ∧
      (f z) 7 = z.1 5 +
        (z.1 2 * Real.sin (z.1 7) + z.1 6 * Real.cos (z.1 7)) * Real.tan (z.1 3))
    (x₀ : Fin 8 → ℝ) (c₀ : Fin 4 → ℝ) (hvalid : (x₀, c₀) ∈ U)
    (hstate : ∀ i : Fin 8, 4 ≤ i.val → x₀ i = 0)
    (hcontrol : ∀ j : Fin 4, 2 ≤ j.val → c₀ j = 0)
    (htrim : f (x₀, c₀) = 0) (hf : DifferentiableAt ℝ f (x₀, c₀)) :
    let A : Matrix (Fin 8) (Fin 8) ℝ :=
      fun i j => (fderiv ℝ f (x₀, c₀) (Pi.single j 1, 0)) i
    let B : Matrix (Fin 8) (Fin 4) ℝ :=
      fun i j => (fderiv ℝ f (x₀, c₀) (0, Pi.single j 1)) i
    let I := R.inertiaTensorAbout R.centerOfMass
    (∀ i j : Fin 8, ((i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4)) → A i j = 0) ∧
    (∀ (i : Fin 8) (j : Fin 4),
      ((i.val < 4 ∧ 2 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 2)) → B i j = 0) ∧
    (∀ (dx : Fin 8 → ℝ) (dc : Fin 4 → ℝ),
      (∀ i : Fin 8, i.val < 4 → dx i = 0) →
      (∀ j : Fin 4, j.val < 2 → dc j = 0) →
      (fderiv ℝ F (x₀, c₀) (dx, dc)) 0 = 0 ∧
      (fderiv ℝ F (x₀, c₀) (dx, dc)) 2 = 0 ∧
      (fderiv ℝ T (x₀, c₀) (dx, dc)) 1 = 0) ∧
    (∀ (dx : Fin 8 → ℝ) (dc : Fin 4 → ℝ),
      (∀ i : Fin 8, 4 ≤ i.val → dx i = 0) →
      (∀ j : Fin 4, 2 ≤ j.val → dc j = 0) →
      (fderiv ℝ F (x₀, c₀) (dx, dc)) 1 = 0 ∧
      (fderiv ℝ T (x₀, c₀) (dx, dc)) 0 = 0 ∧
      (fderiv ℝ T (x₀, c₀) (dx, dc)) 2 = 0) ∧
    I 0 1 = 0 ∧ I 1 2 = 0 ∧
    I = !![I 0 0, 0, I 0 2; 0, I 1 1, 0; I 0 2, 0, I 2 2] := by
  intro A B I
  have _ := hm
  have _ := hg
  have _ := htrim
  have _ := hchart
  obtain ⟨hI01, hI12, hImat⟩ := inertiaTensorAbout_symm_entries R hmass
  have hS_fix : stateControlReflectionCLM (x₀, c₀) = (x₀, c₀) := by
    apply Prod.ext
    · ext i
      simp only [stateControlReflectionCLM_apply, flightSplitReflection_apply]
      split_ifs with hi
      · rfl
      · rw [hstate i (Nat.le_of_not_lt hi), neg_zero]
    · ext j
      simp only [stateControlReflectionCLM_apply, flightSplitReflection_apply]
      split_ifs with hj
      · rfl
      · rw [hcontrol j (Nat.le_of_not_lt hj), neg_zero]
  have hF_eq : (fderiv ℝ F (x₀, c₀)).comp stateControlReflectionCLM =
      forceReflectionCLM.comp (fderiv ℝ F (x₀, c₀)) :=
    fderiv_equivariant hU hvalid stateControlReflectionCLM forceReflectionCLM hS_fix
      (hF.differentiableAt (hU.mem_nhds hvalid)) fun z hz => by
        rw [stateControlReflectionCLM_apply, forceReflectionCLM_apply, hforce z hz]
  have hT_eq : (fderiv ℝ T (x₀, c₀)).comp stateControlReflectionCLM =
      momentReflectionCLM.comp (fderiv ℝ T (x₀, c₀)) :=
    fderiv_equivariant hU hvalid stateControlReflectionCLM momentReflectionCLM hS_fix
      (hT.differentiableAt (hU.mem_nhds hvalid)) fun z hz => by
        rw [stateControlReflectionCLM_apply, momentReflectionCLM_apply, hmoment z hz]
  -- Equivariance of the 8-dimensional state vector field f on U
  have hf_equiv : ∀ z ∈ U, f (stateControlReflectionCLM z) = flightSplitReflection 4 (f z) := by
    intro z hz
    set Sz := stateControlReflectionCLM z
    have hSz : Sz ∈ U := hreflect z hz
    -- Extract the 6-DOF algebraic equations at z and Sz
    have heq_of : ∀ w ∈ U,
        ![(f w) 0, (f w) 4, (f w) 1] =
          R.mass⁻¹ • F w +
            ![-g * Real.sin (w.1 3),
              g * Real.sin (w.1 7) * Real.cos (w.1 3),
              g * Real.cos (w.1 7) * Real.cos (w.1 3)] -
            ![w.1 5, w.1 2, w.1 6] ⨯₃ ![w.1 0, w.1 4, w.1 1] ∧
        I *ᵥ ![(f w) 5, (f w) 2, (f w) 6] +
          ![w.1 5, w.1 2, w.1 6] ⨯₃ (I *ᵥ ![w.1 5, w.1 2, w.1 6]) = T w := by
      intro w hw
      obtain ⟨N, hNR, _, _, hv, hω, hgrav, hdv, hdω, h6⟩ := hbody w hw
      have hdv' : Time.deriv (Mechanics.FlightPlant.bodyVelocity N) 0 =
          ![(f w) 0, (f w) 4, (f w) 1] :=
        Time.deriv_comp_toRealCLE_of_hasDerivAt
          (fun t : ℝ => Mechanics.FlightPlant.bodyVelocity N ⟨t⟩) 0 _ (by simpa using hdv)
      have hdω' : Time.deriv N.bodyAngularVelocity 0 = ![(f w) 5, (f w) 2, (f w) 6] :=
        Time.deriv_comp_toRealCLE_of_hasDerivAt
          (fun t : ℝ => N.bodyAngularVelocity ⟨t⟩) 0 _ (by simpa using hdω)
      rcases h6 with ⟨htrans, hrot⟩
      rw [hdv', hv, hω, hgrav] at htrans
      rw [hdω', hω] at hrot
      have hmass_eq : N.mass = R.mass := congrArg RigidBody.mass hNR
      have hI_eq : N.inertiaTensorAbout N.centerOfMass = I := by
        show N.toRigidBody.inertiaTensorAbout N.toRigidBody.centerOfMass = I
        rw [hNR]
      rw [hmass_eq] at htrans
      rw [hI_eq] at hrot
      exact ⟨htrans, hrot⟩
    obtain ⟨htrans_z, hrot_z⟩ := heq_of z hz
    obtain ⟨htrans_Sz, hrot_Sz⟩ := heq_of Sz hSz
    -- Coordinates of Sz
    have hSz1 : ∀ i : Fin 8, Sz.1 i = if i.val < 4 then z.1 i else -z.1 i :=
      fun i => flightSplitReflection_apply 4 z.1 i
    -- Translational components (0, 4, 1)
    have htrans_rel : ![(f Sz) 0, (f Sz) 4, (f Sz) 1] = ![(f z) 0, -(f z) 4, (f z) 1] := by
      have hfz0 : (f z) 0 = (R.mass⁻¹ • F z +
            ![-g * Real.sin (z.1 3),
              g * Real.sin (z.1 7) * Real.cos (z.1 3),
              g * Real.cos (z.1 7) * Real.cos (z.1 3)] -
            ![z.1 5, z.1 2, z.1 6] ⨯₃ ![z.1 0, z.1 4, z.1 1]) 0 := congrFun htrans_z 0
      have hfz4 : (f z) 4 = (R.mass⁻¹ • F z +
            ![-g * Real.sin (z.1 3),
              g * Real.sin (z.1 7) * Real.cos (z.1 3),
              g * Real.cos (z.1 7) * Real.cos (z.1 3)] -
            ![z.1 5, z.1 2, z.1 6] ⨯₃ ![z.1 0, z.1 4, z.1 1]) 1 := congrFun htrans_z 1
      have hfz1 : (f z) 1 = (R.mass⁻¹ • F z +
            ![-g * Real.sin (z.1 3),
              g * Real.sin (z.1 7) * Real.cos (z.1 3),
              g * Real.cos (z.1 7) * Real.cos (z.1 3)] -
            ![z.1 5, z.1 2, z.1 6] ⨯₃ ![z.1 0, z.1 4, z.1 1]) 2 := congrFun htrans_z 2
      have hFSz : F Sz = ![(F z) 0, -(F z) 1, (F z) 2] := hforce z hz
      rw [htrans_Sz, hFSz, hfz0, hfz4, hfz1]
      ext i
      fin_cases i
      · simp [hSz1, crossProduct, Matrix.vecHead, Matrix.vecTail, Real.sin_neg, Real.cos_neg]
      · simp [hSz1, crossProduct, Matrix.vecHead, Matrix.vecTail, Real.sin_neg, Real.cos_neg]
        ring
      · simp [hSz1, crossProduct, Matrix.vecHead, Matrix.vecTail, Real.sin_neg, Real.cos_neg]
    -- Rotational components (5, 2, 6) via invertibility of I (PosDef)
    have hrot_rel : ![(f Sz) 5, (f Sz) 2, (f Sz) 6] = ![-(f z) 5, (f z) 2, -(f z) 6] := by
      have hI_mul : I *ᵥ ![(f Sz) 5, (f Sz) 2, (f Sz) 6] =
          I *ᵥ ![-(f z) 5, (f z) 2, -(f z) 6] := by
        have h1 : I *ᵥ ![(f Sz) 5, (f Sz) 2, (f Sz) 6] =
            T Sz - ![Sz.1 5, Sz.1 2, Sz.1 6] ⨯₃ (I *ᵥ ![Sz.1 5, Sz.1 2, Sz.1 6]) :=
          eq_sub_of_add_eq hrot_Sz
        have h2 : I *ᵥ ![(f z) 5, (f z) 2, (f z) 6] =
            T z - ![z.1 5, z.1 2, z.1 6] ⨯₃ (I *ᵥ ![z.1 5, z.1 2, z.1 6]) :=
          eq_sub_of_add_eq hrot_z
        have hM_I : ∀ v : Fin 3 → ℝ,
            I *ᵥ ![-v 0, v 1, -v 2] = ![-(I *ᵥ v) 0, (I *ᵥ v) 1, -(I *ᵥ v) 2] := by
          intro v
          dsimp only [I]
          rw [hImat]
          ext i
          fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
        have hTSz : T Sz = ![-(T z) 0, (T z) 1, -(T z) 2] := hmoment z hz
        have hM_I_z := hM_I ![(f z) 5, (f z) 2, (f z) 6]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hM_I_z
        rw [h1, hTSz, hM_I_z, h2]
        dsimp only [I]
        rw [hImat]
        ext i
        fin_cases i <;>
          (simp [hSz1, crossProduct]; ring)
      have hdiff0 :
          I *ᵥ (![(f Sz) 5, (f Sz) 2, (f Sz) 6] - ![-(f z) 5, (f z) 2, -(f z) 6]) = 0 := by
        rw [Matrix.mulVec_sub, hI_mul, sub_self]
      have hzero : ![(f Sz) 5, (f Sz) 2, (f Sz) 6] - ![-(f z) 5, (f z) 2, -(f z) 6] = 0 := by
        by_contra hne
        have hpos := hI.dotProduct_mulVec_pos hne
        simp only [I] at hdiff0
        simp only [hdiff0, dotProduct_zero] at hpos
        exact lt_irrefl 0 hpos
      exact sub_eq_zero.mp hzero
    -- Attitude components (3, 7)
    obtain ⟨hatt3_z, hatt7_z⟩ := hattitude z hz
    obtain ⟨hatt3_Sz, hatt7_Sz⟩ := hattitude Sz hSz
    have hf0 : (f Sz) 0 = (f z) 0 := congrFun htrans_rel 0
    have hf4 : (f Sz) 4 = -(f z) 4 := congrFun htrans_rel 1
    have hf1 : (f Sz) 1 = (f z) 1 := congrFun htrans_rel 2
    have hf5 : (f Sz) 5 = -(f z) 5 := congrFun hrot_rel 0
    have hf2 : (f Sz) 2 = (f z) 2 := congrFun hrot_rel 1
    have hf6 : (f Sz) 6 = -(f z) 6 := congrFun hrot_rel 2
    have hf3 : (f Sz) 3 = (f z) 3 := by
      rw [hatt3_Sz, hatt3_z]
      simp [hSz1, Real.sin_neg, Real.cos_neg]
    have hf7 : (f Sz) 7 = -(f z) 7 := by
      rw [hatt7_Sz, hatt7_z]
      simp [hSz1, Real.sin_neg, Real.cos_neg]
      ring
    ext i
    rw [flightSplitReflection_apply]
    fin_cases i <;> simp [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]
  -- Differentiate the equivariance of f at (x₀, c₀)
  have hf_deriv_eq : (fderiv ℝ f (x₀, c₀)).comp stateControlReflectionCLM =
      (flightSplitReflectionCLM 4).comp (fderiv ℝ f (x₀, c₀)) :=
    fderiv_equivariant hU hvalid stateControlReflectionCLM (flightSplitReflectionCLM 4)
      hS_fix hf hf_equiv
  -- Assemble all 7 conjuncts
  refine ⟨?_, ?_, ?_, ?_, hI01, hI12, hImat⟩
  · -- Cross-blocks of state Jacobian A
    intro i j hij
    have hcomp := congrFun (ContinuousLinearMap.ext_iff.mp hf_deriv_eq (Pi.single j 1, 0)) i
    simp only [ContinuousLinearMap.comp_apply, stateControlReflectionCLM_apply,
      flightSplitReflectionCLM_apply] at hcomp
    have hSj : flightSplitReflection 4 (Pi.single j (1 : ℝ)) =
        if j.val < 4 then Pi.single j 1 else -(Pi.single j 1) := by
      ext k
      rw [flightSplitReflection_apply]
      by_cases hkj : k = j
      · subst hkj; split_ifs <;> simp
      · split_ifs <;> simp [Pi.single_eq_of_ne hkj]
    have hS0 : flightSplitReflection 2 (0 : Fin 4 → ℝ) = 0 := by
      ext k; rw [flightSplitReflection_apply]; simp
    rw [hSj, hS0, flightSplitReflection_apply] at hcomp
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hj' : ¬ j.val < 4 := Nat.not_lt.mpr hj
      simp only [hj', hi, ↓reduceIte] at hcomp
      have hneg : (-(Pi.single j (1 : ℝ) : Fin 8 → ℝ), (0 : Fin 4 → ℝ)) =
          -((Pi.single j (1 : ℝ) : Fin 8 → ℝ), (0 : Fin 4 → ℝ)) := by
        apply Prod.ext <;> simp
      rw [hneg, map_neg, Pi.neg_apply] at hcomp
      linarith
    · have hi' : ¬ i.val < 4 := Nat.not_lt.mpr hi
      simp only [hj, hi', ↓reduceIte] at hcomp
      linarith
  · -- Cross-blocks of input Jacobian B
    intro i j hij
    have hcomp := congrFun (ContinuousLinearMap.ext_iff.mp hf_deriv_eq (0, Pi.single j 1)) i
    simp only [ContinuousLinearMap.comp_apply, stateControlReflectionCLM_apply,
      flightSplitReflectionCLM_apply] at hcomp
    have hSj : flightSplitReflection 2 (Pi.single j (1 : ℝ)) =
        if j.val < 2 then Pi.single j 1 else -(Pi.single j 1) := by
      ext k
      rw [flightSplitReflection_apply]
      by_cases hkj : k = j
      · subst hkj; split_ifs <;> simp
      · split_ifs <;> simp [Pi.single_eq_of_ne hkj]
    have hS0 : flightSplitReflection 4 (0 : Fin 8 → ℝ) = 0 := by
      ext k; rw [flightSplitReflection_apply]; simp
    rw [hS0, hSj, flightSplitReflection_apply] at hcomp
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hj' : ¬ j.val < 2 := Nat.not_lt.mpr hj
      simp only [hj', hi, ↓reduceIte] at hcomp
      have hneg : ((0 : Fin 8 → ℝ), -(Pi.single j (1 : ℝ) : Fin 4 → ℝ)) =
          -((0 : Fin 8 → ℝ), (Pi.single j (1 : ℝ) : Fin 4 → ℝ)) := by
        apply Prod.ext <;> simp
      rw [hneg, map_neg, Pi.neg_apply] at hcomp
      linarith
    · have hi' : ¬ i.val < 4 := Nat.not_lt.mpr hi
      simp only [hj, hi', ↓reduceIte] at hcomp
      linarith
  · -- Lateral perturbation annihilates longitudinal force/moment derivatives
    intro dx dc hdx hdc
    have hS_neg : stateControlReflectionCLM (dx, dc) = -(dx, dc) := by
      apply Prod.ext
      · ext i
        simp only [stateControlReflectionCLM_apply, flightSplitReflection_apply]
        split_ifs with hi
        · simp [hdx i hi]
        · rfl
      · ext j
        simp only [stateControlReflectionCLM_apply, flightSplitReflection_apply]
        split_ifs with hj
        · simp [hdc j hj]
        · rfl
    have hF_v := ContinuousLinearMap.ext_iff.mp hF_eq (dx, dc)
    have hT_v := ContinuousLinearMap.ext_iff.mp hT_eq (dx, dc)
    simp only [ContinuousLinearMap.comp_apply, hS_neg, map_neg, forceReflectionCLM_apply,
      momentReflectionCLM_apply] at hF_v hT_v
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun hF_v 0; simp at h0; linarith
    · have h2 := congrFun hF_v 2; simp at h2; linarith
    · have h1 := congrFun hT_v 1; simp at h1; linarith
  · -- Longitudinal perturbation annihilates lateral force/moment derivatives
    intro dx dc hdx hdc
    have hS_pos : stateControlReflectionCLM (dx, dc) = (dx, dc) := by
      apply Prod.ext
      · ext i
        simp only [stateControlReflectionCLM_apply, flightSplitReflection_apply]
        split_ifs with hi
        · rfl
        · simp [hdx i (Nat.le_of_not_lt hi)]
      · ext j
        simp only [stateControlReflectionCLM_apply, flightSplitReflection_apply]
        split_ifs with hj
        · rfl
        · simp [hdc j (Nat.le_of_not_lt hj)]
    have hF_v := ContinuousLinearMap.ext_iff.mp hF_eq (dx, dc)
    have hT_v := ContinuousLinearMap.ext_iff.mp hT_eq (dx, dc)
    simp only [ContinuousLinearMap.comp_apply, hS_pos, forceReflectionCLM_apply,
      momentReflectionCLM_apply] at hF_v hT_v
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrFun hF_v 1; simp at h1; linarith
    · have h0 := congrFun hT_v 0; simp at h0; linarith
    · have h2 := congrFun hT_v 2; simp at h2; linarith

end WantedExt.Physics
