/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltTopology
public import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
public import MathlibExt.AlgebraicGeometry.HuberPairPerfectCore

/-!
# The Tate ring of the tilt of a Witt model

The integral identification extends by inverting the parameter. In the coefficient
topology the denominator charts identify with open subsets of the given Tate ring.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal

open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open IntegralTiltModels TopologicalSpace
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime]

/-- The power-bounded subring of a perfectoid pair of characteristic p is perfect. -/
scoped instance perfectPowerbounded (C : CharPPerfectoidPair p) : PerfectRing C.powerbounded p := by
  have := C.perfectRing
  constructor
  constructor
  · intro a b h
    exact Subtype.ext (injective_frobenius C.ring p (congrArg Subtype.val h))
  · intro a
    obtain ⟨x, hx⟩ := surjective_frobenius C.ring p (a : C.ring)
    change x ^ p = (a : C.ring) at hx
    have hb : x ^ p ∈ C.powerbounded := hx.symm ▸ a.2
    exact ⟨⟨x, HuberPair.mem_powerbounded_of_pow_mem hp.out.pos hb⟩, Subtype.ext hx⟩

/-- A perfect integral model on the power-bounded ring with the prescribed plus subring
and a parameter that becomes a topologically nilpotent unit. -/
structure Presentation (C : CharPPerfectoidPair p) where
  /-- A perfect Witt model on the ring of power-bounded elements of $C$. -/
  model : PerfectModel p C.powerbounded
  /-- The model parameter is a unit in the Tate ring of $C$. -/
  unit : IsUnit (model.ϖ : C.ring)
  /-- The model parameter is topologically nilpotent in the Tate ring of $C$. -/
  nilpotent : IsTopologicallyNilpotent (model.ϖ : C.ring)
  /-- A power-bounded element belongs to the model's plus ring exactly when it belongs to
  the plus ring of $C$. -/
  plus : ∀ a : C.powerbounded, a ∈ model.plus ↔ (a : C.ring) ∈ C.plus

namespace Presentation

variable {C : CharPPerfectoidPair p} (P : Presentation C)
  [D : IntegralInput p P.model.perfectoid]
  (hr : P.model.tiltEquiv P.model.ϖ = rootElement p P.model.perfectoid)

include hr in
private theorem map_powers : (Submonoid.powers (rootElement p P.model.perfectoid)).map
    P.model.tiltEquiv.symm.toMonoidHom = Submonoid.powers P.model.ϖ := by
  rw [Submonoid.map_powers, ← hr]
  exact congrArg Submonoid.powers (P.model.tiltEquiv.symm_apply_apply _)

/-- Inverting the distinguished denominator recovers the characteristic-p ring when the
integral identification sends the parameter to the prescribed system of roots. -/
@[no_expose] def tateEquiv (hr : P.model.tiltEquiv P.model.ϖ = rootElement p P.model.perfectoid) :
    TateRing p P.model.perfectoid ≃+* C.ring :=
  have := HuberPair.isLocalization_powerbounded P.model.ϖ P.unit P.nilpotent
  IsLocalization.ringEquivOfRingEquiv _ _ _ (P.map_powers hr)

private theorem tateEquiv_apply (a : IntegralRing p P.model.perfectoid) :
    P.tateEquiv hr (algebraMap _ _ a) = (P.model.tiltEquiv.symm a : C.ring) := by
  have := HuberPair.isLocalization_powerbounded P.model.ϖ P.unit P.nilpotent
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := TateRing p P.model.perfectoid)
    (Q := C.ring) (P.map_powers hr) a

private theorem tateEquiv_chart (n : ℕ) (a : IntegralRing p P.model.perfectoid) :
    P.tateEquiv hr (denominatorChart p P.model.perfectoid ⟨n, a⟩) =
      (P.tateEquiv hr (IsLocalization.Away.invSelf (rootElement p P.model.perfectoid))) ^ n *
        (P.model.tiltEquiv.symm a : C.ring) := by
  rw [denominatorChart, map_mul, map_pow, P.tateEquiv_apply, mul_comm]

/-- Suppose the integral identification for the chosen integral input on the Witt untilt of
$C$ sends the model parameter to the prescribed root element. The Tate ring isomorphism
from the tilt with its denominator chart topology to the Tate ring of $C$ is continuous. -/
theorem continuous_tate :
    Continuous[tateTopology p P.model.perfectoid, inferInstance] (P.tateEquiv hr) := by
  let := integralTopology p P.model.perfectoid
  rw [tateTopology, continuous_coinduced_dom, continuous_sigma_iff]
  intro n
  simp only [Function.comp_apply, P.tateEquiv_chart]
  exact (continuous_const_mul _).comp (continuous_subtype_val.comp
    (P.model.continuous_fromTilt (isAdic_powerbounded _ P.unit P.nilpotent)))

private theorem chart_surjective : Function.Surjective (denominatorChart p P.model.perfectoid) := by
  intro x
  let t := rootElement p P.model.perfectoid
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t x
  refine ⟨⟨n, a⟩, ?_⟩
  change algebraMap _ _ a * IsLocalization.Away.invSelf t ^ n = x
  rw [← ha, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

/-- Suppose the integral identification for the chosen integral input on the Witt untilt of
$C$ sends the model parameter to the prescribed root element. The inverse Tate isomorphism
is continuous from the Tate ring of $C$ to the tilt with its denominator chart topology. -/
theorem continuous_tate_symm :
    Continuous[inferInstance, tateTopology p P.model.perfectoid] (P.tateEquiv hr).symm := by
  let := integralTopology p P.model.perfectoid
  let e := P.tateEquiv hr
  let f := denominatorChart p P.model.perfectoid
  have hopen : IsOpenMap (e ∘ f) := by
    rw [isOpenMap_sigma]
    intro n
    let t := rootElement p P.model.perfectoid
    let q := e (IsLocalization.Away.invSelf t)
    have hq : IsUnit q := (isUnit_of_mul_isUnit_right
      (show IsUnit (algebraMap _ (TateRing p P.model.perfectoid) t *
        IsLocalization.Away.invSelf t) by
          rw [IsLocalization.Away.mul_invSelf]; exact isUnit_one)).map e
    have ho : IsOpenMap P.model.tiltEquiv.symm := IsOpenMap.of_inverse
      (P.model.continuous_toTilt (isAdic_powerbounded _ P.unit P.nilpotent))
      P.model.tiltEquiv.left_inv P.model.tiltEquiv.right_inv
    have hc : IsOpenMap (fun x : C.ring ↦ q ^ n * x) := (hq.pow n).isOpenMap_smul
    change IsOpenMap (fun a ↦ P.tateEquiv hr (denominatorChart p P.model.perfectoid ⟨n,a⟩))
    simp only [P.tateEquiv_chart]
    exact hc.comp ((HuberPair.isOpen_powerbounded C.toHuberPair).isOpenMap_subtype_val.comp ho)
  refine continuous_def.mpr fun s hs ↦ ?_
  have hs' : IsOpen (f ⁻¹' s) := isOpen_coinduced.mp hs
  have he := hopen _ hs'
  rw [Set.image_comp, Set.image_preimage_eq _ P.chart_surjective] at he
  rwa [show e.symm ⁻¹' s = e '' s from e.image_eq_preimage_symm s |>.symm]

/-- When the integral identification sends the parameter to the prescribed system of roots,
the tilt model has the original characteristic-p pair with exactly its given plus subring. -/
def tilt (hr : P.model.tiltEquiv P.model.ϖ = rootElement p P.model.perfectoid) :
    TiltModel p P.model.perfectoid where
  pair := C
  ringEquiv := P.tateEquiv hr
  continuous := P.continuous_tate hr
  continuous_inverse := P.continuous_tate_symm hr
  plus x := by
    constructor
    · intro hx
      let a : C.powerbounded := ⟨x, C.plus_bound hx⟩
      refine ⟨P.model.tiltEquiv a, ?_, ?_⟩
      · rw [P.tateEquiv_apply, RingEquiv.symm_apply_apply]
      · rw [show P.model.tiltEquiv a = P.model.toTilt a from rfl,
          P.model.sharp_toTilt]
        exact P.model.sh_mem_plus_iff.mpr ((P.plus a).mpr hx)
    · rintro ⟨a, rfl, ha⟩
      obtain ⟨b, rfl⟩ := P.model.tiltEquiv.surjective a
      rw [P.tateEquiv_apply, RingEquiv.symm_apply_apply]
      rw [show P.model.tiltEquiv b = P.model.toTilt b from rfl,
        P.model.sharp_toTilt] at ha
      exact (P.plus b).mp (P.model.sh_mem_plus_iff.mp ha)

/-- Suppose the integral identification for the chosen integral input on the Witt untilt of
$C$ sends the model parameter to the prescribed root element. For each power-bounded element
$a$ of $C$, the integral map of the reconstructed tilt sends the lift of $a$ to $a$ in the
Tate ring of $C$. -/
theorem integralMap_toTilt (a : C.powerbounded) :
    TiltModel.integralMap p P.model.perfectoid (P.tilt hr) (P.model.toTilt a) = (a : C.ring) := by
  change P.tateEquiv hr (algebraMap _ _ (P.model.tiltEquiv a)) = _
  rw [P.tateEquiv_apply, RingEquiv.symm_apply_apply]

end Presentation
end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal
