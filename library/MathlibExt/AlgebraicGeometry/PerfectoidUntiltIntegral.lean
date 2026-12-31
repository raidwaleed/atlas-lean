/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltPair

/-!
# Recovering the perfect ring from the integral untilt

The map to the inverse Frobenius limit uses the images of the Teichmüller representatives
modulo p. Its inverse identifies the prescribed compatible roots with those in the perfect ring.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.PerfectModel

open WittVector MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal
open IntegralTiltModels

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [CharP A p] [PerfectRing A p]
  (M : PerfectModel p A)

/-- Reduction of the sharp map modulo p is additive as well as multiplicative. -/
def reducedSharp : A →+* PerfectoidResidue p M.untilt where
  toFun a := Ideal.Quotient.mk _ (M.integralSharp a)
  map_one' := by rw [map_one, map_one]
  map_zero' := by
    rw [show M.integralSharp 0 = 0 from Subtype.ext M.sh_zero, map_zero]
  map_mul' a b := by rw [map_mul, map_mul]
  map_add' a b := by
    have h : (p : WittVector p A) ∣
        teichmuller p (a + b) - (teichmuller p a + teichmuller p b) := by
      rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]
      change constantCoeff (teichmuller p (a + b) -
        (teichmuller p a + teichmuller p b)) = (0 : A)
      rw [map_sub, map_add constantCoeff, constantCoeff_apply, constantCoeff_apply,
        constantCoeff_apply, teichmuller_coeff_zero, teichmuller_coeff_zero,
        teichmuller_coeff_zero, sub_self]
    have hh := map_dvd M.incEquiv (map_dvd (Untilt.mk M.ξ) h)
    rw [map_natCast, map_natCast, map_sub, map_add (Untilt.mk M.ξ), map_sub,
      map_add M.incEquiv] at hh
    rw [← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hh

variable [D : IntegralInput p M.perfectoid]

/-- The lift of the reduced sharp map to the inverse Frobenius limit. -/
def toTilt : A →+* IntegralRing p M.perfectoid :=
  Perfection.lift p A (ModP M.perfectoid.powerbounded p) M.reducedSharp

/-- The nth coordinate of the lift is the reduction of the sharp of the nth root. -/
theorem coeff_toTilt (a : A) (n : ℕ) : PreTilt.coeff n (M.toTilt a) =
    Ideal.Quotient.mk (Ideal.span {(p : M.untilt.powerbounded)}) (M.integralSharp (rt p a n)) := rfl

/-- For any integral input on the Witt untilt of $A$, the $n$th untilt root of the lift of
$a \in A$ is the integral sharp of the unique $p^n$th root of $a$ in $A$. -/
theorem untiltRoot_toTilt (a : A) (n : ℕ) :
    PreTilt.untiltRoot (M.toTilt a) n = M.integralSharp (rt p a n) := by
  change Perfection.teichmuller p (Ideal.span {(p : M.perfectoid.powerbounded)}) _ = _
  refine Perfection.teichmuller_spec fun m ↦ ⟨M.integralSharp (rt p a (n + m)), ?_, ?_⟩
  · change _ = PreTilt.coeff m _
    rw [PreTilt.coeff_iterate_frobeniusEquiv_symm, M.coeff_toTilt, add_comm n m]
    rfl
  · have eq : rt p a (n + m) ^ p ^ m = rt p a n := by
      rw [add_comm, rt, Function.iterate_add_apply]
      exact rt_pow _ _
    have eq' := (map_pow M.integralSharp (rt p a (n + m)) (p ^ m)).symm.trans
      (congrArg M.integralSharp eq)
    erw [eq']
    exact SModEq.refl _

/-- For any integral input on the Witt untilt of $A$, the sharp of the lift of $a \in A$
is the image of the Teichmüller representative of $a$ in the untilt's Tate ring. -/
theorem sharp_toTilt (a : A) : sharp p M.perfectoid (M.toTilt a) = M.sh a :=
  congrArg Subtype.val (M.untiltRoot_toTilt a 0)

/-- Given integral input on the Witt untilt of the perfect ring $A$, lifting the reduced
sharp map gives a ring isomorphism from $A$ to the integral tilt of that untilt. -/
def tiltEquiv : A ≃+* IntegralRing p M.perfectoid :=
  RingEquiv.ofBijective M.toTilt (by
    constructor
    · intro a b h
      refine M.eq_of_forall_sh_rt_eq fun n ↦ ?_
      have e := congrArg (fun c ↦ PreTilt.untiltRoot c n) h
      rw [M.untiltRoot_toTilt, M.untiltRoot_toTilt] at e
      exact congrArg Subtype.val e
    · intro c
      obtain ⟨a, ha⟩ := M.exists_sh_rt_eq (fun n ↦ (PreTilt.untiltRoot c n :
        M.perfectoid.powerbounded).val)
        (fun n ↦ (PreTilt.untiltRoot c n).2) (fun n ↦ by
          exact congrArg Subtype.val (PreTilt.untiltRoot_succ_pow c n))
      refine ⟨a, Perfection.ext fun n ↦ ?_⟩
      change PreTilt.coeff n (M.toTilt a) = PreTilt.coeff n c
      rw [M.coeff_toTilt, ← PreTilt.mk_untiltRoot c n]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (ha n)))

omit D in
/-- Suppose $p$ is zero or a unit in the Tate ring of the Witt untilt of $M$. For the
integral input `M.input h` supplied by this hypothesis, the lift of the parameter of $M$
is the denominator formed from the prescribed compatible roots. -/
theorem toTilt_parameter (h : (p : M.untilt.ring) = 0 ∨ IsUnit (p : M.untilt.ring)) :
    M.toTilt (D := M.input h) M.ϖ = rootElement p M.perfectoid (D := M.input h) := by
  let := M.input h
  exact Perfection.ext fun _ ↦ rfl

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.PerfectModel
