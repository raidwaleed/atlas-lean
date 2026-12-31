/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Uniqueness for mixed saddle-point equations

The constraints given by a bounded bilinear form `b` restrict differences of two trial
vectors to the kernel of `v ↦ b v`. Injectivity of `a` restricted to this kernel determines
the trial vector, and injectivity of the flipped form `b` then determines the multiplier. The
positive inf–sup lower bounds of the Babuška–Brezzi theory (Guermond, Theorems 30.1–30.2) imply
both injectivity conditions, so uniqueness under those bounds is a special case.

## References

* J.-L. Guermond, *Math 661: Well-posedness and saddle point problems*, Chapter 30,
  §30.2, Theorems 30.1–30.2.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The form `a` restricted in both arguments to the kernel of `v ↦ b v`. Here `b v` is
zero exactly when `b v q = 0` for every multiplier test vector `q`. -/
noncomputable def kernelForm (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    LinearMap.ker b.toLinearMap →L[ℝ] LinearMap.ker b.toLinearMap →L[ℝ] ℝ :=
  ((a.domRestrict (LinearMap.ker b.toLinearMap)).flip.domRestrict
    (LinearMap.ker b.toLinearMap)).flip

/-- Evaluating the kernel restriction evaluates `a` on the underlying trial vectors. -/
@[simp] theorem kernelForm_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (v w : LinearMap.ker b.toLinearMap) : kernelForm a b v w = a (v : V) (w : V) := rfl

/-- The pair `(u, p)` satisfies `a u w + b w p = f w` for all trial test vectors `w`,
    and `b u q = g q` for all multiplier test vectors `q`. -/
def IsSolution (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ) (u : V) (p : Q) : Prop :=
  (∀ w : V, a u w + b w p = f w) ∧ ∀ q : Q, b u q = g q

/-- Injectivity of `a` restricted to the constraint kernel (`v ↦ kernelForm a b v`) and of the
flipped form `b` (`p ↦ b.flip p`) imply uniqueness of both coordinates of a mixed saddle-point
solution. Positive inf–sup lower bounds `α * ‖v‖ ≤ ‖kernelForm a b v‖` and
`β * ‖p‖ ≤ ‖b.flip p‖` imply these injectivity conditions, so uniqueness under the
Babuška–Brezzi bounds is a special case. Neither completeness nor right nondegeneracy of the
kernel restriction is needed for uniqueness. -/
theorem eq_of_isSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (ha : ∀ v : LinearMap.ker b.toLinearMap, kernelForm a b v = 0 → v = 0)
    (hb : ∀ p : Q, b.flip p = 0 → p = 0)
    {f : V →L[ℝ] ℝ} {g : Q →L[ℝ] ℝ} {u v : V} {p q : Q}
    (hu : IsSolution a b f g u p) (hv : IsSolution a b f g v q) : (u, p) = (v, q) := by
  let x : LinearMap.ker b.toLinearMap := ⟨u - v, by
    change b (u - v) = 0
    ext z
    simp only [map_sub, sub_apply, zero_apply, hu.2 z, hv.2 z, sub_self]⟩
  have hx : kernelForm a b x = 0 := by
    ext z
    have hz : b (z : V) = 0 := z.property
    have hu' := hu.1 (z : V)
    have hv' := hv.1 (z : V)
    rw [hz, zero_apply, add_zero] at hu' hv'
    simp only [kernelForm_apply, zero_apply]
    change a (u - v) (z : V) = 0
    simp only [map_sub, sub_apply, hu', hv', sub_self]
  have huv : u = v := sub_eq_zero.mp (congrArg Subtype.val (ha x hx))
  have hpq : b.flip (p - q) = 0 := by
    ext w
    have hu' := hu.1 w
    rw [huv] at hu'
    simp only [map_sub, sub_apply, ContinuousLinearMap.flip_apply, zero_apply]
    exact sub_eq_zero.mpr (add_left_cancel (hu'.trans (hv.1 w).symm))
  exact Prod.ext huv (sub_eq_zero.mp (hb _ hpq))

end MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
