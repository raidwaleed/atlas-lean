/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltIntegral

/-!
# The coefficient topology on the integral tilt

The topology induced by the reductions of the compatible roots agrees with the adic
topology of the perfect ring, also when p vanishes in the untilt.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal

open WittVector MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open IntegralTiltModels TopologicalSpace Filter
open scoped Topology

/-- A topologically nilpotent unit defines the topology on the power-bounded ring. -/
theorem isAdic_powerbounded {C : HuberPair} (t : C.powerbounded) (hu : IsUnit (t : C.ring))
    (hn : IsTopologicallyNilpotent (t : C.ring)) : IsAdic (Ideal.span {t}) := by
  obtain ⟨u, hu⟩ := hu
  rw [isAdic_iff]
  constructor
  · intro n
    have he : (↑(Ideal.span {t} ^ n : Ideal C.powerbounded) : Set C.powerbounded) =
        (fun x : C.powerbounded ↦ (↑u⁻¹ : C.ring) ^ n * x) ⁻¹' (C.powerbounded : Set C.ring) := by
      ext x
      rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      change _ ↔ (↑u⁻¹ : C.ring) ^ n * x ∈ C.powerbounded
      constructor
      · rintro ⟨b, rfl⟩
        rw [Subring.coe_mul, Subring.coe_pow, ← hu, ← mul_assoc, ← mul_pow, Units.inv_mul,
          one_pow, one_mul]
        exact b.2
      · intro h
        refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
        change (x : C.ring) = (t : C.ring) ^ n * ((↑u⁻¹ : C.ring) ^ n * x)
        rw [← hu, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    rw [he]
    exact (HuberPair.isOpen_powerbounded C).preimage ((continuous_const_mul _).comp
      continuous_subtype_val)
  · intro s hs
    rw [nhds_subtype_eq_comap, mem_comap] at hs
    obtain ⟨V, hv, h⟩ := hs
    obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_subset hn (by simpa using hv)
    refine ⟨n, fun x hx ↦ h ?_⟩
    rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    obtain ⟨b, rfl⟩ := hx
    exact hn _ b.2

namespace PerfectModel

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [CharP A p] [PerfectRing A p]
  (M : PerfectModel p A) [D : IntegralInput p M.perfectoid]

omit D in
private theorem adic_untilt : IsAdic (Ideal.span {M.integralSharp M.ϖ}) :=
  isAdic_powerbounded _ (M.isUnit_inc_root 0) M.isTopologicallyNilpotent_inc_root_zero

variable [TopologicalSpace A] [IsTopologicalRing A] (hA : IsAdic (Ideal.span {M.ϖ}))

include hA in
private theorem continuous_coeff (n : ℕ) :
    Continuous ((PreTilt.coeff n).comp M.toTilt) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_def]
  intro s hs
  let q := Ideal.Quotient.mk (Ideal.span {(p : M.untilt.powerbounded)})
  have hq : Continuous q := (QuotientRing.isOpenQuotientMap_mk _).continuous
  have ht : q ⁻¹' s ∈ 𝓝 (0 : M.untilt.powerbounded) :=
    hq.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨m, hm⟩ := (isAdic_iff.mp M.adic_untilt).2 _ ht
  refine mem_of_superset (((isAdic_iff.mp hA).1 (m * p ^ n)).mem_nhds
    (Ideal.zero_mem _)) fun a ha ↦ ?_
  rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨b, rfl⟩ := ha
  change q (M.integralSharp (rt p (M.ϖ ^ (m * p ^ n) * b) n)) ∈ s
  apply hm
  rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    rt_mul, pow_mul, show rt p ((M.ϖ ^ m) ^ p ^ n) n = M.ϖ ^ m by
      apply (iterateFrobeniusEquiv A p n).injective
      rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, rt_pow], map_mul, map_pow]
  exact dvd_mul_right _ _

include hA in
/-- Give the perfect ring $A$ a topological ring structure with the adic topology defined by
the model parameter. For any integral input on the Witt untilt, the integral identification
from $A$ to the tilt is continuous for the coefficient topology on the tilt. -/
theorem continuous_toTilt :
    Continuous[inferInstance, integralTopology p M.perfectoid] M.tiltEquiv := by
  rw [integralTopology, continuous_induced_rng]
  exact continuous_pi fun n ↦ M.continuous_coeff hA n

omit [TopologicalSpace A] [IsTopologicalRing A] in
private theorem dvd_of_coeff {a : A} {n : ℕ} {b : M.untilt.powerbounded}
    (hb : M.integralSharp M.ϖ ∣ b)
    (he : Ideal.Quotient.mk (Ideal.span {(p : M.untilt.powerbounded)}) b =
      PreTilt.coeff n (M.toTilt a)) : M.ϖ ^ p ^ n ∣ a := by
  change Ideal.Quotient.mk (Ideal.span {(p : M.untilt.powerbounded)}) b =
    Ideal.Quotient.mk _ (M.integralSharp (rt p a n)) at he
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at he
  have h : M.ϖ ∣ rt p a n := (M.integralSharp_dvd _).mp
    ((dvd_sub_right hb).mp (M.integralSharp_dvd_p.trans he))
  simpa only [rt_pow] using pow_dvd_pow_of_dvd h (p ^ n)

include hA in
omit [IsTopologicalRing A] in
/-- Give the perfect ring $A$ the adic topology defined by the model parameter. For any
integral input on the Witt untilt, the inverse integral identification is continuous from
the tilt with its coefficient topology to $A$ with this adic topology. -/
theorem continuous_fromTilt :
    Continuous[integralTopology p M.perfectoid, inferInstance] M.tiltEquiv.symm := by
  let := integralTopology p M.perfectoid
  have hc (n : ℕ) : Continuous (PreTilt.coeff (O := M.perfectoid.powerbounded) (p := p) n) :=
    (continuous_apply n).comp (continuous_induced_dom (f := fun x : IntegralRing p M.perfectoid ↦
      fun i ↦ PreTilt.coeff i x))
  rw [continuous_iff_continuousAt]
  intro c
  obtain ⟨a, rfl⟩ := M.tiltEquiv.surjective c
  rw [ContinuousAt, RingEquiv.symm_apply_apply]
  apply (hA.hasBasis_nhds a).tendsto_right_iff.mpr
  intro n _
  let q := Ideal.Quotient.mk (Ideal.span {(p : M.untilt.powerbounded)})
  let V := q '' (↑(Ideal.span {M.integralSharp M.ϖ} ^ 1 : Ideal M.untilt.powerbounded) :
    Set M.untilt.powerbounded)
  have ho : IsOpen V := QuotientRing.isOpenMap_coe _ _ ((isAdic_iff.mp M.adic_untilt).1 1)
  have hz : 0 ∈ V := ⟨0, Ideal.zero_mem _, map_zero _⟩
  have ht := (hc n).sub (continuous_const (y := PreTilt.coeff n (M.tiltEquiv a)))
  have ev := ht.continuousAt (x := M.tiltEquiv a) |>.eventually
    (ho.mem_nhds (by simp only [Pi.sub_apply, sub_self]; exact hz))
  refine ev.mono fun x hx ↦ ?_
  obtain ⟨b, rfl⟩ := M.tiltEquiv.surjective x
  obtain ⟨z, hz, he⟩ := hx
  rw [SetLike.mem_coe, pow_one, Ideal.mem_span_singleton] at hz
  have he' : q z = PreTilt.coeff n (M.toTilt (b - a)) := by
    rw [map_sub, map_sub]
    exact he
  have h := M.dvd_of_coeff hz he'
  refine ⟨b - a, ?_, ?_⟩
  · rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le).trans h
  · rw [RingEquiv.symm_apply_apply]
    exact add_sub_cancel a b

end PerfectModel
end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal
