/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltPoints
public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltingMaps

/-!
# Base change of a distinguished Witt presentation

A map of characteristic-p perfectoid pairs carries the distinguished Witt relation to a
presentation on the target power-bounded ring and induces a map of the two untilts.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.Presentation

open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal
open PerfectoidUntiltingMaps.Internal CategoryTheory WittVector

variable {p : ℕ} [hp : Fact p.Prime] {C L : CharPPerfectoidPair p}

private theorem plus_integral (C : CharPPerfectoidPair p) :
    IsIntegrallyClosedIn (C.plus.comap C.powerbounded.subtype) C.powerbounded := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨Subtype.val_injective, fun {x} hx ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
  change (x : C.ring) ∈ C.plus
  let i : C.plus.comap C.powerbounded.subtype →+* C.plus :=
    (C.powerbounded.subtype.comp (Subring.subtype _)).codRestrict C.plus fun a ↦ a.2
  have h : IsIntegral C.plus (x : C.ring) :=
    IsIntegral.map_of_comp_eq i C.powerbounded.subtype rfl hx
  have := C.plus_integral
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  rw [← ha]
  exact a.2

private theorem saturated {t : C.powerbounded} (hu : IsUnit (t : C.ring))
    (a : C.powerbounded) (ha : ∀ n, t ∣ rt p t n * a) : t ∣ a := by
  obtain ⟨u, hu⟩ := hu
  let x := (↑u⁻¹ : C.ring) * a
  have hx : x ∈ C.powerbounded := by
    refine HuberPair.mem_powerbounded_of_forall_root hp.out.one_lt
      (t := fun n ↦ (↑(rt p t n) : C.ring)) u.isUnit (fun n ↦ ?_)
      (fun n ↦ (rt p t n).2) fun n ↦ ?_
    · rw [← SubmonoidClass.coe_pow, rt_pow, hu]
    · obtain ⟨b, hb⟩ := ha n
      have h : (↑(rt p t n) : C.ring) * a = u * b := by
        rw [hu]; exact congrArg Subtype.val hb
      dsimp only [x]
      rw [mul_left_comm, h, Units.inv_mul_cancel_left]
      exact b.2
  refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
  change (a : C.ring) = (t : C.ring) * ((↑u⁻¹ : C.ring) * a)
  rw [← hu, Units.mul_inv_cancel_left]

/-- Let $t$ be a power-bounded element of the characteristic-$p$ perfectoid pair $C$ that
is a topologically nilpotent unit in its Tate ring. Given Witt vectors $\xi$ and $z$ over
the power-bounded ring with $\xi = p + [t]^2 z$, there exists a presentation of $C$ whose
parameter is $t$ and whose distinguished Witt vector is $\xi$. -/
theorem exists_presentation (t : C.powerbounded) (hu : IsUnit (t : C.ring))
    (hn : IsTopologicallyNilpotent (t : C.ring)) (ξ z : WittVector p C.powerbounded)
    (hξ : ξ = p + teichmuller p t ^ 2 * z) :
    ∃ P : Presentation C, P.model.ϖ = t ∧ P.model.ξ = ξ := by
  let M : PerfectModel p C.powerbounded :=
    { ϖ := t
      regular := by
        rw [mem_nonZeroDivisors_iff_left]
        exact fun a ha ↦ Subtype.ext (hu.mul_right_eq_zero.mp (congrArg Subtype.val ha))
      complete := HuberPair.isAdicComplete_powerbounded t hu hn
      saturated := saturated hu
      ξ := ξ
      z := z
      ξ_eq := hξ
      plus := C.plus.comap C.powerbounded.subtype
      plus_mem := fun a ↦ HuberPair.mem_plus_of_isTopologicallyNilpotent
        (HuberPair.isTopologicallyNilpotent_mul hn a.2)
      plus_integral := plus_integral C }
  exact ⟨⟨M, hu, hn, fun _ ↦ Iff.rfl⟩, rfl, rfl⟩

variable (P : Presentation C) (Q : Presentation L) (g : L ⟶ C)
  (ht : powerboundedMap g P.model.ϖ = Q.model.ϖ)
  (hξ : WittVector.map (powerboundedMap g) P.model.ξ = Q.model.ξ)

include hξ in
private theorem integral_map : ∃ f : P.model.untilt.powerbounded →+* Q.model.untilt.powerbounded,
    ∀ a, f (P.model.integralSharp a) = Q.model.integralSharp (powerboundedMap g a) := by
  let k := (Untilt.mk Q.model.ξ).comp (WittVector.map (powerboundedMap g))
  have hk : ∀ x ∈ Ideal.span {P.model.ξ}, k x = 0 := by
    intro x hx
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [RingHom.comp_apply, map_mul, hξ, map_mul,
      Untilt.mk_eq_zero_iff.mpr (dvd_refl Q.model.ξ), zero_mul]
  let f := Ideal.Quotient.lift _ k hk
  refine ⟨Q.model.incEquiv.toRingHom.comp (f.comp P.model.incEquiv.symm.toRingHom), fun a ↦ ?_⟩
  change Q.model.incEquiv (f (P.model.incEquiv.symm (P.model.incEquiv
    (Untilt.mk P.model.ξ (teichmuller p a))))) = _
  rw [RingEquiv.symm_apply_apply, Untilt.mk, Ideal.Quotient.lift_mk, RingHom.comp_apply,
    map_teichmuller]
  rfl

include ht hξ in
private theorem tate_map : ∃ f : P.model.untilt.ring →+* Q.model.untilt.ring,
    (∀ x ∈ P.model.untilt.powerbounded, f x ∈ Q.model.untilt.powerbounded) ∧
    (∀ a : C.powerbounded, f (P.model.sh a) = Q.model.sh (powerboundedMap g a)) := by
  obtain ⟨i, hi⟩ := integral_map P Q g hξ
  let π := P.model.integralSharp P.model.ϖ
  have := HuberPair.isLocalization_powerbounded π (P.model.isUnit_inc_root 0)
    P.model.isTopologicallyNilpotent_inc_root_zero
  let j := Q.model.untilt.powerbounded.subtype.comp i
  have hj : IsUnit (j π) := by
    rw [RingHom.comp_apply, hi, ht]
    exact Q.model.isUnit_inc_root 0
  let f := IsLocalization.Away.lift π (S := P.model.untilt.ring) hj
  have hf (a : P.model.untilt.powerbounded) : f a = j a :=
    IsLocalization.Away.lift_eq π hj a
  refine ⟨f, fun x hx ↦ ?_, fun a ↦ ?_⟩
  · rw [hf ⟨x, hx⟩]
    exact (i _).2
  · rw [← P.model.coe_integralSharp a, hf, RingHom.comp_apply, hi]
    rfl

include ht hξ in
private theorem huber_map : ∃ f : RingMap P.model.untilt Q.model.untilt,
    ∀ a : C.powerbounded, f.hom (P.model.sh a) = Q.model.sh (powerboundedMap g a) := by
  obtain ⟨f, hf, ha⟩ := tate_map P Q g ht hξ
  refine ⟨⟨f, ?_, ?_⟩, ha⟩
  · obtain ⟨u, hu⟩ := P.model.isUnit_inc_root 0
    apply HuberPair.continuous_of_map_powerbounded f hf u
    rw [hu]
    change IsTopologicallyNilpotent (f (P.model.sh P.model.ϖ))
    rw [ha, ht]
    exact Q.model.isTopologicallyNilpotent_inc_root_zero
  · intro x hx
    obtain ⟨a, b, he⟩ := P.model.exists_integralSharp_add ⟨x, P.model.untilt.plus_bound hx⟩
    have he' : x = P.model.sh a + p * (b : P.model.untilt.ring) := congrArg Subtype.val he
    have hp' := HuberPair.mem_plus_of_isTopologicallyNilpotent
      (HuberPair.isTopologicallyNilpotent_mul P.model.p_nilpotent b.2)
    have hsa : P.model.sh a ∈ P.model.untilt.plus := by
      rw [he'] at hx
      simpa only [add_sub_cancel_right] using sub_mem hx hp'
    have hca := (P.plus a).mp (P.model.sh_mem_plus_iff.mp hsa)
    rw [he', map_add, map_mul, map_natCast, ha]
    exact add_mem (Q.model.sh_mem_plus_iff.mpr ((Q.plus _).mpr (g.plus _ hca)))
      (HuberPair.mem_plus_of_isTopologicallyNilpotent
        (HuberPair.isTopologicallyNilpotent_mul Q.model.p_nilpotent (hf _ b.2)))

omit ht hξ in
/-- For each presentation $P$ of a characteristic-$p$ perfectoid pair $C$ and morphism
$g : L \to C$ of such pairs, there exist a presentation $Q$ of $L$ and a map of Huber
pairs on rings from the untilt of $P$ to the untilt of $Q$. For every $x$ in the Tate
ring of $C$, this map takes the sharp of $x$ for $P$ to the sharp for $Q$ of the image
of $x$ under the ring map of $g$. -/
theorem exists_map : ∃ (Q : Presentation L) (f : RingMap P.model.untilt Q.model.untilt),
    ∀ x : C.ring, f.hom (P.sharpMap x) = Q.sharpMap (g.hom x) := by
  let i := powerboundedMap g
  have hξ : WittVector.map i P.model.ξ = p + teichmuller p (i P.model.ϖ) ^ 2 *
      WittVector.map i P.model.z := by
    rw [P.model.ξ_eq, map_add, map_natCast, map_mul, map_pow, map_teichmuller]
  obtain ⟨Q, ht, hq⟩ := exists_presentation (C := L) (i P.model.ϖ) (P.unit.map g.hom)
    (P.nilpotent.map g.continuous) _ _ hξ
  obtain ⟨f, hf⟩ := huber_map P Q g ht.symm hq.symm
  have he (a : C.powerbounded) : f.hom (P.sharpMap a) = Q.sharpMap (g.hom a) := by
    rw [P.sharp_coe, hf]
    exact (Q.sharp_coe (i a)).symm
  refine ⟨Q, f, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_mem_powerbounded P.nilpotent x
  have h := he ⟨_, hn⟩
  change f.hom (P.sharpMap ((P.model.ϖ : C.ring) ^ n * x)) =
    Q.sharpMap (g.hom ((P.model.ϖ : C.ring) ^ n * x)) at h
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, he, map_pow, map_pow] at h
  exact (((P.unit.map g.hom).map Q.sharpMap).pow n).mul_left_cancel h

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.Presentation
