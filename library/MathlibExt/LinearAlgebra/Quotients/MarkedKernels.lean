/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Kernels of quotient lifts with fixed source

The equivalence relation changes the target of a lift, never the source. The reduction of a
submodule is its image in the tensor product, as in `Submodule.baseChange`.

## References

* [The Mathlib Community, *Mathlib* (Module.projective_lifting_property,
  LinearMap.quotKerEquivOfSurjective, lTensor_exact and
  Submodule.quotientEquivOfIsCompl)][mathlib-v4-36-0]
-/

open LinearMap
open Function (Surjective Injective)
open scoped TensorProduct

namespace MathlibExt.LinearAlgebra.MarkedKernels

universe u

section General

variable {R R₀ : Type*} [CommRing R] [CommRing R₀] [Algebra R R₀]
  {D : Type u} [AddCommGroup D] [Module R D] {U₀ : Type*} [AddCommGroup U₀] [Module R₀ U₀]
  {q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀}

/-- A finite projective quotient of the fixed source `D`, marked by an identification of its
reduction with `q₀`. The target can be taken in the universe of `D`, as it is isomorphic to a
quotient of `D`.

Source: [T. Zink, *Lectures on p-Divisible Group*
(marked deformation problem)][zink2011lectures] (not read; unverified) -/
public structure Lift (q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀) where
  U : Type u
  [group : AddCommGroup U]
  [mod : Module R U]
  [finite : Module.Finite R U]
  [proj : Module.Projective R U]
  q : D →ₗ[R] U
  onto : Surjective q
  a : R₀ ⊗[R] U ≃ₗ[R₀] U₀
  marked : a.toLinearMap ∘ₗ q.baseChange R₀ = q₀

attribute [instance] Lift.group Lift.mod Lift.finite Lift.proj

private lemma existsUnique_targetEquiv {U V : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] {q : D →ₗ[R] U} {r : D →ₗ[R] V}
    (hq : Surjective q) (hr : Surjective r) (h : ker q = ker r) :
    ∃! e : U ≃ₗ[R] V, e.toLinearMap ∘ₗ q = r := by
  let e := ((q.quotKerEquivOfSurjective hq).symm.trans (Submodule.quotEquivOfEq _ _ h)).trans
    (r.quotKerEquivOfSurjective hr)
  have he : e.toLinearMap ∘ₗ q = r := by
    ext x
    simp [e]
  exact ⟨e, he, fun f hf => LinearEquiv.toLinearMap_injective
    ((LinearMap.cancel_right hq).mp (hf.trans he.symm))⟩

/-- There is a target isomorphism preserving the quotient map and the reduced marking. -/
@[expose] public def SameLift (L M : Lift q₀) : Prop :=
  ∃ e : L.U ≃ₗ[R] M.U, e.toLinearMap ∘ₗ L.q = M.q ∧
    M.a.toLinearMap ∘ₗ e.toLinearMap.baseChange R₀ = L.a.toLinearMap

private lemma sameLift_iff (L M : Lift q₀) : SameLift L M ↔ ker L.q = ker M.q := by
  constructor
  · rintro ⟨e, he, _⟩
    rw [← he, LinearEquiv.ker_comp]
  · intro h
    obtain ⟨e, he, _⟩ := existsUnique_targetEquiv L.onto M.onto h
    refine ⟨e, he, (LinearMap.cancel_right (baseChange_surjective R₀ L.onto)).mp ?_⟩
    rw [comp_assoc, ← baseChange_comp, he, M.marked, L.marked]

/-- The equivalence relation on lifts given by target isomorphisms over the fixed source. -/
@[expose] public def markedSetoid (q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀) : Setoid (Lift q₀) where
  r := SameLift
  iseqv := by
    constructor
    · exact fun L => (sameLift_iff L L).mpr rfl
    · exact fun {L M} h => (sameLift_iff M L).mpr ((sameLift_iff L M).mp h).symm
    · exact fun {L M N} h k => (sameLift_iff L N).mpr
        (((sameLift_iff L M).mp h).trans ((sameLift_iff M N).mp k))

/-- The kernel in `D` of a marked quotient, independent of the representative. -/
@[expose] public def classKernel (q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀) :
    Quotient (markedSetoid q₀) → Submodule R D :=
  Quotient.lift (fun L : Lift q₀ => ker L.q) (by
    intro L M h
    exact (sameLift_iff L M).mp h)

private lemma kernel_conditions (L : Lift q₀) :
    IsComplemented (ker L.q) ∧ (ker L.q).baseChange R₀ = ker q₀ := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property L.q LinearMap.id L.onto
  let p := (LinearMap.id - s ∘ₗ L.q).codRestrict (ker L.q) (by
    intro x
    change L.q (x - s (L.q x)) = 0
    rw [map_sub, ← comp_apply, hs, id_apply, sub_self])
  have hp (x : ker L.q) : p x = x := by
    apply Subtype.ext
    change (x : D) - s (L.q x) = x
    rw [mem_ker.mp x.property, map_zero, sub_zero]
  refine ⟨⟨_, LinearMap.isCompl_of_proj hp⟩, ?_⟩
  -- Tensor the split sequence at its surjective end. No flatness of R₀ is needed.
  have hex : Function.Exact ((ker L.q).subtype.baseChange R₀) (L.q.baseChange R₀) :=
    lTensor_exact R₀ (exact_subtype_ker_map L.q) L.onto
  exact hex.linearMap_ker_eq.symm.trans
    ((L.a.ker_comp (L.q.baseChange R₀)).symm.trans (congrArg ker L.marked))

private lemma quotient_marking [Module.Finite R D] [Module.Projective R D]
    (h₀ : Surjective q₀) (H : Submodule R D) (hc : IsComplemented H)
    (hr : H.baseChange R₀ = ker q₀) :
    Module.Finite R (D ⧸ H) ∧ Module.Projective R (D ⧸ H) ∧
      ∃! a : (R₀ ⊗[R] (D ⧸ H)) ≃ₗ[R₀] U₀, a.toLinearMap ∘ₗ H.mkQ.baseChange R₀ = q₀ := by
  obtain ⟨K, hK⟩ := hc
  let s := K.subtype ∘ₗ (H.quotientEquivOfIsCompl K hK).toLinearMap
  have hs : H.mkQ ∘ₗ s = LinearMap.id :=
    LinearMap.ext fun x => Submodule.mk_quotientEquivOfIsCompl_apply hK x
  refine ⟨Module.Finite.of_surjective H.mkQ H.mkQ_surjective,
    Module.Projective.of_split s H.mkQ hs, ?_⟩
  have hex : Function.Exact (H.subtype.baseChange R₀) (H.mkQ.baseChange R₀) :=
    lTensor_exact R₀ (exact_subtype_mkQ H) H.mkQ_surjective
  exact existsUnique_targetEquiv (baseChange_surjective R₀ H.mkQ_surjective) h₀
    (hex.linearMap_ker_eq.trans hr)

private lemma kernel_bijective [Module.Finite R D] [Module.Projective R D]
    (h₀ : Surjective q₀) : Set.BijOn (classKernel q₀) Set.univ
      {H | IsComplemented H ∧ H.baseChange R₀ = ker q₀} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨L⟩ _
    exact kernel_conditions L
  · rintro ⟨L⟩ _ ⟨M⟩ _ h
    exact Quotient.sound ((sameLift_iff L M).mpr h)
  · rintro H ⟨hc, hr⟩
    obtain ⟨hfin, hproj, a, ha, _⟩ := quotient_marking h₀ H hc hr
    let L : Lift q₀ := { U := D ⧸ H, q := H.mkQ, onto := H.mkQ_surjective, a, marked := ha }
    exact ⟨Quotient.mk _ L, Set.mem_univ _, Submodule.ker_mkQ H⟩

variable {D' : Type u} [AddCommGroup D'] [Module R D']
  {U₀' : Type*} [AddCommGroup U₀'] [Module R₀ U₀'] {q₀' : R₀ ⊗[R] D' →ₗ[R₀] U₀'}

/-- Change the source by `c` and the reduced target by `b`, leaving the lifted target unchanged.

Source: [T. Zink, *Lectures on p-Divisible Group*
(marked deformation problem)][zink2011lectures] (not read; unverified) -/
@[expose] public def transportedLift (c : D' ≃ₗ[R] D) (b : U₀' ≃ₗ[R₀] U₀)
    (h : q₀ ∘ₗ c.toLinearMap.baseChange R₀ = b.toLinearMap ∘ₗ q₀') (L : Lift q₀) : Lift q₀' where
  U := L.U
  q := L.q ∘ₗ c.toLinearMap
  onto := L.onto.comp c.surjective
  a := L.a.trans b.symm
  marked := by
    rw [baseChange_comp, LinearEquiv.coe_trans, comp_assoc, ← comp_assoc _ _ L.a.toLinearMap,
      L.marked, h, ← comp_assoc, LinearEquiv.symm_comp, id_comp]

private lemma transport_equiv (c : D' ≃ₗ[R] D) (b : U₀' ≃ₗ[R₀] U₀)
    (h : q₀ ∘ₗ c.toLinearMap.baseChange R₀ = b.toLinearMap ∘ₗ q₀') :
    ∃ T : Quotient (markedSetoid q₀) ≃ Quotient (markedSetoid q₀'),
      (∀ L, T (Quotient.mk _ L) = Quotient.mk _ (transportedLift c b h L)) ∧
      ∀ C, classKernel q₀' (T C) = (classKernel q₀ C).comap c.toLinearMap := by
  have hr (L M : Lift q₀) :
      SameLift (transportedLift c b h L) (transportedLift c b h M) ↔ SameLift L M := by
    rw [sameLift_iff, sameLift_iff]
    change ker (L.q ∘ₗ c.toLinearMap) = ker (M.q ∘ₗ c.toLinearMap) ↔ _
    rw [ker_comp, ker_comp, (Submodule.comap_injective_of_surjective c.surjective).eq_iff]
  let T : Quotient (markedSetoid q₀) → Quotient (markedSetoid q₀') :=
    Quotient.map (transportedLift c b h) (fun {L M} hLM => (hr L M).mpr hLM)
  have hi : Injective T := by
    rintro ⟨L⟩ ⟨M⟩ hLM
    exact Quotient.sound ((hr L M).mp (Quotient.exact hLM))
  have hs : Surjective T := by
    have h' : q₀' ∘ₗ c.symm.toLinearMap.baseChange R₀ = b.symm.toLinearMap ∘ₗ q₀ := by
      have e := congrArg (fun f => b.symm.toLinearMap ∘ₗ f ∘ₗ c.symm.toLinearMap.baseChange R₀) h
      simpa only [comp_assoc, ← baseChange_comp, LinearEquiv.comp_symm, baseChange_id,
        comp_id, ← comp_assoc _ b.toLinearMap, LinearEquiv.symm_comp, id_comp] using e.symm
    rintro ⟨M⟩
    let L := transportedLift c.symm b.symm h' M
    refine ⟨Quotient.mk _ L, Quotient.sound ((sameLift_iff (transportedLift c b h L) M).mpr ?_)⟩
    change ker ((M.q ∘ₗ c.symm.toLinearMap) ∘ₗ c.toLinearMap) = ker M.q
    rw [comp_assoc, LinearEquiv.symm_comp, comp_id]
  refine ⟨Equiv.ofBijective T ⟨hi, hs⟩, fun _ => rfl, ?_⟩
  rintro ⟨L⟩
  exact ker_comp c.toLinearMap L.q

end General

/-- **The lift from a summand.** Over a commutative ring surjection `R → R₀`, fix a finite
projective source `D` and a surjection `q₀` from its reduction onto a finite projective `U₀`.
For a direct summand `H` reducing to the kernel of `q₀`, the quotient `D/H` is finite projective
and its quotient map admits a unique marking. Surjectivity of the ring map and finite
projectivity of `U₀` are retained but are not needed for this construction.

Source: [T. Zink, *Lectures on p-Divisible Group*
(marked deformation problem)][zink2011lectures] (not read; unverified) -/
public theorem quotient_lift (R R₀ : Type*) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (_hR : Surjective (algebraMap R R₀)) (D : Type u) [AddCommGroup D] [Module R D]
    [Module.Finite R D] [Module.Projective R D] (U₀ : Type*) [AddCommGroup U₀] [Module R₀ U₀]
    [_fu : Module.Finite R₀ U₀] [_pu : Module.Projective R₀ U₀]
    (q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀) (h₀ : Surjective q₀) (H : Submodule R D) (hc : IsComplemented H)
    (hr : H.baseChange R₀ = ker q₀) :
    Module.Finite R (D ⧸ H) ∧ Module.Projective R (D ⧸ H) ∧ Surjective H.mkQ ∧
      ∃! a : (R₀ ⊗[R] (D ⧸ H)) ≃ₗ[R₀] U₀, a.toLinearMap ∘ₗ H.mkQ.baseChange R₀ = q₀ := by
  obtain ⟨hf, hp, ha⟩ := quotient_marking h₀ H hc hr
  exact ⟨hf, hp, H.mkQ_surjective, ha⟩

/-- **Kernels classify marked quotient lifts with fixed source.** Over a commutative ring
surjection `R → R₀`, let `D` be finite projective and `q₀` a surjection from its reduction onto
finite projective `U₀`. Taking kernels bijects the classes of lifts modulo target isomorphisms
respecting both maps with the direct summands of `D` reducing to the kernel of `q₀`. The proof
also applies without surjectivity of the ring map or finite projectivity of `U₀`.

Source: [T. Zink, *Lectures on p-Divisible Group*
(marked deformation problem)][zink2011lectures] (not read; unverified) -/
public theorem kernel_classification (R R₀ : Type*) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (_hR : Surjective (algebraMap R R₀)) (D : Type u) [AddCommGroup D] [Module R D]
    [Module.Finite R D] [Module.Projective R D] (U₀ : Type*) [AddCommGroup U₀] [Module R₀ U₀]
    [_fu : Module.Finite R₀ U₀] [_pu : Module.Projective R₀ U₀]
    (q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀) (h₀ : Surjective q₀) :
    Set.BijOn (classKernel q₀) Set.univ {H | IsComplemented H ∧ H.baseChange R₀ = ker q₀} :=
  kernel_bijective h₀

/-- **Transport of marked lifts.** Over a commutative ring surjection, fix finite projective
`D` and a reduced quotient `q₀` onto finite projective `U₀`. Given a source isomorphism `c`,
a second reduced quotient `q₀'` and a reduced target isomorphism `b` with `q₀ ∘ c̄ = b ∘ q₀'`,
transport sends `(q, a)` to `(q ∘ c, b⁻¹ ∘ a)` on classes and takes inverse images of kernels.
Only the compatibility of `c` and `b` is needed, not the finiteness and projectivity assumptions
on `D` and `U₀` or surjectivity of the ring map and reduced quotients.

Source: [T. Zink, *Lectures on p-Divisible Group*
(marked deformation problem)][zink2011lectures] (not read; unverified) -/
public theorem transport_lift (R R₀ : Type*) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (_hR : Surjective (algebraMap R R₀)) (D : Type u) [AddCommGroup D] [Module R D]
    [_fd : Module.Finite R D] [_pd : Module.Projective R D]
    (U₀ : Type*) [AddCommGroup U₀] [Module R₀ U₀]
    [_fu : Module.Finite R₀ U₀] [_pu : Module.Projective R₀ U₀]
    (q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀) (_h₀ : Surjective q₀)
    (D' : Type u) [AddCommGroup D'] [Module R D'] (c : D' ≃ₗ[R] D)
    (U₀' : Type*) [AddCommGroup U₀'] [Module R₀ U₀']
    (q₀' : R₀ ⊗[R] D' →ₗ[R₀] U₀') (_h₀' : Surjective q₀') (b : U₀' ≃ₗ[R₀] U₀)
    (h : q₀ ∘ₗ c.toLinearMap.baseChange R₀ = b.toLinearMap ∘ₗ q₀') :
    ∃ T : Quotient (markedSetoid q₀) ≃ Quotient (markedSetoid q₀'),
      (∀ L, let M := transportedLift c b h L
            M.q = L.q ∘ₗ c.toLinearMap ∧ M.a = L.a.trans b.symm ∧
              T (Quotient.mk _ L) = Quotient.mk _ M) ∧
      ∀ C, classKernel q₀' (T C) = (classKernel q₀ C).comap c.toLinearMap := by
  obtain ⟨T, ht, hk⟩ := transport_equiv c b h
  exact ⟨T, fun L => ⟨rfl, rfl, ht L⟩, hk⟩

/-- **Transport of summands.** Over a commutative ring surjection, let `D` be finite projective
and `q₀` a reduced quotient onto finite projective `U₀`. If the source isomorphism `c` and the
reduced target isomorphism `b` satisfy `q₀ ∘ c̄ = b ∘ q₀'`, inverse image by `c` bijects the
direct summands reducing to the two kernels. This works without surjectivity of the ring map
or finite projectivity of `U₀`.

Source: [T. Zink, *Lectures on p-Divisible Group*
(marked deformation problem)][zink2011lectures] (not read; unverified) -/
public theorem transport_kernel (R R₀ : Type*) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (_hR : Surjective (algebraMap R R₀)) (D : Type u) [AddCommGroup D] [Module R D]
    [Module.Finite R D] [Module.Projective R D] (U₀ : Type*) [AddCommGroup U₀] [Module R₀ U₀]
    [_fu : Module.Finite R₀ U₀] [_pu : Module.Projective R₀ U₀]
    (q₀ : R₀ ⊗[R] D →ₗ[R₀] U₀) (h₀ : Surjective q₀)
    (D' : Type u) [AddCommGroup D'] [Module R D'] (c : D' ≃ₗ[R] D)
    (U₀' : Type*) [AddCommGroup U₀'] [Module R₀ U₀']
    (q₀' : R₀ ⊗[R] D' →ₗ[R₀] U₀') (h₀' : Surjective q₀') (b : U₀' ≃ₗ[R₀] U₀)
    (h : q₀ ∘ₗ c.toLinearMap.baseChange R₀ = b.toLinearMap ∘ₗ q₀') :
    Set.BijOn (Submodule.comap c.toLinearMap)
      {H | IsComplemented H ∧ H.baseChange R₀ = ker q₀}
      {K | IsComplemented K ∧ K.baseChange R₀ = ker q₀'} := by
  have : Module.Finite R D' := Module.Finite.of_surjective c.symm.toLinearMap c.symm.surjective
  have : Module.Projective R D' := Module.Projective.of_equiv c.symm
  have hD := kernel_bijective h₀
  have hD' := kernel_bijective h₀'
  obtain ⟨T, _, hk⟩ := transport_equiv c b h
  refine ⟨?_, (Submodule.comap_injective_of_surjective c.surjective).injOn, ?_⟩
  · intro H hH
    obtain ⟨C, _, rfl⟩ := hD.surjOn hH
    rw [← hk]
    exact hD'.mapsTo (Set.mem_univ _)
  · intro K hK
    obtain ⟨C, _, rfl⟩ := hD'.surjOn hK
    obtain ⟨C, rfl⟩ := T.surjective C
    exact ⟨_, hD.mapsTo (Set.mem_univ C), (hk C).symm⟩

end MathlibExt.LinearAlgebra.MarkedKernels
