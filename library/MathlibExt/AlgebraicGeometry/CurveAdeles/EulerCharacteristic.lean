/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Tactic

/-!
# Adeles of a family of subalgebras of a field, and the degree of an idele

Let `K` be a field containing a field `k`, and let `O x` be a `k`-subalgebra of `K` for each `x` in
a set `X`: for instance the local rings of an integral curve over `k` at its points. The adeles of
the family are the functions `X → K` whose value at `x` lies in `O x` for all but finitely many `x`.
When every element of `K` lies in almost all `O x`, each adele `a` defines a linear map
`adelicMap h a` from the product of the `O x` to the adeles modulo the constant functions, the
class of the product with `a`; its index (dimension of the kernel minus dimension of the cokernel)
plays the role of an Euler characteristic.

Under the finiteness conditions `IsAdelic`, the difference between the index attached to an idele
`a` and the index attached to `1` is a homomorphism from the group of ideles to `ℤ`, and it is zero
on every idele that is a family of units times a constant. The rings `O x` need not be valuation
rings or integrally closed.

## Main definitions

* `CurveAdeles.adeles`: the algebra of adeles.
* `CurveAdeles.adelicMap`: the linear map attached to an adele.
* `CurveAdeles.IsAdelic`: the finiteness conditions.
* `CurveAdeles.IsAdelic.degree`: the degree homomorphism.

## Main results

* `CurveAdeles.IsAdelic.degree_eq_one_of_forall_eq_mul`: an idele that is a family of units times a
  constant has degree zero.
-/

@[expose] public section

open Module

namespace CurveAdeles

variable {k K X : Type*} [Field k] [Field K] [Algebra k K]

/-- The adeles of a family `O` of `k`-subalgebras of a field `K`: the functions `α : X → K` with
`α x ∈ O x` for all but finitely many `x`. -/
def adeles (O : X → Subalgebra k K) : Subalgebra k (X → K) where
  carrier := {α | {x | α x ∉ O x}.Finite}
  mul_mem' {α β} hα hβ := (hα.union hβ).subset fun x hx ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (mul_mem h.1 h.2)
  add_mem' {α β} hα hβ := (hα.union hβ).subset fun x hx ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (add_mem h.1 h.2)
  algebraMap_mem' c := by simp

variable {O : X → Subalgebra k K}

theorem mem_adeles {α : X → K} : α ∈ adeles O ↔ {x | α x ∉ O x}.Finite := Iff.rfl

/-- A family of elements of the `O x`, as an adele: the homomorphism of `k`-algebras from the
product of the `O x` to the adeles. -/
def integralAdele : (∀ x, O x) →ₐ[k] adeles O where
  toFun o := ⟨fun x ↦ o x, by simp [mem_adeles]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- If every element of `K` lies in `O x` for all but finitely many `x`, the homomorphism of
`k`-algebras from `K` to the adeles that sends `g` to the constant function with value `g`. -/
def constants (h : ∀ g : K, {x | g ∉ O x}.Finite) : K →ₐ[k] adeles O where
  toFun g := ⟨fun _ ↦ g, h g⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The linear map attached to an adele `a`, if every element of `K` lies in `O x` for all but
finitely many `x`: it sends a family of elements of the `O x` to the class of its product with `a`
in the adeles modulo the constant adeles. -/
def adelicMap (h : ∀ g : K, {x | g ∉ O x}.Finite) (a : adeles O) :
    (∀ x, O x) →ₗ[k] (adeles O ⧸ LinearMap.range (constants h).toLinearMap) :=
  (LinearMap.range (constants h).toLinearMap).mkQ ∘ₗ LinearMap.mulLeft k a ∘ₗ
    integralAdele.toLinearMap

private theorem adelicMap_mul_integralAdele (h : ∀ g : K, {x | g ∉ O x}.Finite) (a : adeles O)
    (b : ∀ x, O x) :
    adelicMap h (a * integralAdele b) = adelicMap h a ∘ₗ LinearMap.mulLeft k b := by
  ext o
  simp [adelicMap]

private theorem finiteDimensional_ker_of_comp {U V W : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module k U] [Module k V] [Module k W] (T : V →ₗ[k] W) (m : U →ₗ[k] V)
    [FiniteDimensional k (LinearMap.ker (T ∘ₗ m))]
    [FiniteDimensional k (V ⧸ LinearMap.range m)] : FiniteDimensional k (LinearMap.ker T) := by
  refine Module.Finite.iff_fg.mpr
    (Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.range m).mkQ (IsNoetherian.noetherian _) ?_)
  rw [Submodule.ker_mkQ, inf_comm, ← Submodule.map_comap_eq, ← LinearMap.ker_comp]
  exact (Module.Finite.iff_fg.mp ‹_›).map m

/-- Conditions on a family `O` of `k`-subalgebras of a field `K` that make the index of the linear
map attached to every idele meaningful:

* every element of `K` lies in `O x` for all but finitely many `x`;
* every element of `K` is a quotient of two elements of `O x`, for every `x`;
* the quotient of `O x` by the multiples of a nonzero element is finite-dimensional over `k`;
* the linear map attached to the adele `1` has finite-dimensional kernel and cokernel. -/
structure IsAdelic (O : X → Subalgebra k K) : Prop where
  finite_notMem : ∀ g : K, {x | g ∉ O x}.Finite
  exists_mul_eq : ∀ x (g : K), ∃ a b : O x, b ≠ 0 ∧ g * b = a
  finite_quotient : ∀ x (b : O x), b ≠ 0 →
    FiniteDimensional k (O x ⧸ LinearMap.range (LinearMap.mulLeft k b))
  finite_ker : FiniteDimensional k (LinearMap.ker (adelicMap finite_notMem 1))
  finite_coker : FiniteDimensional k ((adeles O ⧸ LinearMap.range (constants
    finite_notMem).toLinearMap) ⧸ LinearMap.range (adelicMap finite_notMem 1))

namespace IsAdelic

/-- A family of nonzero elements of the `O x`, all but finitely many of them units. -/
private def IsIntegralIdele (b : ∀ x, O x) : Prop := (∀ x, b x ≠ 0) ∧ {x | ¬ IsUnit (b x)}.Finite

private theorem IsIntegralIdele.mul {b c : ∀ x, O x} (hb : IsIntegralIdele b)
    (hc : IsIntegralIdele c) : IsIntegralIdele (b * c) :=
  ⟨fun x ↦ mul_ne_zero (hb.1 x) (hc.1 x), (hb.2.union hc.2).subset fun x hx ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (h.1.mul h.2)⟩

private theorem finite_ker_mulLeft {b : ∀ x, O x} (hb : IsIntegralIdele b) :
    FiniteDimensional k (LinearMap.ker (LinearMap.mulLeft k b)) := by
  rw [LinearMap.ker_eq_bot'.mpr fun o ho ↦ funext fun x ↦ by simpa [hb.1 x] using congrFun ho x]
  infer_instance

variable (H : IsAdelic O)
include H

private theorem finite_coker_mulLeft {b : ∀ x, O x} (hb : IsIntegralIdele b) :
    FiniteDimensional k ((∀ x, O x) ⧸ LinearMap.range (LinearMap.mulLeft k b)) := by
  let T := {x | ¬ IsUnit (b x)}
  have : Finite T := hb.2
  have hq : ∀ x : T, FiniteDimensional k (O x ⧸ LinearMap.range (LinearMap.mulLeft k (b x))) :=
    fun x ↦ H.finite_quotient x (b x) (hb.1 x)
  let q : (∀ x, O x) →ₗ[k] (∀ x : T, O x ⧸ LinearMap.range (LinearMap.mulLeft k (b x))) :=
    LinearMap.pi fun x ↦ (Submodule.mkQ _) ∘ₗ LinearMap.proj (x : X)
  have hker : LinearMap.ker q ≤ LinearMap.range (LinearMap.mulLeft k b) := by
    intro o ho
    have h : ∀ x, ∃ c, b x * c = o x := by
      intro x
      by_cases hx : IsUnit (b x)
      · exact ⟨hx.unit⁻¹ * o x, by rw [← mul_assoc]; simp⟩
      · exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun ho (⟨x, hx⟩ : T))
    choose c hc using h
    exact ⟨c, funext hc⟩
  have : FiniteDimensional k ((∀ x, O x) ⧸ LinearMap.ker q) :=
    Module.Finite.equiv q.quotKerEquivRange.symm
  exact Module.Finite.of_surjective _ (Submodule.factor_surjective hker)

/-- An idele becomes integral after multiplication by an integral idele. -/
private theorem exists_mul_integralAdele_eq (a : (adeles O)ˣ) :
    ∃ b c : ∀ x, O x, IsIntegralIdele b ∧ IsIntegralIdele c ∧
      (a : adeles O) * integralAdele c = integralAdele b := by
  have key : ∀ x, ∃ b c : O x, b ≠ 0 ∧ c ≠ 0 ∧ (a : adeles O).1 x * c = b ∧
      ((a : adeles O).1 x ∈ O x → (a⁻¹ : (adeles O)ˣ).1.1 x ∈ O x → IsUnit b ∧ IsUnit c) := by
    intro x
    have hinv : (a : adeles O).1 x * (a⁻¹ : (adeles O)ˣ).1.1 x = 1 :=
      congrArg (fun t : adeles O ↦ t.1 x) a.mul_inv
    have hne : (a : adeles O).1 x ≠ 0 := left_ne_zero_of_mul (hinv ▸ one_ne_zero)
    by_cases hx : (a : adeles O).1 x ∈ O x ∧ (a⁻¹ : (adeles O)ˣ).1.1 x ∈ O x
    · exact ⟨⟨_, hx.1⟩, 1, fun h ↦ hne (congrArg Subtype.val h), one_ne_zero, by simp,
        fun _ _ ↦ ⟨IsUnit.of_mul_eq_one ⟨_, hx.2⟩ (Subtype.ext hinv), isUnit_one⟩⟩
    · obtain ⟨b, c, hc, hbc⟩ := H.exists_mul_eq x ((a : adeles O).1 x)
      refine ⟨b, c, ?_, hc, hbc, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hx⟩
      rintro rfl
      exact mul_ne_zero hne (fun h ↦ hc (Subtype.ext h)) hbc
  choose b c hb hc hbc hu using key
  have hfin : {x | ¬ ((a : adeles O).1 x ∈ O x ∧ (a⁻¹ : (adeles O)ˣ).1.1 x ∈ O x)}.Finite := by
    refine (a.1.2.union (a⁻¹ : (adeles O)ˣ).1.2).subset fun x hx ↦ ?_
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact hx ⟨not_not.mp h.1, not_not.mp h.2⟩
  exact ⟨b, c, ⟨hb, hfin.subset fun x hx h ↦ hx (hu x h.1 h.2).1⟩,
    ⟨hc, hfin.subset fun x hx h ↦ hx (hu x h.1 h.2).2⟩, Subtype.ext (funext hbc)⟩

-- Finite-dimensional kernel and cokernel for an idele in an adelic family.
theorem Internal.finite_ker_coker (a : (adeles O)ˣ) :
    FiniteDimensional k (LinearMap.ker (adelicMap H.finite_notMem (a : adeles O))) ∧
    FiniteDimensional k ((adeles O ⧸ LinearMap.range (constants H.finite_notMem).toLinearMap) ⧸
      LinearMap.range (adelicMap H.finite_notMem (a : adeles O))) := by
  have := H.finite_ker
  have := H.finite_coker
  obtain ⟨b, c, hb, hc, h⟩ := H.exists_mul_integralAdele_eq a
  have := H.finite_coker_mulLeft hb
  have := H.finite_coker_mulLeft hc
  have := finite_ker_mulLeft hb
  have e : adelicMap H.finite_notMem (a : adeles O) ∘ₗ LinearMap.mulLeft k c =
      adelicMap H.finite_notMem 1 ∘ₗ LinearMap.mulLeft k b := by
    rw [← adelicMap_mul_integralAdele, ← adelicMap_mul_integralAdele, h, one_mul]
  have k1 : FiniteDimensional k (LinearMap.ker
      (adelicMap H.finite_notMem (a : adeles O) ∘ₗ LinearMap.mulLeft k c)) := by
    rw [e, LinearMap.ker_comp]
    infer_instance
  have k2 : FiniteDimensional k ((adeles O ⧸ LinearMap.range (constants
      H.finite_notMem).toLinearMap) ⧸ LinearMap.range
        (adelicMap H.finite_notMem (a : adeles O) ∘ₗ LinearMap.mulLeft k c)) := by
    rw [e, LinearMap.range_comp]
    infer_instance
  exact ⟨finiteDimensional_ker_of_comp _ (LinearMap.mulLeft k c), Module.Finite.of_surjective _
    (Submodule.factor_surjective (LinearMap.range_comp_le_range (LinearMap.mulLeft k c) _))⟩

private theorem index_mul_integralAdele (a : (adeles O)ˣ) {c : ∀ x, O x}
    (hc : IsIntegralIdele c) :
    (adelicMap H.finite_notMem ((a : adeles O) * integralAdele c)).index =
      (adelicMap H.finite_notMem (a : adeles O)).index + (LinearMap.mulLeft k c).index := by
  obtain ⟨h1, h2⟩ := Internal.finite_ker_coker H a
  have := H.finite_coker_mulLeft hc
  have := finite_ker_mulLeft hc
  rw [adelicMap_mul_integralAdele, LinearMap.index_comp]

private theorem index_sub_mul (a a' : (adeles O)ˣ) :
    (adelicMap H.finite_notMem ((a * a' : (adeles O)ˣ) : adeles O)).index -
        (adelicMap H.finite_notMem 1).index =
      ((adelicMap H.finite_notMem (a : adeles O)).index - (adelicMap H.finite_notMem 1).index) +
        ((adelicMap H.finite_notMem (a' : adeles O)).index -
          (adelicMap H.finite_notMem 1).index) := by
  obtain ⟨b, c, hb, hc, h⟩ := H.exists_mul_integralAdele_eq a
  obtain ⟨b', c', hb', hc', h'⟩ := H.exists_mul_integralAdele_eq a'
  have hbb : ∀ {d : ∀ x, O x}, IsIntegralIdele d →
      (adelicMap H.finite_notMem (integralAdele d)).index =
        (adelicMap H.finite_notMem 1).index + (LinearMap.mulLeft k d).index := by
    intro d hd
    simpa using H.index_mul_integralAdele 1 hd
  have hmul : ∀ {d d' : ∀ x, O x}, IsIntegralIdele d → IsIntegralIdele d' →
      (LinearMap.mulLeft k (d * d')).index =
        (LinearMap.mulLeft k d).index + (LinearMap.mulLeft k d').index := by
    intro d d' hd hd'
    have := H.finite_coker_mulLeft hd
    have := finite_ker_mulLeft hd
    have := H.finite_coker_mulLeft hd'
    have := finite_ker_mulLeft hd'
    rw [LinearMap.mulLeft_mul, LinearMap.index_comp]
  have h1 := H.index_mul_integralAdele a hc
  have h2 := H.index_mul_integralAdele a' hc'
  have h3 := H.index_mul_integralAdele (a * a') (hc.mul hc')
  have e : ((a * a' : (adeles O)ˣ) : adeles O) * integralAdele (c * c') =
      integralAdele (b * b') := by
    rw [Units.val_mul, map_mul, map_mul, ← h, ← h']
    ring
  rw [h, hbb hb] at h1
  rw [h', hbb hb'] at h2
  rw [e, hbb (hb.mul hb'), hmul hb hb', hmul hc hc'] at h3
  linarith

/-- The degree of an idele, that is, of a unit of the algebra of adeles, for a family satisfying
`IsAdelic`: the index (dimension of the kernel minus dimension of the cokernel) of the linear map
attached to it, minus the index of the linear map attached to `1`. It is a homomorphism from the
group of ideles to the additive group `ℤ`, written multiplicatively. -/
noncomputable def degree : (adeles O)ˣ →* Multiplicative ℤ :=
  MonoidHom.mk' (fun a ↦ Multiplicative.ofAdd ((adelicMap H.finite_notMem (a : adeles O)).index -
    (adelicMap H.finite_notMem 1).index)) fun a a' ↦ by
      rw [← ofAdd_add, H.index_sub_mul a a']

theorem toAdd_degree (a : (adeles O)ˣ) : (H.degree a).toAdd =
    (adelicMap H.finite_notMem (a : adeles O)).index - (adelicMap H.finite_notMem 1).index := rfl

/-- For a family `O` satisfying `IsAdelic`, the idele given by a family `u` of units of the `O x`
has degree zero. -/
private theorem degree_map_integralAdele (u : (∀ x, O x)ˣ) :
    H.degree (Units.map (integralAdele : (∀ x, O x) →ₐ[k] adeles O).toMonoidHom u) = 1 := by
  have hu : ∀ x, IsUnit (u.1 x) := Pi.isUnit_iff.mp u.isUnit
  have h1 := H.index_mul_integralAdele 1 (c := u.1) ⟨fun x ↦ (hu x).ne_zero, by simp [hu]⟩
  rw [Units.val_one, one_mul, ← Units.toLinearMap_mulLeftLinearEquiv, LinearEquiv.index_eq_zero,
    add_zero] at h1
  exact Multiplicative.toAdd.injective (sub_eq_zero.mpr h1)

/-- For a family `O` satisfying `IsAdelic`, the constant idele with value a nonzero element `g` of
`K` has degree zero. -/
private theorem degree_map_constants (g : Kˣ) :
    H.degree (Units.map (constants H.finite_notMem).toMonoidHom g) = 1 := by
  set a := Units.map (constants H.finite_notMem).toMonoidHom g
  let N := LinearMap.range (constants H.finite_notMem).toLinearMap
  let E : (adeles O ⧸ N) ≃ₗ[k] (adeles O ⧸ N) :=
    Submodule.Quotient.equiv N N (a.mulLeftLinearEquiv k (adeles O)) (by
      have h : (a.mulLeftLinearEquiv k (adeles O)).toLinearMap ∘ₗ
          (constants H.finite_notMem).toLinearMap =
          (constants H.finite_notMem).toLinearMap ∘ₗ (g.mulLeftLinearEquiv k K).toLinearMap := rfl
      rw [← LinearMap.range_comp, h, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top])
  have hcomp : adelicMap H.finite_notMem (a : adeles O) =
      E.toLinearMap ∘ₗ adelicMap H.finite_notMem 1 := by
    ext o
    simp [adelicMap, E]
  refine Multiplicative.toAdd.injective (sub_eq_zero.mpr ?_)
  rw [hcomp, LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, LinearEquiv.ker_comp,
    (Submodule.Quotient.equiv _ _ E
      (LinearMap.range_comp (adelicMap H.finite_notMem 1) E.toLinearMap).symm).finrank_eq]

/-- For a family `O` satisfying `IsAdelic`, an idele whose value at each `x` is a unit of `O x`
times a nonzero element `g` of `K` independent of `x` has degree zero. -/
theorem degree_eq_one_of_forall_eq_mul (a : (adeles O)ˣ) (u : ∀ x, (O x)ˣ) (g : Kˣ)
    (h : ∀ x, (a : adeles O).1 x = (u x : O x) * (g : K)) : H.degree a = 1 := by
  have ha : a = Units.map (integralAdele : (∀ x, O x) →ₐ[k] adeles O).toMonoidHom
      (MulEquiv.piUnits.symm u) * Units.map (constants H.finite_notMem).toMonoidHom g :=
    Units.ext (Subtype.ext (funext h))
  rw [ha, map_mul, H.degree_map_integralAdele, H.degree_map_constants, one_mul]

end IsAdelic

end CurveAdeles
