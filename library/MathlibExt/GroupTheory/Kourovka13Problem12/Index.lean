/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Basic
public import MathlibExt.GroupTheory.Kourovka13Problem12.LocalPresentation
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Finite-index changes and products in finite presentations
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup Filter

universe u

variable {A : Type u} [Group A]

/- A finite-index subgroup of a finitely presented group is finitely presented. -/
theorem finiteIndex_down (H : Subgroup A) [H.FiniteIndex] (hA : Group.IsFinitelyPresented A) :
    Group.IsFinitelyPresented H := by
  classical
  have : Group.FG A := by
    obtain ⟨_, _, hf, _⟩ := hA.out
    exact Group.fg_of_surjective hf
  have hH : Group.FG H := inferInstance
  obtain ⟨S, hs, hfin⟩ := Group.fg_iff.mp hH
  let X := A ⧸ H
  let p : X := QuotientGroup.mk (1 : A)
  let t (x : X) : A := if x = p then 1 else Quotient.out x
  have ht (x : X) : (QuotientGroup.mk (t x) : X) = x := by
    dsimp [t]
    split
    · exact ‹x = p›.symm
    · exact QuotientGroup.out_eq' x
  let c (g : A) (x : X) : H := ⟨(t (g • x))⁻¹ * (g * t x), by
    apply QuotientGroup.eq.mp
    rw [ht]
    change g • x = g • (QuotientGroup.mk (t x) : X)
    rw [ht]⟩
  have hc (g h : A) (x : X) : c (g * h) x = c g (h • x) * c h x := by
    apply Subtype.ext
    simp [c, mul_smul, mul_assoc]
  have hp (h : H) : h.val • p = p := by
    rw [← MulAction.mem_stabilizer_iff]
    exact show h.val ∈ MulAction.stabilizer A (QuotientGroup.mk 1 : A ⧸ H) by
      rw [MulAction.stabilizer_quotient]; exact h.property
  have hc' (h : H) : c h p = h := by
    apply Subtype.ext
    simp [c, hp, t]
  apply finitelyPresented_of_eventual_lift hH
  intro J Q _ L f hf
  let W (j : J) (g : A) : Equiv.Perm (X × Q j) :=
    { toFun z := (g • z.1, f j (c g z.1) * z.2)
      invFun z := (g⁻¹ • z.1, (f j (c g (g⁻¹ • z.1)))⁻¹ * z.2)
      left_inv := by rintro ⟨x, y⟩; simp
      right_inv := by rintro ⟨x, y⟩; simp }
  have : Finite X := finiteIndex_iff_finite_quotient.mp ‹H.FiniteIndex›
  have hW : EventuallyMul L W := by
    intro g h
    filter_upwards [eventually_all.mpr (fun x : X => hf (c g (h • x)) (c h x))] with j hj
    apply Equiv.Perm.ext
    rintro ⟨x, y⟩
    simp [W, Equiv.Perm.mul_apply, hc, hj, mul_smul, mul_assoc]
  obtain ⟨V, hV⟩ := hW.lift hA
  let b (j : J) (h : H) := (V j h.val (p, 1)).2
  let good (j : J) (h : H) := ∀ y : Q j, V j h.val (p, y) = (p, b j h * y)
  have he (j : J) (h : H) (e : V j h.val = W j h.val) : b j h = f j h := by
    simp [b, e, W, hc']
  have hgood : ∀ᶠ j in L, ∀ h : H, good j h := by
    filter_upwards [hfin.eventually_all.mpr (fun h _ => hV h.val)] with j hj
    intro h
    have hmem : h ∈ closure S := hs ▸ mem_top _
    induction hmem using closure_induction with
    | mem h hh =>
      intro y
      rw [he j h (hj h hh), hj h hh]
      simp [W, hp, hc']
    | one => simp [good, b]
    | mul x y _ _ hx hy =>
      intro z
      unfold b
      rw [coe_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hy, hx, hx]
      simp [mul_assoc]
    | inv x _ hx =>
      have hin (z : Q j) : V j (x⁻¹ : H).val (p, z) = (p, (b j x)⁻¹ * z) := by
        apply (V j x.val).injective
        rw [coe_inv, map_inv, ← Equiv.Perm.mul_apply, mul_inv_cancel, hx, mul_inv_cancel_left]
        rfl
      intro z
      unfold b
      rw [hin, hin]
      simp
  have hhom (j : J) (hj : ∀ h : H, good j h) : ∃ F : H →* Q j, ∀ h, F h = b j h := by
    refine ⟨{ toFun := b j, map_one' := by simp [b], map_mul' := ?_ }, fun _ => rfl⟩
    intro x y
    change (V j (x * y : H).val (p, 1)).2 = b j x * b j y
    rw [coe_mul, map_mul, Equiv.Perm.mul_apply, hj, hj, mul_one]
  let F (j) : H →* Q j := if hj : ∀ h, good j h then (hhom j hj).choose else 1
  refine ⟨F, fun h => ?_⟩
  filter_upwards [hgood, hV h.val] with j hj h'
  rw [show F j = _ from dite_eq_left hj, (hhom j hj).choose_spec, he j h h']

/- A finite extension of a finitely presented group is finitely presented. -/
theorem finiteIndex_up (H : Subgroup A) [H.FiniteIndex] (hH : Group.IsFinitelyPresented H) :
    Group.IsFinitelyPresented A := by
  have := finiteIndex_down (H.normalCore.subgroupOf H) hH
  have hN := Group.IsFinitelyPresented.equiv (subgroupOfEquivOfLe H.normalCore_le)
  exact isFinitelyPresented_of_normal H.normalCore hN inferInstance

/- A virtually cyclic group is finitely presented. -/
theorem fp_virtuallyCyclic [Group.IsVirtuallyCyclic A] : Group.IsFinitelyPresented A := by
  obtain ⟨H, hc, hi, _⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal A
  obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := H)
  let f := zpowersHom H g
  have hf : Function.Surjective f := by
    intro h
    obtain ⟨n, rfl⟩ := hg h
    exact ⟨Multiplicative.ofAdd n, rfl⟩
  obtain ⟨x, hx⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq f.ker).mp inferInstance
  have : Group.FG f.ker := by
    rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    exact ⟨{x}, by rw [← zpowers_eq_closure, hx], Set.finite_singleton _⟩
  exact finiteIndex_up H (.of_surjective f hf (IsFinitelyNormallyGenerated.of_FG _))

/- The product of two finitely presented groups is finitely presented. -/
private theorem fp_prod {B : Type*} [Group B] (hA : Group.IsFinitelyPresented A)
    (hB : Group.IsFinitelyPresented B) : Group.IsFinitelyPresented (A × B) := by
  let f := MonoidHom.fst A B
  have hf : Function.Surjective f := fun a => ⟨(a, 1), rfl⟩
  let e : B ≃* f.ker :=
    { toFun b := ⟨(1, b), rfl⟩
      invFun t := t.val.2
      left_inv := fun _ => rfl
      right_inv := fun t => Subtype.ext (Prod.ext (show t.val.1 = 1 from t.property).symm rfl)
      map_mul' := fun x y => Subtype.ext (Prod.ext (one_mul _).symm rfl) }
  exact isFinitelyPresented_of_normal f.ker (.equiv e)
    (.equiv (QuotientGroup.quotientKerEquivOfSurjective f hf).symm)

/- Finite direct products of finitely presented groups are finitely presented. -/
theorem fp_pi {I : Type*} [Finite I] {B : I → Type u} [∀ i, Group (B i)]
    (h : ∀ i, Group.IsFinitelyPresented (B i)) : Group.IsFinitelyPresented (∀ i, B i) := by
  classical
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    have := ih (B := fun i => B (e i)) (fun i => h (e i))
    let m : (∀ i, B i) ≃* (∀ i, B (e i)) :=
      { (Equiv.piCongrLeft B e).symm with map_mul' := fun _ _ => rfl }
    exact .equiv m.symm
  | h_empty => infer_instance
  | @h_option I _ ih =>
    have h' := fp_prod (h none) (ih (B := fun i => B (some i)) (fun i => h (some i)))
    let m : (∀ i, B i) ≃* B none × (∀ i, B (some i)) :=
      { Equiv.piOptionEquivProd with map_mul' := fun _ _ => rfl }
    exact .equiv m.symm

/- A group separated by finitely many virtually cyclic quotients is finitely presented. -/
theorem fp_of_vc_coordinates {I : Type*} [Finite I] {B : I → Type*}
    [∀ i, Group (B i)] [∀ i, Group.IsVirtuallyCyclic (B i)]
    (f : ∀ i, A →* B i) (hf : ∀ a : A, (∀ i, f i a = 1) → a = 1) :
    Group.IsFinitelyPresented A := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : ∀ (C : Type u) [Group C] (g : ∀ i, C →* B i),
      (∀ a : C, (∀ i ∈ s, g i a = 1) → a = 1) → Group.IsFinitelyPresented C := by
    induction s using Finset.induction_on with
    | empty =>
      intro C _ g hg
      have : Subsingleton C := ⟨fun x y => (hg x (by simp)).trans (hg y (by simp)).symm⟩
      infer_instance
    | insert i s _ ih =>
      intro C _ g hg
      have hk : Group.IsFinitelyPresented (g i).ker := by
        apply ih _ (fun j => (g j).comp (g i).ker.subtype)
        intro x hx
        apply Subtype.ext
        apply hg
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact x.property
        exact hx _ hj
      have := fp_virtuallyCyclic (A := (g i).range)
      exact isFinitelyPresented_of_normal (g i).ker hk
        (.equiv (QuotientGroup.quotientKerEquivRange (g i)).symm)
  exact aux Finset.univ A f fun x hx => hf x fun i => hx _ (Finset.mem_univ i)

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
