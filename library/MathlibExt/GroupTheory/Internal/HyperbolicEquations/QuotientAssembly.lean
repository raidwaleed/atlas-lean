/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.RelativeDescent
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SkeletonCapture

/-!
# Assembling a lift over a normal subgroup with finitely presented quotient
-/

@[expose] public section

open MathlibExt.GroupTheory.Shortening.Internal

open Filter Set

namespace MathlibExt.GroupTheory.TreeAction.Internal.Approx

variable {G Q : Type*} [Group G] [Group Q] {A : Subgroup G} {N : Approx G}
  {n : ℕ} {q : A →* Q}

private theorem free_near (N : Approx G) (p : FreeGroup (Fin n) →* A)
    (b : ∀ i, FreeGroup (Fin n) →* N.U i)
    (hb : ∀ j i, b i (FreeGroup.of j) = N.rep (p (FreeGroup.of j)) i) (w : FreeGroup (Fin n)) :
    ∀ᶠ i in N.l, b i w = N.rep (p w) i := by
  induction w using FreeGroup.induction_on with
  | one => filter_upwards [N.one] with i hi; rw [map_one, map_one, Subgroup.coe_one, hi]
  | of j => exact Eventually.of_forall (hb j)
  | inv_of j h =>
    filter_upwards [h, N.inv (p (FreeGroup.of j))] with i hi he
    rw [map_inv, map_inv, Subgroup.coe_inv, hi, he]
  | mul x y hx hy =>
    filter_upwards [hx, hy, N.mul (p x) (p y)] with i hi hj he
    rw [map_mul, map_mul, Subgroup.coe_mul, he, hi, hj]

private theorem descendant_lift {F : Type*} [Group F] (p : F →* A)
    (hs : Function.Surjective (q.comp p)) (b : ∀ i, F →* N.U i)
    (hb : ∀ w, ∀ᶠ i in N.l, b i w = N.rep (p w) i) (a : N.Lift (q.ker.map A.subtype))
    (he : ∀ᶠ i in N.l, ∃ f : A →* N.U i, (∀ x : q.ker, f x = a.val x.val i) ∧
      ∀ w : F, f (p w) = b i w) :
    ∃ c : N.Lift A, ∀ᶠ i in N.l, ∀ x ∈ q.ker.map A.subtype, c.val x i = a.val x i := by
  classical
  have hh (i : N.I) : ∃ f : A →* N.U i, (∃ f' : A →* N.U i,
      (∀ x : q.ker, f' x = a.val x.val i) ∧ ∀ w : F, f' (p w) = b i w) →
      (∀ x : q.ker, f x = a.val x.val i) ∧ ∀ w : F, f (p w) = b i w := by
    by_cases h : ∃ f' : A →* N.U i, (∀ x : q.ker, f' x = a.val x.val i) ∧
        ∀ w : F, f' (p w) = b i w
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun he => (h he).elim⟩
  choose f hf using hh
  let ψ : A →* (∀ i, N.U i) := MonoidHom.mk' (fun x i => f i x) (fun x y => funext fun i =>
    map_mul (f i) x y)
  have hψ (x : A) : ∀ᶠ i in N.l, ψ x i = N.rep x i := by
    obtain ⟨w, hw⟩ := hs (q x)
    let d : q.ker := ⟨x * (p w)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, show q (p w) = q x from hw, mul_inv_cancel]⟩
    have hd : d.val * p w = x := by change x * (p w)⁻¹ * p w = x; group
    have h₁ := a.near _ (Subgroup.mem_map_of_mem A.subtype d.2)
    filter_upwards [he, h₁, hb w, N.mul d.val (p w)] with i hi ha hw' hm
    change f i x = N.rep (x : G) i
    rw [← hd, map_mul, (hf i hi).1 d, (hf i hi).2 w, hw']
    exact (congrArg (fun z => z * N.rep (p w) i) ha).trans hm.symm
  refine ⟨liftOfHom ψ hψ, ?_⟩
  filter_upwards [he] with i hi x hx
  obtain ⟨k, hk, rfl⟩ := hx
  change (liftOfHom ψ hψ).val k i = a.val k i
  rw [liftOfHom_apply]; exact (hf i hi).1 ⟨k, hk⟩

-- Assume `Detects G`. For a surjection from `A` onto a finitely presented group with relatively
-- finitely generated kernel, any lift of the kernel compatible with itself eventually agrees
-- uniformly on the kernel with some lift of `A`.
theorem extend_quotient [Group.IsFinitelyPresented Q] (hd : Detects G)
    (hs : Function.Surjective q) (hfg : RelativeFG (q.ker.map A.subtype))
    (a : N.Lift (q.ker.map A.subtype)) (hc : Compatible a a) :
    ∃ c : N.Lift A, ∀ᶠ i in N.l, ∀ x ∈ q.ker.map A.subtype, c.val x i = a.val x i := by
  obtain ⟨n, π, hπ, R, hf, hR⟩ := Group.IsFinitelyPresented.out (G := Q)
  choose t ht using fun j => hs (π (FreeGroup.of j))
  let p : FreeGroup (Fin n) →* A := FreeGroup.lift t
  have he : q.comp p = π := by
    apply FreeGroup.ext_hom
    intro j; simp only [MonoidHom.comp_apply, p, FreeGroup.lift_apply_of, ht]
  let b (i : N.I) := FreeGroup.lift (fun j => N.rep (p (FreeGroup.of j)) i)
  have hb := free_near N p b (fun _ _ => FreeGroup.lift_apply_of)
  let f (i : N.I) : q.ker →* N.U i := MonoidHom.mk' (fun x => a.val x.val i) (fun x y =>
    a.mul _ (Subgroup.mem_map_of_mem _ x.2) _ (Subgroup.mem_map_of_mem _ y.2) i)
  have hnorm (w : FreeGroup (Fin n)) : (q.ker.map A.subtype).map
      (MulAut.conj (p w : G)).toMonoidHom ≤ q.ker.map A.subtype := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨p w * x * (p w)⁻¹, ?_, rfl⟩
    change q (p w * x * (p w)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hx, mul_one, mul_inv_cancel]
  have hint : ∀ᶠ i in N.l, ∀ j : Fin n, Intertwines q p (f i) (b i) (FreeGroup.of j) := by
    refine eventually_all.mpr fun j => ?_
    let w := FreeGroup.of j
    filter_upwards [hc.relative hd hfg le_rfl (hnorm w), hb w] with i hi he x y hxy
    have hh := hi x.val (Subgroup.mem_map_of_mem _ x.2)
    have he' : (p w : G) * x.val.val * (p w : G)⁻¹ = y.val.val := congrArg A.subtype hxy
    rw [he'] at hh
    change b i w * a.val x.val i * (b i w)⁻¹ = a.val y.val i
    rw [he]; exact hh.symm
  have hrel : ∀ᶠ i in N.l, ∀ w ∈ R, Matches q p (f i) (b i) w := by
    refine hf.eventually_all.mpr fun w hw => ?_
    have hm : p w ∈ q.ker := by
      change w ∈ (q.comp p).ker
      rw [he, ← hR]; exact Subgroup.subset_normalClosure hw
    filter_upwards [hb w, a.near _ (Subgroup.mem_map_of_mem A.subtype hm)] with i hi ha
    exact ⟨⟨p w, hm⟩, rfl, hi.trans ha.symm⟩
  refine descendant_lift p (he.symm ▸ hπ) b hb a ?_
  filter_upwards [hint, hrel] with i hi hr
  have hw := intertwines_closure (q := q) (p := p) (f := f i) (b := b i)
    (FreeGroup.closure_range_of (Fin n)) (by rintro _ ⟨j, rfl⟩; exact hi j)
  have hk : Subgroup.normalClosure R = (q.comp p).ker := by rwa [he]
  exact descend_kernel (he.symm ▸ hπ) hw (matches_normal hk hw hr)

end MathlibExt.GroupTheory.TreeAction.Internal.Approx
