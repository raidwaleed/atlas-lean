/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AdmissibleSubgroup
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.Complement
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Projections onto admissible direct factors

The coordinate maps of an internal direct product commute with all operators preserving the
factors and with all inner automorphisms. The groups need not be finite or commutative.
-/

namespace MathlibExt

variable {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G]

private theorem coordinate_projection_laws {ι : Type*} [Finite ι] [DecidableEq ι]
    (H : ι → Subgroup G) (e : (∀ j, H j) ≃* G) (he : ∀ j (x : H j), e (Pi.mulSingle j x) = x)
    (hH : ∀ j, (H j).IsAdmissible A) (i : ι) :
    let p := fun x => (e.symm x i).val
    (∀ x y, p (x * y) = p x * p y) ∧ p 1 = 1 ∧
      (∀ (a : A) x, p (a • x) = a • p x) ∧ ∀ g x, p (g * x * g⁻¹) = g * p x * g⁻¹ := by
  let p : G →* G := (H i).subtype.comp ((Pi.evalMonoidHom (fun j => H j) i).comp e.symm)
  have hp (t : ∀ j, H j) : p (e t) = (t i).val := by
    change (e.symm (e t) i).val = _
    rw [e.symm_apply_apply]
  have hfix (x : G) (hx : x ∈ H i) : p x = x := by
    have h := hp (Pi.mulSingle i (⟨x, hx⟩ : H i))
    rwa [he, Pi.mulSingle_eq_same] at h
  -- The join of the other factors is the trivial subgroup when i is the only index.
  let K := ⨆ j, ⨆ (_ : j ≠ i), H j
  have hle (j : ι) (hji : j ≠ i) : H j ≤ K := le_iSup₂ (f := fun j (_ : j ≠ i) => H j) j hji
  have hker : p.ker = K := by
    let _ := Fintype.ofFinite ι
    apply le_antisymm
    · intro x hx
      have h : e.symm x ∈ K.comap e.toMonoidHom := by
        rw [← Finset.noncommProd_mulSingle (e.symm x)]
        refine Subgroup.noncommProd_mem _ _ fun j _ => ?_
        change e (Pi.mulSingle j (e.symm x j)) ∈ K
        rw [he]
        by_cases hji : j = i
        · subst j
          change p x ∈ K
          rw [MonoidHom.mem_ker.mp hx]
          exact K.one_mem
        · exact hle j hji (e.symm x j).property
      change e (e.symm x) ∈ K at h
      rwa [e.apply_symm_apply] at h
    · refine iSup_le fun j => iSup_le fun hji => ?_
      intro x hx
      have h := hp (Pi.mulSingle j (⟨x, hx⟩ : H j))
      rw [he, Pi.mulSingle_eq_of_ne (Ne.symm hji)] at h
      exact h
  refine ⟨p.map_mul, p.map_one, ?_, ?_⟩
  · intro a x
    let f := MulDistribMulAction.toMonoidHom G a
    have hstable : p.ker ≤ p.ker.comap f := by
      rw [hker]
      refine iSup_le fun j => iSup_le fun hji => ?_
      exact (show H j ≤ (H j).comap f from fun y hy => (hH j a y).mp hy).trans
        (Subgroup.comap_mono (hle j hji))
    have hx : x / p x ∈ p.ker := p.div_mem_ker_iff.mpr (hfix _ (e.symm x i).property).symm
    have h : f (x / p x) ∈ p.ker := hstable hx
    rw [map_div, p.div_mem_ker_iff, hfix (f (p x)) ((hH i a (p x)).mp (e.symm x i).property)] at h
    exact h
  · intro g x
    obtain ⟨u, rfl⟩ := e.surjective g
    obtain ⟨v, rfl⟩ := e.surjective x
    change p (e u * e v * (e u)⁻¹) = e u * p (e v) * (e u)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, hp, hp, ← he, ← he, ← map_mul, ← map_mul]
    apply congrArg e
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [Pi.mulSingle_eq_of_ne hji]

/-- **Projections onto admissible direct factors.** Let a group `A` act by automorphisms on `G`.
Suppose `n ≥ 1` and the `A`-invariant subgroups `H j` form an internal direct product: the
isomorphism `e` from their product to `G` restricts to the inclusion on every factor.
For each `i`, the projection onto `H i`, viewed as a map from `G` to itself, preserves products
and the identity and commutes with the action of `A` and with every inner automorphism of `G`.
The lower bound on `n` ensures a factor exists; the proof only needs the given index `i`. -/
public theorem normal_admissible_coordinate_projections (n : ℕ) (_hn : 1 ≤ n)
    (H : Fin n → Subgroup G) (e : (∀ j, H j) ≃* G) (he : ∀ j (x : H j), e (Pi.mulSingle j x) = x)
    (hH : ∀ j, (H j).IsAdmissible A) (i : Fin n) :
    let p := fun x => (e.symm x i).val
    (∀ x y, p (x * y) = p x * p y) ∧ p 1 = 1 ∧
      (∀ (a : A) x, p (a • x) = a • p x) ∧ ∀ g x, p (g * x * g⁻¹) = g * p x * g⁻¹ :=
  coordinate_projection_laws H e he hH i

/-! ## Fitting's lemma for groups with operators -/

private theorem exists_bijOn_iterate_range {X : Type*} [Finite X] (f : X → X) :
    ∃ n : ℕ, 0 < n ∧ Set.BijOn f^[n] (Set.range f^[n]) (Set.range f^[n]) := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨k, -, hk⟩ := Finset.image_iterate_stabilises_le_card (s := Finset.univ) (f := f)
    (fun _ _ => Finset.mem_univ _)
  let n := k + 1
  have h : f '' Set.range f^[n] = Set.range f^[n] := by
    rw [← Set.range_comp, ← Function.iterate_succ']
    have he := (hk (n + 1) (by omega)).trans (hk n (by omega)).symm
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      congrArg (fun s : Finset X => (s : Set X)) he
  have hb : Set.BijOn f (Set.range f^[n]) (Set.range f^[n]) :=
    ((Set.toFinite _).surjOn_iff_bijOn_of_mapsTo (Set.mapsTo_iff_image_subset.mpr h.le)).mp h.ge
  exact ⟨n, Nat.succ_pos _, hb.iterate n⟩

open scoped Pointwise in
private theorem fitting_alternative [Finite G] (f : G →* G)
    (hind : ∀ B C : Subgroup G, B.IsAdmissible A → C.IsAdmissible A → B.IsComplement' C →
      (∀ x ∈ B, ∀ y ∈ C, Commute x y) → B = ⊥ ∨ C = ⊥)
    (ha : ∀ (a : A) x, f (a • x) = a • f x)
    (hc : ∀ g x, f (g * x * g⁻¹) = g * f x * g⁻¹) :
    Function.Bijective f ∨ ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] x = 1 := by
  obtain ⟨n, hn, hb⟩ := exists_bijOn_iterate_range f
  let F : Monoid.End G := f
  let h : G →* G := F ^ n
  change Set.BijOn h h.range h.range at hb
  have hact (a : A) : Function.Commute h (fun x => a • x) :=
    Function.Commute.iterate_left (f := f) (g := fun x => a • x) (ha a) n
  have hconj (g : G) : Function.Commute h (fun x => g * x * g⁻¹) :=
    Function.Commute.iterate_left (f := f) (g := fun x => g * x * g⁻¹) (hc g) n
  have hk : h.ker.IsAdmissible A := by
    apply (Subgroup.isAdmissible_iff_smul_mem A _).mpr
    intro a x hx
    exact (hact a x).trans (by simp [MonoidHom.mem_ker.mp hx])
  have hr : h.range.IsAdmissible A := by
    apply (Subgroup.isAdmissible_iff_smul_mem A _).mpr
    rintro a _ ⟨x, rfl⟩
    exact ⟨a • x, hact a x⟩
  have hnormal : h.range.Normal := by
    constructor
    rintro _ ⟨x, rfl⟩ g
    exact ⟨g * x * g⁻¹, hconj g x⟩
  -- On the stable image, injectivity gives a trivial intersection and surjectivity gives
  -- the factorization x = (x / y) * y with h y = h x.
  have hd : Disjoint h.ker h.range := Subgroup.disjoint_def.mpr fun hx hy =>
    hb.injOn hy h.range.one_mem ((MonoidHom.mem_ker.mp hx).trans h.map_one.symm)
  have hprod : h.ker.IsComplement' h.range := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hd (Set.eq_univ_of_forall fun x => ?_)
    obtain ⟨y, hy, he⟩ := hb.surjOn (show h x ∈ h.range from ⟨x, rfl⟩)
    exact Set.mem_mul.mpr ⟨x / y, h.div_mem_ker_iff.mpr he.symm, y, hy, div_mul_cancel x y⟩
  rcases hind _ _ hk hr hprod (fun x hx y hy =>
    Subgroup.commute_of_normal_of_disjoint _ _ h.normal_ker hnormal hd x y hx hy) with hker | him
  · have hi : Function.Injective f^[n] := (MonoidHom.ker_eq_bot_iff h).mp hker
    rw [← Function.iterate_pred_comp_of_pos f hn] at hi
    exact Or.inl (Finite.injective_iff_bijective.mp hi.of_comp)
  · right
    refine ⟨n, hn, fun x => Subgroup.mem_bot.mp ?_⟩
    rw [← him]
    exact ⟨x, rfl⟩

/-- **Fitting's lemma for a group with operators.** Let `A` act by automorphisms on a finite
nontrivial group `G`. Suppose that whenever two `A`-invariant subgroups commute elementwise and
every element of `G` is uniquely a product of an element of each, one subgroup is trivial.
Let `f` be an endomorphism commuting with `A` and with every inner automorphism of `G`.
Exactly one of the following holds: `f` is bijective, or some positive iterate sends every
element to the identity. Bijectivity here gives an admissible automorphism, since the inverse
of an equivariant bijection is equivariant. -/
public theorem fitting_admissible_indecomposable [Finite G] [Nontrivial G] (f : G →* G)
    (hind : ∀ B C : Subgroup G, B.IsAdmissible A → C.IsAdmissible A → B.IsComplement' C →
      (∀ x ∈ B, ∀ y ∈ C, Commute x y) → B = ⊥ ∨ C = ⊥)
    (ha : ∀ (a : A) x, f (a • x) = a • f x)
    (hc : ∀ g x, f (g * x * g⁻¹) = g * f x * g⁻¹) :
    let nil := ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] x = 1
    (Function.Bijective f ∨ nil) ∧ ¬ (Function.Bijective f ∧ nil) :=
  ⟨fitting_alternative f hind ha hc, fun ⟨hb, n, _, hn⟩ =>
    not_subsingleton G ⟨fun x y => hb.1.iterate n ((hn x).trans (hn y).symm)⟩⟩

end MathlibExt
