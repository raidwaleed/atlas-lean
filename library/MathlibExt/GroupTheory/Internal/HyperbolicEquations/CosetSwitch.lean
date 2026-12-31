/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.NetEdge
public import MathlibExt.GroupTheory.TreeAction.VertexStabilizers

/-!
# Testing relative generation by conjugating a regular action
-/

@[expose] public section

open MathlibExt.GroupTheory.Shortening.Internal

open Set Filter

namespace MathlibExt.GroupTheory.TreeAction.Internal.Switch

open Approx

variable {G : Type*} [Group G] (V : Subgroup G)

-- Indices for the finite approximations of the marked subgroup.
abbrev Index := Finset V × Finset {E : Subgroup G // E ≤ V ∧ Approx.IsAbelian E}

-- The subgroup retained at one index.
def part (i : Index V) : Subgroup G :=
  Subgroup.closure (V.subtype '' (i.1 : Set V)) ⊔
    sSup (Subtype.val '' (i.2 : Set {E : Subgroup G // E ≤ V ∧ Approx.IsAbelian E}))

private theorem part_relative (i : Index V) : RelativeFG (part V i) := by
  refine ⟨_, _, i.1.finite_toSet.image V.subtype, i.2.finite_toSet.image Subtype.val, ?_, rfl⟩
  rintro _ ⟨E, -, rfl⟩; exact E.property.2

private theorem part_le (i : Index V) : part V i ≤ V := by
  refine sup_le ((Subgroup.closure_le _).mpr ?_) (sSup_le ?_)
  · rintro _ ⟨x, -, rfl⟩; exact x.property
  · rintro _ ⟨E, -, rfl⟩; exact E.property.1

private theorem eventual_mem {x : G} (hx : x ∈ V) : ∀ᶠ i in atTop, x ∈ part V i := by
  classical
  filter_upwards [eventually_ge_atTop (({⟨x, hx⟩}, ∅) : Index V)] with i hi
  exact (le_sup_left : Subgroup.closure (V.subtype '' (i.1 : Set V)) ≤ part V i)
    (Subgroup.subset_closure ⟨⟨x, hx⟩, hi.1 (Finset.mem_singleton_self _), rfl⟩)

private theorem eventual_le {E : Subgroup G} (he : E ≤ V) (ha : Approx.IsAbelian E) :
    ∀ᶠ i in atTop, E ≤ part V i := by
  classical
  filter_upwards [eventually_ge_atTop ((∅, {⟨E, he, ha⟩}) : Index V)] with i hi
  exact le_sup_of_le_right (le_sSup ⟨⟨E, he, ha⟩, hi.2 (Finset.mem_singleton_self _), rfl⟩)

-- The approximation by left translations on two copies.
noncomputable abbrev net : Approx G where
  I := Index V
  l := atTop
  ne := by classical exact (inferInstance : (atTop : Filter (Index V)).NeBot)
  U _ := Equiv.Perm (G × Bool)
  group _ := inferInstance
  rep x _ := left x
  mul x y := Eventually.of_forall fun _ => left_mul _ _

-- The unmodified lift by left translations.
noncomputable def regular (A : Subgroup G) : (net V).Lift A where
  val x _ := left x
  mul x _ y _ _ := left_mul x y
  near _ _ := Eventually.of_forall fun _ => rfl

-- The lift conjugated by the switch at each index.
noncomputable def special : (net V).Lift V where
  val x i := MulAut.conj (flip (part V i)) (left x)
  mul x _ y _ i := by rw [left_mul, map_mul]
  near x hx := by
    filter_upwards [eventual_mem V hx] with i hi
    change flip (part V i) * left x * (flip (part V i))⁻¹ = left x
    rw [((commutes _).mpr hi).eq, mul_inv_cancel_right]

private theorem special_eq (i : Index V) (x : G) : (special V).val x i = left x ↔ x ∈ part V i := by
  change flip (part V i) * left x * (flip (part V i))⁻¹ = left x ↔ _
  rw [mul_inv_eq_iff_eq_mul, ← commute_iff_eq, commutes]

-- Choose the switched lift on the distinguished mark and regular lifts elsewhere.
private noncomputable def patch (A : Subgroup G) : (net V).Lift A := by
  classical
  exact if h : A = V then h.symm ▸ special V else regular V A

private theorem patch_self : patch V V = special V := by
  classical
  rw [patch, dite_eq_left (rfl : V = V)]

-- Eventual agreement with the regular lift on the required test elements.
private def Accurate {A : Subgroup G} (a : (net V).Lift A) : Prop :=
  ∀ E : Subgroup G, Testable E → E ≤ A → ∀ᶠ i in (net V).l, ∀ x ∈ E, a.val x i = left x

private theorem patch_accurate (A : Subgroup G) : Accurate V (patch V A) := by
  classical
  intro E he ha
  by_cases h : A = V
  · subst A
    rw [patch_self]
    exact (eventual_le V ha he.1).mono fun i hi x hx => (special_eq V i x).mpr (hi hx)
  · rw [patch, dite_eq_right h]; exact Eventually.of_forall fun _ _ _ => rfl

private theorem accurate_compatible {A B : Subgroup G} {a : (net V).Lift A} {b : (net V).Lift B}
    (ha : Accurate V a) (hb : Accurate V b) : Compatible a b := by
  intro g E he hA hB
  filter_upwards [ha E he hA, hb _ (he.conj g) hB] with i h₁ h₂ x hx
  have hm : g * x * g⁻¹ ∈ E.map (MulAut.conj g).toMonoidHom := Subgroup.mem_map_of_mem _ hx
  rw [h₂ _ hm, h₁ x hx]
  have h : left g⁻¹ = (left g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← left_mul, inv_mul_cancel]
    apply Equiv.ext
    rintro ⟨y, b⟩; simp [left]
  change left _ = left g * left x * (left g)⁻¹
  rw [left_mul, left_mul, h]

end MathlibExt.GroupTheory.TreeAction.Internal.Switch

namespace MathlibExt.GroupTheory.TreeAction.Internal

open Approx Switch

-- Assembly forces the indicated relative generation of the mark.
theorem generated_of_assembly {G : Type*} [Group G] (hd : Detects G)
    {A : Subgroup G} {M : Set (Subgroup G)} (ha : RelativeFG A)
    (hr : Reduces A M) (hm : AssemblesAt A M) (V : Subgroup G) (hv : V ∈ M) (hle : V ≤ A) :
    RelativeFG V := by
  let N := Switch.net V
  obtain ⟨b, hb⟩ := hm N (fun H => patch V H.val)
    (fun H L => accurate_compatible V (patch_accurate _ _) (patch_accurate _ _))
  have hc : Compatible b (regular V A) := by
    refine Compatible.enlarge hr (fun C hC => ⟨patch V C, ?_, hb ⟨C, hC⟩⟩)
    exact accurate_compatible V (patch_accurate V C)
      (fun _ _ _ => Eventually.of_forall fun _ _ _ => rfl)
  have hA : A.map (MulAut.conj 1).toMonoidHom ≤ A := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hi := hc.relative hd ha le_rfl hA
  have : N.l.NeBot := N.ne
  have hh := hb ⟨V, hv⟩
  change ∀ᶠ i in N.l, ∀ x ∈ V, b.val x i = (patch V V).val x i at hh
  rw [patch_self] at hh
  obtain ⟨i, h₁, h₂, h₃⟩ := (hi.and (hh.and N.one)).exists
  have he : V = part V i := by
    refine le_antisymm (fun x hx => (special_eq V i x).mp ?_) (part_le _ _)
    have h := h₁ x (hle hx)
    rw [one_mul, inv_one, mul_one, h₃, inv_one, one_mul, mul_one, h₂ x hx] at h
    exact h.symm
  exact he.symm ▸ part_relative V i

end MathlibExt.GroupTheory.TreeAction.Internal
