/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LabelResolution

/-!
# Coherent shortening at intersections containing infinitely generated groups
-/

@[expose] public section

open Set Filter Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G U : Type*} [Group G] [Group U] {f : G →* U}

-- Transport data for an element with infinite-order image in a non-finitely generated group.
structure Flag (f : G →* U) where
  -- The element transporting the subgroup.
  g : G
  -- A subgroup that is not finitely generated.
  L : Subgroup G
  large : ¬ L.FG
  -- An element of `L` whose image has infinite order.
  a : L
  infinite : ¬ IsOfFinOrder (f a)
  -- An element commuting with the image of `a`.
  value : U
  commutes : Commute value (f a)

namespace Flag

-- The group acts on transport data by left multiplication on the element `g`.
instance instMulActionFlag : MulAction G (Flag f) where
  smul g z := { z with g := g * z.g }
  one_smul z := by change { z with g := 1 * z.g } = z; rw [one_mul]
  mul_smul g h z := by
    change { z with g := g * h * z.g } = { z with g := g * (h * z.g) }
    rw [mul_assoc]

-- The subgroup carried by a flag.
def carrier (z : Flag f) : Subgroup G := z.L.map (MulAut.conj z.g).toMonoidHom

private theorem carrier_smul (g : G) (z : Flag f) :
    (g • z).carrier = z.carrier.map (MulAut.conj g).toMonoidHom := by
  change z.L.map (MulAut.conj (g * z.g)).toMonoidHom =
    (z.L.map (MulAut.conj z.g).toMonoidHom).map _
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro x
  change g * z.g * x * (g * z.g)⁻¹ = g * (z.g * x * z.g⁻¹) * g⁻¹
  group

private theorem carrier_not_fg (z : Flag f) : ¬ z.carrier.FG := by
  intro hf
  obtain ⟨A, ha, hfin⟩ := (Subgroup.fg_iff _).mp hf
  let e := MulAut.conj z.g
  refine z.large ((Subgroup.fg_iff _).mpr ⟨e.symm.toMonoidHom '' A, ?_, hfin.image _⟩)
  have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    apply MonoidHom.ext; exact e.symm_apply_apply
  rw [← MonoidHom.map_closure, ha, carrier, Subgroup.map_map, he, Subgroup.map_id]

-- The carrier labels associated with all flags of a representation.
def labels (f : G →* U) : Labels f (Flag f) where
  val z := f z.g * z.value * (f z.g)⁻¹
  carries H z := z.carrier ≤ H
  equiv := by
    intro g z
    change f (g * z.g) * z.value * (f (g * z.g))⁻¹ = _
    rw [map_mul]; group
  conj g A z := by
    rw [carrier_smul, Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective]
  mono h _ hz := hz.trans h
  meet hx hy := le_inf hx hy
  witness := by
    intro L z hz
    refine ⟨_, hz (Subgroup.mem_map_of_mem (MulAut.conj z.g).toMonoidHom z.a.property), ?_⟩
    change (¬ IsOfFinOrder (f (z.g * z.a * z.g⁻¹))) ∧ Commute _ (f (z.g * z.a * z.g⁻¹))
    rw [map_mul, map_mul, map_inv]
    let e := MulAut.conj (f z.g)
    refine ⟨fun hn => ?_, z.commutes.map e⟩
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hn
    refine z.infinite (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, e.injective ?_⟩)
    rw [map_pow, map_one]; exact he

-- Flag labels satisfy the thickness requirement.
theorem thick (f : G →* U) : (labels f).Thick := fun _ z h => ⟨z.carrier, h, z.carrier_not_fg⟩

end Flag

-- A deformation with compatible centralizer corrections.
def Coherent (S : Subgroup U) (f : G →* U) (H : Set (Subgroup G)) : Prop :=
  ∃ (ψ : G →* S) (c : H → U), (∀ A : H, ∀ a ∈ A.val, (ψ a : U) = c A * f a * (c A)⁻¹) ∧
    ∀ A B : H, ∀ g : G, ∀ L : Subgroup G, ¬ L.FG → L ≤ A.val →
      L.map (MulAut.conj g).toMonoidHom ≤ B.val → ∀ a ∈ L, ¬ IsOfFinOrder (f a) →
        Guard (f a) ((f g)⁻¹ * ((c B)⁻¹ * (ψ g : U) * c A))

-- Deformations respecting flag labels give coherent deformations.
theorem coherent_of_flags {S : Subgroup U} {H : Set (Subgroup G)}
    (h : (Flag.labels f).Deforms S H) : Coherent S f H := by
  obtain ⟨ψ, v, hv, h⟩ := h
  choose c hc hh using fun A : H => h A A.property
  refine ⟨ψ, c, hc, fun A B g L hn hA hB a ha hi t ht => ?_⟩
  let z : Flag f := ⟨1, L, hn, ⟨a, ha⟩, hi, t, ht⟩
  have hz : (Flag.labels f).carries A.val z := by
    change L.map (MulAut.conj 1).toMonoidHom ≤ A.val
    rintro _ ⟨x, hx, rfl⟩
    simpa using hA hx
  have hg : (Flag.labels f).carries B.val (g • z) := by
    change L.map (MulAut.conj (g * 1)).toMonoidHom ≤ B.val
    rwa [mul_one]
  have he := hv g z
  rw [hh A z hz, hh B _ hg] at he
  change c B * (f (g * 1) * t * (f (g * 1))⁻¹) * (c B)⁻¹ =
    (ψ g : U) * (c A * (f 1 * t * (f 1)⁻¹) * (c A)⁻¹) * (ψ g : U)⁻¹ at he
  simp only [mul_one, map_one, one_mul, inv_one] at he
  let d := (f g)⁻¹ * ((c B)⁻¹ * (ψ g : U) * c A)
  suffices d * t * d⁻¹ = t from mul_inv_eq_iff_eq_mul.mp this
  calc
    _ = (f g)⁻¹ * (c B)⁻¹ * ((ψ g : U) * (c A * t * (c A)⁻¹) * (ψ g : U)⁻¹) *
        c B * f g := by unfold d; group
    _ = _ := by rw [← he]; group

end MathlibExt.GroupTheory.Shortening.Internal
