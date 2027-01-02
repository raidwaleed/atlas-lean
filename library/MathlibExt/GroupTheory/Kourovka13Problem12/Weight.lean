/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Transport
public import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Basic.Finite.Sum
public import Mathlib.Algebra.Group.Action.Sigma

/-!
# Weighted orbit counts of disjoint unions
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]

/- Points of an orbit have stabilizers of the same order. -/
theorem card_stabilizer_smul_eq (g : G) (x : X) :
    Nat.card (stabilizer G (g • x)) = Nat.card (stabilizer G x) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

/- The chosen representative of an orbit has a stabilizer of the same order. -/
theorem card_stabilizer_out (x : X) :
    Nat.card (stabilizer G (Quotient.mk'' x : orbitRel.Quotient G X).out) =
      Nat.card (stabilizer G x) := by
  obtain ⟨g, hg⟩ : orbitRel G X (Quotient.mk'' x : orbitRel.Quotient G X).out x :=
    Quotient.exact (Quotient.out_eq _)
  rw [← hg]
  exact card_stabilizer_smul_eq g x

/- Equivariantly isomorphic sets have the same weighted orbit count. -/
theorem weight_congr (e : X ≃ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    weight G X = weight G Y := by
  have hst (x : X) : stabilizer G (e x) = stabilizer G x := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← he, e.injective.eq_iff]
  let q : orbitRel.Quotient G X ≃ orbitRel.Quotient G Y := Quotient.congr e fun a b => by
    constructor
    · rintro ⟨g, hg⟩; exact ⟨g, by rw [← hg]; exact (he g b).symm⟩
    · rintro ⟨g, hg⟩; exact ⟨g, e.injective (by rw [← hg]; exact he g b)⟩
  unfold weight
  rw [← finsum_comp_equiv q]
  refine finsum_congr fun ω => ?_
  induction ω using Quotient.inductionOn' with
  | h x =>
    rw [card_stabilizer_out, show q (Quotient.mk'' x) = Quotient.mk'' (e x) from rfl,
      card_stabilizer_out, hst]

omit [MulAction G Y] in
/- Weighted orbit counts are preserved by bijections equivariant along an isomorphism. -/
theorem weight_equiv {H : Type*} [Group H] [MulAction H Y] (e : G ≃* H) (f : X ≃ Y)
    (hf : ∀ (g : G) x, f (g • x) = e g • f x) : weight G X = weight H Y := by
  have hst (x : X) : Nat.card (stabilizer H (f x)) = Nat.card (stabilizer G x) := by
    have h : stabilizer H (f x) = (stabilizer G x).map (e : G →* H) := by
      ext h
      rw [Subgroup.mem_map]
      constructor
      · intro hh
        refine ⟨e.symm h, ?_, e.apply_symm_apply h⟩
        rw [mem_stabilizer_iff, ← f.injective.eq_iff, hf, e.apply_symm_apply]
        exact hh
      · rintro ⟨g, hg, rfl⟩
        rw [mem_stabilizer_iff]
        exact (hf g x).symm.trans (congrArg f hg)
    rw [h]
    exact Subgroup.card_map_of_injective e.injective
  let q : orbitRel.Quotient G X ≃ orbitRel.Quotient H Y := Quotient.congr f fun a b => by
    constructor
    · rintro ⟨g, hg⟩; exact ⟨e g, by rw [← hg]; exact (hf g b).symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨e.symm g, f.injective (by rw [← hg, hf, e.apply_symm_apply])⟩
  unfold weight
  rw [← finsum_comp_equiv q]
  refine finsum_congr fun ω => ?_
  induction ω using Quotient.inductionOn' with
  | h x =>
    rw [card_stabilizer_out, show q (Quotient.mk'' x) = Quotient.mk'' (f x) from rfl,
      card_stabilizer_out, hst]

/- Weighted orbit counts are additive over disjoint unions of two sets with finitely many orbits.
-/
theorem weight_sum [Finite (orbitRel.Quotient G X)] [Finite (orbitRel.Quotient G Y)] :
    weight G (X ⊕ Y) = weight G X + weight G Y := by
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  let _ := Fintype.ofFinite (orbitRel.Quotient G Y)
  let i : orbitRel.Quotient G X → orbitRel.Quotient G (X ⊕ Y) :=
    Quotient.map' Sum.inl (by rintro _ b ⟨g, rfl⟩; exact ⟨g, rfl⟩)
  let j : orbitRel.Quotient G Y → orbitRel.Quotient G (X ⊕ Y) :=
    Quotient.map' Sum.inr (by rintro _ b ⟨g, rfl⟩; exact ⟨g, rfl⟩)
  have hb : Function.Bijective (Sum.elim i j) := by
    constructor
    · rintro (a | a) (b | b) h <;> induction a using Quotient.inductionOn' <;>
        induction b using Quotient.inductionOn' <;> obtain ⟨g, hg⟩ := Quotient.exact h
      · exact congrArg Sum.inl (Quotient.sound ⟨g, Sum.inl_injective hg⟩)
      · cases hg
      · cases hg
      · exact congrArg Sum.inr (Quotient.sound ⟨g, Sum.inr_injective hg⟩)
    · intro ω
      induction ω using Quotient.inductionOn' with
      | h x =>
        rcases x with x | y
        · exact ⟨Sum.inl (Quotient.mk'' x), rfl⟩
        · exact ⟨Sum.inr (Quotient.mk'' y), rfl⟩
  have hl (x : X) : stabilizer G (Sum.inl x : X ⊕ Y) = stabilizer G x := by
    ext g; exact Sum.inl_injective.eq_iff (a := g • x) (b := x)
  have hr (y : Y) : stabilizer G (Sum.inr y : X ⊕ Y) = stabilizer G y := by
    ext g; exact Sum.inr_injective.eq_iff (a := g • y) (b := y)
  unfold weight
  rw [← finsum_comp_equiv (Equiv.ofBijective _ hb), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun ω _ => ?_
    induction ω using Quotient.inductionOn' with
    | h x =>
      rw [card_stabilizer_out, Equiv.ofBijective_apply,
        show Sum.elim i j (Sum.inl (Quotient.mk'' x)) = Quotient.mk'' (Sum.inl x) from rfl,
        card_stabilizer_out, hl]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    induction ω using Quotient.inductionOn' with
    | h x =>
      rw [card_stabilizer_out, Equiv.ofBijective_apply,
        show Sum.elim i j (Sum.inr (Quotient.mk'' x)) = Quotient.mk'' (Sum.inr x) from rfl,
        card_stabilizer_out, hr]

/- A disjoint union of two sets with finitely many orbits has finitely many orbits. -/
theorem finite_orbits_sum [Finite (orbitRel.Quotient G X)] [Finite (orbitRel.Quotient G Y)] :
    Finite (orbitRel.Quotient G (X ⊕ Y)) := by
  let i : orbitRel.Quotient G X → orbitRel.Quotient G (X ⊕ Y) :=
    Quotient.map' Sum.inl (by rintro _ b ⟨g, rfl⟩; exact ⟨g, rfl⟩)
  let j : orbitRel.Quotient G Y → orbitRel.Quotient G (X ⊕ Y) :=
    Quotient.map' Sum.inr (by rintro _ b ⟨g, rfl⟩; exact ⟨g, rfl⟩)
  refine Finite.of_surjective (Sum.elim i j) fun ω => ?_
  induction ω using Quotient.inductionOn' with
  | h x =>
    rcases x with x | y
    · exact ⟨Sum.inl (Quotient.mk'' x), rfl⟩
    · exact ⟨Sum.inr (Quotient.mk'' y), rfl⟩

/- An equivariant image of a set with finitely many orbits has finitely many orbits. -/
theorem finite_orbits_congr [Finite (orbitRel.Quotient G X)] (f : X → Y)
    (hf : Function.Surjective f) (he : ∀ (g : G) x, f (g • x) = g • f x) :
    Finite (orbitRel.Quotient G Y) := by
  refine Finite.of_surjective (Quotient.map' f (by
    rintro _ b ⟨g, rfl⟩; exact ⟨g, (he g b).symm⟩) :
      orbitRel.Quotient G X → orbitRel.Quotient G Y) fun ω => ?_
  induction ω using Quotient.inductionOn' with | h y => ?_
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨Quotient.mk'' x, rfl⟩

/- Finitely many copies of the group acting on itself have finitely many orbits. -/
theorem finite_orbits_free (S : Type*) [Finite S] : Finite (orbitRel.Quotient G (Σ _ : S, G)) :=
  Finite.of_surjective (fun s : S => (Quotient.mk'' ⟨s, 1⟩ : orbitRel.Quotient G (Σ _ : S, G)))
    fun ω => by
      induction ω using Quotient.inductionOn' with
      | h x => exact ⟨x.1, Quotient.sound ⟨x.2⁻¹, Sigma.ext rfl (heq_of_eq (inv_mul_cancel x.2))⟩⟩

/- Weighted orbit counts are nonnegative. -/
theorem weight_nonneg : 0 ≤ weight G X :=
  finsum_nonneg fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)

/- The weighted orbit count of copies of the group acting on itself is the number of copies. -/
theorem weight_free (S : Type*) [Fintype S] : weight G (Σ _ : S, G) = Fintype.card S := by
  let q : S ≃ orbitRel.Quotient G (Σ _ : S, G) := Equiv.ofBijective
    (fun s => Quotient.mk'' ⟨s, 1⟩) ⟨fun a b h => by
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact (congrArg Sigma.fst hg).symm, fun ω => by
      induction ω using Quotient.inductionOn' with
      | h x => exact ⟨x.1, Quotient.sound ⟨x.2⁻¹, Sigma.ext rfl (heq_of_eq (inv_mul_cancel x.2))⟩⟩⟩
  unfold weight
  rw [← finsum_comp_equiv q, finsum_eq_sum_of_fintype]
  have h (s : S) : (Nat.card (stabilizer G (q s).out) : ℝ)⁻¹ = 1 := by
    have : stabilizer G (⟨s, 1⟩ : Σ _ : S, G) = ⊥ := by
      ext g
      rw [mem_stabilizer_iff, Subgroup.mem_bot]
      constructor
      · intro h
        have := eq_of_heq (Sigma.mk.inj h).2
        simpa using this
      · rintro rfl; exact one_smul _ _
    rw [show q s = Quotient.mk'' ⟨s, 1⟩ from rfl, card_stabilizer_out, this]
    simp
  rw [Finset.sum_congr rfl (fun s _ => h s), Finset.sum_const, Finset.card_univ, nsmul_one]

/- The empty set has weighted orbit count zero. -/
theorem weight_empty [IsEmpty X] : weight G X = 0 := by
  have : IsEmpty (orbitRel.Quotient G X) := ⟨fun ω => isEmptyElim ω.out⟩
  exact finsum_of_isEmpty _

/- The weighted orbit count of a point is the inverse of the order of the group. -/
theorem weight_unique [Unique X] : weight G X = (Nat.card G : ℝ)⁻¹ := by
  let ω₀ : orbitRel.Quotient G X := Quotient.mk'' default
  unfold weight
  rw [finsum_eq_single _ ω₀ (fun ω hω => (hω ?_).elim), card_stabilizer_out]
  · have : stabilizer G (default : X) = ⊤ := by
      ext g
      rw [mem_stabilizer_iff]
      exact ⟨fun _ => Subgroup.mem_top g, fun _ => Subsingleton.elim _ _⟩
    rw [this, Subgroup.card_top]
  · induction ω using Quotient.inductionOn' with
    | h x => exact congrArg _ (Subsingleton.elim _ _)

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
