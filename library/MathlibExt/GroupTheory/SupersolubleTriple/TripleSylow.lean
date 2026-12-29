/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SupersolubleTriple.NormalSylow
import MathlibExt.GroupTheory.DoubleCosetCard

/-!
# Sylow subgroups of product factors

A factorization lets us put normal Sylow subgroups of the two factors in a common
Sylow subgroup. Comparing orders then gives equality with their set product. With
three pairwise factorizations the third Sylow subgroup and all its conjugates lie
in that product.
-/

@[expose] public section

namespace SupersolubleTriple

open Subgroup MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted
open scoped Pointwise

variable {G : Type} [Group G] {p : ℕ}

/-- The size of the set product of two subgroups times the order of their intersection
is the product of their orders, by `DoubleCoset.ncard_eq_card_mul_relIndex` at the
identity. Infinite cardinalities count as zero. No normality is needed. -/
theorem card_product (A B : Subgroup G) :
    ((A : Set G) * (B : Set G)).ncard * Nat.card (A ⊓ B : Subgroup G) =
      Nat.card A * Nat.card B := by
  have he := DoubleCoset.ncard_eq_card_mul_relIndex A B 1
  have hid : B.map (MulAut.conj (1 : G)).toMonoidHom = B :=
    mem_normalizer_iff_map_conj_eq.mp (normalizer (B : Set G)).one_mem
  rw [DoubleCoset.doubleCoset, subgroup_mul_singleton A.one_mem, hid] at he
  rw [he, mul_assoc, inf_comm, relIndex_mul_card, mul_comm]

variable [Finite G] [Fact p.Prime]

/-- `X` lies in `A`, is normalized by `A`, and has order `p` raised to the exponent
of `p` in the prime factorization of the order of `A`. For a finite group and a prime
`p` this describes a normal Sylow `p`-subgroup of `A` in the ambient group. -/
structure Part (p : ℕ) (A X : Subgroup G) : Prop where
  le : X ≤ A
  normalizes : A ≤ normalizer X
  card : Nat.card X = p ^ (Nat.card A).factorization p

variable {A B C X Y Z : Subgroup G}

private theorem exists_part (h : IsSupersoluble A)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) : ∃ X, Part p A X := by
  let P : Sylow p A := Classical.arbitrary _
  have hn := normal_sylow h (fun q hq hd => hmax q hq (hd.trans A.card_subgroup_dvd_card)) P
  let X := P.1.map A.subtype
  have hx : X ≤ A := map_subtype_le _
  refine ⟨X, hx, (normal_subgroupOf_iff_le_normalizer hx).mp ?_, ?_⟩
  · have he : X.subgroupOf A = P.1 := map_subtype_inj.mp (map_subgroupOf_eq_of_le hx)
    rwa [he]
  · exact (card_map_of_injective A.subtype_injective).trans P.card_eq_multiplicity

omit [Finite G] [Fact p.Prime] in
private theorem Part.conj (hX : Part p A X) {a : G} (ha : a ∈ A) :
    MulAut.conj a • X = X := by
  exact mem_normalizer_iff_map_conj_eq.mp (hX.normalizes ha)

private theorem common_sylow (hX : Part p A X) (hY : Part p B Y)
    (hAB : (A : Set G) * (B : Set G) = Set.univ) :
    ∃ P : Sylow p G, X ≤ P.1 ∧ Y ≤ P.1 := by
  obtain ⟨P, hx⟩ := (IsPGroup.of_card hX.card).exists_le_sylow
  obtain ⟨Q, hy⟩ := (IsPGroup.of_card hY.card).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (show g ∈ (A : Set G) * (B : Set G) by
    rw [hAB]; exact Set.mem_univ _)
  rw [mul_smul] at hg
  refine ⟨b • Q, ?_, ?_⟩
  · have he : a⁻¹ • P = b • Q := by rw [← hg, inv_smul_smul]
    rw [← he, Sylow.coe_subgroup_smul, ← hX.conj (A.inv_mem ha)]
    exact pointwise_smul_le_pointwise_smul_iff.mpr hx
  · rw [Sylow.coe_subgroup_smul, ← hY.conj hb]
    exact pointwise_smul_le_pointwise_smul_iff.mpr hy

private theorem product_sylow (hX : Part p A X) (hY : Part p B Y)
    (hAB : (A : Set G) * (B : Set G) = Set.univ) :
    ∃ P : Sylow p G, (X : Set G) * (Y : Set G) = (P : Set G) := by
  obtain ⟨P, hx, hy⟩ := common_sylow hX hY hAB
  refine ⟨P, Set.eq_of_subset_of_ncard_le (Subgroup.mul_subset (H := P.1) hx hy) ?_⟩
  have hab := card_product A B
  rw [hAB, Set.ncard_univ] at hab
  have he := congrArg (fun n : ℕ => n.factorization p) hab
  simp only [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply] at he
  have hi : Nat.card (X ⊓ Y : Subgroup G) ≤
      p ^ (Nat.card (A ⊓ B : Subgroup G)).factorization p := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp ((IsPGroup.of_card hX.card).to_le
      (inf_le_left : X ⊓ Y ≤ X))
    rw [hn]
    have hp : p.Prime := Fact.out
    apply Nat.pow_le_pow_right hp.pos
    rw [← hp.pow_dvd_iff_le_factorization Nat.card_pos.ne', ← hn]
    exact card_dvd_of_le (inf_le_inf hX.le hY.le)
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := (X ⊓ Y : Subgroup G)))
  rw [card_product, hX.card, hY.card, ← pow_add, ← he, pow_add]
  change (P.1 : Set G).ncard * _ ≤ _
  rw [← Nat.card_coe_set_eq]
  change Nat.card P.1 * _ ≤ _
  rw [P.card_eq_multiplicity]
  exact Nat.mul_le_mul_left _ hi

private theorem permutes_conjugate (hX : Part p A X) (hY : Part p B Y)
    (hAB : (A : Set G) * (B : Set G) = Set.univ) (g : G) :
    Commute (X : Set G) ((MulAut.conj g • Y : Subgroup G) : Set G) := by
  obtain ⟨P, hP⟩ := product_sylow hX hY hAB
  have he : (Y : Set G) * (X : Set G) = (X : Set G) * (Y : Set G) := by
    rw [hP]
    simpa only [mul_inv_rev, inv_coe_set, Sylow.coe_coe] using
      congrArg Inv.inv (show (X : Set G) * (Y : Set G) = (P.1 : Set G) from hP)
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (show g ∈ (A : Set G) * (B : Set G) by
    rw [hAB]; exact Set.mem_univ _)
  rw [map_mul, mul_smul, hY.conj hb]
  have hc := congrArg (fun s => (MulAut.conj a) '' s) he.symm
  simp only [Set.image_mul] at hc
  change Commute ((MulAut.conj a • X : Subgroup G) : Set G)
    ((MulAut.conj a • Y : Subgroup G) : Set G) at hc
  rwa [hX.conj ha] at hc

private theorem le_sylow_of_commute (P : Sylow p G) (hZ : IsPGroup p Z)
    (h : Commute (P : Set G) (Z : Set G)) : Z ≤ P.1 := by
  let T : Subgroup G := {
    carrier := (P : Set G) * (Z : Set G)
    one_mem' := ⟨1, P.1.one_mem, 1, Z.one_mem, one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨a, ha, b, hb, rfl⟩
      have hm : y * a ∈ (P : Set G) * (Z : Set G) := h.eq.ge (Set.mul_mem_mul hy ha)
      obtain ⟨c, hc, d, hd, he⟩ := Set.mem_mul.mp hm
      exact ⟨x * c, P.1.mul_mem hx hc, d * b, Z.mul_mem hd hb, by
        change x * c * (d * b) = x * y * (a * b)
        rw [mul_assoc, ← mul_assoc c, he]; simp only [mul_assoc]⟩
    inv_mem' := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [mul_inv_rev]
      exact h.eq.ge (Set.mul_mem_mul (Z.inv_mem hy) (P.1.inv_mem hx)) }
  have ht : IsPGroup p T := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hZ
    refine isPGroup_iff_card_dvd_pow.mpr ⟨(Nat.card G).factorization p + n, ?_⟩
    rw [pow_add, ← hn, ← P.card_eq_multiplicity, ← card_product]
    change Nat.card ↥((P.1 : Set G) * (Z : Set G)) ∣ _
    rw [Nat.card_coe_set_eq]
    exact dvd_mul_right _ _
  have hp : P.1 ≤ T := Set.subset_mul_left _ Z.one_mem
  exact (show Z ≤ T from Set.subset_mul_right _ P.1.one_mem).trans
    (P.maximal_isPGroup.2 ht hp)

private theorem conjugate_le (hX : Part p A X) (hY : Part p B Y) (hZ : Part p C Z)
    (hBC : (B : Set G) * (C : Set G) = Set.univ)
    (hCA : (C : Set G) * (A : Set G) = Set.univ)
    {P : Sylow p G} (hP : (X : Set G) * (Y : Set G) = (P : Set G)) (g : G) :
    MulAut.conj g • Z ≤ P.1 := by
  have hAC : (A : Set G) * (C : Set G) = Set.univ := by
    simpa only [mul_inv_rev, inv_coe_set, Set.inv_univ] using congrArg Inv.inv hCA
  apply le_sylow_of_commute P ((IsPGroup.of_card hZ.card).of_equiv (equivSMul _ Z))
  rw [← hP]
  exact (permutes_conjugate hX hZ hAC g).mul_left (permutes_conjugate hY hZ hBC g)

omit [Finite G] [Fact p.Prime] in
private theorem same_sylow {P Q : Sylow p G} (hX : X ≤ P.1) (hY : Y ≤ P.1)
    (hQ : (X : Set G) * (Y : Set G) = (Q : Set G)) : Q = P := by
  have hle : Q.1 ≤ P.1 := hQ.ge.trans (Subgroup.mul_subset (H := P.1) hX hY)
  exact Sylow.ext (Q.maximal_isPGroup.eq_of_ge P.isPGroup hle).symm

/-- Suppose a finite group is the set product of any two of three supersoluble
subgroups and `p` is a prime at least as large as every prime divisor of its order.
There is a normal Sylow `p`-subgroup which is the set product of each pair of
corresponding Sylow subgroups of the three factors. -/
theorem triple_sylow (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p)
    (ha : IsSupersoluble A) (hb : IsSupersoluble B) (hc : IsSupersoluble C)
    (hAB : (A : Set G) * (B : Set G) = Set.univ)
    (hBC : (B : Set G) * (C : Set G) = Set.univ)
    (hCA : (C : Set G) * (A : Set G) = Set.univ) :
    ∃ (P : Sylow p G) (X Y Z : Subgroup G), P.Normal ∧ Part p A X ∧ Part p B Y ∧
      Part p C Z ∧ (X : Set G) * (Y : Set G) = (P : Set G) ∧
      (Y : Set G) * (Z : Set G) = (P : Set G) ∧ (Z : Set G) * (X : Set G) = (P : Set G) := by
  obtain ⟨X, hX⟩ := exists_part ha hmax
  obtain ⟨Y, hY⟩ := exists_part hb hmax
  obtain ⟨Z, hZ⟩ := exists_part hc hmax
  obtain ⟨P, hP⟩ := product_sylow hX hY hAB
  obtain ⟨Q, hQ⟩ := product_sylow hY hZ hBC
  obtain ⟨S, hS⟩ := product_sylow hZ hX hCA
  have hx : X ≤ P.1 := (Set.subset_mul_left _ Y.one_mem).trans hP.le
  have hy : Y ≤ P.1 := (Set.subset_mul_right _ X.one_mem).trans hP.le
  have hz : Z ≤ P.1 := by simpa using conjugate_le hX hY hZ hBC hCA hP 1
  have eQ := same_sylow hy hz hQ
  have eS := same_sylow hz hx hS
  subst Q S
  refine ⟨P, X, Y, Z, ?_, hX, hY, hZ, hP, hQ, hS⟩
  constructor
  intro x h g
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (hP.ge h)
  rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
  exact P.1.mul_mem (conjugate_le hY hZ hX hCA hAB hQ g (smul_mem_pointwise_smul _ _ _ ha))
    (conjugate_le hZ hX hY hAB hBC hS g (smul_mem_pointwise_smul _ _ _ hb))

end SupersolubleTriple
