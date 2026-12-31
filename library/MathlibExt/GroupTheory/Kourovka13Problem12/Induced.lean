/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Weight
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Sigma

/-!
# Induced actions
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open MulAction

variable {G : Type*} [Group G]

/- The set induced from a set with an action of a subgroup: a coset together with a point. -/
@[ext]
structure Ind (V : Subgroup G) (X : Type*) where
  coset : G ⧸ V
  pt : X

namespace Ind

variable {V : Subgroup G} {X : Type*}

/- Comparison of coset representatives. -/
theorem mem_of_smul (g : G) (q : G ⧸ V) : (g • q).out⁻¹ * (g * q.out) ∈ V := by
  apply QuotientGroup.eq.mp
  rw [QuotientGroup.out_eq']
  exact (MulAction.Quotient.coe_smul_out V g q).symm

/- The element of `V` by which `g` acts in the fibre over a coset. -/
noncomputable def coc (g : G) (q : G ⧸ V) : V := ⟨(g • q).out⁻¹ * (g * q.out), mem_of_smul g q⟩

/- The identity acts trivially in the fibres. -/
private theorem coc_one (q : G ⧸ V) : coc 1 q = 1 := by
  apply Subtype.ext
  change ((1 : G) • q).out⁻¹ * (1 * q.out) = 1
  rw [one_smul, one_mul, inv_mul_cancel]

/- The cocycle identity for the action in the fibres. -/
theorem coc_mul (g h : G) (q : G ⧸ V) : coc (g * h) q = coc g (h • q) * coc h q := by
  apply Subtype.ext
  change ((g * h) • q).out⁻¹ * (g * h * q.out) =
    (g • h • q).out⁻¹ * (g * (h • q).out) * ((h • q).out⁻¹ * (h * q.out))
  rw [mul_smul]
  group

variable [MulAction V X]

/- The induced action. -/
noncomputable instance instMulAction : MulAction G (Ind V X) where
  smul g z := ⟨g • z.1, coc g z.1 • z.2⟩
  one_smul z := Ind.ext (one_smul G z.1) (by
    change coc (1 : G) z.1 • z.2 = z.2
    rw [coc_one, one_smul])
  mul_smul g h z := Ind.ext (mul_smul g h z.1) (by
    change coc (g * h) z.1 • z.2 = coc g (h • z.1) • coc h z.1 • z.2
    rw [coc_mul, mul_smul])

/- The action in coordinates. -/
private theorem smul_def (g : G) (q : G ⧸ V) (x : X) :
    g • (⟨q, x⟩ : Ind V X) = ⟨g • q, coc g q • x⟩ := rfl

/- An element fixes a coset if and only if its conjugate by the representative lies in the
subgroup. -/
theorem smul_coset (g : G) (q : G ⧸ V) : g • q = q ↔ q.out⁻¹ * g * q.out ∈ V := by
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm (a := q)]
  exact Iff.of_eq (congrArg (· = q) (MulAction.Quotient.coe_smul_out V g q).symm)

/- The action in the fibre over a fixed coset is by conjugation with the representative. -/
theorem coc_of_fix {g : G} {q : G ⧸ V} (h : g • q = q) : (coc g q).val = q.out⁻¹ * g * q.out := by
  change (g • q).out⁻¹ * (g * q.out) = _
  rw [h, mul_assoc]

/- Stabilizers in coordinates. -/
theorem mem_stabilizer (q : G ⧸ V) (x : X) (g : G) :
    g ∈ stabilizer G (⟨q, x⟩ : Ind V X) ↔ g • q = q ∧ coc g q • x = x := by
  rw [mem_stabilizer_iff, smul_def, Ind.mk.injEq]

/- Stabilizers in an induced set are stabilizers for the subgroup. -/
noncomputable def stabEquiv (q : G ⧸ V) (x : X) :
    stabilizer G (⟨q, x⟩ : Ind V X) ≃* stabilizer V x where
  toFun g := ⟨coc g.val q, ((mem_stabilizer q x g.val).mp g.property).2⟩
  invFun v := ⟨q.out * v.val.val * q.out⁻¹, by
    have h : (q.out * v.val.val * q.out⁻¹) • q = q := by
      rw [smul_coset]
      simp [mul_assoc]
    refine (mem_stabilizer q x _).mpr ⟨h, ?_⟩
    have hc : coc (q.out * v.val.val * q.out⁻¹) q = v.val := by
      apply Subtype.ext
      rw [coc_of_fix h]
      group
    rw [hc]
    exact v.property⟩
  left_inv g := by
    apply Subtype.ext
    have h := ((mem_stabilizer q x g.val).mp g.property).1
    change q.out * (coc g.val q).val * q.out⁻¹ = g.val
    rw [coc_of_fix h]
    group
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    have h : (q.out * v.val.val * q.out⁻¹) • q = q := by
      rw [smul_coset]
      simp [mul_assoc]
    change (coc (q.out * v.val.val * q.out⁻¹) q).val = v.val.val
    rw [coc_of_fix h]
    group
  map_mul' g h := by
    apply Subtype.ext
    have hh := ((mem_stabilizer q x h.val).mp h.property).1
    change coc (g.val * h.val) q = coc g.val q * coc h.val q
    rw [coc_mul, hh]

/- The orbits of the subgroup are those of the induced action. -/
private noncomputable def orbitMap : orbitRel.Quotient V X → orbitRel.Quotient G (Ind V X) :=
  Quotient.map' (fun x => ⟨((1 : G) : G ⧸ V), x⟩) (by
    rintro _ x ⟨v, rfl⟩
    have h : ((((1 : G) : G ⧸ V)).out * v.val * (((1 : G) : G ⧸ V)).out⁻¹) •
        ((1 : G) : G ⧸ V) = ((1 : G) : G ⧸ V) := by
      rw [smul_coset]
      simp [mul_assoc]
    refine ⟨_, Ind.ext h ?_⟩
    change coc _ _ • x = v • x
    congr 1
    apply Subtype.ext
    rw [coc_of_fix h]
    group)

/- The orbits of the subgroup correspond to the orbits of the induced action. -/
private theorem orbitMap_bijective : Function.Bijective (orbitMap (V := V) (X := X)) := by
  constructor
  · intro a b h
    induction a using Quotient.inductionOn' with | h x => ?_
    induction b using Quotient.inductionOn' with | h y => ?_
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact Quotient.sound ⟨coc g _, congrArg Ind.pt hg⟩
  · intro ω
    induction ω using Quotient.inductionOn' with | h z => ?_
    obtain ⟨q, x⟩ := z
    refine ⟨Quotient.mk'' x, Quotient.sound ?_⟩
    let g := (((1 : G) : G ⧸ V)).out * q.out⁻¹
    have h : g • q = ((1 : G) : G ⧸ V) := by
      rw [← MulAction.Quotient.coe_smul_out V, ← QuotientGroup.out_eq' ((1 : G) : G ⧸ V)]
      congr 1
      change _ * q.out⁻¹ * q.out = _
      rw [inv_mul_cancel_right]
    refine ⟨g, Ind.ext h ?_⟩
    change coc g q • x = x
    have hc : coc g q = 1 := by
      apply Subtype.ext
      change (g • q).out⁻¹ * (g * q.out) = 1
      rw [h]
      change _ * (_ * q.out⁻¹ * q.out) = _
      rw [inv_mul_cancel_right, inv_mul_cancel]
    rw [hc, one_smul]

/- Weighted orbit counts are unchanged by induction. -/
theorem weight_eq : weight G (Ind V X) = weight V X := by
  unfold weight
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (orbitMap_bijective (V := V) (X := X)))]
  refine finsum_congr fun ω => ?_
  induction ω using Quotient.inductionOn' with | h x => ?_
  rw [card_stabilizer_out, Equiv.ofBijective_apply,
    show orbitMap (Quotient.mk'' x) = Quotient.mk'' ⟨((1 : G) : G ⧸ V), x⟩ from rfl,
    card_stabilizer_out]
  rw [Nat.card_congr (stabEquiv ((1 : G) : G ⧸ V) x).toEquiv]

/- The induced action has finitely many orbits if the action of the subgroup has. -/
theorem finite_orbits [Finite (orbitRel.Quotient V X)] : Finite (orbitRel.Quotient G (Ind V X)) :=
  Finite.of_surjective _ (orbitMap_bijective (V := V) (X := X)).surjective

end Ind

section Sigma

variable {ι : Type*} {A : ι → Type*} [∀ i, MulAction G (A i)]

/- Stabilizers in a disjoint union. -/
theorem stabilizer_sigma (i : ι) (a : A i) :
    stabilizer G (⟨i, a⟩ : Σ i, A i) = stabilizer G a := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff]
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => Sigma.ext rfl (heq_of_eq h)⟩

/- The orbits of a disjoint union. -/
private def sigmaOrbit : (Σ i, orbitRel.Quotient G (A i)) → orbitRel.Quotient G
    (Σ i, A i) := fun p =>
  Quotient.map' (Sigma.mk p.1) (by rintro _ b ⟨g, rfl⟩; exact ⟨g, rfl⟩) p.2

/- The orbits of a disjoint union are the orbits of its parts. -/
private theorem sigmaOrbit_bijective : Function.Bijective (sigmaOrbit (G := G) (A := A)) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    induction a using Quotient.inductionOn' with | h x => ?_
    induction b using Quotient.inductionOn' with | h y => ?_
    obtain ⟨g, hg⟩ := Quotient.exact h
    obtain rfl : j = i := congrArg Sigma.fst hg
    refine Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨g, ?_⟩))
    exact eq_of_heq (Sigma.mk.inj hg).2
  · intro ω
    induction ω using Quotient.inductionOn' with | h z => ?_
    exact ⟨⟨z.1, Quotient.mk'' z.2⟩, rfl⟩

/- A finite disjoint union of sets with finitely many orbits has finitely many orbits. -/
theorem finite_orbits_sigma [Finite ι] [∀ i, Finite (orbitRel.Quotient G (A i))] :
    Finite (orbitRel.Quotient G (Σ i, A i)) :=
  Finite.of_surjective _ (sigmaOrbit_bijective (G := G) (A := A)).surjective

/- Weighted orbit counts are additive over finite disjoint unions of sets with finitely many
orbits. -/
theorem weight_sigma [Fintype ι] [∀ i, Finite (orbitRel.Quotient G (A i))] :
    weight G (Σ i, A i) = ∑ i, weight G (A i) := by
  classical
  let _ (i) := Fintype.ofFinite (orbitRel.Quotient G (A i))
  unfold weight
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (sigmaOrbit_bijective (G := G) (A := A))),
    finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun ω _ => ?_
  induction ω using Quotient.inductionOn' with | h x => ?_
  rw [card_stabilizer_out, Equiv.ofBijective_apply,
    show sigmaOrbit ⟨i, Quotient.mk'' x⟩ = Quotient.mk'' ⟨i, x⟩ from rfl,
    card_stabilizer_out, stabilizer_sigma]

end Sigma

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
