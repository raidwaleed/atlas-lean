/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.PairwiseFaithful
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.LinearCombination

/-!
# Signed counts of fixed cosets

For a subgroup `K` of a finite group, a finite set `s` of subgroups and integer weights on them, add
over the sets `J` of nonidentity elements of `K` the sign `(-1) ^ |J|` times the product of the
weights of the members of `s` that do not contain `J`. When the members of `s` are normal of prime
index with weights at least `2`, this sum multiplied by `-1` to the number of prime factors of the
order of `K`, counted with multiplicity, is nonnegative, and it is positive when only the identity
of `K` lies in all of them.

For a finite group of operators acting on a finite group `G`, sum over the sets `J` of nonidentity
operators the sign `(-1) ^ |J|` times the number of cosets of the subgroup fixed by `J` that are
fixed by an element `x` of `G`. If there is a nonidentity operator, this class function sums to `0`
over `G`, and its sum over each subgroup is divisible by the order of that subgroup. The class
stabilizer of `x` consists of the operators mapping `x` to a conjugate of `x`. The value at `x` is
`1` when its class stabilizer is trivial. For a coprime action of a soluble group it is `0` when the
class stabilizer of `x` fixes `x` and one of its nonidentity members fixes the centralizer of `x`
elementwise. For a coprime action of a nontrivial soluble group, suppose each nonidentity element
with nontrivial class stabilizer has a conjugate of this second kind. Suppose also that for each
prime some Sylow subgroup has all its nonidentity elements with nontrivial class stabilizer. Then
the value at the identity is `0`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction

section SignedSum

open Subgroup ArithmeticFunction

variable {A : Type} [Group A] [Finite A]

/-- The nonidentity elements of a subgroup of a finite group. -/
noncomputable def nonidentity (K : Subgroup A) : Finset A :=
  (Set.toFinite {a : A | a ∈ K ∧ a ≠ 1}).toFinset

/- Membership in `nonidentity K`. -/
private theorem mem_nonidentity {K : Subgroup A} {a : A} : a ∈ nonidentity K ↔ a ∈ K ∧ a ≠ 1 := by
  simp [nonidentity]

/- A subgroup has no nonidentity element exactly when it is trivial. -/
private theorem nonidentity_eq_empty {K : Subgroup A} : nonidentity K = ∅ ↔ K = ⊥ := by
  rw [Finset.eq_empty_iff_forall_notMem, eq_bot_iff]
  constructor
  · intro h a ha
    by_contra h1
    exact h a (mem_nonidentity.mpr ⟨ha, fun h2 => h1 (mem_bot.mpr h2)⟩)
  · intro h a ha
    exact (mem_nonidentity.mp ha).2 (mem_bot.mp (h (mem_nonidentity.mp ha).1))

open Classical in
/-- For a subgroup `K` of a finite group, the sum over the sets `J` of nonidentity elements of `K`
of `(-1) ^ |J|` times the product of the weights `m D` over the members `D` of `s` not containing
`J`. -/
noncomputable def signedSum (m : Subgroup A → ℤ) (K : Subgroup A) (s : Finset (Subgroup A)) : ℤ :=
  ∑ J ∈ (nonidentity K).powerset, (-1) ^ J.card * ∏ D ∈ s, if (J : Set A) ⊆ D then 1 else m D

open Classical in
/- For the empty family, the signed sum is `1` for the trivial subgroup and `0` otherwise. -/
private theorem signedSum_empty (m : Subgroup A → ℤ) (K : Subgroup A) :
    signedSum m K ∅ = if K = ⊥ then 1 else 0 := by
  unfold signedSum
  simp only [Finset.prod_empty, mul_one]
  rw [Finset.sum_powerset_neg_one_pow_card]
  simp only [nonidentity_eq_empty]

/- Adding a member `D` to the family: the signed sum is the weight of `D` times the former sum,
minus the weight less one times the former sum over `K ⊓ D`. -/
private theorem signedSum_insert [DecidableEq (Subgroup A)] (m : Subgroup A → ℤ) (K : Subgroup A)
    {D : Subgroup A} {s : Finset (Subgroup A)} (hD : D ∉ s) :
    signedSum m K (insert D s) = m D * signedSum m K s - (m D - 1) * signedSum m (K ⊓ D) s := by
  classical
  have h1 : signedSum m (K ⊓ D) s = ∑ J ∈ (nonidentity K).powerset, if (J : Set A) ⊆ D then
      (-1) ^ J.card * ∏ D' ∈ s, (if (J : Set A) ⊆ D' then 1 else m D') else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext J
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · intro h
      exact ⟨fun a ha => mem_nonidentity.mpr
        ⟨(mem_nonidentity.mp (h ha)).1.1, (mem_nonidentity.mp (h ha)).2⟩,
        fun a ha => (mem_nonidentity.mp (h ha)).1.2⟩
    · rintro ⟨h1, h2⟩ a ha
      exact mem_nonidentity.mpr
        ⟨⟨(mem_nonidentity.mp (h1 ha)).1, h2 ha⟩, (mem_nonidentity.mp (h1 ha)).2⟩
  rw [h1]
  unfold signedSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_insert hD]
  by_cases h : (J : Set A) ⊆ D
  · simp only [h, ite_true]
    ring
  · simp only [h, ite_false]
    ring

private theorem cardFactors_inf {K D : Subgroup A} [D.Normal] (hD : D.index.Prime)
    (hKD : ¬ K ≤ D) :
    cardFactors (Nat.card K) = cardFactors (Nat.card (K ⊓ D : Subgroup A)) + 1 := by
  have h1 : D.relIndex K = D.index := by
    rcases (Nat.dvd_prime hD).mp (relIndex_dvd_index_of_normal D K) with h | h
    · exact absurd (relIndex_eq_one.mp h) hKD
    · exact h
  have h2 := relIndex_mul_card D K
  rw [h1, inf_comm] at h2
  rw [← h2, cardFactors_mul hD.ne_zero Nat.card_pos.ne', cardFactors_apply_prime hD, add_comm]

/-- In a finite group, for normal subgroups of prime index with weights at least `2`, the signed sum
multiplied by `-1` to the number of prime factors of `|K|`, counted with multiplicity, is
nonnegative, and positive when no nonidentity element of `K` lies in all of them. -/
theorem signedSum_sign {m : Subgroup A → ℤ} (s : Finset (Subgroup A))
    (hs : ∀ D ∈ s, D.Normal ∧ D.index.Prime) (hm : ∀ D ∈ s, 2 ≤ m D) (K : Subgroup A) :
    0 ≤ (-1) ^ cardFactors (Nat.card K) * signedSum m K s ∧
      ((∀ a ∈ K, (∀ D ∈ s, a ∈ D) → a = 1) →
        0 < (-1) ^ cardFactors (Nat.card K) * signedSum m K s) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    rw [signedSum_empty]
    by_cases hK : K = ⊥
    · subst hK
      simp
    · simp only [hK, ite_false, mul_zero, le_refl, lt_self_iff_false, imp_false, true_and]
      intro h
      exact hK (eq_bot_iff.mpr fun a ha => mem_bot.mpr
        (h a ha fun D hD => absurd hD (Finset.notMem_empty D)))
  | @insert D s hDs ih =>
    have ihs := ih (fun D' h => hs D' (Finset.mem_insert_of_mem h))
      (fun D' h => hm D' (Finset.mem_insert_of_mem h))
    have hDn := (hs D (Finset.mem_insert_self D s)).1
    have hDp := (hs D (Finset.mem_insert_self D s)).2
    have hmD := hm D (Finset.mem_insert_self D s)
    rw [signedSum_insert m K hDs]
    by_cases hKD : K ≤ D
    · rw [inf_of_le_left hKD, show m D * signedSum m K s - (m D - 1) * signedSum m K s =
        signedSum m K s by ring]
      refine ⟨(ihs K).1, fun h => (ihs K).2 fun a ha hall => h a ha fun D' hD' => ?_⟩
      rcases Finset.mem_insert.mp hD' with rfl | h'
      · exact hKD ha
      · exact hall D' h'
    · have hsign : (-1 : ℤ) ^ cardFactors (Nat.card K) =
          -(-1) ^ cardFactors (Nat.card (K ⊓ D : Subgroup A)) := by
        rw [cardFactors_inf hDp hKD, pow_succ]
        ring
      have key : (-1 : ℤ) ^ cardFactors (Nat.card K) *
          (m D * signedSum m K s - (m D - 1) * signedSum m (K ⊓ D) s) =
          m D * ((-1) ^ cardFactors (Nat.card K) * signedSum m K s) +
            (m D - 1) * ((-1) ^ cardFactors (Nat.card (K ⊓ D : Subgroup A)) *
              signedSum m (K ⊓ D) s) := by
        linear_combination (-(m D - 1) * signedSum m (K ⊓ D) s) * hsign
      have h1 := mul_nonneg (by linarith : (0 : ℤ) ≤ m D) (ihs K).1
      rw [key]
      refine ⟨add_nonneg h1 (mul_nonneg (by linarith) (ihs (K ⊓ D)).1), fun h => ?_⟩
      refine add_pos_of_nonneg_of_pos h1 (mul_pos (by linarith) ((ihs (K ⊓ D)).2 ?_))
      intro a ha hall
      refine h a ha.1 fun D' hD' => ?_
      rcases Finset.mem_insert.mp hD' with rfl | h'
      · exact ha.2
      · exact hall D' h'

end SignedSum

section SignedWeight

open Subgroup MulAction

variable {A G : Type} [Group A] [Group G] {f : A →* MulAut G}

/- The sum over a subgroup `P` of the numbers of cosets of `H` fixed by its elements is a multiple
of the order of `P`. -/
private theorem card_dvd_sum_marks [Finite G] (H P : Subgroup G) [Fintype P] :
    Nat.card P ∣ ∑ x : P, marks H x := by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  have he := sum_card_fixedBy_eq_card_orbits_mul_card_group P (G ⧸ H)
  have hs : ∑ x : P, marks H x = ∑ x : P, Fintype.card (fixedBy (G ⧸ H) x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [marks, Nat.card_eq_fintype_card]
    rfl
  rw [hs, he, Nat.card_eq_fintype_card]
  exact dvd_mul_left _ _

/- The identity fixes every coset. -/
private theorem marks_one (L : Subgroup G) : marks L 1 = L.index := by
  rw [marks, fixedBy_one_eq_univ, Nat.card_univ]
  rfl

/- If some element of `B` does not map `x` to a conjugate of `x`, then `x` fixes no coset of the
subgroup fixed by `B`. -/
private theorem marks_eq_zero_of_not_le_classStab {B : Subgroup A} {x : G}
    (h : ¬ B ≤ classStab f x) : marks (fixedGroup f B) x = 0 :=
  marks_eq_zero _ fun _ hg => h (le_classStab_of_conj_mem hg)

private theorem le_fixedGroup_zpowers {t : A} {X : Subgroup G} (h : ∀ y ∈ X, f t y = y) :
    X ≤ fixedGroup f (zpowers t) := by
  let _ : MulAction A G := MulAction.compHom G f
  exact fun y hy _ hb => smul_eq_self_of_mem_zpowers hb (show t • y = y from h y hy)

/- The points fixed by `B ⊔ D` are those fixed by both `B` and `D`. -/
private theorem fixedGroup_sup (B D : Subgroup A) :
    fixedGroup f (B ⊔ D) = fixedGroup f B ⊓ fixedGroup f D := by
  rw [fixedGroup_eq_fixedPoints_subgroup, Subgroup.map_sup, fixedGroup_eq_fixedPoints_subgroup,
    fixedGroup_eq_fixedPoints_subgroup]
  exact SetLike.coe_injective (fixedPoints_subgroup_sup (MulAut G) G)

variable [Finite A] [Finite G]

omit [Finite G] in
/- For a coprime action of soluble operators, let `T` fix `x` and let the subgroup `L₀` of `T` fix
the centralizer of `x` elementwise. For every subgroup `B` of `T`, the element `x` fixes as many
cosets of the subgroup fixed by `B` as of the subgroup fixed by `L₀ ⊔ B`. -/
private theorem marks_fixedGroup_sup [Group.IsSolvable A]
    (co : Nat.Coprime (Nat.card A) (Nat.card G))
    {x : G} {T L₀ B : Subgroup A} (hx : x ∈ fixedGroup f T) (hBT : B ≤ T) (hL₀T : L₀ ≤ T)
    (hC : centralizer {x} ≤ fixedGroup f L₀) :
    marks (fixedGroup f B) x = marks (fixedGroup f (L₀ ⊔ B)) x := by
  have hxB : x ∈ fixedGroup f B := fun b hb => hx b (hBT hb)
  have hxLB : x ∈ fixedGroup f (L₀ ⊔ B) := fun b hb => hx b (sup_le hL₀T hBT hb)
  rw [marks_fixedGroup co B hxB, marks_fixedGroup co _ hxLB, fixedGroup_sup,
    ← inf_relIndex_right (fixedGroup f B),
    ← inf_relIndex_right (fixedGroup f L₀ ⊓ fixedGroup f B),
    inf_comm (fixedGroup f L₀) (fixedGroup f B), inf_assoc, inf_of_le_right hC]

/-- For a finite group of operators, the sum over the sets `J` of nonidentity operators of
`(-1) ^ |J|` times the number of cosets, of the subgroup fixed by `J`, that are fixed by `x`. An
infinite number counts as `0`. -/
noncomputable def signedWeight (f : A →* MulAut G) (x : G) : ℤ :=
  ∑ J ∈ (nonidentity (⊤ : Subgroup A)).powerset,
    (-1) ^ J.card * (marks (fixedGroup f (closure (J : Set A))) x : ℤ)

omit [Finite G] in
/- Conjugate elements have the same signed count. -/
private theorem signedWeight_conj (x g : G) : signedWeight f (g * x * g⁻¹) = signedWeight f x := by
  simp [signedWeight, marks_conj]

omit [Finite G] in
/- If there is a nonidentity operator, the signed counts sum to `0` over the group. -/
private theorem sum_signedWeight [Nontrivial A] [Fintype G] : ∑ x : G, signedWeight f x = 0 := by
  have hne : (nonidentity (⊤ : Subgroup A)).Nonempty := by
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    exact ⟨a, mem_nonidentity.mpr ⟨mem_top a, ha⟩⟩
  unfold signedWeight
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Nat.cast_sum, sum_marks]
  rw [← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_mul]

/- The sum of the signed counts over a subgroup is a multiple of its order. -/
private theorem card_dvd_sum_signedWeight (P : Subgroup G) [Fintype P] :
    (Nat.card P : ℤ) ∣ ∑ x : P, signedWeight f x := by
  unfold signedWeight
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun J _ => ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum]
  exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (card_dvd_sum_marks _ P)) _

omit [Finite G] in
/-- For a finite group of operators, the signed count at the identity is the sum over the sets `J`
of nonidentity operators of `(-1) ^ |J|` times the index of the subgroup fixed by `J`, where an
infinite index counts as `0`. -/
theorem signedWeight_one : signedWeight f 1 = ∑ J ∈ (nonidentity (⊤ : Subgroup A)).powerset,
    (-1) ^ J.card * ((fixedGroup f (closure (J : Set A))).index : ℤ) := by
  unfold signedWeight
  simp only [marks_one]

omit [Finite G] in
/- The signed count is `1` at an element mapped to a conjugate by no nonidentity operator. -/
private theorem signedWeight_eq_one {x : G} (hx : classStab f x = ⊥) : signedWeight f x = 1 := by
  unfold signedWeight
  rw [Finset.sum_eq_single ∅]
  · have h1 : fixedGroup f (closure ((∅ : Finset A) : Set A)) = ⊤ := by
      rw [Finset.coe_empty, closure_empty, eq_top_iff]
      intro y _ b hb
      rw [mem_bot.mp hb, map_one, MulAut.one_apply]
    have h2 : marks (⊤ : Subgroup G) x = 1 := by
      have := QuotientGroup.subsingleton_quotient_top (G := G)
      have h3 : marks (⊤ : Subgroup G) x = Nat.card (G ⧸ (⊤ : Subgroup G)) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv fun _ =>
          MulAction.mem_fixedBy.mpr (Subsingleton.elim _ _))
      rw [h3]
      exact index_top
    rw [h1, h2]
    simp
  · intro J hJ hne
    have hnot : ¬ closure (J : Set A) ≤ classStab f x := by
      rw [hx, le_bot_iff, closure_eq_bot_iff]
      intro h
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact (mem_nonidentity.mp (Finset.mem_powerset.mp hJ ha)).2 (h ha)
    rw [marks_eq_zero_of_not_le_classStab hnot, Nat.cast_zero, mul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

omit [Finite G] in
/- For a coprime action of soluble operators, the signed count is `0` at an element `x` fixed by
all operators mapping it to one of its conjugates, when one of them, not the identity, fixes the
centralizer of `x` elementwise. -/
private theorem signedWeight_eq_zero [Group.IsSolvable A]
    (co : Nat.Coprime (Nat.card A) (Nat.card G))
    {x : G} (hx : x ∈ fixedGroup f (classStab f x)) {t : A} (ht : t ∈ classStab f x) (ht1 : t ≠ 1)
    (hfix : ∀ y ∈ centralizer {x}, f t y = y) : signedWeight f x = 0 := by
  classical
  have hw (J : Finset A) :
      marks (fixedGroup f (closure ((insert t J : Finset A) : Set A))) x =
        marks (fixedGroup f (closure (J : Set A))) x := by
    have he : closure ((insert t J : Finset A) : Set A) = zpowers t ⊔ closure (J : Set A) := by
      rw [Finset.coe_insert, Set.insert_eq, closure_union, zpowers_eq_closure]
    have hz : zpowers t ≤ classStab f x := zpowers_le.mpr ht
    rw [he]
    by_cases hJ : closure (J : Set A) ≤ classStab f x
    · exact (marks_fixedGroup_sup co hx hJ hz (le_fixedGroup_zpowers hfix)).symm
    · rw [marks_eq_zero_of_not_le_classStab hJ,
        marks_eq_zero_of_not_le_classStab fun h => hJ (le_sup_right.trans h)]
  have hmem : t ∈ nonidentity (⊤ : Subgroup A) := mem_nonidentity.mpr ⟨mem_top t, ht1⟩
  unfold signedWeight
  rw [← Finset.insert_erase hmem, Finset.sum_powerset_insert (Finset.notMem_erase t _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun J hJ => ?_
  have htJ : t ∉ J := fun h => Finset.notMem_erase t _ (Finset.mem_powerset.mp hJ h)
  rw [hw, Finset.card_insert_of_notMem htJ, pow_succ]
  ring

/-- Let a nontrivial finite soluble group act coprimely on a finite group. The class stabilizer
`classStab f x` of an element `x` consists of the operators mapping `x` to a conjugate of `x`.
Suppose that every nonidentity element with nontrivial class stabilizer has a conjugate fixed by
that stabilizer whose centralizer is fixed pointwise by a nonidentity member of the stabilizer.
Suppose also that for each prime some Sylow subgroup has all its nonidentity elements with
nontrivial class stabilizer. Then the signed count at the identity is `0`. -/
theorem signedWeight_one_eq_zero [Nontrivial A] [Group.IsSolvable A]
    (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (hker : ∀ x : G, x ≠ 1 → classStab f x ≠ ⊥ → ∃ g : G,
      g * x * g⁻¹ ∈ fixedGroup f (classStab f x) ∧
        ∃ t ∈ classStab f x, t ≠ 1 ∧ ∀ y ∈ centralizer {g * x * g⁻¹}, f t y = y)
    (hsyl : ∀ (p : ℕ) [Fact p.Prime], ∃ P : Sylow p G,
      ∀ x ∈ P.toSubgroup, x ≠ 1 → classStab f x ≠ ⊥) : signedWeight f 1 = 0 := by
  classical
  have := Fintype.ofFinite G
  have hzero (x : G) (hx1 : x ≠ 1) (hx : classStab f x ≠ ⊥) : signedWeight f x = 0 := by
    obtain ⟨g, hg, t, ht, ht1, hfix⟩ := hker x hx1 hx
    rw [← signedWeight_conj x g]
    rw [← classStab_conj x g] at hg ht
    exact signedWeight_eq_zero co hg ht ht1 hfix
  have hval (x : G) (hx1 : x ≠ 1) : signedWeight f x = 0 ∨ signedWeight f x = 1 := by
    by_cases hx : classStab f x = ⊥
    · exact Or.inr (signedWeight_eq_one hx)
    · exact Or.inl (hzero x hx1 hx)
  -- every Sylow order divides the value at the identity
  have hloc (p : ℕ) [Fact p.Prime] :
      (p ^ (Nat.card G).factorization p : ℤ) ∣ signedWeight f 1 := by
    obtain ⟨P, hP⟩ := hsyl p
    set S : Subgroup G := P.toSubgroup with hS
    have hsum : ∑ x : S, signedWeight f x = signedWeight f 1 := by
      rw [Fintype.sum_eq_add_sum_compl (1 : S), Finset.sum_eq_zero, add_zero, OneMemClass.coe_one]
      intro x hx
      have hx1 : (x : G) ≠ 1 := fun h => (by simpa using hx : x ≠ 1) (Subtype.ext h)
      exact hzero x hx1 (hP x x.2 hx1)
    have hdvd := card_dvd_sum_signedWeight (f := f) S
    rw [hsum, hS, P.card_eq_multiplicity] at hdvd
    exact_mod_cast hdvd
  have hG : (Nat.card G : ℤ) ∣ signedWeight f 1 := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    have : Fact p.Prime := ⟨hp⟩
    have h2 := hloc p
    rw [← Int.natAbs_dvd_natAbs] at h2
    simp only [Int.natAbs_pow, Int.natAbs_natCast] at h2
    exact (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hpk)).trans h2
  -- the sum over the whole group
  have hglob := sum_signedWeight (f := f)
  rw [Fintype.sum_eq_add_sum_compl (1 : G)] at hglob
  have h0 : 0 ≤ ∑ x ∈ ({1}ᶜ : Finset G), signedWeight f x := Finset.sum_nonneg fun x hx => by
    rcases hval x (by simpa using hx) with h | h <;> simp [h]
  have h1 : ∑ x ∈ ({1}ᶜ : Finset G), signedWeight f x ≤ Nat.card G - 1 := by
    calc ∑ x ∈ ({1}ᶜ : Finset G), signedWeight f x
        ≤ ∑ _x ∈ ({1}ᶜ : Finset G), (1 : ℤ) := Finset.sum_le_sum fun x hx => by
          rcases hval x (by simpa using hx) with h | h <;> simp [h]
      _ = Nat.card G - 1 := by
          rw [Finset.sum_const, Finset.card_compl, Finset.card_singleton,
            ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
          have h1 : 1 ≤ Nat.card G := Nat.card_pos
          push_cast [h1]
          ring
  exact Int.eq_zero_of_abs_lt_dvd hG (abs_lt.mpr ⟨by linarith, by
    have : (0 : ℤ) < Nat.card G := by exact_mod_cast Nat.card_pos
    linarith⟩)

end SignedWeight

end MathlibExt.GroupTheory.CoprimeAction
