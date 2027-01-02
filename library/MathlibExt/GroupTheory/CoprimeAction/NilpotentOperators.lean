/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.PairwiseFaithful

/-!
# Cyclic and nilpotent groups of operators

Suppose that a group of operators has nontrivial normal subgroups `B` and `C` such that every
nontrivial normal subgroup contains `B` or `C`. For a faithful action on a finite simple group, the
subgroups fixed by `B` and by `C` have indices with a common prime divisor `p`. If the group of
operators is moreover finite and soluble and the action is coprime, a stable Sylow `p`-subgroup is
then fixed pointwise only by the identity. This covers the nontrivial finite cyclic groups of
operators whose order has at most two prime divisors.

For a finite nilpotent group of operators all of whose abelian sections are cyclic with at most two
prime divisors or of order dividing the square of a prime, every coprime action on a finite group
has a stable soluble subgroup fixed pointwise only by the operators acting trivially. In particular
this holds for the nonabelian groups whose order is the cube of a prime.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction

open Subgroup

variable {A G : Type} [Group A] [Group G] [Finite A] [Finite G]

/-- There are nontrivial normal subgroups `B` and `C`, possibly equal, such that every nontrivial
normal subgroup contains `B` or `C`. -/
def TwoTests (A : Type) [Group A] : Prop :=
  ∃ B C : Subgroup A, B.Normal ∧ C.Normal ∧ B ≠ ⊥ ∧ C ≠ ⊥ ∧
    ∀ D : Subgroup A, D.Normal → D ≠ ⊥ → B ≤ D ∨ C ≤ D

omit [Finite A] in
/-- For a faithful action on a finite simple group, the fixed subgroups of two nontrivial subgroups
of operators, one of them normal, have indices with a common prime divisor. -/
theorem exists_prime_dvd_index_fixedGroup [IsSimpleGroup G] (f : A →* MulAut G)
    (hi : Function.Injective f) (B C : Subgroup A) [B.Normal] (hb : B ≠ ⊥) (hc : C ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (fixedGroup f B).index ∧ p ∣ (fixedGroup f C).index := by
  rw [← Nat.Prime.not_coprime_iff_dvd]
  intro co
  have d := faithfulOn_of_mul_eq_univ f _ _ (fixedGroup_ne_top f hi B hb)
    (stable_fixedGroup f B) (exists_mem_of_coprime_index co)
  apply hc
  refine le_bot_iff.mp (fun a ha => mem_bot.mpr (hi ?_))
  rw [map_one]
  exact d a (fun x hx => hx a ha)

private theorem exists_stable_sylow_faithfulOn [Group.IsSolvable A] (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (p : ℕ) [Fact p.Prime]
    (h : ∀ D : Subgroup A, D.Normal → D ≠ ⊥ → p ∣ (fixedGroup f D).index) :
    ∃ P : Sylow p G, Stable f P.toSubgroup ∧ FaithfulOn f P.toSubgroup := by
  obtain ⟨P, ht⟩ := exists_stable_sylow f co p
  refine ⟨P, ht, fun a ha => ?_⟩
  by_cases he : kernelOn f P.toSubgroup = ⊥
  · have hmem : a ∈ kernelOn f P.toSubgroup := ha
    rw [he, mem_bot] at hmem
    rw [hmem, map_one]
  have hle : P.toSubgroup ≤ fixedGroup f (kernelOn f P.toSubgroup) :=
    fun x hx b hb => hb x hx
  exact (P.not_dvd_index ((h _ (kernelOn_normal f ht) he).trans (index_dvd_of_le hle))).elim

/-- For a faithful coprime action on a finite simple group of a finite soluble group `A` satisfying
`TwoTests A`, some stable Sylow subgroup is fixed pointwise only by the identity. -/
theorem exists_stable_sylow_faithfulOn_of_twoTests [Group.IsSolvable A] [IsSimpleGroup G]
    (f : A →* MulAut G) (hi : Function.Injective f) (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (ht : TwoTests A) : ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G,
      Stable f P.toSubgroup ∧ FaithfulOn f P.toSubgroup := by
  obtain ⟨B, C, bn, _, hb, hc, hh⟩ := ht
  obtain ⟨p, hp, hpb, hpc⟩ := exists_prime_dvd_index_fixedGroup f hi B C hb hc
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, exists_stable_sylow_faithfulOn f co p ?_⟩
  intro D dn hd
  rcases hh D dn hd with h | h
  · exact hpb.trans (index_dvd_of_le (fun _ hx b hb => hx b (h hb)))
  · exact hpc.trans (index_dvd_of_le (fun _ hx c hc => hx c (h hc)))

private theorem twoTests_of_cyclic [IsCyclic A] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hap : p ∣ Nat.card A) (haq : q ∣ Nat.card A)
    (ht : ∀ r : ℕ, r.Prime → r ∣ Nat.card A → r = p ∨ r = q) : TwoTests A := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hap
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q haq
  have cx : Nat.card (zpowers x) = p := (Nat.card_zpowers _).trans hx
  have cy : Nat.card (zpowers y) = q := (Nat.card_zpowers _).trans hy
  refine ⟨_, _, normal_of_isMulCommutative (zpowers x), normal_of_isMulCommutative (zpowers y),
    ?_, ?_, ?_⟩
  · exact fun h => hp.ne_one (cx.symm.trans (card_eq_one.mpr h))
  · exact fun h => hq.ne_one (cy.symm.trans (card_eq_one.mpr h))
  intro D _ hd
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.mp hd)
  rw [IsCyclic.subgroup_le_iff_card_dvd, IsCyclic.subgroup_le_iff_card_dvd, cx, cy]
  rcases ht r hr (hrd.trans D.card_subgroup_dvd_card) with rfl | rfl
  · exact Or.inl hrd
  · exact Or.inr hrd

/-- At most two primes divide `n`. -/
def SmallSupport (n : ℕ) : Prop :=
  ∃ p q : ℕ, ∀ r : ℕ, r.Prime → r ∣ n → r = p ∨ r = q

/-- A nontrivial finite cyclic group whose order has at most two prime divisors satisfies
`TwoTests`. -/
theorem twoTests_of_cyclic_smallSupport [IsCyclic A] [Nontrivial A]
    (hs : SmallSupport (Nat.card A)) : TwoTests A := by
  obtain ⟨p, q, h⟩ := hs
  have hn : Nat.card A ≠ 1 := (Finite.one_lt_card_iff_nontrivial.mpr (by infer_instance)).ne'
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hn
  by_cases he : ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card A ∧ s ≠ r
  · obtain ⟨s, hs, hsd, hne⟩ := he
    refine twoTests_of_cyclic r s hr hs hd hsd ?_
    intro t ht htd
    have := h r hr hd
    have := h s hs hsd
    have := h t ht htd
    omega
  · refine twoTests_of_cyclic r r hr hr hd hd ?_
    intro t ht htd
    exact Or.inl (by_contra fun hne => he ⟨t, ht, htd, hne⟩)

/-- Every abelian section of a finite subgroup of `A` is cyclic of order with at most two prime
divisors, or has order dividing the square of a prime. -/
def NarrowAbelianSections (A : Type) [Group A] : Prop :=
  ∀ {B X : Type} [Group B] [Group X] [Finite B] [Finite X],
    ∀ e : B →* A, Function.Injective e → ∀ q : B →* X, Function.Surjective q →
    ∀ U : Subgroup X, IsMulCommutative U →
      (IsCyclic U ∧ SmallSupport (Nat.card U)) ∨ ∃ p : ℕ, p.Prime ∧ Nat.card U ∣ p ^ 2

private theorem tests_of_cyclic_center [Group.IsNilpotent A] [Nontrivial A] [IsCyclic (center A)]
    (hs : SmallSupport (Nat.card (center A))) : TwoTests A := by
  let Z := center A
  have : Nontrivial Z := (nontrivial_iff_ne_bot Z).mpr (Group.IsNilpotent.center_ne_bot A)
  obtain ⟨B, C, _, _, hb, hc, h⟩ := twoTests_of_cyclic_smallSupport hs
  have hne (U : Subgroup Z) (hu : U ≠ ⊥) : U.map Z.subtype ≠ ⊥ := by
    intro h0
    apply hu
    rwa [← map_subtype_inj, Subgroup.map_bot]
  refine ⟨_, _, normal_of_le_center (map_subtype_le B), normal_of_le_center (map_subtype_le C),
    hne B hb, hne C hc, ?_⟩
  intro D hn hd
  have hm : D.subgroupOf Z ≠ ⊥ := by
    rw [ne_eq, subgroupOf_eq_bot, disjoint_iff]
    exact Group.IsNilpotent.inf_center_ne_bot_of_normal hd
  rcases h (D.subgroupOf Z) (by infer_instance) hm with hl | hl
  · exact Or.inl (map_le_iff_le_comap.mpr hl)
  · exact Or.inr (map_le_iff_le_comap.mpr hl)

private theorem prime_square_of_noncyclic_center
    (h : ∀ U : Subgroup A, IsMulCommutative U →
      (IsCyclic U ∧ SmallSupport (Nat.card U)) ∨ ∃ p : ℕ, p.Prime ∧ Nat.card U ∣ p ^ 2)
    (hn : ¬ IsCyclic (center A)) : ∃ p : ℕ, p.Prime ∧ Nat.card A ∣ p ^ 2 := by
  let Z := center A
  have he : Z = ⊤ := by
    apply top_le_iff.mp
    intro x _
    let U := Z ⊔ zpowers x
    have hz : Z ≤ U := le_sup_left
    have hc (V : Subgroup A) : Z ≤ centralizer (V : Set A) := center_le_centralizer _
    have hu : IsMulCommutative U := by
      apply le_centralizer_iff_isMulCommutative.mp
      exact sup_le (hc _) (le_centralizer_iff.mpr
        (sup_le (hc _) (le_centralizer_iff_isMulCommutative.mpr inferInstance)))
    obtain ⟨p, hp, hd⟩ := (h U hu).resolve_left fun ⟨_, _⟩ =>
      hn (isCyclic_of_injective (inclusion hz) (inclusion_injective hz))
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp ((card_dvd_of_le hz).trans hd)
    have h2 : k = 2 := by
      by_contra hk2
      apply hn
      apply isCyclic_of_card_dvd_prime (p := p)
      rw [he]
      simpa only [pow_one] using (pow_dvd_pow p (show k ≤ 1 by omega))
    have heq : Z = U := eq_of_le_of_card_ge hz (by
      rw [he, h2]
      exact Nat.le_of_dvd (pow_pos hp.pos 2) hd)
    rw [heq]
    exact mem_sup_right (mem_zpowers x)
  obtain ⟨p, hp, hd⟩ := (h Z inferInstance).resolve_left fun ht => hn ht.1
  rw [he, card_top] at hd
  exact ⟨p, hp, hd⟩

/-- For a finite nilpotent group of operators all of whose abelian sections are cyclic with at most
two prime divisors or of order dividing the square of a prime, every coprime action on a finite
group has a stable soluble subgroup fixed pointwise only by the operators acting trivially. -/
theorem hasFaithfulSolubleSubgroup_of_narrowAbelianSections [Group.IsNilpotent A]
    (ha : NarrowAbelianSections A) (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) : HasFaithfulSolubleSubgroup f := by
  refine hasFaithfulSolubleSubgroup_of_simpleSections ?_ f co
  intro K B _ _ _ _ _ _ e he hk g hc
  apply exists_faithfulOn_of_range
  rcases subsingleton_or_nontrivial g.range with hs | hs
  · exact exists_faithfulOn_of_subsingleton _
  have hb : Group.IsNilpotent B :=
    isNilpotent_of_ker_le_center e ((e.ker_eq_bot he).le.trans bot_le)
  have hx := Group.nilpotent_of_surjective _ g.rangeRestrict_surjective
  have h := ha e he g.rangeRestrict g.rangeRestrict_surjective
  have hco := hc.coprime_dvd_left (card_range_dvd g)
  by_cases hz : IsCyclic (center g.range)
  · have ht : SmallSupport (Nat.card (center g.range)) := by
      rcases h (center g.range) inferInstance with ht | ⟨p, hp, hd⟩
      · exact ht.2
      refine ⟨p, p, fun r hr hrd => Or.inl ?_⟩
      exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow (hrd.trans hd))
    obtain ⟨p, hp, P, hs, hd⟩ := exists_stable_sylow_faithfulOn_of_twoTests g.range.subtype
      g.range.subtype_injective hco (tests_of_cyclic_center ht)
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨P.toSubgroup, sylow_ne_top_of_not_isSolvable hk P, hs, hd⟩
  obtain ⟨p, hp, hd⟩ := prime_square_of_noncyclic_center h hz
  obtain ⟨U, hu, ht, hdet⟩ :=
    hasFaithfulSolubleSubgroup_of_card_dvd_prime_sq g.range.subtype hp hd hco
  refine ⟨U, ?_, ht, hdet⟩
  rintro rfl
  exact hk (Group.isSolvable_of_surjective (f := (⊤ : Subgroup K).subtype)
    (fun x => ⟨⟨x, mem_top x⟩, rfl⟩))

/-- Every coprime action on a finite group of a nonabelian group of order the cube of a prime has a
stable soluble subgroup fixed pointwise only by the operators acting trivially. -/
theorem hasFaithfulSolubleSubgroup_of_nonabelian_prime_cube (f : A →* MulAut G) {p : ℕ}
    (hp : p.Prime) (ha : Nat.card A = p ^ 3) (hn : ¬ IsMulCommutative A)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) : HasFaithfulSolubleSubgroup f := by
  have : Fact p.Prime := ⟨hp⟩
  have hnil := (IsPGroup.of_card ha).isNilpotent
  refine hasFaithfulSolubleSubgroup_of_narrowAbelianSections ?_ f co
  intro B X _ _ _ _ e he q hq U hu
  have hd := U.card_subgroup_dvd_card.trans
    ((card_dvd_of_surjective hq).trans ((card_dvd_of_injective e he).trans ha.dvd))
  obtain ⟨k, hk, hku⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : k ≠ 3 := by
    intro h3
    have hxb := Nat.card_le_card_of_surjective q hq
    have hba := Nat.card_le_card_of_injective e he
    have hux := Nat.card_le_card_of_injective U.subtype U.subtype_injective
    have hau : Nat.card A ≤ Nat.card U := le_of_eq (by rw [ha, hku, h3])
    have he' := (he.bijective_of_nat_card_le ((hau.trans hux).trans hxb)).2
    have hq' := (hq.bijective_of_nat_card_le ((hba.trans hau).trans hux)).1
    have hu' := (U.subtype_injective.bijective_of_nat_card_le ((hxb.trans hba).trans hau)).2
    apply hn
    apply isMulCommutative_iff.mpr
    intro x y
    obtain ⟨u, rfl⟩ := he' x
    obtain ⟨v, rfl⟩ := he' y
    rw [← map_mul, ← map_mul]
    apply congrArg e
    apply hq'
    rw [map_mul, map_mul]
    obtain ⟨a, ha'⟩ := hu' (q u)
    obtain ⟨b, hb'⟩ := hu' (q v)
    rw [← ha', ← hb', ← map_mul, ← map_mul, isMulCommutative_iff.mp hu a b]
  exact Or.inr ⟨p, hp, hku.dvd.trans (pow_dvd_pow p (by omega))⟩

end MathlibExt.GroupTheory.CoprimeAction
