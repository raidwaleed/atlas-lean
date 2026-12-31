/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.FixedSubgroupIndex

/-!
# Pairwise generating normal subgroups of operators

For a subgroup `H` of a finite group, the number `marks H x` of cosets of `H` fixed by an element
`x` is a class function, and its sum over the group is the order of the group.

The centralizer of a point fixed by all operators is stable. For a coprime action of a finite
soluble group, a subgroup of operators maps an element to conjugates of it exactly when it fixes one
of its conjugates.

Counting the cosets fixed in the actions on the cosets of the subgroups fixed by minimal normal
subgroups of a finite soluble group of operators gives: if any two nontrivial normal subgroups of
operators meeting trivially generate the group of operators, a faithful coprime action on a
nonsoluble finite simple group has a proper stable subgroup fixed pointwise only by the identity.
Hence every coprime action, on a finite group, of a group whose order divides the square of a prime
has a stable soluble subgroup fixed pointwise only by the operators acting trivially.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction

section Marks

open Subgroup MulAction
open scoped Pointwise

variable {G : Type} [Group G] [Finite G]

/-- The number of cosets of `H` fixed by `x`, or `0` if there are infinitely many. -/
noncomputable def marks (H : Subgroup G) (x : G) : ℕ := Nat.card (fixedBy (G ⧸ H) x)

omit [Finite G] in
/-- Conjugate elements fix the same number of cosets. -/
theorem marks_conj (L : Subgroup G) (x g : G) : marks L (g * x * g⁻¹) = marks L x := by
  unfold marks
  rw [← smul_fixedBy]
  exact (Nat.card_congr (Equiv.Set.image (MulAction.toPerm g) (fixedBy (G ⧸ L) x)
    (MulAction.toPerm g).injective)).symm

omit [Finite G] in
/-- In a finite group, the numbers of cosets of `H` fixed by the elements sum to the order of the
group. -/
theorem sum_marks [Fintype G] (H : Subgroup G) : ∑ x, marks H x = Nat.card G := by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  have horb : Fintype.card (Quotient (orbitRel G (G ⧸ H))) = 1 := by
    exact Fintype.card_eq_one_iff_nonempty_unique.mpr
      ⟨(pretransitive_iff_unique_quotient_of_nonempty G (G ⧸ H)).mp inferInstance |>.some⟩
  have he := sum_card_fixedBy_eq_card_orbits_mul_card_group G (G ⧸ H)
  rw [horb, one_mul] at he
  simp only [marks, Nat.card_eq_fintype_card]
  exact he

omit [Finite G] in
/-- An element with no conjugate in `L` fixes no coset of `L`. -/
theorem marks_eq_zero (L : Subgroup G) {x : G} (h : ∀ g : G, g * x * g⁻¹ ∉ L) :
    marks L x = 0 := by
  have he : fixedBy (G ⧸ L) x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    apply h g⁻¹
    rw [inv_inv, mul_assoc]
    exact QuotientGroup.eq.mp (mem_fixedBy.mp hy).symm
  simp [marks, he]

end Marks

section ClassStabilizer

open Subgroup MulAction

variable {A G : Type} [Group A] [Group G] {f : A →* MulAut G}

/-- The operators mapping `x` to a conjugate of `x`. -/
def classStab (f : A →* MulAut G) (x : G) : Subgroup A where
  carrier := {a | ∃ g : G, f a x = g * x * g⁻¹}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨f a h * g, ?_⟩
    rw [map_mul, MulAut.mul_apply, hh, map_mul, map_mul, map_inv, hg]
    group
  inv_mem' := by
    rintro a ⟨g, hg⟩
    have hinv : f a⁻¹ = (f a)⁻¹ := map_inv f a
    refine ⟨((f a)⁻¹ g)⁻¹, ?_⟩
    rw [hinv]
    have h1 : (f a)⁻¹ (f a x) = x := by simp
    rw [hg, map_mul (f a)⁻¹, map_mul (f a)⁻¹, map_inv (f a)⁻¹] at h1
    calc (f a)⁻¹ x = ((f a)⁻¹ g)⁻¹ * ((f a)⁻¹ g * (f a)⁻¹ x * ((f a)⁻¹ g)⁻¹) * (f a)⁻¹ g := by
          group
      _ = ((f a)⁻¹ g)⁻¹ * x * (((f a)⁻¹ g)⁻¹)⁻¹ := by rw [h1]; group

/-- If a conjugate of `x` is fixed by a subgroup `B` of operators, then `B` maps `x` to conjugates
of `x`. -/
theorem le_classStab_of_conj_mem {B : Subgroup A} {x g : G}
    (h : g * x * g⁻¹ ∈ fixedGroup f B) : B ≤ classStab f x := by
  intro b hb
  refine ⟨(f b g)⁻¹ * g, ?_⟩
  have h1 : f b (g * x * g⁻¹) = g * x * g⁻¹ := h b hb
  rw [map_mul, map_mul, map_inv] at h1
  calc f b x = (f b g)⁻¹ * (f b g * f b x * (f b g)⁻¹) * f b g := by group
    _ = (f b g)⁻¹ * g * x * ((f b g)⁻¹ * g)⁻¹ := by rw [h1]; group

/-- Conjugate elements are mapped to their conjugates by the same operators. -/
theorem classStab_conj (x g : G) : classStab f (g * x * g⁻¹) = classStab f x := by
  ext a
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(f a g)⁻¹ * k * g, ?_⟩
    rw [map_mul, map_mul, map_inv] at hk
    calc f a x = (f a g)⁻¹ * (f a g * f a x * (f a g)⁻¹) * f a g := by group
      _ = (f a g)⁻¹ * k * g * x * ((f a g)⁻¹ * k * g)⁻¹ := by rw [hk]; group
  · rintro ⟨k, hk⟩
    refine ⟨f a g * k * g⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, hk]
    group

/-- The centralizer of a point fixed by all operators is stable. -/
theorem stable_centralizer_of_fixed {x : G} (hx : ∀ a, f a x = x) :
    Stable f (centralizer ({x} : Set G)) := by
  apply Stable.of_mem
  intro a y hy
  apply mem_centralizer_singleton_iff.mpr
  change f a y * x = x * f a y
  simpa only [map_mul, hx a] using congrArg (f a) (mem_centralizer_singleton_iff.mp hy)

variable [Finite A] [Group.IsSolvable A]

/-- For a coprime action of a finite soluble group, if a subgroup `B` of operators maps `x` to
conjugates of `x`, then `B` fixes a conjugate of `x`. -/
theorem exists_conj_mem_of_le_classStab (co : Nat.Coprime (Nat.card A) (Nat.card G))
    {B : Subgroup A} {x : G} (hB : B ≤ classStab f x) :
    ∃ g : G, g * x * g⁻¹ ∈ fixedGroup f B := by
  let S := {u : G | ∃ k : G, k * x * k⁻¹ = u}
  have hs : ∀ b : B, ∀ u ∈ S, f b u ∈ S := by
    rintro ⟨b, hb⟩ _ ⟨k, rfl⟩
    obtain ⟨g, hg⟩ := hB hb
    refine ⟨f b k * g, ?_⟩
    rw [map_mul, map_mul, map_inv, hg]
    group
  let _ : MulAction G S :=
    { smul := fun h u => ⟨h * u * h⁻¹, by
        obtain ⟨k, hk⟩ := u.2
        exact ⟨h * k, by rw [← hk]; group⟩⟩
      one_smul := fun u => Subtype.ext (by
        change (1 : G) * u * (1 : G)⁻¹ = u
        group)
      mul_smul := fun h₁ h₂ u => Subtype.ext (by
        change h₁ * h₂ * u * (h₁ * h₂)⁻¹ = h₁ * (h₂ * u * h₂⁻¹) * h₁⁻¹
        group) }
  let _ : MulAction B S :=
    { smul := fun a u => ⟨f a u, hs a u u.2⟩
      one_smul := fun u => Subtype.ext (by
        change f 1 (u : G) = u
        rw [map_one]
        rfl)
      mul_smul := fun a b u => Subtype.ext (by
        change f (a * b) (u : G) = f a (f b u)
        rw [map_mul]
        rfl) }
  have : MulAction.IsPretransitive G S := ⟨fun u v => by
    obtain ⟨k, hk⟩ := u.2
    obtain ⟨l, hl⟩ := v.2
    refine ⟨l * k⁻¹, Subtype.ext ?_⟩
    change l * k⁻¹ * (u : G) * (l * k⁻¹)⁻¹ = v
    rw [← hk, ← hl]
    group⟩
  have : Nonempty S := ⟨⟨x, 1, by group⟩⟩
  obtain ⟨⟨_, z, rfl⟩, hz⟩ := exists_fixed_point_of_isPretransitive (X := S) (f.comp B.subtype)
    (co.coprime_dvd_left B.card_subgroup_dvd_card)
    (fun a h u => Subtype.ext (by
      change f a (h * u * h⁻¹) = f a h * f a u * (f a h)⁻¹
      rw [map_mul, map_mul, map_inv]))
  exact ⟨z, fun b hb => congrArg Subtype.val (hz ⟨b, hb⟩)⟩

/-- For a coprime action of a finite soluble group, a subgroup `B` of operators maps `x` to
conjugates of `x` exactly when it fixes a conjugate of `x`. -/
theorem le_classStab_iff (co : Nat.Coprime (Nat.card A) (Nat.card G)) {B : Subgroup A} {x : G} :
    B ≤ classStab f x ↔ ∃ g : G, g * x * g⁻¹ ∈ fixedGroup f B :=
  ⟨exists_conj_mem_of_le_classStab co, fun ⟨_, h⟩ => le_classStab_of_conj_mem h⟩

/-- For a coprime action of a finite soluble group, a point `x` fixed by a subgroup `D` of operators
fixes as many cosets of the subgroup fixed by `D` as the index, in the centralizer of `x`, of the
points fixed by `D`. -/
theorem marks_fixedGroup (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (D : Subgroup A) {x : G} (hx : x ∈ fixedGroup f D) :
    marks (fixedGroup f D) x = (fixedGroup f D).relIndex (centralizer {x}) := by
  let M := fixedGroup f D
  have he : fixedBy (G ⧸ M) x = orbit (centralizer ({x} : Set G))
      (QuotientGroup.mk 1 : G ⧸ M) := by
    ext q
    rw [mem_fixedBy, mem_orbit_iff]
    constructor
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      intro hg
      have hy : g⁻¹ * x * g ∈ M := by rw [mul_assoc]; exact QuotientGroup.eq.mp hg.symm
      obtain ⟨z, hz, hzf⟩ := exists_fixed_conj_eq (f.comp D.subtype)
        (co.coprime_dvd_left D.card_subgroup_dvd_card)
        (fun d => hx d d.2) (fun d => hy d d.2) ⟨g⁻¹, by rw [inv_inv]⟩
      have hgz : g * z ∈ centralizer {x} := by
        apply mem_centralizer_singleton_iff.mpr
        calc
          _ = g * (z * x * z⁻¹) * z := by group
          _ = _ := by rw [hz]; group
      refine ⟨⟨_, hgz⟩, ?_⟩
      change (QuotientGroup.mk (g * z * 1) : G ⧸ M) = QuotientGroup.mk g
      rw [mul_one, eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
      exact fun d hd => hzf ⟨d, hd⟩
    · rintro ⟨⟨g, hg⟩, rfl⟩
      change (QuotientGroup.mk (x * (g * 1)) : G ⧸ M) = QuotientGroup.mk (g * 1)
      rw [mul_one, ← mem_centralizer_singleton_iff.mp hg, eq_comm, QuotientGroup.eq,
        inv_mul_cancel_left]
      exact hx
  change Nat.card (fixedBy (G ⧸ M) x) = _
  rw [he, card_orbit_mk_one]

end ClassStabilizer

section Pairwise

open Subgroup MulAction
open scoped Pointwise
open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted
  (IsMinimalNormal)

variable {A G ι : Type} [Group A] [Group G] [Finite A] [Finite G] [Group.IsSolvable A]
  {f : A →* MulAut G} {B : ι → Subgroup A} [∀ i, (B i).Normal]

omit [Finite G] in
private theorem class_meets_fixed (co : Nat.Coprime (Nat.card A) (Nat.card G))
    {D E : Subgroup A} (hgen : ∀ a : A, ∃ d ∈ D, ∃ e ∈ E, a = d * e)
    {x g : G} (hx : x ∈ fixedGroup f D) (hy : g * x * g⁻¹ ∈ fixedGroup f E) :
    ∃ z : G, z * x * z⁻¹ ∈ fixedGroup f ⊤ := by
  refine exists_conj_mem_of_le_classStab co fun a _ => ?_
  obtain ⟨d, hd, e, he, rfl⟩ := hgen a
  exact mul_mem (le_classStab_of_conj_mem (g := 1) (by simpa using hx) hd)
    (le_classStab_of_conj_mem hy he)

omit [Finite A] [Finite G] [Group.IsSolvable A] [∀ i, (B i).Normal] in
private theorem pair_fixed
    (hgen : ∀ i j, i ≠ j → ∀ a : A, ∃ b ∈ B i, ∃ c ∈ B j, a = b * c)
    {i j : ι} (hne : i ≠ j) {x : G} (hi : x ∈ fixedGroup f (B i))
    (hj : x ∈ fixedGroup f (B j)) : x ∈ fixedGroup f ⊤ := by
  intro a _
  obtain ⟨b, hb, c, hc, rfl⟩ := hgen i j hne a
  rw [map_mul, MulAut.mul_apply, hj c hc, hi b hb]

omit [Finite A] [Finite G] [Group.IsSolvable A] in
private theorem no_cross_commute [IsSimpleGroup G] (hp : ∀ i, fixedGroup f (B i) ≠ ⊤)
    (hgen : ∀ i j, i ≠ j → ∀ a : A, ∃ b ∈ B i, ∃ c ∈ B j, a = b * c)
    (hc : ∀ U : Subgroup G, U ≠ ⊤ → Stable f U → ∃ i, U ≤ fixedGroup f (B i))
    {i j : ι} {x y : G} (hx : x ∈ fixedGroup f (B i)) (hx' : x ∉ fixedGroup f ⊤)
    (hy : y ∈ fixedGroup f (B j)) (hy' : y ∉ fixedGroup f (B i)) (he : x * y = y * x) : False := by
  let S := Set.range fun a => f a x
  let U := closure S
  have hxu : x ∈ U := subset_closure ⟨1, by simp⟩
  have hsub : U ≤ fixedGroup f (B i) := by
    apply (closure_le _).mpr
    rintro _ ⟨a, rfl⟩
    exact (stable_fixedGroup f (B i)).mem a hx
  have hs : Stable f U := by
    apply Stable.of_mem
    intro a u hu
    have hle : U.map (f a).toMonoidHom ≤ U := by
      change (closure S).map _ ≤ _
      rw [MonoidHom.map_closure, closure_le]
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact subset_closure ⟨a * b, by change f (a * b) x = f a (f b x); rw [map_mul]; rfl⟩
    exact hle ⟨u, hu, rfl⟩
  have hne : normalizer (U : Set G) ≠ ⊤ := by
    intro h
    rcases (normalizer_eq_top_iff.mp h).eq_bot_or_eq_top with hb | ht
    · rw [hb, mem_bot] at hxu
      exact hx' (hxu ▸ (fixedGroup f ⊤).one_mem)
    · exact hp i (top_le_iff.mp (ht ▸ hsub))
  have hij : i ≠ j := fun h => hy' (h ▸ hy)
  have hyu : y ∈ centralizer (U : Set G) := by
    rw [mem_centralizer_iff]
    have hle : U ≤ centralizer {y} := by
      apply (closure_le _).mpr
      rintro _ ⟨a, rfl⟩
      obtain ⟨c, hc', b, hb, rfl⟩ := hgen j i hij.symm a
      change f (c * b) x ∈ centralizer {y}
      rw [map_mul, MulAut.mul_apply, hx b hb]
      exact mem_centralizer_singleton_iff.mpr (by
        change f c x * y = y * f c x
        simpa only [map_mul, hy c hc'] using congrArg (f c) he)
    exact fun u hu => mem_centralizer_singleton_iff.mp (hle hu)
  obtain ⟨k, hk⟩ := hc _ hne (hs.normalizer)
  by_cases h : i = k
  · subst k
    exact hy' (hk (centralizer_le_normalizer _ hyu))
  exact hx' (pair_fixed hgen h hx (hk (le_normalizer hxu)))

private theorem centralizer_class [IsSimpleGroup G] (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (ns : ¬ Group.IsSolvable G) (hp : ∀ i, fixedGroup f (B i) ≠ ⊤)
    (hgen : ∀ i j, i ≠ j → ∀ a : A, ∃ b ∈ B i, ∃ c ∈ B j, a = b * c)
    (hc : ∀ U : Subgroup G, U ≠ ⊤ → Stable f U → ∃ i, U ≤ fixedGroup f (B i))
    (i : ι) {x : G} (hx : x ∈ fixedGroup f (B i)) (hm : ∀ z : G, z * x * z⁻¹ ∉ fixedGroup f ⊤) :
    centralizer {x} ≤ fixedGroup f (B i) := by
  let M := fixedGroup f (B i)
  let L := centralizer ({x} : Set G)
  let g := f.comp (B i).subtype
  have hg : Nat.Coprime (Nat.card (B i)) (Nat.card G) :=
    co.coprime_dvd_left (B i).card_subgroup_dvd_card
  have hs : Stable g L := stable_centralizer_of_fixed fun b => hx b.val b.2
  by_contra h
  obtain ⟨p, hpr, hd⟩ := Nat.exists_prime_and_dvd (mt (relIndex_eq_one (H := M) (K := L)).mp h)
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨R, hR⟩ := exists_stable_sylow (subAct g L hs)
    (hg.coprime_dvd_right L.card_subgroup_dvd_card) p
  let V := R.toSubgroup.map L.subtype
  have ht : Stable g V := Stable.map_subtype hR
  obtain ⟨y, hy, hyM⟩ : ∃ y ∈ V, y ∉ M := by
    by_contra! hc'
    have hl : R.toSubgroup ≤ M.subgroupOf L := fun y hy => hc' y ⟨y, hy, rfl⟩
    exact R.not_dvd_index (hd.trans (index_dvd_of_le hl))
  obtain ⟨Q, hV, hQ⟩ := exists_le_stable_sylow hg ht (R.isPGroup.map L.subtype)
  obtain ⟨P, hP⟩ := exists_stable_sylow f co p
  obtain ⟨m, he, hfm⟩ := exists_fixed_smul_sylow_eq g hg Q P hQ (fun b => hP b)
  have hmM : m ∈ M := fun b hb => hfm ⟨b, hb⟩
  have hym : m * y * m⁻¹ ∈ P.toSubgroup := by
    rw [← he, Sylow.smul_def]
    exact ⟨y, hV hy, rfl⟩
  have hn : m * y * m⁻¹ ∉ M := by
    intro hh
    apply hyM
    simpa [mul_assoc] using M.mul_mem (M.mul_mem (M.inv_mem hmM) hh) hmM
  obtain ⟨j, hj⟩ := hc P (sylow_ne_top_of_not_isSolvable ns P) hP
  refine no_cross_commute hp hgen hc (M.mul_mem (M.mul_mem hmM hx) (M.inv_mem hmM))
    (hm m) (hj hym) hn ?_
  have hyx := (mem_centralizer_singleton_iff.mp (map_subtype_le R.toSubgroup hy)).symm
  exact (map_mul (MulAut.conj m) x y).symm.trans
    ((congrArg (MulAut.conj m) hyx).trans (map_mul (MulAut.conj m) y x))

private theorem sum_except [Fintype ι] (p : ι → ℕ) (c : ℕ) (i : ι)
    (hi : p i = 1) (hs : ∀ j, j ≠ i → p j ≤ c) : (∑ j, p j) + c ≤ 1 + ∑ _j : ι, c := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ.erase i) (f := p) (g := fun _ => c)
    (fun j hj => hs j (Finset.mem_erase.mp hj).1)
  rw [← Finset.add_sum_erase _ p (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun _ => c) (Finset.mem_univ i), hi]
  omega

private theorem sum_identity [Fintype ι] (p : ι → ℕ) (c : ℕ) (i j : ι) (hne : i ≠ j)
    (hi : 2 * p i ≤ c) (hj : 2 * p j ≤ c) (hs : ∀ k, p k ≤ c) :
    (∑ k, p k) + c < 1 + ∑ _k : ι, c := by
  classical
  have hji := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  have h := Finset.sum_le_sum (s := (Finset.univ.erase i).erase j) (f := p) (g := fun _ => c)
    (fun k _ => hs k)
  rw [← Finset.add_sum_erase _ p (Finset.mem_univ i), ← Finset.add_sum_erase _ p hji,
    ← Finset.add_sum_erase _ (fun _ => c) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun _ => c) hji]
  omega

omit [∀ i, (B i).Normal] in
private theorem strict_at_identity [Fintype ι] (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (ns : ¬ Group.IsSolvable G) (hp : ∀ i, fixedGroup f (B i) ≠ ⊤)
    (hc : ∀ U : Subgroup G, U ≠ ⊤ → Stable f U → ∃ i, U ≤ fixedGroup f (B i)) :
    (∑ i, marks (fixedGroup f (B i)) 1) + marks (fixedGroup f ⊤) 1 <
      1 + ∑ _i : ι, marks (fixedGroup f ⊤) 1 := by
  let C := fixedGroup f ⊤
  let M := fun i => fixedGroup f (B i)
  have hsub (i : ι) : C ≤ M i := fixedGroup_top_le f (B i)
  have hother (U : Subgroup G) (hu : U ≠ ⊤) : ∃ i, ¬ M i ≤ U := by
    obtain ⟨p, hpr, hd⟩ := Nat.exists_prime_and_dvd (mt index_eq_one.mp hu)
    have : Fact p.Prime := ⟨hpr⟩
    obtain ⟨Q, hQ⟩ := exists_stable_sylow f co p
    obtain ⟨i, hi⟩ := hc _ (sylow_ne_top_of_not_isSolvable ns Q) hQ
    exact ⟨i, fun h => Q.not_dvd_index (hd.trans (index_dvd_of_le (hi.trans h)))⟩
  obtain ⟨k, _⟩ := hc ⊥ (fun he => ns (Group.isSolvable_of_top_eq_bot G he.symm))
    (Stable.of_mem (by simp))
  obtain ⟨i, hi⟩ := hother C (fun h => hp k (top_le_iff.mp (h ▸ hsub k)))
  obtain ⟨j, hj⟩ := hother (M i) (hp i)
  have hne : i ≠ j := by intro e; subst j; exact hj le_rfl
  have hle (a : ι) (ha : ¬ M a ≤ C) : 2 * (M a).index ≤ C.index := by
    have h1 : C.relIndex (M a) ≠ 1 := mt relIndex_eq_one.mp ha
    have h2 : 0 < C.relIndex (M a) := (C.subgroupOf (M a)).index_pos
    rw [← relIndex_mul_index (hsub a)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hw (L : Subgroup G) : marks L 1 = L.index := by
    rw [marks, fixedBy_one_eq_univ, Nat.card_univ]; rfl
  simp only [hw]
  exact sum_identity (fun k => (M k).index) C.index i j hne (hle i hi)
    (hle j (fun h => hj (h.trans (hsub i)))) (fun a => Nat.le_of_dvd C.index_pos
      (index_dvd_of_le (hsub a)))

private theorem count_at_member [Fintype ι] [IsSimpleGroup G]
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (ns : ¬ Group.IsSolvable G)
    (hp : ∀ i, fixedGroup f (B i) ≠ ⊤)
    (hgen : ∀ i j, i ≠ j → ∀ a : A, ∃ b ∈ B i, ∃ c ∈ B j, a = b * c)
    (hc : ∀ U : Subgroup G, U ≠ ⊤ → Stable f U → ∃ i, U ≤ fixedGroup f (B i))
    {x : G} (hn : x ≠ 1) :
    (∑ i, marks (fixedGroup f (B i)) x) + marks (fixedGroup f ⊤) x ≤
      1 + ∑ _i : ι, marks (fixedGroup f ⊤) x := by
  let C := fixedGroup f ⊤
  let M := fun i => fixedGroup f (B i)
  have hsub (i : ι) : C ≤ M i := fixedGroup_top_le f (B i)
  by_cases h : ∃ g : G, g * x * g⁻¹ ∈ C
  · obtain ⟨g, hg⟩ := h
    let y := g * x * g⁻¹
    let T := centralizer ({y} : Set G)
    have hT : T ≠ ⊤ := by
      intro he
      have hy : y ∈ center G := mem_center_iff.mpr (fun z =>
        mem_centralizer_singleton_iff.mp (show z ∈ T from he ▸ mem_top z))
      rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with h1 | h1
      · rw [h1, mem_bot] at hy
        exact hn (conj_eq_one_iff.mp hy)
      · exact ns (Group.isSolvable_of_comm fun a b => mem_center_iff.mp (h1 ▸ mem_top b) a)
    have ht : Stable f T := stable_centralizer_of_fixed fun a => hg a (mem_top a)
    obtain ⟨i, hi⟩ := hc T hT ht
    have he (j : ι) : marks (M j) x = (M j).relIndex T := by
      rw [← marks_conj (M j) x g]; exact marks_fixedGroup co _ (hsub j hg)
    have hce : marks C x = C.relIndex T := by
      rw [← marks_conj C x g]; exact marks_fixedGroup co _ hg
    refine sum_except (fun j => marks (M j) x) (marks C x) i ((he i).trans
      (relIndex_eq_one.mpr hi)) ?_
    intro j hj
    have hEq : M j ⊓ T = C ⊓ T := le_antisymm
      (fun z hz => ⟨pair_fixed hgen hj hz.1 (hi hz.2), hz.2⟩) (inf_le_inf_right _ (hsub j))
    rw [he, hce, ← inf_relIndex_right (M j), hEq, inf_relIndex_right]
  push Not at h
  by_cases ht : ∃ i, ∃ g : G, g * x * g⁻¹ ∈ M i
  · obtain ⟨i, g, hg⟩ := ht
    have hn' (z : G) : z * (g * x * g⁻¹) * z⁻¹ ∉ C := by
      rw [show z * (g * x * g⁻¹) * z⁻¹ = z * g * x * (z * g)⁻¹ by group]
      exact h _
    have he : marks (M i) x = 1 := by
      rw [← marks_conj (M i) x g, marks_fixedGroup co _ hg, relIndex_eq_one]
      exact centralizer_class co ns hp hgen hc i hg hn'
    refine sum_except (fun j => marks (M j) x) (marks C x) i he ?_
    intro j hj
    have hz (z : G) : z * x * z⁻¹ ∉ M j := by
      intro hm
      have hzy : (z * g⁻¹) * (g * x * g⁻¹) * (z * g⁻¹)⁻¹ ∈ M j := by
        rwa [show (z * g⁻¹) * (g * x * g⁻¹) * (z * g⁻¹)⁻¹ = z * x * z⁻¹ by group]
      obtain ⟨v, hv⟩ := class_meets_fixed co (hgen i j hj.symm) hg hzy
      exact hn' v hv
    rw [marks_eq_zero (M j) hz]
    exact Nat.zero_le _
  push Not at ht
  have he (i : ι) : marks (fixedGroup f (B i)) x = 0 := marks_eq_zero _ (ht i)
  have hz : marks (fixedGroup f ⊤) x = 0 := marks_eq_zero _ h
  simp [he, hz]

/- For a coprime action of a finite soluble group on a finite nonsoluble simple group, no finite
family of normal subgroups of operators, any two of which generate all operators, has proper
fixed subgroups covering all the proper stable subgroups. -/
private theorem no_pairwise_cover [Finite ι] [IsSimpleGroup G]
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (ns : ¬ Group.IsSolvable G)
    (hp : ∀ i, fixedGroup f (B i) ≠ ⊤)
    (hgen : ∀ i j, i ≠ j → ∀ a : A, ∃ b ∈ B i, ∃ c ∈ B j, a = b * c)
    (hc : ∀ U : Subgroup G, U ≠ ⊤ → Stable f U → ∃ i, U ≤ fixedGroup f (B i)) : False := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite ι
  let C := fixedGroup f ⊤
  let M := fun i => fixedGroup f (B i)
  have h1 := strict_at_identity co ns hp hc
  have hs : ∑ x : G, ((∑ i, marks (M i) x) + marks C x) <
      ∑ x : G, (1 + ∑ _i : ι, marks C x) := by
    apply Finset.sum_lt_sum _ ⟨1, Finset.mem_univ _, h1⟩
    intro x _
    by_cases h : x = 1
    · exact h ▸ h1.le
    exact count_at_member co ns hp hgen hc h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (f := fun x (_i : ι) => marks C x)] at hs
  simp only [sum_marks, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card] at hs
  omega

/-- For a faithful coprime action of a finite soluble group on a finite nonsoluble simple group:
if any two nontrivial normal subgroups of operators meeting trivially generate the group of
operators, some proper stable subgroup is fixed pointwise only by the identity. -/
theorem exists_faithfulOn_of_pairwise [IsSimpleGroup G] (hi : Function.Injective f)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (ns : ¬ Group.IsSolvable G)
    (hg : ∀ D E : Subgroup A, D.Normal → E.Normal → D ≠ ⊥ → E ≠ ⊥ → D ⊓ E = ⊥ →
      ∀ a : A, ∃ d ∈ D, ∃ e ∈ E, a = d * e) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ Stable f H ∧ FaithfulOn f H := by
  by_contra hn
  let I := {D : Subgroup A // IsMinimalNormal D}
  let T : I → Subgroup A := Subtype.val
  have hT : ∀ i, (T i).Normal := fun i => i.property.1
  refine no_pairwise_cover (B := T) co ns (fun i => fixedGroup_ne_top f hi _ i.property.2.1) ?_ ?_
  · intro i j hij
    refine hg (T i) (T j) (hT i) (hT j) i.property.2.1 j.property.2.1 ?_
    by_contra h
    apply hij
    exact Subtype.ext (((i.property.2.2 _ inferInstance inf_le_left).resolve_left h).symm.trans
      ((j.property.2.2 _ inferInstance inf_le_right).resolve_left h))
  · intro U hU ht
    obtain ⟨D, hD, hu⟩ := NoProperFaithfulStable.le_fixedGroup (f := f) hn hU ht
    exact ⟨⟨D, hD⟩, hu⟩

omit [Group.IsSolvable A] in
/-- Every coprime action, on a finite group, of a group whose order divides the square of a prime
has a stable soluble subgroup fixed pointwise only by the operators acting trivially. -/
theorem hasFaithfulSolubleSubgroup_of_card_dvd_prime_sq (f : A →* MulAut G) {p : ℕ} (hp : p.Prime)
    (ha : Nat.card A ∣ p ^ 2) (co : Nat.Coprime (Nat.card A) (Nat.card G)) :
    HasFaithfulSolubleSubgroup f := by
  have : Fact p.Prime := ⟨hp⟩
  refine hasFaithfulSolubleSubgroup_of_simpleSections ?_ f co
  intro K D _ _ _ _ _ _ e he hn g hc
  apply exists_faithfulOn_of_range
  have hd : Nat.card g.range ∣ p ^ 2 := (card_range_dvd g).trans
    ((card_dvd_of_injective e he).trans ha)
  have := (IsPGroup.of_card_dvd_pow hd).isNilpotent
  refine exists_faithfulOn_of_pairwise g.range.subtype_injective
    (hc.coprime_dvd_left (card_range_dvd g)) hn ?_
  intro X Y _ _ hx hy hxy a
  have hlow (L : Subgroup g.range) (hl : L ≠ ⊥) : p ≤ Nat.card L :=
    Nat.le_of_dvd Nat.card_pos ((IsPGroup.of_card_dvd_pow (L.card_subgroup_dvd_card.trans hd)
      ).card_eq_or_dvd.resolve_left (mt card_eq_one.mp hl))
  let t : X × Y → g.range := fun u => u.1.val * u.2.val
  have ht : Function.Injective t := Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hxy)
  have hcard : Nat.card (X × Y) = Nat.card g.range := by
    refine le_antisymm (Nat.card_le_card_of_injective t ht) ?_
    rw [Nat.card_prod]
    exact (Nat.le_of_dvd (pow_pos hp.pos 2) hd).trans
      (by rw [pow_two]; exact Nat.mul_le_mul (hlow X hx) (hlow Y hy))
  obtain ⟨⟨x, y⟩, h⟩ := ((Nat.bijective_iff_injective_and_card t).mpr ⟨ht, hcard⟩).surjective a
  exact ⟨x, x.2, y, y.2, h.symm⟩

end Pairwise

end MathlibExt.GroupTheory.CoprimeAction
