/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.SignedFixedCosets
import Mathlib.GroupTheory.IndexNormal

/-!
# Operators inducing groups of prime order on stable Sylow subgroups

Let a finite soluble group act coprimely on a finite group, so that its kernel on every stable Sylow
subgroup has index `1` or a prime. Then there is a stable soluble subgroup fixed pointwise only by
the operators acting trivially. In particular this holds for a group of operators of order `r ^ 3`,
with `r` prime, when each stable Sylow subgroup not fixed pointwise by all operators is fixed
pointwise by a subgroup of operators of order `r ^ 2`.

The condition on the kernels passes to stable subgroups, to quotients by stable normal subgroups
and to the image of the operators in the automorphism group. Induct on the order of the group,
factoring out any nontrivial stable soluble normal subgroup. If there is none, and the action is
faithful without a subgroup as claimed, then no proper stable subgroup is fixed pointwise only by
the identity. The class stabilizer of an element consists of the operators mapping it to one of its
conjugates. Each nonidentity element with nontrivial class stabilizer has a conjugate fixed by
that stabilizer, with centralizer fixed pointwise by a nonidentity member of the stabilizer. Every
nonidentity element of a stable Sylow subgroup has nontrivial class stabilizer. Thus the signed
count of fixed cosets vanishes at the identity. But there it equals a signed sum of products of
indices over normal subgroups of prime index, which is nonzero because only the identity lies in
all of them.

For any coprime action of a finite soluble group on a finite group, a stable soluble subgroup as
above exists exactly when there are stable subgroups of stable Sylow subgroups, one for each prime
dividing the order of the group acted on, that centralize each other and are together fixed
pointwise only by operators acting trivially.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction

open Subgroup
open scoped Pointwise

variable {A G : Type} [Group A] [Group G] {f : A →* MulAut G}

/- A subgroup of prime index and a subgroup not contained in it generate the group. -/
private theorem sup_eq_top_of_index_prime {T K : Subgroup A} (hK : K.index.Prime) (h : ¬ T ≤ K) :
    T ⊔ K = ⊤ :=
  (isCoatom_of_index_prime hK).2 _ (right_lt_sup.mpr h)

private theorem eq_of_le_of_index_prime {D K : Subgroup A} (hD : D.index.Prime)
    (hK : K.index.Prime) (h : D ≤ K) : D = K :=
  (((isCoatom_of_index_prime hD).le_iff_eq (isCoatom_of_index_prime hK).1).mp h).symm

variable [Finite A] [Finite G]

omit [Finite G] in
private theorem central_of_sup_centralizer [Group.IsSolvable G]
    (h : _root_.commutator G ⊔ centralizer (_root_.commutator G : Set G) = ⊤) :
    _root_.commutator G ≤ center G := by
  let C := centralizer (_root_.commutator G : Set G)
  have hc : C.Normal := inferInstance
  have he : _root_.commutator (G ⧸ C) = ⊤ := by
    have he' := congrArg (Subgroup.map (QuotientGroup.mk' C)) h
    change (_root_.commutator G ⊔ C).map (QuotientGroup.mk' C) = _ at he'
    rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq, map_commutator_of_surjective
      (QuotientGroup.mk'_surjective C), Subgroup.map_top, MonoidHom.range_eq_top_of_surjective _
      (QuotientGroup.mk'_surjective C)] at he'
  have ht : C = ⊤ := by
    by_contra hn
    have : Nontrivial (G ⧸ C) := QuotientGroup.nontrivial_iff.mpr hn
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ C)).ne he
  exact centralizer_eq_top_iff_subset.mp ht

omit [Finite G] in
private theorem nilpotent_central_derived (h : _root_.commutator G ≤ center G) :
    Group.IsNilpotent G := by
  refine nilpotent_iff_lowerCentralSeries.mpr ⟨2, ?_⟩
  rw [lowerCentralSeries_succ, lowerCentralSeries_succ, lowerCentralSeries_zero,
    commutator_top_right_eq_bot_iff_le_center]
  exact h

omit [Finite A] in
/-- For a coprime action on a finite group, a stable soluble subgroup fixed pointwise only by
operators acting trivially exists exactly when a stable subgroup with the same property and with
central derived subgroup exists. -/
theorem hasFaithfulSolubleSubgroup_iff_central_commutator
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) : HasFaithfulSolubleSubgroup f ↔
      ∃ H : Subgroup G, _root_.commutator H ≤ center H ∧ Stable f H ∧ FaithfulOn f H := by
  constructor
  · intro hg
    obtain ⟨H, ⟨hs, ht, hd⟩, hm⟩ := exists_minimal_of_wellFoundedLT
      (fun K : Subgroup G => Group.IsSolvable K ∧ Stable f K ∧ FaithfulOn f K) hg
    refine ⟨H, central_of_sup_centralizer ?_, ht, hd⟩
    let g := subAct f H ht
    let N := _root_.commutator H
    let D := N ⊔ centralizer (N : Set H)
    have hN : Stable g N := fun a => characteristic_iff_map_eq.mp
      (inferInstance : N.Characteristic) (g a)
    have hD : Stable g D := by
      intro a
      change (N ⊔ centralizer (N : Set H)).map (g a).toMonoidHom = _
      rw [Subgroup.map_sup]
      exact congrArg₂ (· ⊔ ·) (hN a) (hN.centralizer a)
    have hs' : Stable f (D.map H.subtype) := Stable.map_subtype hD
    have hd' : FaithfulOn f (D.map H.subtype) := by
      intro a ha
      have hfix : (∀ x ∈ D, g a x = x) := fun x hx => Subtype.ext (ha _ ⟨x, hx, rfl⟩)
      have he : g a = 1 := by
        refine eq_one_of_fixes_displacements g
          (co.coprime_dvd_right H.card_subgroup_dvd_card) a fun x => ?_
        exact hfix _ (mem_sup_right (inv_mul_mem_centralizer_of_fixes N (g a)
          (fun y hy => hfix _ (mem_sup_left hy)) x))
      apply hd
      intro x hx
      exact congrArg (fun u : MulAut H => (u ⟨x, hx⟩ : G)) he
    have hle := hm ⟨Group.isSolvable_of_surjective (H.subtype.subgroupMap_surjective D), hs', hd'⟩
      (map_subtype_le D)
    apply top_le_iff.mp
    intro x _
    obtain ⟨y, hy, he⟩ := hle x.2
    exact (H.subtype_injective (show H.subtype y = H.subtype x from he) : y = x) ▸ hy
  · rintro ⟨H, h, ht, hd⟩
    have := nilpotent_central_derived h
    exact ⟨H, inferInstance, ht, hd⟩

/-- For a coprime action of a finite soluble group on a finite group, some stable soluble subgroup
is fixed pointwise only by the operators acting trivially exactly when there are, for the primes `p`
dividing the order of the group, stable subgroups `U p` of stable Sylow `p`-subgroups which
centralize each other and are such that only the operators acting trivially fix every point of all
of them. -/
theorem hasFaithfulSolubleSubgroup_iff_commuting_parts [Group.IsSolvable A]
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) :
    HasFaithfulSolubleSubgroup f ↔ ∃ U : (Nat.card G).primeFactors → Subgroup G,
      (∀ p, Stable f (U p) ∧ ∃ P : Sylow p.val G, Stable f P.toSubgroup ∧ U p ≤ P.toSubgroup) ∧
      (∀ p q, p ≠ q → U p ≤ centralizer (U q : Set G)) ∧
      ∀ a, (∀ p, ∀ x ∈ U p, f a x = x) → f a = 1 := by
  classical
  let ι := (Nat.card G).primeFactors
  have hpr (p : ι) : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  constructor
  · intro hg
    obtain ⟨H, h, ht, hd⟩ := (hasFaithfulSolubleSubgroup_iff_central_commutator co).mp hg
    have := nilpotent_central_derived h
    let R (p : ι) : Sylow p.val H := default
    let U (p : ι) := (R p).toSubgroup.map H.subtype
    refine ⟨U, ?_, ?_, ?_⟩
    · intro p
      have hchar := (R p).characteristic_of_normal (by infer_instance)
      have hr : Stable (subAct f H ht) (R p).toSubgroup := fun a =>
        characteristic_iff_map_eq.mp hchar _
      have hu : Stable f (U p) := Stable.map_subtype hr
      obtain ⟨P, hl, hs⟩ := exists_le_stable_sylow co hu ((R p).isPGroup.map H.subtype)
      exact ⟨hu, P, hs, hl⟩
    · rintro p q hne _ ⟨x, hx, rfl⟩
      apply mem_centralizer_iff.mpr
      rintro _ ⟨y, hy, rfl⟩
      have hdis := IsPGroup.disjoint_of_ne q.val p.val (fun e => hne (Subtype.ext e.symm))
        _ _ (R q).isPGroup (R p).isPGroup
      have he := commute_of_normal_of_disjoint _ _ (by infer_instance) (by infer_instance)
        hdis y x hy hx
      exact congrArg H.subtype he.eq
    · intro a ha
      have he : (⨆ p : ι, (R p).toSubgroup) = ⊤ := by
        by_contra hn
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt index_eq_one.mp hn)
        have hpg := hpd.trans ((index_dvd_card _).trans H.card_subgroup_dvd_card)
        let q : ι := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpg, Nat.card_pos.ne'⟩⟩
        exact (R q).not_dvd_index (hpd.trans
          (index_dvd_of_le (le_iSup (fun p : ι => (R p).toSubgroup) q)))
      have hfix : ∀ x ∈ ⨆ p : ι, (R p).toSubgroup, subAct f H ht a x = x := by
        apply fixes_iSup
        exact fun p x hx => Subtype.ext (ha p _ ⟨x, hx, rfl⟩)
      rw [he] at hfix
      exact hd a (fun x hx => congrArg H.subtype (hfix ⟨x, hx⟩ (mem_top _)))
  · rintro ⟨U, hu, hc, hd⟩
    have hnil (p : ι) : Group.IsNilpotent (U p) := by
      obtain ⟨P, _, hl⟩ := (hu p).2
      exact (P.isPGroup.to_le hl).isNilpotent
    have hcomm : Pairwise fun p q : ι => ∀ x y : G, x ∈ U p → y ∈ U q → Commute x y := by
      intro p q hne x y hx hy
      exact mem_centralizer_iff.mp (hc q p hne.symm hy) x hx
    refine ⟨⨆ p, U p, ?_, ?_, fun a ha => hd a (fun p x hx => ha _ (le_iSup U p hx))⟩
    · rw [← Subgroup.noncommPiCoprod_range (hcomm := hcomm)]
      exact Group.isSolvable_of_surjective (Subgroup.noncommPiCoprod hcomm).rangeRestrict_surjective
    · intro a
      change (⨆ p, U p).map (f a).toMonoidHom = _
      rw [Subgroup.map_iSup]
      exact iSup_congr fun p => (hu p).1 a

omit [Finite A] [Finite G] in
/- The centralizer of a point fixed by `T` is stable under `T`. -/
private theorem stable_centralizer_singleton {T : Subgroup A} {x : G} (hx : x ∈ fixedGroup f T) :
    Stable (f.comp T.subtype) (centralizer {x}) :=
  stable_centralizer_of_fixed (f := f.comp T.subtype) fun t => hx t t.2

/- Let soluble operators act coprimely on a group without nontrivial stable soluble normal
subgroups, no proper stable subgroup being fixed pointwise only by operators acting trivially. Let
`x` be fixed by a nontrivial subgroup `T` of operators containing `classStab f x`, let `T` and the
kernel on `Q` generate the group of operators for every stable Sylow subgroup `Q` whose points `T`
does not all fix, and let the action of `T` on the centralizer of `x` have a stable soluble subgroup
fixed pointwise only by the operators acting trivially there. Then some nonidentity element of `T`
fixes the centralizer of `x` elementwise. -/
private theorem NoProperFaithfulStable.exists_fixes_centralizer [Group.IsSolvable A]
    (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (hrad : ∀ N : Subgroup G, N.Normal → Stable f N → Group.IsSolvable N → N = ⊥)
    (hn : NoProperFaithfulStable f) {x : G} {T : Subgroup A} (hT : classStab f x ≤ T)
    (hxT : x ∈ fixedGroup f T) (hT1 : T ≠ ⊥)
    (hmax : ∀ (p : ℕ) [Fact p.Prime] (Q : Sylow p G), Stable f Q.toSubgroup →
      ¬ T ≤ kernelOn f Q.toSubgroup → T ⊔ kernelOn f Q.toSubgroup = ⊤)
    (hgood : HasFaithfulSolubleSubgroup (subAct (f.comp T.subtype) (centralizer {x})
      (stable_centralizer_singleton hxT))) :
    ∃ t ∈ T, t ≠ 1 ∧ ∀ y ∈ centralizer {x}, f t y = y := by
  classical
  by_contra hcon
  push Not at hcon
  set L := centralizer ({x} : Set G) with hL
  set g := subAct (f.comp T.subtype) L (stable_centralizer_singleton hxT) with hg
  have coT : Nat.Coprime (Nat.card T) (Nat.card G) :=
    co.coprime_dvd_left T.card_subgroup_dvd_card
  have coTL : Nat.Coprime (Nat.card T) (Nat.card L) :=
    coT.coprime_dvd_right L.card_subgroup_dvd_card
  obtain ⟨U, hu, hcomm, hdet⟩ :=
    (hasFaithfulSolubleSubgroup_iff_commuting_parts (f := g) coTL).mp hgood
  obtain ⟨t, htT, ht1⟩ := T.bot_or_exists_ne_one.resolve_left hT1
  have hmove : ∃ p, ¬ (∀ x ∈ U p, g ⟨t, htT⟩ x = x) := by
    by_contra hall
    push Not at hall
    have h1 := hdet ⟨t, htT⟩ hall
    obtain ⟨y, hy, hty⟩ := hcon t htT ht1
    apply hty
    have h2 := congrArg (fun φ : MulAut L => (φ ⟨y, hy⟩ : G)) h1
    exact h2
  obtain ⟨p₀, hp₀⟩ := hmove
  have hpp : Fact (p₀ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p₀.2⟩
  obtain ⟨hUs, P', -, hUP'⟩ := hu p₀
  set Y := (U p₀).map L.subtype with hY
  have hYp : IsPGroup p₀ Y := (P'.isPGroup.to_le hUP').map L.subtype
  have hYs : Stable (f.comp T.subtype) Y := Stable.map_subtype hUs
  obtain ⟨Q₀, hYQ₀, hQ₀s⟩ := exists_le_stable_sylow coT hYs hYp
  obtain ⟨Q, hQ⟩ := exists_stable_sylow f co p₀
  obtain ⟨m, hmQ, hmfix⟩ := exists_fixed_smul_sylow_eq (f.comp T.subtype) coT Q₀ Q hQ₀s
    (fun a => hQ a.val)
  have hmT : ∀ a ∈ T, f a m = m := fun a ha => hmfix ⟨a, ha⟩
  set Y' := Y.map (MulAut.conj m).toMonoidHom with hY'
  have hY'Q : Y' ≤ Q.toSubgroup := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← hmQ, Sylow.smul_def]
    exact ⟨y, hYQ₀ hy, rfl⟩
  obtain ⟨y₀, hy₀, hty₀⟩ : ∃ y₀ ∈ U p₀, g ⟨t, htT⟩ y₀ ≠ y₀ := by
    by_contra h
    push Not at h
    exact hp₀ h
  have hty₀' : f t (y₀ : G) ≠ y₀ := fun h => hty₀ (Subtype.ext h)
  have hmem₀ : m * (y₀ : G) * m⁻¹ ∈ Y' := ⟨y₀, ⟨y₀, hy₀, rfl⟩, rfl⟩
  have hTK : ¬ T ≤ kernelOn f Q.toSubgroup := by
    intro hle
    have h1 : f t (m * y₀ * m⁻¹) = m * y₀ * m⁻¹ := hle htT _ (hY'Q hmem₀)
    rw [map_mul, map_mul, map_inv, hmT t htT] at h1
    exact hty₀' (mul_left_cancel (mul_right_cancel h1))
  have := kernelOn_normal f hQ
  have htop := hmax p₀ Q hQ hTK
  have hY's : Stable f Y' := by
    apply Stable.of_mem
    intro a z hz
    have ha : a ∈ T ⊔ kernelOn f Q.toSubgroup := htop ▸ mem_top a
    obtain ⟨t', ht', k, hk, rfl⟩ := mem_sup_of_normal_right.mp ha
    obtain ⟨y, hy, rfl⟩ := hz
    rw [map_mul, MulAut.mul_apply]
    have hk' : f k ((MulAut.conj m).toMonoidHom y) = (MulAut.conj m).toMonoidHom y :=
      hk _ (hY'Q ⟨y, hy, rfl⟩)
    rw [hk']
    change f t' (m * y * m⁻¹) ∈ Y'
    rw [map_mul, map_mul, map_inv, hmT t' ht']
    exact ⟨f t' y, hYs.mem ⟨t', ht'⟩ hy, rfl⟩
  have hY'1 : Y' ≠ ⊥ := by
    intro h
    have h1 := hmem₀
    rw [h, mem_bot] at h1
    apply hty₀'
    rw [conj_eq_one_iff.mp h1, map_one]
  have hNtop : normalizer (Y' : Set G) ≠ ⊤ := by
    intro h
    have hsol : Group.IsSolvable Y' := by
      have := (hYp.map (MulAut.conj m).toMonoidHom).isNilpotent
      infer_instance
    exact hY'1 (hrad Y' (normalizer_eq_top_iff.mp h) hY's hsol)
  obtain ⟨N, ⟨-, hN1, -⟩, hNfix⟩ := hn.le_fixedGroup hNtop (hY's.normalizer)
  have hx' : m * x * m⁻¹ ∈ normalizer (Y' : Set G) := by
    apply centralizer_le_normalizer
    rw [mem_centralizer_iff]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzx : (z : G) * x = x * z := mem_centralizer_singleton_iff.mp z.2
    change m * z * m⁻¹ * (m * x * m⁻¹) = m * x * m⁻¹ * (m * z * m⁻¹)
    calc m * z * m⁻¹ * (m * x * m⁻¹) = m * (z * x) * m⁻¹ := by group
      _ = m * (x * z) * m⁻¹ := by rw [hzx]
      _ = m * x * m⁻¹ * (m * z * m⁻¹) := by group
  have hNT : N ≤ T := by
    intro n hn'
    have h1 : f n (m * x * m⁻¹) = m * x * m⁻¹ := hNfix hx' n hn'
    have h2 : n ∈ classStab f (m * x * m⁻¹) := ⟨1, by rw [h1]; group⟩
    rw [classStab_conj] at h2
    exact hT h2
  have hwing : ∀ q, ∀ n ∈ N, ∀ u ∈ U q, f n (u : G) = u := by
    intro q n hn' u hu
    have hmem : m * (u : G) * m⁻¹ ∈ normalizer (Y' : Set G) := by
      by_cases hq : q = p₀
      · subst hq
        exact le_normalizer ⟨u, ⟨u, hu, rfl⟩, rfl⟩
      · apply centralizer_le_normalizer
        rw [mem_centralizer_iff]
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have h1 : z * u = u * z := mem_centralizer_iff.mp (hcomm q p₀ hq hu) z hz
        have h2 : (z : G) * u = u * z := congrArg Subtype.val h1
        change m * z * m⁻¹ * (m * u * m⁻¹) = m * u * m⁻¹ * (m * z * m⁻¹)
        calc m * z * m⁻¹ * (m * u * m⁻¹) = m * (z * u) * m⁻¹ := by group
          _ = m * (u * z) * m⁻¹ := by rw [h2]
          _ = m * u * m⁻¹ * (m * z * m⁻¹) := by group
    have h1 : f n (m * u * m⁻¹) = m * u * m⁻¹ := hNfix hmem n hn'
    rw [map_mul, map_mul, map_inv, hmT n (hNT hn')] at h1
    exact mul_left_cancel (mul_right_cancel h1)
  apply hN1
  rw [eq_bot_iff]
  intro n hn'
  rw [mem_bot]
  by_contra hn1
  obtain ⟨y, hy, hny⟩ := hcon n (hNT hn') hn1
  have h1 := hdet ⟨n, hNT hn'⟩ (fun q u hu => Subtype.ext (hwing q n hn' u hu))
  apply hny
  have h2 := congrArg (fun φ : MulAut L => (φ ⟨y, hy⟩ : G)) h1
  exact h2

/-- The kernel of the operators on every stable Sylow subgroup has index `1` or a prime. -/
def PrimeSylowImages (f : A →* MulAut G) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Sylow p G), Stable f Q.toSubgroup →
    (kernelOn f Q.toSubgroup).index = 1 ∨ (kernelOn f Q.toSubgroup).index.Prime

private theorem one_or_prime_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n = 1 ∨ n.Prime) :
    m = 1 ∨ m.Prime := by
  rcases hn with rfl | hn
  · exact Or.inl (Nat.dvd_one.mp h)
  · exact ((Nat.dvd_prime hn).mp h).imp_right fun h1 => by rwa [h1]

/-- Let the finite soluble group `A` act coprimely on a finite group with the property
`PrimeSylowImages`, and let a finite soluble group `B` act coprimely through a homomorphism to `A`.
The property passes to the action of `B` on every subgroup stable under `B`. -/
theorem PrimeSylowImages.restrict {B : Type} [Group B] [Finite B] [Group.IsSolvable A]
    [Group.IsSolvable B] (h : PrimeSylowImages f) (co : Nat.Coprime (Nat.card A) (Nat.card G))
    {g : B →* MulAut G} (coB : Nat.Coprime (Nat.card B) (Nat.card G)) (e : B →* A)
    (hg : ∀ b, g b = f (e b)) {H : Subgroup G} (hs : Stable g H) :
    PrimeSylowImages (subAct g H hs) := by
  intro p _ S hS
  have hYp : IsPGroup p (S.toSubgroup.map H.subtype) := S.isPGroup.map H.subtype
  have hYs : Stable g (S.toSubgroup.map H.subtype) := by
    apply Stable.of_mem
    rintro b _ ⟨y, hy, rfl⟩
    exact ⟨subAct g H hs b y,
      hS.mem b hy, rfl⟩
  obtain ⟨Q₀, hYQ₀, hQ₀⟩ := exists_le_stable_sylow coB hYs hYp
  obtain ⟨Q, hQ⟩ := exists_stable_sylow f co p
  have hQg : Stable g Q.toSubgroup := fun b => by rw [hg]; exact hQ (e b)
  obtain ⟨m, hm, hmfix⟩ := exists_fixed_smul_sylow_eq g coB Q₀ Q hQ₀ hQg
  have := kernelOn_normal f hQ
  have hle : (kernelOn f Q.toSubgroup).comap e ≤
      kernelOn (subAct g H hs)
        S.toSubgroup := by
    intro b hb y hy
    have hmem : m * (y : G) * m⁻¹ ∈ Q.toSubgroup := by
      rw [← hm, Sylow.smul_def]
      exact ⟨y, hYQ₀ ⟨y, hy, rfl⟩, rfl⟩
    have h1 : f (e b) (m * y * m⁻¹) = m * y * m⁻¹ := hb _ hmem
    rw [← hg, map_mul, map_mul, map_inv, hmfix b] at h1
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  refine one_or_prime_of_dvd ((index_dvd_of_le hle).trans ?_) (h p Q hQ)
  rw [index_comap]
  exact relIndex_dvd_index_of_normal _ _

/-- For a coprime action of a finite soluble group on a finite group, the property
`PrimeSylowImages` passes to the action on the quotient by a stable normal subgroup. -/
theorem PrimeSylowImages.quotient [Group.IsSolvable A] (h : PrimeSylowImages f)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (N : Subgroup G) [N.Normal]
    (hs : Stable f N) : PrimeSylowImages (quotAct f N hs) := by
  intro p _ S hS
  obtain ⟨Q, hQ⟩ := exists_stable_sylow f co p
  let R : Sylow p (G ⧸ N) := Q.mapSurjective (QuotientGroup.mk'_surjective N)
  have hR : Stable (quotAct f N hs) R.toSubgroup := by
    apply Stable.of_mem
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨f a x, hQ.mem a hx, rfl⟩
  obtain ⟨m, hm, hmfix⟩ := exists_fixed_smul_sylow_eq (quotAct f N hs)
    (co.coprime_dvd_right N.card_quotient_dvd_card) S R hS hR
  refine one_or_prime_of_dvd (index_dvd_of_le ?_) (h p Q hQ)
  intro a ha y hy
  have hmem : m * y * m⁻¹ ∈ R.toSubgroup := by
    rw [← hm, Sylow.smul_def]
    exact ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxe⟩ := hmem
  have h1 : quotAct f N hs a (m * y * m⁻¹) = m * y * m⁻¹ := by
    rw [← hxe]
    exact congrArg (QuotientGroup.mk' N) (ha x hx)
  rw [map_mul, map_mul, map_inv, hmfix a] at h1
  exact mul_left_cancel (mul_right_cancel h1)

omit [Finite A] [Finite G] in
/-- The property `PrimeSylowImages` passes to the image of the operators in the automorphism group.
-/
theorem PrimeSylowImages.range (h : PrimeSylowImages f) : PrimeSylowImages f.range.subtype := by
  intro p _ Q hQ
  have hQ' : Stable f Q.toSubgroup := fun a => hQ ⟨f a, a, rfl⟩
  have he : (kernelOn f.range.subtype Q.toSubgroup).comap f.rangeRestrict =
      kernelOn f Q.toSubgroup := rfl
  have h1 := index_comap_of_surjective (kernelOn f.range.subtype Q.toSubgroup)
    f.rangeRestrict_surjective
  rw [he] at h1
  rw [← h1]
  exact h p Q hQ'

/- For a coprime action of soluble operators and a stable Sylow `p`-subgroup `P`, the orders of the
subgroup fixed by `B` and of its intersection with `P` have the same `p`-part. -/
private theorem factorization_card_fixedGroup [Group.IsSolvable A]
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) {p : ℕ} [Fact p.Prime] {P : Sylow p G}
    (hP : Stable f P.toSubgroup) (B : Subgroup A) :
    (Nat.card (fixedGroup f B)).factorization p =
      (Nat.card (P.toSubgroup ⊓ fixedGroup f B : Subgroup G)).factorization p := by
  have h := stable_sylow_fixed (f := f.comp B.subtype)
    (co.coprime_dvd_left B.card_subgroup_dvd_card) P (fun b => hP b)
  rw [fixedGroup_comp_subtype_top] at h
  have h1 := relIndex_mul_card P.toSubgroup (fixedGroup f B)
  have h2 : P.toSubgroup.relIndex (fixedGroup f B) ≠ 0 :=
    index_ne_zero_of_finite (H := P.toSubgroup.subgroupOf (fixedGroup f B))
  rw [← h1, Nat.factorization_mul h2 Nat.card_pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h, zero_add]

omit [Finite A] in
private theorem relIndex_top_ne_zero (D : Subgroup A) :
    (fixedGroup f ⊤).relIndex (fixedGroup f D) ≠ 0 :=
  index_ne_zero_of_finite (H := (fixedGroup f ⊤).subgroupOf (fixedGroup f D))

/-- For a finite group of operators, the set of its normal subgroups of prime index that fix a point
not fixed by all operators. -/
noncomputable def activeHyperplanes (f : A →* MulAut G) : Finset (Subgroup A) :=
  haveI : Finite (Subgroup A) :=
    Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  (Set.toFinite {D : Subgroup A | D.Normal ∧ D.index.Prime ∧
    ¬ fixedGroup f D ≤ fixedGroup f ⊤}).toFinset

omit [Finite G] in
/- Membership in `activeHyperplanes f`. -/
private theorem mem_activeHyperplanes {D : Subgroup A} : D ∈ activeHyperplanes f ↔
    D.Normal ∧ D.index.Prime ∧ ¬ fixedGroup f D ≤ fixedGroup f ⊤ := by
  simp [activeHyperplanes]

omit [Finite G] in
/- If `PrimeSylowImages f` holds, the kernel on a stable Sylow subgroup not fixed by all operators
belongs to `activeHyperplanes f`. -/
private theorem kernelOn_mem_activeHyperplanes (h : PrimeSylowImages f) {p : ℕ} [Fact p.Prime]
    {P : Sylow p G} (hP : Stable f P.toSubgroup) (hPC : ¬ P.toSubgroup ≤ fixedGroup f ⊤) :
    kernelOn f P.toSubgroup ∈ activeHyperplanes f := by
  have hle : P.toSubgroup ≤ fixedGroup f (kernelOn f P.toSubgroup) := fun x hx a ha => ha x hx
  refine mem_activeHyperplanes.mpr ⟨kernelOn_normal f hP, (h p P hP).resolve_left fun h1 => hPC ?_,
    fun h1 => hPC (hle.trans h1)⟩
  rw [index_eq_one.mp h1] at hle
  exact hle

open Classical in
/-- For a coprime action, satisfying `PrimeSylowImages`, of a finite soluble group on a finite
group, let `B` be a subgroup of operators. Then the index of the subgroup fixed by `B` is the
product, over the members `D` of `activeHyperplanes f` not containing `B`, of the index of the
points fixed by all operators in the subgroup fixed by `D`. -/
theorem index_fixedGroup_eq_prod_active [Group.IsSolvable A]
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (h : PrimeSylowImages f) (B : Subgroup A) :
    (fixedGroup f B).index = ∏ D ∈ activeHyperplanes f,
      if B ≤ D then 1 else (fixedGroup f ⊤).relIndex (fixedGroup f D) := by
  have hne : ∀ D ∈ activeHyperplanes f,
      (if B ≤ D then 1 else (fixedGroup f ⊤).relIndex (fixedGroup f D)) ≠ 0 := by
    intro D _
    by_cases hBD : B ≤ D
    · simp only [hBD, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
    · simp only [hBD, ite_false]
      exact relIndex_top_ne_zero D
  refine Nat.eq_of_factorization_eq index_ne_zero_of_finite (Finset.prod_ne_zero_iff.mpr hne)
    fun p => ?_
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := exists_stable_sylow f co p
  set u : Subgroup A → ℕ := fun X =>
    (Nat.card (P.toSubgroup ⊓ fixedGroup f X : Subgroup G)).factorization p with hu
  have hcu (X : Subgroup A) : (Nat.card (fixedGroup f X)).factorization p = u X :=
    factorization_card_fixedGroup co hP X
  have hG : (Nat.card G).factorization p = (Nat.card P.toSubgroup).factorization p := by
    rw [← index_mul_card P.toSubgroup, Nat.factorization_mul index_ne_zero_of_finite
      Nat.card_pos.ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd P.not_dvd_index,
      zero_add]
  have hidx (X : Subgroup A) : (fixedGroup f X).index.factorization p + u X =
      (Nat.card P.toSubgroup).factorization p := by
    rw [← hG, ← index_mul_card (fixedGroup f X), Nat.factorization_mul index_ne_zero_of_finite
      Nat.card_pos.ne', Finsupp.add_apply, hcu]
  have hrel (D : Subgroup A) :
      ((fixedGroup f ⊤).relIndex (fixedGroup f D)).factorization p + u ⊤ = u D := by
    have h1 := relIndex_mul_card (fixedGroup f ⊤) (fixedGroup f D)
    have h2 : fixedGroup f ⊤ ≤ fixedGroup f D := fun x hx b _ => hx b (mem_top b)
    rw [inf_of_le_left h2] at h1
    rw [← hcu D, ← h1, Nat.factorization_mul (relIndex_top_ne_zero D) Nat.card_pos.ne',
      Finsupp.add_apply, hcu]
  have hfull (X : Subgroup A) (hX : P.toSubgroup ≤ fixedGroup f X) :
      u X = (Nat.card P.toSubgroup).factorization p := by
    simp only [hu]
    rw [inf_of_le_left hX]
  rw [Nat.factorization_prod_apply hne]
  by_cases hPC : P.toSubgroup ≤ fixedGroup f ⊤
  · -- a Sylow subgroup fixed by all operators contributes nothing
    have hall (X : Subgroup A) : u X = (Nat.card P.toSubgroup).factorization p :=
      hfull X fun x hx b _ => hPC hx b (mem_top b)
    rw [Finset.sum_eq_zero]
    · have h1 := hidx B
      rw [hall] at h1
      omega
    · intro D _
      by_cases hBD : B ≤ D
      · simp only [hBD, ite_true, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
      · simp only [hBD, ite_false]
        have h1 := hrel D
        rw [hall, hall] at h1
        omega
  · -- otherwise only its kernel contributes
    have hD₀ := kernelOn_mem_activeHyperplanes h hP hPC
    set D₀ := kernelOn f P.toSubgroup with hD₀def
    have hPD₀ : P.toSubgroup ≤ fixedGroup f D₀ := fun x hx a ha => ha x hx
    have hD₀p : D₀.index.Prime := (mem_activeHyperplanes.mp hD₀).2.1
    have hsup (X : Subgroup A) (hX : ¬ X ≤ D₀) : u X = u ⊤ := by
      have he : P.toSubgroup ⊓ fixedGroup f X = P.toSubgroup ⊓ fixedGroup f ⊤ := by
        apply le_antisymm
        · rintro x ⟨hxP, hxX⟩
          refine ⟨hxP, ?_⟩
          intro a _
          have := kernelOn_normal f hP
          obtain ⟨b, hb, d, hd, rfl⟩ :=
            mem_sup_of_normal_right.mp (sup_eq_top_of_index_prime hD₀p hX ▸ mem_top a)
          rw [map_mul, MulAut.mul_apply, hPD₀ hxP d hd, hxX b hb]
        · rintro x ⟨hxP, hxA⟩
          exact ⟨hxP, fun b _ => hxA b (mem_top b)⟩
      simp only [hu, he]
    rw [Finset.sum_eq_single D₀]
    · by_cases hB : B ≤ D₀
      · simp only [hB, ite_true, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
        have h1 := hidx B
        rw [hfull B fun x hx b hb => hPD₀ hx b (hB hb)] at h1
        omega
      · simp only [hB, ite_false]
        have h1 := hidx B
        have h2 := hrel D₀
        rw [hsup B hB] at h1
        rw [hfull D₀ hPD₀] at h2
        omega
    · intro D hD hne'
      by_cases hBD : B ≤ D
      · simp only [hBD, ite_true, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
      · simp only [hBD, ite_false]
        have h1 := hrel D
        rw [hsup D fun hle => hne' (eq_of_le_of_index_prime (mem_activeHyperplanes.mp hD).2.1
          hD₀p hle)] at h1
        omega
    · exact fun h1 => absurd hD₀ h1

/- For a faithful coprime action of soluble operators satisfying `PrimeSylowImages`, only the
identity lies in all members of `activeHyperplanes f`. -/
private theorem eq_one_of_mem_activeHyperplanes [Group.IsSolvable A] (hi : Function.Injective f)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (h : PrimeSylowImages f) {a : A}
    (ha : ∀ D ∈ activeHyperplanes f, a ∈ D) : a = 1 := by
  apply hi
  rw [map_one]
  let X : Subgroup G := (f a : G →* G).eqLocus (MonoidHom.id G)
  have hX : X = ⊤ := by
    apply index_eq_one.mp
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hP⟩ := exists_stable_sylow f co p
    have hPX : P.toSubgroup ≤ X := by
      intro x hx
      change f a x = x
      by_cases hPC : P.toSubgroup ≤ fixedGroup f ⊤
      · exact hPC hx a (mem_top a)
      · exact ha _ (kernelOn_mem_activeHyperplanes h hP hPC) x hx
    exact P.not_dvd_index (hdvd.trans (index_dvd_of_le hPX))
  ext x
  have hx : x ∈ X := hX ▸ mem_top x
  exact hx

/- The case of a faithful action on a group without nontrivial stable normal soluble subgroups,
under the assertion for all smaller groups. -/
private theorem false_of_minimal [Group.IsSolvable A] (hi : Function.Injective f)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (h : PrimeSylowImages f)
    (hrad : ∀ N : Subgroup G, N.Normal → Stable f N → Group.IsSolvable N → N = ⊥)
    (ih : ∀ {K B : Type} [Group K] [Group B] [Finite K] [Finite B] [Group.IsSolvable B],
      Nat.card K < Nat.card G → ∀ g : B →* MulAut K,
        Nat.Coprime (Nat.card B) (Nat.card K) → PrimeSylowImages g → HasFaithfulSolubleSubgroup g)
    (hbad : ¬ HasFaithfulSolubleSubgroup f) : False := by
  have hG : ¬ Group.IsSolvable G := fun hs => hbad ⟨⊤, inferInstance,
    Stable.of_mem (fun _ _ _ => mem_top _), fun a ha => MulEquiv.ext fun x => ha x (mem_top x)⟩
  have hA : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with hs | hs
    · refine absurd ⟨⊥, inferInstance, Stable.of_mem fun a x hx => ?_, fun a _ => ?_⟩ hbad
      · rw [mem_bot.mp hx, map_one]
        exact one_mem _
      · rw [Subsingleton.elim a 1, map_one]
    · exact hs
  -- no proper stable subgroup is fixed pointwise only by the identity
  have hlt : ∀ {H : Subgroup G}, H ≠ ⊤ → Nat.card H < Nat.card G := fun hH => by
    simpa only [card_top] using card_lt_of_lt (lt_top_iff_ne_top.mpr hH)
  have hn : NoProperFaithfulStable f := by
    rintro ⟨H, hH, hs, hd⟩
    obtain ⟨U, -, hu, us, ud⟩ := (ih (hlt hH) (subAct f H hs)
      (co.coprime_dvd_right H.card_subgroup_dvd_card)
      (h.restrict co co (MonoidHom.id A) (fun _ => rfl) hs)).exists_le
    exact hbad ⟨U, hu, us, fun a ha => hd a (ud a ha)⟩
  have hZ : center G = ⊥ := hrad _ inferInstance
    (fun a => characteristic_iff_map_eq.mp inferInstance (f a)) inferInstance
  -- a nonidentity operator preserving the class of `x` fixes a centralizer
  have hker : ∀ x : G, x ≠ 1 → classStab f x ≠ ⊥ → ∃ g : G,
      g * x * g⁻¹ ∈ fixedGroup f (classStab f x) ∧
        ∃ t ∈ classStab f x, t ≠ 1 ∧ ∀ y ∈ centralizer {g * x * g⁻¹}, f t y = y := by
    intro x hx1 hT
    obtain ⟨g, hg⟩ := exists_conj_mem_of_le_classStab co (le_refl (classStab f x))
    refine ⟨g, hg, ?_⟩
    have hy1 : g * x * g⁻¹ ≠ 1 := fun h1 => hx1 (conj_eq_one_iff.mp h1)
    have hCy : centralizer {g * x * g⁻¹} ≠ ⊤ := by
      intro htop
      apply hy1
      have hy : g * x * g⁻¹ ∈ center G := centralizer_eq_top_iff_subset.mp htop rfl
      rw [hZ] at hy
      exact mem_bot.mp hy
    have coT := co.coprime_dvd_left (classStab f x).card_subgroup_dvd_card
    have hgood := ih (hlt hCy)
      (subAct (f.comp (classStab f x).subtype) (centralizer {g * x * g⁻¹})
        (stable_centralizer_singleton hg))
      (coT.coprime_dvd_right (centralizer _).card_subgroup_dvd_card)
      (h.restrict co coT (classStab f x).subtype (fun _ => rfl) _)
    refine NoProperFaithfulStable.exists_fixes_centralizer co hrad hn (classStab_conj x g).le hg hT
      (fun p _ Q hQ hTQ => sup_eq_top_of_index_prime ((h p Q hQ).resolve_left fun h1 => hTQ ?_)
        hTQ) hgood
    rw [index_eq_one.mp h1]
    exact le_top
  -- the operators preserving the class of an element of a stable Sylow subgroup
  have hsyl : ∀ (p : ℕ) [Fact p.Prime], ∃ P : Sylow p G,
      ∀ x ∈ P.toSubgroup, x ≠ 1 → classStab f x ≠ ⊥ := by
    intro p _
    obtain ⟨P, hP⟩ := exists_stable_sylow f co p
    obtain ⟨N, ⟨-, hN, -⟩, hPN⟩ := hn.le_fixedGroup (sylow_ne_top_of_not_isSolvable hG P) hP
    refine ⟨P, fun x hx _ h0 => hN ?_⟩
    rw [eq_bot_iff, ← h0]
    exact le_classStab_of_conj_mem (g := 1) (by simpa using hPN hx)
  have h0 := signedWeight_one_eq_zero co hker hsyl
  -- the value at the identity as a signed sum of products
  have h1 : signedWeight f 1 =
      signedSum (fun D => ((fixedGroup f ⊤).relIndex (fixedGroup f D) : ℤ)) ⊤
        (activeHyperplanes f) := by
    rw [signedWeight_one]
    unfold signedSum
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [index_fixedGroup_eq_prod_active co h, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun D _ => ?_
    by_cases hJ : (J : Set A) ⊆ D
    · simp only [hJ, (closure_le D).mpr hJ, ite_true, Nat.cast_one]
    · have hJ' : ¬ closure (J : Set A) ≤ D := fun hle => hJ ((closure_le D).mp hle)
      simp only [hJ, hJ', ite_false]
  have h2 := (signedSum_sign (m := fun D => ((fixedGroup f ⊤).relIndex (fixedGroup f D) : ℤ))
    (activeHyperplanes f)
    (fun D hD => ⟨(mem_activeHyperplanes.mp hD).1, (mem_activeHyperplanes.mp hD).2.1⟩)
    (fun D hD => by
      have h3 : (fixedGroup f ⊤).relIndex (fixedGroup f D) ≠ 1 :=
        fun h4 => (mem_activeHyperplanes.mp hD).2.2 (relIndex_eq_one.mp h4)
      have h4 := relIndex_top_ne_zero (f := f) D
      exact_mod_cast (by omega : 2 ≤ (fixedGroup f ⊤).relIndex (fixedGroup f D))) ⊤).2
    (fun a _ ha => eq_one_of_mem_activeHyperplanes hi co h ha)
  rw [← h1, h0, mul_zero] at h2
  exact lt_irrefl _ h2

/-- For a coprime action of a finite soluble group on a finite group, if the kernel on every stable
Sylow subgroup has index `1` or a prime, then some stable soluble subgroup is fixed pointwise only
by the operators acting trivially. -/
theorem hasFaithfulSolubleSubgroup_of_primeSylowImages [Group.IsSolvable A] (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (h : PrimeSylowImages f) :
    HasFaithfulSolubleSubgroup f := by
  induction hcard : Nat.card G using Nat.strong_induction_on generalizing G A with
  | ind n ih =>
    have IH : ∀ {K B : Type} [Group K] [Group B] [Finite K] [Finite B] [Group.IsSolvable B],
        Nat.card K < Nat.card G → ∀ g : B →* MulAut K,
          Nat.Coprime (Nat.card B) (Nat.card K) → PrimeSylowImages g →
            HasFaithfulSolubleSubgroup g :=
      fun {_ _} _ _ _ _ _ hlt g cg hg => ih _ (hcard ▸ hlt) g cg hg rfl
    by_cases hrad : ∀ N : Subgroup G, N.Normal → Stable f N → Group.IsSolvable N → N = ⊥
    · -- no stable normal soluble subgroup: pass to the image of the operators
      have hgood : HasFaithfulSolubleSubgroup f.range.subtype := by
        by_contra hbad
        have : Group.IsSolvable f.range :=
          Group.isSolvable_of_surjective f.rangeRestrict_surjective
        exact false_of_minimal f.range.subtype_injective
          (co.coprime_dvd_left (card_range_dvd f)) h.range
          (fun N hN hs => hrad N hN fun a => hs ⟨f a, a, rfl⟩) IH hbad
      obtain ⟨H, hsol, hs, hd⟩ := hgood
      exact ⟨H, hsol, fun a => hs ⟨f a, a, rfl⟩, fun a ha => hd ⟨f a, a, rfl⟩ ha⟩
    · -- factor out a stable normal soluble subgroup
      push Not at hrad
      obtain ⟨N, hN, hs, hsol, hne⟩ := hrad
      have hlt : Nat.card (G ⧸ N) < Nat.card G := by
        rw [← index_eq_card]
        simpa only [index_bot] using index_strictAnti (bot_lt_iff_ne_bot.mpr hne)
      exact (IH hlt (quotAct f N hs) (co.coprime_dvd_right N.card_quotient_dvd_card)
        (h.quotient co N hs)).of_quotAct co

/-- For a coprime action of a group of order `r ^ 3`, with `r` prime, on a finite group, suppose
every stable Sylow subgroup not fixed pointwise by all operators is fixed pointwise by a subgroup
of operators of order `r ^ 2`. Then some stable soluble subgroup is fixed pointwise only by the
operators acting trivially. -/
theorem hasFaithfulSolubleSubgroup_of_sylows_fixed {r : ℕ} (hr : r.Prime)
    (hcard : Nat.card A = r ^ 3) (f : A →* MulAut G) (co : Nat.Coprime (Nat.card A) (Nat.card G))
    (hplane : ∀ (p : ℕ) [Fact p.Prime] (Q : Sylow p G), Stable f Q.toSubgroup →
      ¬ Q.toSubgroup ≤ fixedGroup f ⊤ → ∃ D : Subgroup A, Nat.card D = r ^ 2 ∧
        Q.toSubgroup ≤ fixedGroup f D) : HasFaithfulSolubleSubgroup f := by
  have : Fact r.Prime := ⟨hr⟩
  have := (IsPGroup.of_card hcard).isNilpotent
  refine hasFaithfulSolubleSubgroup_of_primeSylowImages f co fun p _ Q hQ => ?_
  by_cases hQC : Q.toSubgroup ≤ fixedGroup f ⊤
  · left
    rw [index_eq_one, eq_top_iff]
    exact fun a _ x hx => hQC hx a (mem_top a)
  · obtain ⟨D, hD, hQD⟩ := hplane p Q hQ hQC
    have hle : D ≤ kernelOn f Q.toSubgroup := fun a ha x hx => hQD hx a ha
    have hi : D.index = r := by
      have h := D.card_mul_index
      rw [hD, hcard] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hr.pos 2) (by rw [h]; ring)
    have hd := index_dvd_of_le hle
    rw [hi] at hd
    rcases (Nat.dvd_prime hr).mp hd with h | h
    · exact Or.inl h
    · exact Or.inr (h ▸ hr)

end MathlibExt.GroupTheory.CoprimeAction
