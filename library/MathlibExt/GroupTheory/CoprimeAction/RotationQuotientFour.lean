/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Basic
import Mathlib.Data.Finite.Perm

/-!
# Coprime operators and two-dimensional rotations

The displacement group of an automorphism `α` of an abelian group `V` is the image of the
homomorphism `v ↦ α v * v⁻¹`, called `dispHom α` below.

Let a finite soluble group `A` act coprimely on a finite group `Γ`, and let both act compatibly
on a finite elementary abelian `2`-group `V` with trivial `A`-fixed subgroup. An odd-order element
of `Γ` whose displacement group has order dividing four acts trivially on `V`. The last theorem
applies this to the normalizer of a stable Sylow `2`-subgroup `S` of a finite group, acting by
conjugation on a stable elementary abelian `2`-subgroup that `S` centralizes.

An invariant Sylow `3`-subgroup would contain an element `x` displacing a plane. Its operator
translates commute on `V`: two such elements displace a group of order at most sixteen, on which a
`3`-group acts through an abelian group. The stabilizer of the plane fixes a nonidentity vector in
it. The product over its orbit is fixed by `A` but moved by `x`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction

open Subgroup MulAction
open scoped Pointwise

variable {A Γ V : Type} [Group A] [Group Γ] [CommGroup V] [Finite A] [Finite Γ] [Finite V]

omit [Finite Γ] in
private lemma mem_of_sq_mem {K : Subgroup Γ} {x : Γ} {n : ℕ} (hn : Odd n) (h1 : x ^ n = 1)
    (h2 : x ^ 2 ∈ K) : x ∈ K := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
    (Nat.coprime_two_left.mpr (hn.of_dvd_nat (orderOf_dvd_of_pow_eq_one h1)))
  exact hm ▸ K.pow_mem h2 m

private lemma fixed_of_sq_fixed {M : Type} [Group M] {α : MulAut M} {n : ℕ} (hn : Odd n)
    (h1 : α ^ n = 1) {v : M} (h2 : (α ^ 2) v = v) : α v = v :=
  mem_stabilizer_iff.mp (mem_of_sq_mem (K := stabilizer (MulAut M) v) hn h1
    (mem_stabilizer_iff.mpr h2))

/-- In a finite group, if all elements outside a subgroup of index greater than two are
involutions, the elements of the subgroup also have square one. -/
private lemma sq_eq_one_of_large_complement {M : Type} [Group M] [Finite M] (H : Subgroup M)
    (hlt : Nat.card H < Nat.card {x : M // x ∉ H}) (hsq : ∀ x ∉ H, x * x = 1) :
    ∀ x : M, x * x = 1 := by
  have hinv (a : M) (ha : a ∉ H) (x : M) (hx : x ∈ H) : a * x = x⁻¹ * a := by
    have hax : a * x ∉ H := fun h => ha ((H.mul_mem_cancel_right hx).mp h)
    have he := inv_eq_of_mul_eq_one_left (hsq _ hax)
    rwa [mul_inv_rev, inv_eq_of_mul_eq_one_left (hsq _ ha), eq_comm] at he
  intro x
  by_cases hx : x ∈ H
  · obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
      have hpos := (Nat.card_pos (α := H)).trans hlt
      obtain ⟨a⟩ := Nat.card_pos_iff.mp hpos |>.1
      exact ⟨a, a.2⟩
    obtain ⟨b, hb, hab⟩ : ∃ b ∉ H, a * b ∉ H := by
      by_contra! h
      let i : {b : M // b ∉ H} → H := fun b => ⟨a * b, h _ b.2⟩
      exact hlt.not_ge (Nat.card_le_card_of_injective i fun u v huv =>
        Subtype.ext (mul_left_cancel (congrArg Subtype.val huv)))
    have he : x⁻¹ * (a * b) = x * (a * b) := by
      rw [← hinv _ hab x hx, mul_assoc a b x, hinv _ hb x hx, ← mul_assoc,
        hinv _ ha x⁻¹ (H.inv_mem hx), inv_inv, mul_assoc]
    exact inv_eq_iff_mul_eq_one.mp (mul_right_cancel he)
  · exact hsq x hx

/-- For every action of a finite `3`-group `Q` by automorphisms on a group of order at most `16`,
the derived subgroup of `Q` acts trivially. -/
theorem fixedGroup_commutator_eq_top_of_card_le_sixteen {Q M : Type} [Group Q] [Group M]
    [Finite Q] [Finite M] (hQ : IsPGroup 3 Q) (hM : Nat.card M ≤ 16) (ρ : Q →* MulAut M) :
    fixedGroup ρ (_root_.commutator Q) = ⊤ := by
  classical
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- The elements moved by the derived subgroup split into `Q`-orbits of length divisible by nine.
  -- If there were any, they would form a single `Q`-orbit of length nine, closed under inversion.
  let K := _root_.commutator Q
  let M₀ := fixedGroup ρ K
  have hKn : K.Normal := inferInstance
  have hs : Stable ρ M₀ := stable_fixedGroup ρ K
  let _ : MulAction Q M := MulAction.compHom M ρ
  let X : SubMulAction Q M := {
    carrier := {v | v ∉ M₀}
    smul_mem' := fun q v hv h => hv (by
      have h1 := hs.mem q⁻¹ h
      change ρ q⁻¹ (ρ q v) ∈ M₀ at h1
      rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h1) }
  have horb : ∀ v : X, 9 ∣ Nat.card (orbit Q v) := by
    intro v
    have hv : ¬ K ≤ stabilizer Q v := fun h => v.2 fun k hk =>
      congrArg Subtype.val (mem_stabilizer_iff.mp (h hk))
    have h1 : Nat.card (orbit Q v) = (stabilizer Q v).index := by
      rw [index_stabilizer, Nat.card_coe_set_eq]
    rw [h1]
    obtain ⟨n, hn⟩ := hQ.index (stabilizer Q v)
    rcases n with _ | _ | n
    · exact absurd (index_eq_one.mp hn ▸ le_top) hv
    · exfalso
      rw [zero_add, pow_one] at hn
      have := hQ.isNilpotent
      have hnor : (stabilizer Q v).Normal := NormalizerCondition.normal_of_coatom _
        Group.normalizerCondition_of_isNilpotent
        (hQ.isCoatom_iff_index_eq_prime.mpr hn)
      have hcyc : IsCyclic (Q ⧸ stabilizer Q v) :=
        isCyclic_of_prime_card (p := 3) (by rw [← index_eq_card, hn])
      exact hv (Normal.quotient_commutative_iff_commutator_le.mp inferInstance)
    · exact hn ▸ ⟨3 ^ n, by ring⟩
  have hX : 9 ∣ Nat.card X := by
    have := Fintype.ofFinite (Quotient (orbitRel Q X))
    rw [Nat.card_congr (selfEquivSigmaOrbits Q X), Nat.card_sigma]
    exact Finset.dvd_sum fun ω _ => horb _
  have hsum : Nat.card M₀ + Nat.card X = Nat.card M := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun v => v ∈ M₀))
  apply (card_eq_iff_eq_top M₀).mp
  by_contra hne
  have h9 : Nat.card X = 9 := by omega
  have hsq : ∀ x ∉ M₀, x * x = 1 := by
    intro x hx
    let u : X := ⟨x, hx⟩
    let v : X := ⟨x⁻¹, fun h => hx (M₀.inv_mem_iff.mp h)⟩
    have hcard : 9 ≤ Nat.card (orbit Q u) := by
      have : Nonempty (orbit Q u) := ⟨⟨u, mem_orbit_self u⟩⟩
      exact Nat.le_of_dvd Nat.card_pos (horb u)
    have hall : orbit Q u = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rwa [Set.ncard_univ, h9, ← Nat.card_coe_set_eq]
    obtain ⟨a, ha⟩ : v ∈ orbit Q u := hall.symm ▸ Set.mem_univ _
    have hinv : ρ a x = x⁻¹ := congrArg Subtype.val ha
    obtain ⟨k, hk⟩ := hQ a
    have hfix : ρ a x = x := fixed_of_sq_fixed (n := 3 ^ k) (Odd.pow (by decide : Odd 3))
      (by rw [← map_pow, hk, map_one]) (by rw [sq, MulAut.mul_apply, hinv, map_inv, hinv, inv_inv])
    exact inv_eq_iff_mul_eq_one.mp (hinv.symm.trans hfix)
  have hall := sq_eq_one_of_large_complement M₀
    (show Nat.card M₀ < Nat.card X by omega) hsq
  have hM2 : IsPGroup 2 M := fun x => ⟨1, by rw [pow_one, sq, hall]⟩
  obtain ⟨k, hk⟩ := hM2.exists_card_eq
  have hk4 : k ≤ 4 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
    rw [← hk]; exact hM)
  have h16 : Nat.card M ∣ 16 := hk.symm ▸ pow_dvd_pow 2 hk4
  have h09 : Nat.card M₀ ∣ 9 := by
    rw [← h9]
    exact (Nat.dvd_add_iff_right (dvd_refl (Nat.card M₀))).mpr
      (hsum.symm ▸ M₀.card_subgroup_dvd_card)
  have h01 := Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 9 16) h09
    (M₀.card_subgroup_dvd_card.trans h16)
  have h10 : Nat.card M = 10 := by omega
  rw [h10] at h16
  omega

/-- The homomorphism sending `v` to `α v * v⁻¹`, for an automorphism `α` of a commutative group.
Its range is the displacement group of `α`. -/
def dispHom (α : MulAut V) : V →* V := α.toMonoidHom * (MonoidHom.id V)⁻¹

omit [Finite V] in
/-- The displacement homomorphism of `α` sends `v` to `α v * v⁻¹`. -/
theorem dispHom_apply (α : MulAut V) (v : V) : dispHom α v = α v * v⁻¹ := rfl

omit [Finite V] in
private lemma fixed_of_disp_fixed (hV : ∀ v : V, v * v = 1) {α : MulAut V} {n : ℕ} (hn : Odd n)
    (h1 : α ^ n = 1) {v : V} (h : α (dispHom α v) = dispHom α v) : α v = v := by
  apply fixed_of_sq_fixed hn h1
  have h2 : α v = dispHom α v * v := by rw [dispHom_apply, inv_mul_cancel_right]
  rw [pow_two, MulAut.mul_apply]
  nth_rewrite 1 [h2]
  rw [map_mul, h, h2, ← mul_assoc, hV, one_mul]

omit [Finite V] in
private lemma range_conj (α β : MulAut V) :
    (dispHom (β * α * β⁻¹)).range = (dispHom α).range.map β.toMonoidHom := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨dispHom α (β⁻¹ v), ⟨_, rfl⟩, ?_⟩
    change β (α (β⁻¹ v) * (β⁻¹ v)⁻¹) = β (α (β⁻¹ v)) * v⁻¹
    rw [map_mul, map_inv]
    congr 2
    exact MulAut.apply_inv_self V β v
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨β v, ?_⟩
    change β (α (β⁻¹ (β v))) * (β v)⁻¹ = β (α v * v⁻¹)
    rw [show β⁻¹ (β v) = v from MulAut.inv_apply_self V β v, map_mul, map_inv]

omit [Finite V] in
private lemma pow_disp_mem (α : MulAut V) (k : ℕ) (v : V) :
    (α ^ k) v * v⁻¹ ∈ (dispHom α).range := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_mem (⟨(α ^ k) v, rfl⟩ : dispHom α ((α ^ k) v) ∈ (dispHom α).range) ih
    rw [dispHom_apply, ← mul_assoc, inv_mul_cancel_right] at h1
    rwa [pow_succ', MulAut.mul_apply]

omit [Finite V] in
private lemma card_sup_dvd (W W' : Subgroup V) : Nat.card ↥(W ⊔ W') ∣ Nat.card W * Nat.card W' := by
  rw [← relIndex_mul_card W (W ⊔ W'), inf_sup_self, relIndex_sup_left, mul_comm]
  exact mul_dvd_mul_left _ (relIndex_dvd_card W W')

/-- Two elements of a `3`-subgroup of the finite group `Γ`, each displacing a finite elementary
abelian `2`-group `V` by a subgroup of order dividing `4`, commute on `V`. -/
private lemma commute_of_threeGroup (hV : ∀ v : V, v * v = 1) (ρ : Γ →* MulAut V) {P : Subgroup Γ}
    (hP : IsPGroup 3 P) {x y : Γ} (hxP : x ∈ P) (hyP : y ∈ P)
    (hx : Nat.card (dispHom (ρ x)).range ∣ 4) (hy : Nat.card (dispHom (ρ y)).range ∣ 4) (v : V) :
    ρ x (ρ y v) = ρ y (ρ x v) := by
  let M := (dispHom (ρ x)).range ⊔ (dispHom (ρ y)).range
  have hM : Nat.card M ∣ 16 := (card_sup_dvd _ _).trans (mul_dvd_mul hx hy)
  let Q : Subgroup Γ := {
    carrier := {q | q ∈ P ∧ ∀ v, dispHom (ρ q) v ∈ M}
    one_mem' := ⟨P.one_mem, fun v => by
      rw [map_one, dispHom_apply, MulAut.one_apply, mul_inv_cancel]; exact M.one_mem⟩
    mul_mem' := fun {q q'} h h' => ⟨P.mul_mem h.1 h'.1, fun v => by
      have h1 := M.mul_mem (h.2 (ρ q' v)) (h'.2 v)
      rw [dispHom_apply, dispHom_apply, ← mul_assoc, inv_mul_cancel_right] at h1
      rwa [dispHom_apply, map_mul, MulAut.mul_apply]⟩
    inv_mem' := fun {q} h => ⟨P.inv_mem h.1, fun v => by
      have h1 := M.inv_mem (h.2 (ρ q⁻¹ v))
      have h2 : ρ q (ρ q⁻¹ v) = v := by
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      rw [dispHom_apply, h2, mul_inv, inv_inv, mul_comm] at h1
      rwa [dispHom_apply]⟩ }
  have hQs : Stable (ρ.comp Q.subtype) M := Stable.of_mem fun q m hm => by
    have h1 := M.mul_mem (q.2.2 m) hm
    rwa [dispHom_apply, inv_mul_cancel_right] at h1
  have hQ : IsPGroup 3 Q := hP.to_le fun q hq => hq.1
  have htop := fixedGroup_commutator_eq_top_of_card_le_sixteen hQ
    (Nat.le_of_dvd (by norm_num) hM)
    (subAct (ρ.comp Q.subtype) M hQs)
  have hxQ : x ∈ Q := ⟨hxP, fun v => mem_sup_left ⟨v, rfl⟩⟩
  have hyQ : y ∈ Q := ⟨hyP, fun v => mem_sup_right ⟨v, rfl⟩⟩
  let c : Q := ⟨x, hxQ⟩ * ⟨y, hyQ⟩ * (⟨x, hxQ⟩ : Q)⁻¹ * (⟨y, hyQ⟩ : Q)⁻¹
  have hc : c ∈ _root_.commutator Q :=
    commutator_mem_commutator (H₁ := (⊤ : Subgroup Q)) (H₂ := ⊤) (mem_top _) (mem_top _)
  have hcM : ∀ m ∈ M, ρ c m = m := fun m hm =>
    congrArg Subtype.val ((htop ▸ mem_top (⟨m, hm⟩ : M) :
      (⟨m, hm⟩ : M) ∈ fixedGroup (subAct (ρ.comp Q.subtype) M hQs) (_root_.commutator Q)) c hc)
  obtain ⟨k, hk⟩ := hP ⟨c, c.2.1⟩
  have hk' : (ρ c) ^ 3 ^ k = 1 := by
    rw [← map_pow, show (c : Γ) ^ 3 ^ k = 1 from congrArg Subtype.val hk, map_one]
  have h1 : ∀ w, ρ c w = w := fun w =>
    fixed_of_disp_fixed hV (Odd.pow (by decide)) hk' (hcM _ (c.2.2 w))
  have h2 := h1 (ρ y (ρ x v))
  have h3 : ρ c (ρ y (ρ x v)) = ρ x (ρ y v) := by
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul,
      ← map_mul]
    congr 2
    have h4 : (c : Γ) = x * y * x⁻¹ * y⁻¹ := rfl
    rw [h4]
    group
  rw [← h3, h2]

open Nat in
-- The restriction of `α` to `W` has order dividing both `m` and `4!`.
private lemma fixed_of_card_dvd_four {α : MulAut V} {m : ℕ} (hm : Nat.Coprime m 6)
    (hα : α ^ m = 1) {W : Subgroup V} (hW : Nat.card W ∣ 4) (hs : ∀ w ∈ W, α w ∈ W) {w : V}
    (hw : w ∈ W) : α w = w := by
  let β : Equiv.Perm W := Equiv.Perm.subtypePermOfFintype (MulAut.toPerm V α) hs
  have h1 : β ^ m = 1 := by
    rw [Equiv.Perm.subtypePerm_pow]
    ext x
    change ((MulAut.toPerm V α) ^ m) x = x
    rw [← map_pow, hα, map_one, Equiv.Perm.one_apply]
  have h2 : β ^ (Nat.card W)! = 1 := Nat.card_perm (α := W) ▸ pow_card_eq_one'
  have h3 : (Nat.card W)! ∣ 6 ^ 3 :=
    (Nat.factorial_dvd_factorial (Nat.le_of_dvd (by norm_num) hW)).trans (by decide)
  have h4 := (pow_eq_one_iff_of_coprime ((hm.pow_right 3).coprime_dvd_right h3)).mp ⟨h1, h2⟩
  exact congrArg Subtype.val (Equiv.congr_fun h4 ⟨w, hw⟩)

open Nat in
omit [Finite A] in
-- The stabilizer of `U` acts on `U` through a group of order prime to three dividing `4!`, that is,
-- through a `2`-group. It fixes the identity, and hence another element of `U`.
private lemma exists_fixed_by_stabilizer (σ : A →* MulAut V)
    (h3 : ¬ 3 ∣ Nat.card A) {U : Subgroup V} (hU : Nat.card U ∣ 4) (hne : U ≠ ⊥) :
    ∃ u ∈ U, u ≠ 1 ∧ ∀ a : A, U.map (σ a).toMonoidHom = U → σ a u = u := by
  let K := (stabilizer (MulAut V) U).comap σ
  have hs : Stable (σ.comp K.subtype) U := fun a => a.2
  let r := (MulAut.toPerm U).comp (subAct (σ.comp K.subtype) U hs)
  have hR : IsPGroup 2 r.range := IsPGroup.of_card_dvd_pow (n := 3) (by
    have h4 : Nat.card r.range ∣ 2 ^ 3 * 3 := by
      refine r.range.card_subgroup_dvd_card.trans ?_
      rw [Nat.card_perm]
      exact Nat.factorial_dvd_factorial (Nat.le_of_dvd (by norm_num) hU)
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h4
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun h =>
      h3 (h.trans ((Subgroup.card_range_dvd r).trans K.card_subgroup_dvd_card))).symm)
  have h2 : 2 ∣ Nat.card U := by
    have h5 : Nat.card U ∣ 2 ^ 2 := by norm_num; exact hU
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h5
    rw [hk]
    exact dvd_pow_self 2 (by rintro rfl; exact hne (card_eq_one.mp hk))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu, hu1⟩ := hR.exists_fixed_point_of_prime_dvd_card_of_fixed_point U h2 (a := 1) (by
    rintro ⟨_, a, rfl⟩
    exact map_one (subAct (σ.comp K.subtype) U hs a))
  exact ⟨u, u.2, fun h => hu1 (Subtype.ext h.symm), fun a ha =>
    congrArg Subtype.val (hu ⟨_, ⟨a, mem_stabilizer_iff.mpr ha⟩, rfl⟩)⟩

/-- Let a finite soluble group `A` act coprimely on a finite group `Γ`, both acting compatibly
on a finite elementary abelian `2`-group `V`, with `Γ` acting through `ρ`. If only the identity of
`V` is fixed by all of `A`, then every odd-order element `g` of `Γ` whose displacement group
`{ρ g v * v⁻¹ | v ∈ V}` has order dividing `4` acts trivially on `V`. -/
theorem act_eq_one_of_card_range_dvd_four [Group.IsSolvable A] (hV : ∀ v : V, v * v = 1)
    (ρ : Γ →* MulAut V) (φ : A →* MulAut Γ) (σ : A →* MulAut V)
    (compat : ∀ a γ v, σ a (ρ γ v) = ρ (φ a γ) (σ a v))
    (co : Nat.Coprime (Nat.card A) (Nat.card Γ))
    (hfix : ∀ v : V, (∀ a, σ a v = v) → v = 1) {g : Γ} (hgo : Odd (orderOf g))
    (hg : Nat.card (dispHom (ρ g)).range ∣ 4) : ρ g = 1 := by
  classical
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra hne
  -- a power of `g` of order a power of three that still acts nontrivially
  obtain ⟨e, m, hm3, hem⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' 3 (by norm_num)
  have hmo : Odd m := hgo.of_dvd_nat ⟨3 ^ e, by rw [hem, mul_comm]⟩
  have hm6 : Nat.Coprime m 6 := Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hmo)
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3).symm
  have hgpow : (ρ g) ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hg3 : (ρ g) ^ 3 ^ e = 1 := by
    have h1 : ((ρ g) ^ 3 ^ e) ^ m = 1 := by rw [← pow_mul, ← hem, hgpow]
    refine MulEquiv.ext fun v => fixed_of_disp_fixed hV hmo h1 ?_
    refine fixed_of_card_dvd_four hm6 h1 hg (fun w hw => ?_) (pow_disp_mem (ρ g) (3 ^ e) v)
    have h2 := mul_mem (pow_disp_mem (ρ g) (3 ^ e) w) hw
    rwa [inv_mul_cancel_right] at h2
  have hgm : ρ (g ^ m) ≠ 1 := by
    intro h
    rw [map_pow] at h
    exact hne ((pow_eq_one_iff_of_coprime
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3).pow_left e)).mp ⟨hg3, h⟩)
  -- move it into an invariant Sylow `3`-subgroup
  have hy : IsPGroup 3 (zpowers (g ^ m)) := IsPGroup.of_card_dvd_pow (n := e) (by
    rw [Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, ← hem, pow_orderOf_eq_one]))
  obtain ⟨Q, hQ⟩ := hy.exists_le_sylow
  obtain ⟨P, hP⟩ := exists_stable_sylow φ co 3
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq Γ Q P
  obtain ⟨x, hx⟩ : ∃ x, x = γ * g ^ m * γ⁻¹ := ⟨_, rfl⟩
  have hxP : x ∈ P.toSubgroup := by
    rw [hx, ← hγ, Sylow.smul_def]
    exact ⟨g ^ m, hQ (mem_zpowers _), rfl⟩
  have hρx : ρ x = ρ γ * ρ (g ^ m) * (ρ γ)⁻¹ := by rw [hx, map_mul, map_mul, map_inv]
  have hx1 : ρ x ≠ 1 := fun h => hgm (conj_eq_one_iff.mp (hρx ▸ h))
  let U := (dispHom (ρ x)).range
  have hU : Nat.card U ∣ 4 := by
    change Nat.card (dispHom (ρ x)).range ∣ 4
    rw [hρx, range_conj]
    refine (card_map_dvd _ _).trans ((card_dvd_of_le ?_).trans hg)
    rintro _ ⟨v, rfl⟩
    rw [dispHom_apply, map_pow]
    exact pow_disp_mem (ρ g) m v
  obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hxP⟩
  have hxk : (ρ x) ^ 3 ^ k = 1 := by
    rw [← map_pow, show x ^ 3 ^ k = 1 from congrArg Subtype.val hk, map_one]
  have hodd3 : Odd (3 ^ k) := Odd.pow (by decide)
  -- `ρ x` has no nonidentity fixed point among its displacements
  have hfree : ∀ v, ρ x (dispHom (ρ x) v) = dispHom (ρ x) v → dispHom (ρ x) v = 1 := by
    intro v h
    rw [dispHom_apply, fixed_of_disp_fixed hV hodd3 hxk h, mul_inv_cancel]
  have hA3 : ¬ 3 ∣ Nat.card A := by
    have hPne : Nontrivial P.toSubgroup :=
      ⟨⟨⟨x, hxP⟩, 1, fun h => hx1 (by rw [show x = 1 from congrArg Subtype.val h, map_one])⟩⟩
    obtain ⟨n, hn0, hn⟩ := P.isPGroup.nontrivial_iff_card.mp hPne
    have hΓ : 3 ∣ Nat.card Γ :=
      (dvd_pow_self 3 hn0.ne').trans (hn ▸ P.toSubgroup.card_subgroup_dvd_card)
    exact fun hd => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hd hΓ co
  have hconj : ∀ a, ρ (φ a x) = σ a * ρ x * (σ a)⁻¹ := by
    intro a
    refine MulEquiv.ext fun v => ?_
    have h1 := compat a x ((σ a)⁻¹ v)
    rw [MulAut.apply_inv_self] at h1
    exact h1.symm
  have hUne : U ≠ ⊥ := by
    intro h
    apply hx1
    refine MulEquiv.ext fun v => mul_inv_eq_one.mp ?_
    exact mem_bot.mp (h ▸ (show dispHom (ρ x) v ∈ U from ⟨v, rfl⟩))
  obtain ⟨u, huU, hu1, hstab⟩ := exists_fixed_by_stabilizer σ hA3 hU hUne
  -- each translate of `u` is `u` or is fixed by `ρ x`
  have hor : ∀ a, σ a u = u ∨ ρ x (σ a u) = σ a u := by
    intro a
    by_cases hd : ρ x (σ a u) = σ a u
    · exact Or.inr hd
    left
    let Ua := (dispHom (ρ (φ a x))).range
    have hUa : Ua = U.map (σ a).toMonoidHom := by
      change (dispHom (ρ (φ a x))).range = _
      rw [hconj, range_conj]
    have hUa4 : Nat.card Ua ∣ 4 := by
      rw [hUa]
      exact (card_map_dvd _ _).trans hU
    have hcomm := commute_of_threeGroup hV ρ P.isPGroup hxP (hP.mem a hxP) hU hUa4
    have hUas : ∀ w ∈ Ua, ρ x w ∈ Ua := by
      rintro _ ⟨v, rfl⟩
      refine ⟨ρ x v, ?_⟩
      rw [dispHom_apply, dispHom_apply, map_mul, map_inv, hcomm]
    have hσu : σ a u ∈ Ua := by
      rw [hUa]
      exact ⟨u, huU, rfl⟩
    obtain ⟨d, hdd⟩ : ∃ d, d = dispHom (ρ x) (σ a u) := ⟨_, rfl⟩
    have hd1 : d ≠ 1 := fun h => hd (mul_inv_eq_one.mp (hdd ▸ h : dispHom (ρ x) (σ a u) = 1))
    have hdU : d ∈ U ⊓ Ua := ⟨hdd ▸ ⟨_, rfl⟩, by
      rw [hdd, dispHom_apply]
      exact Ua.mul_mem (hUas _ hσu) (Ua.inv_mem hσu)⟩
    have hd'U : ρ x d ∈ U ⊓ Ua := ⟨by
      refine ⟨ρ x (σ a u), ?_⟩
      rw [hdd, dispHom_apply, dispHom_apply, map_mul, map_inv], hUas _ hdU.2⟩
    have hdd' : d ≠ ρ x d := fun h => hd1 (by
      rw [hdd] at h ⊢
      exact hfree _ h.symm)
    have hd'1 : (1 : V) ≠ ρ x d := fun h => hd1 ((ρ x).injective (h.symm.trans (map_one _).symm))
    have h3 : 3 ≤ Nat.card ↥(U ⊓ Ua) := by
      have h4 : ({1, d, ρ x d} : Set V).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨1, d, ρ x d, hd1.symm, hd'1, hdd', rfl⟩
      rw [← h4]
      change _ ≤ Nat.card ((U ⊓ Ua : Subgroup V) : Set V)
      rw [Nat.card_coe_set_eq]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro w (rfl | rfl | rfl)
      · exact one_mem _
      · exact hdU
      · exact hd'U
    have h4 : ∀ {W : Subgroup V}, U ⊓ Ua ≤ W → Nat.card W ∣ 4 → U ⊓ Ua = W := by
      intro W hW hW4
      apply eq_of_le_of_card_ge hW
      have h5 : Nat.card ↥(U ⊓ Ua) ∣ 4 := (card_dvd_of_le inf_le_left).trans hU
      have h6 : Nat.card ↥(U ⊓ Ua) ≤ 4 := Nat.le_of_dvd (by norm_num) h5
      have h7 : Nat.card ↥(U ⊓ Ua) = 4 := by
        have h8 : Nat.card ↥(U ⊓ Ua) = 3 ∨ Nat.card ↥(U ⊓ Ua) = 4 := by omega
        rcases h8 with h8 | h8
        · rw [h8] at h5
          omega
        · exact h8
      rw [h7]
      exact Nat.le_of_dvd (by norm_num) hW4
    have hUeq : U = Ua := (h4 inf_le_left hU).symm.trans (h4 inf_le_right hUa4)
    exact hstab a (hUeq.trans hUa).symm
  -- the product of the orbit of `u` is fixed by all operators
  have := Fintype.ofFinite A
  let O : Finset V := Finset.univ.image fun a => σ a u
  have huO : u ∈ O :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [map_one, MulAut.one_apply]⟩
  have hN : ∏ w ∈ O, w = 1 := by
    apply hfix
    intro b
    have himg : O.image (σ b) = O := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw'
        exact Finset.mem_image.mpr ⟨b * a, Finset.mem_univ _, by rw [map_mul, MulAut.mul_apply]⟩
      · rw [Finset.card_image_of_injective _ (σ b).injective]
    rw [map_prod]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image fun _ _ _ _ h => (σ b).injective h]
  have hR : ρ x (∏ w ∈ O.erase u, w) = ∏ w ∈ O.erase u, w := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun w hw => ?_
    obtain ⟨hwu, hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    exact (hor a).resolve_left hwu
  have h1 : u * ∏ w ∈ O.erase u, w = 1 := by
    rw [Finset.mul_prod_erase O (fun w => w) huO]
    exact hN
  have h2 : ρ x u = u := by
    have h3 := congrArg (ρ x) h1
    rw [map_mul, hR, map_one, ← h1] at h3
    exact mul_right_cancel h3
  obtain ⟨v, hv⟩ := huU
  exact hu1 (hv ▸ hfree v (by rwa [hv]))

/-- Suppose a finite soluble group `A` acts on a finite elementary abelian `2`-group `V` with
trivial common fixed subgroup. If `A` normalizes `Γ ≤ MulAut V` and their orders are coprime,
no element `g` of order three in `Γ` has a displacement group `{g v * v⁻¹ | v ∈ V}` of order four.
Equivalently, its difference from the identity on the binary vector space `V` cannot have rank
two. -/
theorem card_range_dispHom_ne_four [Group.IsSolvable A] (hV : ∀ v : V, v * v = 1)
    (σ : A →* MulAut V) (Γ : Subgroup (MulAut V))
    (hn : ∀ a, ∀ g ∈ Γ, σ a * g * (σ a)⁻¹ ∈ Γ)
    (co : Nat.Coprime (Nat.card A) (Nat.card Γ)) (hfix : ∀ v : V, (∀ a, σ a v = v) → v = 1)
    {g : MulAut V} (hg : g ∈ Γ) (hgo : orderOf g = 3) : Nat.card (dispHom g).range ≠ 4 := by
  intro he
  let c := MulAut.conj.comp σ
  have hs : Stable c Γ := Stable.of_mem hn
  let x : Γ := ⟨g, hg⟩
  have ho : Odd (orderOf x) := by
    rw [← Subgroup.orderOf_coe, show (x : MulAut V) = g from rfl, hgo]
    decide
  have h : g = 1 := act_eq_one_of_card_range_dvd_four hV Γ.subtype (subAct c Γ hs) σ
    (fun a y v => by
      change σ a ((y : MulAut V) v) = (σ a * (y : MulAut V) * (σ a)⁻¹) (σ a v)
      rw [MulAut.mul_apply, MulAut.inv_apply_self, MulAut.mul_apply]) co hfix ho he.dvd
  rw [h, orderOf_one] at hgo
  omega

/-- Let a finite soluble group act coprimely on a finite group `G` with a stable Sylow
`2`-subgroup `S`. Let `E` be a stable subgroup of exponent dividing two, centralized by `S`
and normalized by the normalizer of `S`, with no nonidentity element fixed by all operators.
If an element of the normalizer of `S` centralizes `Y ≤ G` and `E ⊓ Y` has index dividing
four in `E`, then it centralizes `E`. -/
theorem no_rank_two_rotation {G : Type} [Group G] [Finite G] [Group.IsSolvable A]
    {f : A →* MulAut G} (co : Nat.Coprime (Nat.card A) (Nat.card G)) (S : Sylow 2 G)
    (hS : Stable f S.toSubgroup) {E Y : Subgroup G} (hEs : Stable f E) (hE : ∀ x ∈ E, x * x = 1)
    (hES : ∀ s ∈ S.toSubgroup, ∀ x ∈ E, s * x = x * s)
    (hEn : ∀ g ∈ normalizer (S.toSubgroup : Set G), ∀ x ∈ E, g * x * g⁻¹ ∈ E)
    (hfix : E ⊓ fixedGroup f ⊤ = ⊥) {g : G} (hg : g ∈ normalizer (S.toSubgroup : Set G))
    (hY : Y.relIndex E ∣ 4) (hgY : ∀ y ∈ Y, g * y = y * g) : ∀ x ∈ E, g * x = x * g := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hEsq : ∀ x : E, x * x = 1 := fun x => Subtype.ext (hE x x.2)
  let _ : CommGroup E := { (inferInstance : Group E) with
    mul_comm := Commute.of_orderOf_dvd_two fun x =>
      orderOf_dvd_of_pow_eq_one ((sq x).trans (hEsq x)) }
  let N := normalizer (S.toSubgroup : Set G)
  let c : N →* MulAut G := MulAut.conj.comp N.subtype
  have hc : Stable c E := Stable.of_mem fun n x hx => hEn n n.2 x hx
  let ρ : N →* MulAut E := subAct c E hc
  have hρ : ∀ (n : N) (x : E), ((ρ n x : E) : G) = n * x * (n : G)⁻¹ := fun _ _ => rfl
  let g₀ : N := ⟨g, hg⟩
  suffices h : ρ g₀ = 1 by
    intro x hx
    have h1 := hρ g₀ ⟨x, hx⟩
    rw [h, MulAut.one_apply] at h1
    exact (eq_mul_inv_iff_mul_eq.mp h1).symm
  obtain ⟨e, m, hm2, hem⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g₀).ne' 2 (by norm_num)
  have hmo : Odd m := Nat.not_even_iff_odd.mp fun h => hm2 h.two_dvd
  refine (pow_eq_one_iff_of_coprime ((Nat.coprime_two_right.mpr hmo).pow_right e)).mp ⟨?_, ?_⟩
  · -- a power of `g` of order a power of two lies in `S`
    have h1 : IsPGroup 2 (zpowers (g ^ m)) := IsPGroup.of_card_dvd_pow (n := e) (by
      rw [Nat.card_zpowers]
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [← pow_mul, mul_comm, ← hem]
      exact congrArg Subtype.val (pow_orderOf_eq_one g₀))
    have h3 : g ^ m ∈ S.toSubgroup := by
      have h4 : g ^ m ∈ zpowers (g ^ m) ⊓ normalizer (S : Set G) :=
        ⟨mem_zpowers _, N.pow_mem hg m⟩
      rw [h1.inf_normalizer_sylow S] at h4
      exact h4.2
    rw [← map_pow]
    refine MulEquiv.ext fun x => Subtype.ext ?_
    rw [hρ, MulAut.one_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (hES _ h3 x x.2)
  · rw [← map_pow]
    refine act_eq_one_of_card_range_dvd_four hEsq ρ (subAct f N (hS.normalizer))
      (subAct f E hEs) (fun a n x => Subtype.ext ?_)
      (co.coprime_dvd_right N.card_subgroup_dvd_card) (fun x hx => ?_) ?_ ?_
    · change f a (n * x * (n : G)⁻¹) = f a n * f a x * (f a n)⁻¹
      rw [map_mul, map_mul, map_inv]
    · have h1 : (x : G) ∈ E ⊓ fixedGroup f ⊤ :=
        ⟨x.2, fun a _ => congrArg Subtype.val (hx a)⟩
      rw [hfix, mem_bot] at h1
      exact Subtype.ext h1
    · have h1 : orderOf (g₀ ^ 2 ^ e) ∣ m := orderOf_dvd_of_pow_eq_one (by
        rw [← pow_mul, ← hem, pow_orderOf_eq_one])
      exact hmo.of_dvd_nat h1
    · rw [← index_ker]
      refine (index_dvd_of_le fun x hx => ?_).trans hY
      rw [MonoidHom.mem_ker, dispHom_apply, mul_inv_eq_one]
      refine Subtype.ext ?_
      rw [hρ, mul_inv_eq_iff_eq_mul]
      exact ((show Commute g (x : G) from hgY x hx).pow_left (2 ^ e)).eq

end MathlibExt.GroupTheory.CoprimeAction
