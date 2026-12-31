/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Nat.Prime.Int
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.SpecificGroups.Dihedral.IndexTwo

/-!
# Odd primary inversion in a cyclic subgroup of index two

For a finite nonnilpotent group with a cyclic subgroup of index two, the image of the
cyclic subgroup modulo the center has an odd prime divisor in its order. The other coset
acts by inversion on the corresponding primary subgroup. Reduction modulo this prime
gives a dihedral quotient, without requiring an involution in the original coset.
-/

@[expose] public section

namespace IndexTwoCyclic

open Subgroup

variable {G : Type*} [Group G] {x t : G}

private theorem conj_of_mem (ht : t ∈ zpowers x) : t * x * t⁻¹ = x := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ht
  exact mul_inv_eq_iff_eq_mul.mpr ((Commute.refl x).zpow_left i).eq

private theorem conj_of_notMem (hi : (zpowers x).index = 2) (ht : t ∉ zpowers x)
    {u : G} (hu : u ∉ zpowers x) : u * x * u⁻¹ = t * x * t⁻¹ := by
  have h : t⁻¹ * u ∈ zpowers x := (mul_mem_iff_of_index_two hi).mpr
    (iff_of_false (fun h => ht ((zpowers x).inv_mem_iff.mp h)) hu)
  calc
    u * x * u⁻¹ = t * (t⁻¹ * u * x * (t⁻¹ * u)⁻¹) * t⁻¹ := by group
    _ = t * x * t⁻¹ := by rw [conj_of_mem h]

-- A prime visible modulo the center detects a nontrivial action on the cyclic subgroup.
private theorem odd_prime_mod_center [Finite G] (hi : (zpowers x).index = 2)
    (hn : ¬ Group.IsNilpotent G) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ 2 ∧ p ∣ orderOf (QuotientGroup.mk' (center G) x) := by
  let π := QuotientGroup.mk' (center G)
  have hnot : ¬ IsPGroup 2 (G ⧸ center G) := by
    intro h
    have := h.isNilpotent
    exact hn (Subgroup.isNilpotent_of_ker_le_center π (QuotientGroup.ker_mk' _).le)
  obtain ⟨p, hp, hp2⟩ := Finset.not_subset.mp
    (mt (isPGroup_iff_primeFactors_card_subset two_ne_zero).mpr hnot)
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hp
  have h2 : ¬p ∣ 2 := fun h => hp2 (hp.mem_primeFactors h two_ne_zero)
  refine ⟨p, hp, h2, ?_⟩
  let D := (zpowers x).map π
  have hD : D.index ∣ 2 := hi ▸ (zpowers x).index_map_dvd (QuotientGroup.mk'_surjective _)
  rw [← D.index_mul_card] at hd
  have hcard := (hp.dvd_mul.mp hd).resolve_left (fun h => h2 (h.trans hD))
  rwa [show D = zpowers (π x) from MonoidHom.map_zpowers π x, Nat.card_zpowers] at hcard

private theorem primary_congruence (hi : (zpowers x).index = 2) (ht : t ∉ zpowers x)
    {r : ℤ} (hr : t * x * t⁻¹ = x ^ r) {p : ℕ} (hp : p.Prime) (h2 : ¬p ∣ 2)
    (hd : p ∣ orderOf (QuotientGroup.mk' (center G) x)) :
    Int.ModEq ((p ^ (orderOf x).factorization p : ℕ) : ℤ) r (-1) := by
  have hs : x ^ (r * r) = x := by
    calc
      x ^ (r * r) = t * (t * x * t⁻¹) * t⁻¹ := by rw [zpow_mul, hr, ← conj_zpow, hr]
      _ = t ^ 2 * x * (t ^ 2)⁻¹ := by simp only [pow_two, mul_inv_rev, mul_assoc]
      _ = x := conj_of_mem (sq_mem_of_index_two hi t)
  have hc : x ^ (r + 1) ∈ center G := by
    apply Subgroup.mem_center_iff.mpr
    intro u
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← conj_zpow]
    by_cases hu : u ∈ zpowers x
    · rw [conj_of_mem hu]
    · rw [conj_of_notMem hi ht hu, hr, ← zpow_mul, mul_add, mul_one, zpow_add, hs,
        add_comm r, zpow_add, zpow_one]
  have hplus : (p : ℤ) ∣ r + 1 := by
    refine (Int.natCast_dvd_natCast.mpr hd).trans (orderOf_dvd_iff_zpow_eq_one.mpr ?_)
    rw [← map_zpow]
    exact (QuotientGroup.eq_one_iff _).mpr hc
  have hminus : ¬(p : ℤ) ∣ r - 1 := by
    intro h
    have htwo := dvd_sub hplus h
    rw [show r + 1 - (r - 1) = 2 by ring] at htwo
    exact h2 (by exact_mod_cast htwo)
  have hprod : (orderOf x : ℤ) ∣ (r - 1) * (r + 1) := by
    rw [show (r - 1) * (r + 1) = r * r - 1 by ring]
    exact orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (by rw [hs, zpow_one])
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, sub_neg_eq_add, Int.natCast_pow]
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hminus
  rw [← Int.natCast_pow]
  exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd _ _)).trans hprod

variable [Finite G]

/-- **Odd primary action in a cyclic subgroup of index two.** Suppose the finite group $G$ is
not nilpotent and $C = \langle x\rangle$ has index two. Set $n = |C|$. There is an odd prime
$p$ dividing $n$ such that, for the largest power $q$ of $p$ dividing $n$, the subgroup
$\langle x^{n/q}\rangle$ has order $q$ and every element outside $C$ acts on it by inversion.
A single integer $r$ with $r \equiv -1 \pmod q$ satisfies $txt^{-1} = x^r$ for all $t$ outside
$C$. In particular $n$ cannot be a power of two, including $1$. -/
theorem exists_odd_primary_inversion (x : G) (hi : (zpowers x).index = 2)
    (hn : ¬ Group.IsNilpotent G) :
    let n := Nat.card (zpowers x)
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n ∧
      let q := p ^ n.factorization p
      let P := zpowers (x ^ (n / q))
      Nat.card P = q ∧ ∃ r : ℤ, Int.ModEq (q : ℤ) r (-1) ∧
        ∀ u : G, u ∉ zpowers x → u * x * u⁻¹ = x ^ r ∧ ∀ y ∈ P, u * y * u⁻¹ = y⁻¹) ∧
    ¬ ∃ k : ℕ, n = 2 ^ k := by
  obtain ⟨p, hp, h2, hd⟩ := odd_prime_mod_center hi hn
  have hpx := hd.trans (orderOf_map_dvd _ x)
  obtain ⟨t, ht, -⟩ := index_eq_two_iff_exists_notMem_and.mp hi
  have := normal_of_index_eq_two hi
  obtain ⟨r, hr⟩ := mem_zpowers_iff.mp (Normal.conj_mem x (mem_zpowers x) t)
  have hmod := primary_congruence hi ht hr.symm hp h2 hd
  rw [Nat.card_zpowers]
  refine ⟨⟨p, hp, hp.odd_of_ne_two (fun h => h2 h.dvd), hpx, ?_⟩, ?_⟩
  · let q := p ^ (orderOf x).factorization p
    have ho : orderOf (x ^ (orderOf x / q)) = q :=
      orderOf_pow_orderOf_div (orderOf_pos x).ne' (Nat.ordProj_dvd _ _)
    refine ⟨(Nat.card_zpowers _).trans ho, r, hmod, ?_⟩
    intro u hu
    have hu' := (conj_of_notMem hi ht hu).trans hr.symm
    refine ⟨hu', ?_⟩
    have hinv : u * x ^ (orderOf x / q) * u⁻¹ = (x ^ (orderOf x / q))⁻¹ := by
      rw [← conj_pow, hu', ← zpow_natCast, zpow_comm, zpow_natCast, ← zpow_neg_one,
        zpow_eq_zpow_iff_modEq, ho]
      exact hmod
    rintro y hy
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
    rw [← conj_zpow, hinv, inv_zpow]
  · rintro ⟨k, hk⟩
    exact h2 (hp.dvd_of_dvd_pow (hk ▸ hpx : p ∣ 2 ^ k))

/-- **Dihedral quotient data.** For a subgroup $C$ of $G$, an element $x$ and a natural
number $p$, put $N = \langle x^p\rangle$. This says that $N$ is the unique subgroup of index
$p$ in $C$, is normal in $G$, and gives a quotient $G/N$ of order $2p$ isomorphic to $D_p$.
The image of $C$ is cyclic of order $p$, and every element outside this image has order two.
Orders of groups and subgroup indices are natural numbers, with zero for infinite values. -/
def QuotientData (C : Subgroup G) (x : G) (p : ℕ) : Prop :=
  let N := zpowers (x ^ p)
  N ≤ C ∧ N.relIndex C = p ∧
  (∀ U : Subgroup G, U ≤ C → U.relIndex C = p → U = N) ∧
  ∃ _ : N.Normal, Nonempty ((G ⧸ N) ≃* DihedralGroup p) ∧
    Nat.card (G ⧸ N) = 2 * p ∧
    let D := C.map (QuotientGroup.mk' N)
    IsCyclic D ∧ Nat.card D = p ∧ ∀ y : G ⧸ N, y ∉ D → orderOf y = 2

private theorem quotientData_of_inversion (hi : (zpowers x).index = 2)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ Nat.card (zpowers x))
    (ht : t ∉ zpowers x) {r : ℤ} (hr : t * x * t⁻¹ = x ^ r) (hm : Int.ModEq p r (-1)) :
    QuotientData (zpowers x) x p := by
  let C := zpowers x
  let N := zpowers (x ^ p)
  have hNC : N ≤ C := zpowers_le.mpr (npow_mem_zpowers x p)
  have hidx : N.relIndex C = p := by
    have hc := N.relIndex_mul_card C
    rw [inf_of_le_left hNC] at hc
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N))
    rw [hc]
    rw [Nat.card_zpowers] at hd
    unfold C N
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero hd,
      Nat.mul_div_cancel' hd]
  have huniq (U : Subgroup G) (hle : U ≤ C) (hu : U.relIndex C = p) : U = N := by
    have h : U.subgroupOf C = N.subgroupOf C :=
      IsCyclic.subgroup_eq_iff_index_eq.mpr (hu.trans hidx.symm)
    simpa only [inf_of_le_left hle, inf_of_le_left hNC] using subgroupOf_inj.mp h
  have hC : C.Normal := normal_of_index_eq_two hi
  have hN : N.Normal := by
    constructor
    intro y hy g
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hy
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hC.conj_mem x (mem_zpowers x) g)
    rw [← conj_zpow, ← conj_pow, ← hk, ← zpow_natCast, zpow_comm x, zpow_natCast]
    exact N.zpow_mem (zpow_mem_zpowers _ _) _
  let π := QuotientGroup.mk' N
  let D := C.map π
  have hgen : D = zpowers (π x) := MonoidHom.map_zpowers π x
  have hcyc : IsCyclic D := hgen.symm ▸ isCyclic_zpowers (π x)
  have hcard : Nat.card D = p := by
    have h := C.relIndex_ker π
    rw [show π.ker = N from QuotientGroup.ker_mk' N, hidx] at h
    exact h.symm
  have hiD : D.index = 2 :=
    (C.index_map_eq (QuotientGroup.mk'_surjective N)
      ((QuotientGroup.ker_mk' N).le.trans hNC)).trans hi
  have horder : orderOf (π x) = p := by rw [← Nat.card_zpowers, ← hgen, hcard]
  -- An outside element fixes its square but inverts every element of the cyclic image.
  have hsquare (y : G ⧸ N) (hy : y ∉ D) : y ^ 2 = 1 := by
    have hinv : y * π x * y⁻¹ = (π x)⁻¹ := by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N y
      have hu : u ∉ C := fun h => hy (mem_map_of_mem π h)
      change π u * π x * (π u)⁻¹ = _
      rw [← map_inv, ← map_mul, ← map_mul, conj_of_notMem hi ht hu, hr, map_zpow,
        ← zpow_neg_one, zpow_eq_zpow_iff_modEq, horder]
      exact hm
    have hsq := sq_mem_of_index_two hiD y
    have hpow : (y ^ 2) ^ p = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((D.orderOf_dvd_natCard hsq).trans hcard.dvd)
    apply (pow_eq_one_iff_of_coprime (Nat.coprime_two_right.mpr ho)).mp
    refine ⟨hpow, ?_⟩
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (hgen ▸ hsq : y ^ 2 ∈ zpowers (π x))
    have he : y ^ 2 = (y ^ 2)⁻¹ := by
      calc
        y ^ 2 = y * y ^ 2 * y⁻¹ :=
          (mul_inv_eq_iff_eq_mul.mpr ((Commute.refl y).pow_right 2).eq).symm
        _ = (y ^ 2)⁻¹ := by rw [← hj, ← conj_zpow, hinv, inv_zpow]
    rw [pow_two]
    exact (congrArg (fun z => y ^ 2 * z) he).trans (mul_inv_cancel _)
  have he := MetaMathlibExt.nonempty_mulEquiv_dihedralGroup_of_index_eq_two D hcyc hiD hsquare
  rw [hcard] at he
  refine ⟨hNC, hidx, huniq, hN, he, ?_, hcyc, hcard, ?_⟩
  · rw [← D.index_mul_card, hiD, hcard]
  · intro y hy
    exact orderOf_eq_prime (hsquare y hy) (fun h => hy (h.symm ▸ D.one_mem))

/-- **Dihedral quotient from an odd inversion factor.** Let $C = \langle x\rangle$ have
index two in a finite group $G$. If $G$ is not nilpotent, some odd prime $p$ dividing $|C|$
gives the following quotient. Even without that hypothesis, the conclusion holds for every
such prime for which some $t$ outside $C$ satisfies $txt^{-1}=x^r$ with $r \equiv -1 \pmod p$.

The subgroup $N=\langle x^p\rangle$ is the unique subgroup of index $p$ in $C$ and is normal
in $G$. The quotient $G/N$ is dihedral of order $2p$, the image of $C$ is cyclic of order $p$,
and each element outside this image has order two. No involution outside $C$ in $G$ is assumed.

The result is derived here.

Source: [J. S. Milne, *Group Theory* (version 4.01, Example 1.17)][milne2025gt]
(not read; unverified), for the dihedral group convention only. -/
theorem exists_dihedral_quotient (x : G) (hi : (zpowers x).index = 2) :
    let C := zpowers x
    (¬ Group.IsNilpotent G → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card C ∧ QuotientData C x p) ∧
    ∀ p : ℕ, p.Prime → Odd p → p ∣ Nat.card C →
      (∃ t : G, t ∉ C ∧ ∃ r : ℤ, t * x * t⁻¹ = x ^ r ∧ Int.ModEq (p : ℤ) r (-1)) →
      QuotientData C x p := by
  constructor
  · intro hn
    obtain ⟨p, hp, ho, hd, _, r, hm, hall⟩ := (exists_odd_primary_inversion x hi hn).1
    obtain ⟨t, ht, -⟩ := index_eq_two_iff_exists_notMem_and.mp hi
    have hpq := Nat.dvd_ordProj_of_dvd Nat.card_pos.ne' hp hd
    exact ⟨p, hp, ho, hd, quotientData_of_inversion hi hp ho hd ht (hall t ht).1
      (hm.of_dvd (Int.natCast_dvd_natCast.mpr hpq))⟩
  · rintro p hp ho hd ⟨t, ht, r, hr, hm⟩
    exact quotientData_of_inversion hi hp ho hd ht hr hm

end IndexTwoCyclic
