/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Torsion
public import MathlibExt.Combinatorics.SumsetSetsOfSizeK
public import MathlibExt.Combinatorics.SumsetSetsOfSizeKSumsetSizesInterIccOfIsAddTorsionFree
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith

/-!
# Rajagopal's family of missing sumset sizes

We prove `MetaMathlibExt.card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree`: for any
torsion-free additive commutative group `G`, natural numbers `h, k, ℓ` with
`ℓ + 3 ≤ min h k`, and any `k`-element finset `A ⊆ G`, the `h`-fold sumset cardinality
`(h • A).card` does not lie in
`[h * k - h + 1 + ℓ * h + 1, h * k - h + 1 + ℓ * h + (h - 2 - ℓ)]`.

The proof has four parts:
1. Kneser's addition theorem for finite abelian groups (and its iterated `t • B` form).
2. A lower bound on `∑ t ∈ range (h + 1), (t • B).card` for generating subsets
   `B ⊆ ZMod a` with `0 ∈ B`, `B.card = k - 1`, and `a ≥ k + ℓ`.
3. The gap theorem for normalized sets `E : Finset ℕ` with `0 ∈ E`, `E.card = k`, and
   `E.gcd id = 1`, splitting on `E.max' ≤ k + ℓ - 1` versus `E.max' ≥ k + ℓ`.
4. Reduction from an arbitrary torsion-free abelian group `G` to a normalized `Finset ℕ`
   via a finite `ℤ`-basis of `Submodule.span ℤ A`, a base-`N` Freiman `h`-isomorphism into
   `ℤ`, translation to `ℕ`, and division by the `gcd`.

Source: Vincent Schinina, *On the Sumset of Sets of Size k*, INTEGERS 26 (2026),
Article A31, Theorem 6 (credited to Rajagopal, Theorem 1.3).
-/

open scoped Pointwise

namespace MetaMathlibExt

namespace SumsetSetsOfSizeKComplete

/-! ### Part 1: Kneser's addition theorem for finite abelian groups -/

section Kneser

private def stab {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) : AddSubgroup G where
  carrier := {g | g +ᵥ S = S}
  zero_mem' := zero_vadd G S
  add_mem' {a b} ha hb := by
    change (a + b) +ᵥ S = S
    rw [add_vadd, hb, ha]
  neg_mem' {a} ha := by
    change (-a) +ᵥ S = S
    have h := congrArg ((-a) +ᵥ ·) ha
    simpa [← add_vadd] using h.symm

private lemma mem_stab {G : Type} [AddCommGroup G] [DecidableEq G] {S : Finset G} {g : G} :
    g ∈ stab S ↔ g +ᵥ S = S := Iff.rfl

private noncomputable def subFinset {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) : Finset G := by
  classical exact Finset.univ.filter (· ∈ H)

private lemma mem_subFinset {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) {g : G} : g ∈ subFinset H ↔ g ∈ H := by
  classical simp [subFinset]

private lemma card_subFinset {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) : (subFinset H).card = Nat.card H := by
  classical
  rw [subFinset, ← Fintype.card_subtype, Nat.card_eq_fintype_card]

private lemma add_subFinset_eq_self {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} {H : AddSubgroup G} (hH : H ≤ stab S) :
    S + subFinset H = S := by
  ext x
  simp only [Finset.mem_add, mem_subFinset]
  constructor
  · rintro ⟨s, hs, h, hh, rfl⟩
    have hv : h +ᵥ S = S := hH hh
    rw [← hv, Finset.mem_vadd_finset]
    exact ⟨s, hs, add_comm h s⟩
  · intro hx
    exact ⟨x, hx, 0, H.zero_mem, add_zero x⟩

private lemma add_subFinset_mono {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) {H₁ H₂ : AddSubgroup G} (h : H₁ ≤ H₂) :
    S + subFinset H₁ ⊆ S + subFinset H₂ := by
  intro x hx
  obtain ⟨s, hs, g, hg, rfl⟩ := Finset.mem_add.mp hx
  exact Finset.add_mem_add hs ((mem_subFinset H₂).mpr (h ((mem_subFinset H₁).mp hg)))

private lemma subset_add_subFinset {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (H : AddSubgroup G) : S ⊆ S + subFinset H := by
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, (mem_subFinset H).mpr H.zero_mem, add_zero x⟩

private lemma add_subFinset_idem {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (H : AddSubgroup G) :
    (S + subFinset H) + subFinset H = S + subFinset H := by
  ext x
  simp only [Finset.mem_add, mem_subFinset]
  constructor
  · rintro ⟨_, ⟨s, hs, h₁, hh₁, rfl⟩, h₂, hh₂, rfl⟩
    exact ⟨s, hs, h₁ + h₂, H.add_mem hh₁ hh₂, (add_assoc s h₁ h₂).symm⟩
  · rintro ⟨s, hs, h, hh, rfl⟩
    exact ⟨s + h, ⟨s, hs, h, hh, rfl⟩, 0, H.zero_mem, add_zero _⟩

private lemma le_stab_add_subFinset {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (H : AddSubgroup G) : H ≤ stab (S + subFinset H) := by
  intro g hg
  rw [mem_stab]
  ext x
  simp only [Finset.mem_vadd_finset, Finset.mem_add, mem_subFinset, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨s, hs, h, hh, rfl⟩, rfl⟩
    exact ⟨s, hs, g + h, H.add_mem hg hh, by abel⟩
  · rintro ⟨s, hs, h, hh, rfl⟩
    exact ⟨s + (h - g), ⟨s, hs, h - g, H.sub_mem hh hg, rfl⟩, by abel⟩

private lemma mk'_eq_zero_iff {G : Type} [AddCommGroup G] (H : AddSubgroup G) (x : G) :
    QuotientAddGroup.mk' H x = 0 ↔ x ∈ H :=
  QuotientAddGroup.eq_zero_iff x

private lemma card_add_subFinset_eq_mul_card_quotient
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] :
    (S + subFinset H).card =
      (S.image (QuotientAddGroup.mk' H)).card * Nat.card H := by
  classical
  have h1 : S + subFinset H =
      (S.image (QuotientAddGroup.mk' H)).biUnion
        (fun q => Finset.univ.filter (fun x : G => QuotientAddGroup.mk' H x = q)) := by
    ext x
    simp only [Finset.mem_add, mem_subFinset, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, h, hh, rfl⟩
      refine ⟨QuotientAddGroup.mk' H s, ⟨s, hs, rfl⟩, ?_⟩
      rw [map_add, (mk'_eq_zero_iff H h).mpr hh, add_zero]
    · rintro ⟨q, ⟨s, hs, rfl⟩, hq⟩
      have hmem : x - s ∈ H := by
        rw [← mk'_eq_zero_iff, map_sub, hq, sub_self]
      exact ⟨s, hs, x - s, hmem, add_sub_cancel s x⟩
  rw [h1, Finset.card_biUnion]
  · calc ∑ q ∈ S.image (QuotientAddGroup.mk' H),
          (Finset.univ.filter (fun x : G => QuotientAddGroup.mk' H x = q)).card
        = ∑ _q ∈ S.image (QuotientAddGroup.mk' H), Nat.card H := by
            refine Finset.sum_congr rfl fun q _ => ?_
            obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H q
            have hbij : (Finset.univ.filter
                (fun x : G => QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H g)) =
                g +ᵥ subFinset H := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_vadd_finset,
                mem_subFinset, vadd_eq_add]
              constructor
              · intro hx
                have hmem : x - g ∈ H := by
                  rw [← mk'_eq_zero_iff, map_sub, hx, sub_self]
                exact ⟨x - g, hmem, add_sub_cancel g x⟩
              · rintro ⟨h, hh, rfl⟩
                rw [map_add, (mk'_eq_zero_iff H h).mpr hh, add_zero]
            rw [hbij, Finset.card_vadd_finset, card_subFinset]
      _ = (S.image (QuotientAddGroup.mk' H)).card * Nat.card H := by simp
  · intro q₁ _ q₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hx₁.symm.trans hx₂

private lemma card_eq_card_quotient_mul_of_le_stab
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {S : Finset G} {H : AddSubgroup G} [DecidableEq (G ⧸ H)] (hH : H ≤ stab S) :
    S.card = (S.image (QuotientAddGroup.mk' H)).card * Nat.card H := by
  let _ := Fintype.ofFinite G
  calc S.card = (S + subFinset H).card := by rw [add_subFinset_eq_self hH]
    _ = (S.image (QuotientAddGroup.mk' H)).card * Nat.card H :=
          card_add_subFinset_eq_mul_card_quotient S H

private lemma stab_quotient_image_eq_bot
    {G : Type} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) [DecidableEq (G ⧸ stab S)] :
    stab (S.image (QuotientAddGroup.mk' (stab S))) = ⊥ := by
  ext q
  simp only [mem_stab, AddSubgroup.mem_bot]
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective (stab S) q
  constructor
  · intro hq
    rw [mk'_eq_zero_iff, mem_stab]
    ext x
    have hmem : ∀ y : G, y ∈ S ↔ QuotientAddGroup.mk' (stab S) y ∈
        S.image (QuotientAddGroup.mk' (stab S)) := by
      intro y
      simp only [Finset.mem_image]
      constructor
      · intro hy; exact ⟨y, hy, rfl⟩
      · rintro ⟨s, hs, hsy⟩
        have hdiff : y - s ∈ stab S := by
          rw [← mk'_eq_zero_iff, map_sub, hsy, sub_self]
        have hv : (y - s) +ᵥ S = S := hdiff
        rw [← hv, Finset.mem_vadd_finset]
        exact ⟨s, hs, by simp [vadd_eq_add]⟩
    rw [Finset.mem_vadd_finset]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [hmem, vadd_eq_add, map_add]
      have : QuotientAddGroup.mk' (stab S) g +ᵥ S.image (QuotientAddGroup.mk' (stab S)) =
          S.image (QuotientAddGroup.mk' (stab S)) := hq
      rw [← this, Finset.mem_vadd_finset]
      exact ⟨QuotientAddGroup.mk' (stab S) s, Finset.mem_image_of_mem _ hs, rfl⟩
    · intro hx
      have hx' : QuotientAddGroup.mk' (stab S) x ∈
          QuotientAddGroup.mk' (stab S) g +ᵥ S.image (QuotientAddGroup.mk' (stab S)) := by
        rw [hq]; exact (hmem x).mp hx
      obtain ⟨z, hz, hgs⟩ := Finset.mem_vadd_finset.mp hx'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      refine ⟨x - g, ?_, by simp [vadd_eq_add]⟩
      rw [hmem, map_sub]
      have : QuotientAddGroup.mk' (stab S) x - QuotientAddGroup.mk' (stab S) g =
          QuotientAddGroup.mk' (stab S) s := by
        rw [← hgs, vadd_eq_add, add_sub_cancel_left]
      rw [this]
      exact Finset.mem_image_of_mem _ hs
  · rintro h0
    rw [h0, zero_vadd]

/-- Core algebraic inequality on a finite abelian group `G`: if `S₁, S₂ ⊆ G` have
`S₁ ∪ S₂ ≠ univ`, `H₁ ≤ stab S₁`, `H₂ ≤ stab S₂`, and `H₁ ⊓ H₂ = ⊥`, then
`S₁.card + Nat.card H₁ + S₂.card + Nat.card H₂ ≤ (S₁ ∪ S₂).card + 1 + Fintype.card G`. -/
private lemma card_union_add_one_add_card_ge
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S₁ S₂ : Finset G) (H₁ H₂ : AddSubgroup G)
    (hH₁ : H₁ ≤ stab S₁) (hH₂ : H₂ ≤ stab S₂)
    (hdisj : H₁ ⊓ H₂ = ⊥) (hne : S₁ ∪ S₂ ≠ Finset.univ) :
    S₁.card + Nat.card H₁ + S₂.card + Nat.card H₂ ≤
      (S₁ ∪ S₂).card + 1 + Fintype.card G := by
  classical
  let M : AddSubgroup G := H₁ ⊔ H₂
  let m₁ := Nat.card H₁
  let m₂ := Nat.card H₂
  have hm₁_pos : 0 < m₁ := Nat.card_pos
  have hm₂_pos : 0 < m₂ := Nat.card_pos
  -- Each coset of M is parameterized by H₁ × H₂ bijectively since H₁ ⊓ H₂ = ⊥.
  have hM_card : Nat.card M = m₁ * m₂ := by
    -- Direct bijection H₁ × H₂ ≃ M:
    let f : H₁ × H₂ → M := fun p =>
      ⟨(p.1 : G) + (p.2 : G),
        M.add_mem ((le_sup_left : H₁ ≤ M) p.1.2) ((le_sup_right : H₂ ≤ M) p.2.2)⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro a b hab
        have hval : (a.1 : G) + (a.2 : G) = (b.1 : G) + (b.2 : G) := congrArg Subtype.val hab
        have hdiff : (a.1 : G) - (b.1 : G) = (b.2 : G) - (a.2 : G) := by
          have := congrArg (· - (b.1 : G) - (a.2 : G)) hval
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have hmem : (a.1 : G) - (b.1 : G) ∈ H₁ ⊓ H₂ :=
          ⟨H₁.sub_mem a.1.2 b.1.2, hdiff ▸ H₂.sub_mem b.2.2 a.2.2⟩
        rw [hdisj, AddSubgroup.mem_bot] at hmem
        have h1 : a.1 = b.1 := Subtype.ext (sub_eq_zero.mp hmem)
        have h2 : a.2 = b.2 := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
        exact Prod.ext h1 h2
      · rintro ⟨x, hx⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    simpa [m₁, m₂, Nat.card_prod] using (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  -- Partition G into cosets q ∈ G ⧸ M.
  let Q := G ⧸ M
  let coset (q : Q) : Finset G := Finset.univ.filter (fun x => QuotientAddGroup.mk' M x = q)
  have hcoset_card (q : Q) : (coset q).card = m₁ * m₂ := by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective M q
    have hbij : coset (QuotientAddGroup.mk' M g) = g +ᵥ subFinset M := by
      ext x
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_vadd_finset,
        mem_subFinset, vadd_eq_add]
      constructor
      · intro hx
        have hmem : x - g ∈ M := by
          rw [← mk'_eq_zero_iff, map_sub, hx, sub_self]
        exact ⟨x - g, hmem, add_sub_cancel g x⟩
      · rintro ⟨m, hm, rfl⟩
        rw [map_add, (mk'_eq_zero_iff M m).mpr hm, add_zero]
    rw [hbij, Finset.card_vadd_finset, card_subFinset, hM_card]
  -- On each coset q of M, count missing H₁-cosets p(q) and missing H₂-cosets r(q).
  let p (q : Q) : ℕ :=
    (Finset.univ.filter (fun y : H₂ =>
      (Quotient.out q) + (y : G) ∉ S₁)).card
  let r (q : Q) : ℕ :=
    (Finset.univ.filter (fun x : H₁ =>
      (Quotient.out q) + (x : G) ∉ S₂)).card
  have hp_le (q : Q) : p q ≤ m₂ := by
    calc p q ≤ (Finset.univ : Finset H₂).card := Finset.card_filter_le _ _
      _ = m₂ := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hr_le (q : Q) : r q ≤ m₁ := by
    calc r q ≤ (Finset.univ : Finset H₁).card := Finset.card_filter_le _ _
      _ = m₁ := by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  -- Bijection (H₁ × H₂) ≃ coset q via (x, y) ↦ out q + x + y.
  have hcoset_miss (q : Q) :
      ((coset q) \ S₁).card = m₁ * p q ∧
      ((coset q) \ S₂).card = m₂ * r q ∧
      ((coset q) \ (S₁ ∪ S₂)).card = p q * r q := by
    let g := Quotient.out q
    have hg : QuotientAddGroup.mk' M g = q := Quotient.out_eq q
    let φ : H₁ × H₂ → G := fun u => g + (u.1 : G) + (u.2 : G)
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have hval : (a.1 : G) + (a.2 : G) = (b.1 : G) + (b.2 : G) := by
        have := congrArg (· - g) hab
        simpa [φ, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have hdiff : (a.1 : G) - (b.1 : G) = (b.2 : G) - (a.2 : G) := by
        have := congrArg (· - (b.1 : G) - (a.2 : G)) hval
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      have hmem : (a.1 : G) - (b.1 : G) ∈ H₁ ⊓ H₂ :=
        ⟨H₁.sub_mem a.1.2 b.1.2, hdiff ▸ H₂.sub_mem b.2.2 a.2.2⟩
      rw [hdisj, AddSubgroup.mem_bot] at hmem
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem))
        (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm)
    have hφ_mem (u : H₁ × H₂) : φ u ∈ coset q := by
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and, φ, map_add, hg]
      have h1 : QuotientAddGroup.mk' M (u.1 : G) = 0 :=
        (mk'_eq_zero_iff M _).mpr ((le_sup_left : H₁ ≤ M) u.1.2)
      have h2 : QuotientAddGroup.mk' M (u.2 : G) = 0 :=
        (mk'_eq_zero_iff M _).mpr ((le_sup_right : H₂ ≤ M) u.2.2)
      rw [h1, h2, add_zero, add_zero]
    have hφ_surj : ∀ z ∈ coset q, ∃ u : H₁ × H₂, φ u = z := by
      intro z hz
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hmem : z - g ∈ M := by
        rw [← mk'_eq_zero_iff, map_sub, hz, hg, sub_self]
      obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hmem
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
      change g + a + b = z
      rw [add_assoc, hab, add_sub_cancel]
    -- Membership in S₁ depends only on y ∈ H₂, and in S₂ only on x ∈ H₁.
    have hmemS₁ (x : H₁) (y : H₂) : φ (x, y) ∈ S₁ ↔ g + (y : G) ∈ S₁ := by
      have hv : (x : G) +ᵥ S₁ = S₁ := hH₁ x.2
      constructor
      · intro h
        have h' : (-(x : G)) +ᵥ S₁ = S₁ := hH₁ (H₁.neg_mem x.2)
        rw [← h', Finset.mem_vadd_finset]
        exact ⟨φ (x, y), h, by simp [φ, vadd_eq_add]; abel⟩
      · intro h
        rw [← hv, Finset.mem_vadd_finset]
        exact ⟨g + (y : G), h, by simp [φ, vadd_eq_add]; abel⟩
    have hmemS₂ (x : H₁) (y : H₂) : φ (x, y) ∈ S₂ ↔ g + (x : G) ∈ S₂ := by
      have hv : (y : G) +ᵥ S₂ = S₂ := hH₂ y.2
      constructor
      · intro h
        have h' : (-(y : G)) +ᵥ S₂ = S₂ := hH₂ (H₂.neg_mem y.2)
        rw [← h', Finset.mem_vadd_finset]
        exact ⟨φ (x, y), h, by simp [φ, vadd_eq_add]⟩
      · intro h
        rw [← hv, Finset.mem_vadd_finset]
        exact ⟨g + (x : G), h, by simp only [φ, vadd_eq_add]; abel⟩
    let P_set := Finset.univ.filter (fun y : H₂ => g + (y : G) ∉ S₁)
    let R_set := Finset.univ.filter (fun x : H₁ => g + (x : G) ∉ S₂)
    have h1 : (coset q) \ S₁ = ((Finset.univ : Finset H₁) ×ˢ P_set).image φ := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        true_and, P_set, Finset.mem_filter]
      constructor
      · rintro ⟨hz, hzS⟩
        obtain ⟨⟨x, y⟩, rfl⟩ := hφ_surj z hz
        exact ⟨(x, y), fun h => hzS ((hmemS₁ x y).mpr h), rfl⟩
      · rintro ⟨⟨x, y⟩, hy, rfl⟩
        exact ⟨hφ_mem (x, y), fun h => hy ((hmemS₁ x y).mp h)⟩
    have h2 : (coset q) \ S₂ = (R_set ×ˢ (Finset.univ : Finset H₂)).image φ := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        and_true, R_set, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨hz, hzS⟩
        obtain ⟨⟨x, y⟩, rfl⟩ := hφ_surj z hz
        exact ⟨(x, y), fun h => hzS ((hmemS₂ x y).mpr h), rfl⟩
      · rintro ⟨⟨x, y⟩, hx, rfl⟩
        exact ⟨hφ_mem (x, y), fun h => hx ((hmemS₂ x y).mp h)⟩
    have h3 : (coset q) \ (S₁ ∪ S₂) = (R_set ×ˢ P_set).image φ := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or, Finset.mem_image,
        Finset.mem_product, R_set, P_set, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hz, hz1, hz2⟩
        obtain ⟨⟨x, y⟩, rfl⟩ := hφ_surj z hz
        exact ⟨(x, y), ⟨fun h => hz2 ((hmemS₂ x y).mpr h),
          fun h => hz1 ((hmemS₁ x y).mpr h)⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨hφ_mem (x, y), fun h => hy ((hmemS₁ x y).mp h),
          fun h => hx ((hmemS₂ x y).mp h)⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, Finset.card_image_of_injective _ hφ_inj, Finset.card_product,
        Finset.card_univ, ← Nat.card_eq_fintype_card]
    · rw [h2, Finset.card_image_of_injective _ hφ_inj, Finset.card_product,
        Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]
    · rw [h3, Finset.card_image_of_injective _ hφ_inj, Finset.card_product, mul_comm]
  -- Sum missing counts over all cosets q ∈ Q.
  have hsum_sdiff (T : Finset G) :
      Fintype.card G - T.card = ∑ q : Q, ((coset q) \ T).card := by
    have huniv : (Finset.univ : Finset G) \ T =
        Finset.univ.biUnion (fun q : Q => (coset q) \ T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, coset,
        Finset.mem_filter]
      exact ⟨fun hx => ⟨QuotientAddGroup.mk' M x, rfl, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
    have hdisj_c : Set.PairwiseDisjoint (Finset.univ : Finset Q) (fun q => (coset q) \ T) := by
      intro q₁ _ q₂ _ hq
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hq ?_
      simp only [Finset.mem_sdiff, coset, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hx₁.1.symm.trans hx₂.1
    rw [← Finset.card_biUnion hdisj_c, ← huniv, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ]
  have hS₁_miss : Fintype.card G - S₁.card = m₁ * ∑ q : Q, p q := by
    rw [hsum_sdiff S₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (hcoset_miss q).1
  have hS₂_miss : Fintype.card G - S₂.card = m₂ * ∑ q : Q, r q := by
    rw [hsum_sdiff S₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (hcoset_miss q).2.1
  have hU_miss : Fintype.card G - (S₁ ∪ S₂).card = ∑ q : Q, p q * r q := by
    rw [hsum_sdiff (S₁ ∪ S₂)]
    exact Finset.sum_congr rfl fun q _ => (hcoset_miss q).2.2
  -- Key algebraic inequality: ∑ p q * r q ≤ m₁ * (∑ p q - 1) + m₂ * (∑ r q - 1) + 1.
  have hU_lt : (S₁ ∪ S₂).card < Fintype.card G := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have hU_pos : 0 < ∑ q : Q, p q * r q := by omega
  obtain ⟨q₀, _, hq₀_pos⟩ := Finset.sum_pos_iff.mp hU_pos
  have hp₀ : 1 ≤ p q₀ := by
    by_contra h; push Not at h; simp [Nat.lt_one_iff.mp h] at hq₀_pos
  have hr₀ : 1 ≤ r q₀ := by
    by_contra h; push Not at h; simp [Nat.lt_one_iff.mp h] at hq₀_pos
  have hkey_q₀ : p q₀ * r q₀ ≤ m₁ * (p q₀ - 1) + m₂ * (r q₀ - 1) + 1 := by
    have h1 := hp_le q₀
    have h2 := hr_le q₀
    zify [hp₀, hr₀, h1, h2]
    nlinarith
  have hkey_other (q : Q) : p q * r q ≤ m₁ * p q + m₂ * r q := by
    have h2 := hr_le q
    nlinarith
  have hP_ge : 1 ≤ ∑ q : Q, p q :=
    hp₀.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀))
  have hR_ge : 1 ≤ ∑ q : Q, r q :=
    hr₀.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀))
  have hmain_sum :
      ∑ q : Q, p q * r q ≤ m₁ * (∑ q : Q, p q - 1) + m₂ * (∑ q : Q, r q - 1) + 1 := by
    have hsplit_pr := Finset.add_sum_erase Finset.univ (fun q : Q => p q * r q) (Finset.mem_univ q₀)
    have hsplit_p := Finset.add_sum_erase Finset.univ p (Finset.mem_univ q₀)
    have hsplit_r := Finset.add_sum_erase Finset.univ r (Finset.mem_univ q₀)
    have hrest : ∑ q ∈ Finset.univ.erase q₀, p q * r q ≤
        m₁ * ∑ q ∈ Finset.univ.erase q₀, p q + m₂ * ∑ q ∈ Finset.univ.erase q₀, r q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ => hkey_other q
    have hP_eq : ∑ q : Q, p q - 1 = (p q₀ - 1) + ∑ q ∈ Finset.univ.erase q₀, p q := by omega
    have hR_eq : ∑ q : Q, r q - 1 = (r q₀ - 1) + ∑ q ∈ Finset.univ.erase q₀, r q := by omega
    rw [← hsplit_pr, hP_eq, hR_eq, mul_add, mul_add]
    omega
  have hS₁_le : S₁.card ≤ Fintype.card G := Finset.card_le_univ S₁
  have hS₂_le : S₂.card ≤ Fintype.card G := Finset.card_le_univ S₂
  have hU_le : (S₁ ∪ S₂).card ≤ Fintype.card G := Finset.card_le_univ _
  have hm₁_mul : m₁ * (∑ q : Q, p q - 1) + m₁ = m₁ * ∑ q : Q, p q := by
    rw [← mul_add_one, Nat.sub_add_cancel hP_ge]
  have hm₂_mul : m₂ * (∑ q : Q, r q - 1) + m₂ = m₂ * ∑ q : Q, r q := by
    rw [← mul_add_one, Nat.sub_add_cancel hR_ge]
  omega

/-- If `Z` is `H`-invariant, `W` is nonempty and strictly contained in a single `H`-coset `c + H`
disjoint from `Z`, then `stab (Z ∪ W) = stab W` and `stab W < H`. -/
private lemma stab_union_partial_coset
    {G : Type} [AddCommGroup G] [DecidableEq G]
    {Z W : Finset G} {H : AddSubgroup G} {c : G}
    (hZ : H ≤ stab Z) (hWne : W.Nonempty)
    (hWsub : ∀ w ∈ W, w - c ∈ H)
    (hWstrict : ∃ x : G, x - c ∈ H ∧ x ∉ W)
    (hdisj : ∀ z ∈ Z, z - c ∉ H) :
    stab (Z ∪ W) = stab W ∧ stab W < H := by
  have hL_le : stab W ≤ H := by
    intro g hg
    obtain ⟨w, hw⟩ := hWne
    have hgw : g + w ∈ W := by
      rw [← (mem_stab.mp hg), Finset.mem_vadd_finset]
      exact ⟨w, hw, rfl⟩
    have h1 := hWsub (g + w) hgw
    have h2 := hWsub w hw
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using H.sub_mem h1 h2
  have hL_lt : stab W < H := by
    refine lt_of_le_of_ne hL_le fun heq => ?_
    obtain ⟨x, hxH, hxW⟩ := hWstrict
    obtain ⟨w, hw⟩ := hWne
    have hxw : x - w ∈ stab W := by
      rw [heq]
      have h1 := hWsub w hw
      have h2 : x - w = (x - c) - (w - c) := by abel
      exact h2 ▸ H.sub_mem hxH h1
    have hx_in : x ∈ W := by
      rw [← (mem_stab.mp hxw), Finset.mem_vadd_finset]
      exact ⟨w, hw, by simp [vadd_eq_add]⟩
    exact hxW hx_in
  refine ⟨le_antisymm ?_ ?_, hL_lt⟩
  · intro g hg
    have hgH : g ∈ H := by
      by_contra hgH
      -- If g ∉ H, then g +ᵥ (c + H) ≠ c + H, so g +ᵥ W ⊆ Z (since W ⊆ c + H).
      -- Wait: actually consider (-g) +ᵥ W ⊆ Z? Let's check:
      -- For every w ∈ W, g + w ∈ Z ∪ W, and (g + w) - c = g + (w - c) ∉ H, so g + w ∉ W,
      -- hence g + w ∈ Z. Then for x ∈ (c + H) \ W, (g + x) - (g + w) = x - w ∈ H.
      -- Since g + w ∈ Z and Z is H-invariant, g + x ∈ Z ⊆ Z ∪ W.
      -- Since g ∈ stab (Z ∪ W), x ∈ Z ∪ W. Since x - c ∈ H, x ∉ Z, so x ∈ W, contradiction!
      obtain ⟨w, hw⟩ := hWne
      obtain ⟨x, hxH, hxW⟩ := hWstrict
      have hgw_mem : g + w ∈ Z ∪ W := by
        rw [← (mem_stab.mp hg), Finset.mem_vadd_finset]
        exact ⟨w, Finset.mem_union_right _ hw, rfl⟩
      have hgw_notW : g + w ∉ W := fun h => by
        have h1 := hWsub (g + w) h
        have h2 := hWsub w hw
        have : g ∈ H := by
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using H.sub_mem h1 h2
        exact hgH this
      have hgw_Z : g + w ∈ Z := (Finset.mem_union.mp hgw_mem).resolve_right hgw_notW
      have hxw_H : x - w ∈ H := by
        have h2 : x - w = (x - c) - (w - c) := by abel
        exact h2 ▸ H.sub_mem hxH (hWsub w hw)
      have hgx_Z : g + x ∈ Z := by
        rw [← (mem_stab.mp (hZ hxw_H)), Finset.mem_vadd_finset]
        exact ⟨g + w, hgw_Z, by simp [vadd_eq_add]; abel⟩
      have hgx_ZW : g + x ∈ Z ∪ W := Finset.mem_union_left _ hgx_Z
      have hng : (-g) +ᵥ (Z ∪ W) = Z ∪ W := (stab (Z ∪ W)).neg_mem hg
      have hx_ZW : x ∈ Z ∪ W := by
        rw [← hng, Finset.mem_vadd_finset]
        exact ⟨g + x, hgx_ZW, by simp [vadd_eq_add]⟩
      rcases Finset.mem_union.mp hx_ZW with hxZ | hxW'
      · exact hdisj x hxZ hxH
      · exact hxW hxW'
    rw [mem_stab]
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_vadd_finset.mp hy
      have hgw_ZW : g + w ∈ Z ∪ W := by
        rw [← (mem_stab.mp hg), Finset.mem_vadd_finset]
        exact ⟨w, Finset.mem_union_right _ hw, rfl⟩
      rcases Finset.mem_union.mp hgw_ZW with hgwZ | hgwW
      · exfalso
        have : (g + w) - c ∈ H := by
          simpa [sub_eq_add_neg, add_assoc] using H.add_mem hgH (hWsub w hw)
        exact hdisj (g + w) hgwZ this
      · exact hgwW
    · intro hy
      have hng : (-g) +ᵥ (Z ∪ W) = Z ∪ W := (stab (Z ∪ W)).neg_mem hg
      have hmy_ZW : -g + y ∈ Z ∪ W := by
        rw [← hng, Finset.mem_vadd_finset]
        exact ⟨y, Finset.mem_union_right _ hy, rfl⟩
      rcases Finset.mem_union.mp hmy_ZW with hmyZ | hmyW
      · exfalso
        have : (-g + y) - c ∈ H := by
          simpa [sub_eq_add_neg, add_assoc] using H.add_mem (H.neg_mem hgH) (hWsub y hy)
        exact hdisj (-g + y) hmyZ this
      · exact Finset.mem_vadd_finset.mpr ⟨-g + y, hmyW, by simp [vadd_eq_add]⟩
  · intro g hg
    rw [mem_stab, Finset.vadd_finset_union, mem_stab.mp (hZ (hL_le hg)), mem_stab.mp hg]

open scoped Classical in
private lemma card_subFinset_diff_coset
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : Finset G) {H L : AddSubgroup G} (hLH : L ≤ H) (d : G) (hd : d ∈ Y) :
    (Y + subFinset H).card - (Y + subFinset L).card ≥
      Nat.card H - ((Y.filter (fun u => u - d ∈ H)) + subFinset L).card := by
  classical
  let C_d := d +ᵥ subFinset H
  have hC_sub : C_d ⊆ Y + subFinset H := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_vadd_finset.mp hz
    exact Finset.add_mem_add hd hh
  have hYL_sub : Y + subFinset L ⊆ Y + subFinset H := add_subFinset_mono Y hLH
  have hC_inter : (Y + subFinset L) ∩ C_d ⊆
      (Y.filter (fun u => u - d ∈ H)) + subFinset L := by
    intro z hz
    obtain ⟨hzYL, hzC⟩ := Finset.mem_inter.mp hz
    obtain ⟨y, hy, l, hl, rfl⟩ := Finset.mem_add.mp hzYL
    obtain ⟨h, hh, heq⟩ := Finset.mem_vadd_finset.mp hzC
    have hlH : l ∈ H := hLH ((mem_subFinset L).mp hl)
    have hhH : h ∈ H := (mem_subFinset H).mp hh
    have hyH : y - d ∈ H := by
      have h1 : d + h = y + l := heq
      have h2 : y - d = h - l := by
        have := congrArg (· - d - l) h1
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this.symm
      exact h2 ▸ H.sub_mem hhH hlH
    exact Finset.add_mem_add (Finset.mem_filter.mpr ⟨hy, hyH⟩) hl
  have hC_card : C_d.card = Nat.card H := by rw [Finset.card_vadd_finset, card_subFinset]
  have hsdiff_sub : C_d \ (Y + subFinset L) ⊆ (Y + subFinset H) \ (Y + subFinset L) :=
    Finset.sdiff_subset_sdiff hC_sub le_rfl
  have h1 := Finset.card_le_card hsdiff_sub
  rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hYL_sub] at h1
  have h2 := Finset.card_le_card hC_inter
  omega

open scoped Classical in
private lemma card_subFinset_diff_two_cosets
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : Finset G) {H L : AddSubgroup G} (hLH : L ≤ H) {a b : G}
    (ha : a ∈ Y) (hb : b ∈ Y) (hab_disj : a - b ∉ H) :
    (Y + subFinset H).card - (Y + subFinset L).card ≥
      (Nat.card H - ((Y.filter (fun u => u - a ∈ H)) + subFinset L).card) +
      (Nat.card H - ((Y.filter (fun u => u - b ∈ H)) + subFinset L).card) := by
  classical
  let C₁ := a +ᵥ subFinset H
  let C₂ := b +ᵥ subFinset H
  have hC₁_sub : C₁ ⊆ Y + subFinset H := fun z hz => by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_vadd_finset.mp hz
    exact Finset.add_mem_add ha hh
  have hC₂_sub : C₂ ⊆ Y + subFinset H := fun z hz => by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_vadd_finset.mp hz
    exact Finset.add_mem_add hb hh
  have hC_disj : Disjoint C₁ C₂ := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hab_disj ?_
    obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_vadd_finset.mp hz₁
    obtain ⟨h₂, hh₂, heq⟩ := Finset.mem_vadd_finset.mp hz₂
    have : a - b = h₂ - h₁ := by
      have h1 : b + h₂ = a + h₁ := heq
      have h2 := congrArg (· - b - h₁) h1
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h2.symm
    exact this ▸ H.sub_mem ((mem_subFinset H).mp hh₂) ((mem_subFinset H).mp hh₁)
  have hYL_sub : Y + subFinset L ⊆ Y + subFinset H := add_subFinset_mono Y hLH
  have hsub_u : (C₁ \ (Y + subFinset L)) ∪ (C₂ \ (Y + subFinset L)) ⊆
      (Y + subFinset H) \ (Y + subFinset L) :=
    Finset.union_subset (Finset.sdiff_subset_sdiff hC₁_sub le_rfl)
      (Finset.sdiff_subset_sdiff hC₂_sub le_rfl)
  have h1 := Finset.card_le_card hsub_u
  rw [Finset.card_union_of_disjoint (hC_disj.mono Finset.sdiff_subset Finset.sdiff_subset),
    Finset.card_sdiff, Finset.card_sdiff, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hYL_sub] at h1
  have hC_inter (d : G) :
      (Y + subFinset L) ∩ (d +ᵥ subFinset H) ⊆
        (Y.filter (fun u => u - d ∈ H)) + subFinset L := by
    intro z hz
    obtain ⟨hzYL, hzC⟩ := Finset.mem_inter.mp hz
    obtain ⟨y, hy, l, hl, rfl⟩ := Finset.mem_add.mp hzYL
    obtain ⟨h, hh, heq⟩ := Finset.mem_vadd_finset.mp hzC
    have hyH : y - d ∈ H := by
      have : y - d = h - l := by
        have h1 : d + h = y + l := heq
        have h2 := congrArg (· - d - l) h1
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h2.symm
      exact this ▸ H.sub_mem ((mem_subFinset H).mp hh) (hLH ((mem_subFinset L).mp hl))
    exact Finset.add_mem_add (Finset.mem_filter.mpr ⟨hy, hyH⟩) hl
  have hi₁ : ((Y + subFinset L) ∩ C₁).card ≤
      ((Y.filter (fun u => u - a ∈ H)) + subFinset L).card := Finset.card_le_card (hC_inter a)
  have hi₂ : ((Y + subFinset L) ∩ C₂).card ≤
      ((Y.filter (fun u => u - b ∈ H)) + subFinset L).card := Finset.card_le_card (hC_inter b)
  have hc₁ : C₁.card = Nat.card H := by rw [Finset.card_vadd_finset, card_subFinset]
  have hc₂ : C₂.card = Nat.card H := by rw [Finset.card_vadd_finset, card_subFinset]
  omega

open scoped Classical in
private lemma kneser_in_coset
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G)
    (hih : ∀ (U' V' : Finset H), U'.Nonempty → V'.Nonempty →
      (U' + subFinset (stab (U' + V'))).card + (V' + subFinset (stab (U' + V'))).card ≤
        (U' + V').card + Nat.card (stab (U' + V')))
    (U V : Finset G) (u₀ v₀ : G)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hUsub : ∀ u ∈ U, u - u₀ ∈ H) (hVsub : ∀ v ∈ V, v - v₀ ∈ H) :
    (U + subFinset (stab (U + V))).card + (V + subFinset (stab (U + V))).card ≤
      (U + V).card + Nat.card (stab (U + V)) := by
  classical
  let U' : Finset H := Finset.univ.filter (fun h : H => u₀ + (h : G) ∈ U)
  let V' : Finset H := Finset.univ.filter (fun h : H => v₀ + (h : G) ∈ V)
  have hinj (t : G) : Function.Injective (fun h : H => t + (h : G)) :=
    fun _ _ heq => Subtype.ext (add_left_cancel heq)
  have hU'_ne : U'.Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    exact ⟨⟨u - u₀, hUsub u hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩⟩
  have hV'_ne : V'.Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    exact ⟨⟨v - v₀, hVsub v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
  have hUV'_img : (U' + V').image (fun h : H => (u₀ + v₀) + (h : G)) = U + V := by
    ext z
    simp only [Finset.mem_image, Finset.mem_add, U', V', Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨h₁, hh₁, h₂, hh₂, rfl⟩, rfl⟩
      exact ⟨u₀ + h₁, hh₁, v₀ + h₂, hh₂, by simp only [AddSubgroup.coe_add]; abel⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      refine ⟨⟨u - u₀, hUsub u hu⟩ + ⟨v - v₀, hVsub v hv⟩,
        ⟨⟨u - u₀, hUsub u hu⟩, by simpa using hu,
         ⟨v - v₀, hVsub v hv⟩, by simpa using hv, rfl⟩, ?_⟩
      simp only [AddSubgroup.coe_add]; abel
  have hstab_map : ∀ h : H, h ∈ stab (U' + V') ↔ (h : G) ∈ stab (U + V) := by
    intro h
    simp only [mem_stab]
    rw [← hUV'_img]
    constructor
    · intro hh
      ext z
      simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine ⟨h + w, ?_, by simp only [AddSubgroup.coe_add]; abel⟩
        rw [← hh, Finset.mem_vadd_finset]
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ∈ h +ᵥ (U' + V') := by rwa [hh]
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_vadd_finset.mp hw'
        exact ⟨u₀ + v₀ + w₁, ⟨w₁, hw₁, rfl⟩,
          by simp only [AddSubgroup.coe_add, vadd_eq_add]; abel⟩
    · intro hh
      ext w
      have hiff : ∀ t : H, t ∈ U' + V' ↔
          u₀ + v₀ + (t : G) ∈ (U' + V').image (fun h : H => u₀ + v₀ + (h : G)) := by
        intro t
        simp only [Finset.mem_image]
        exact ⟨fun ht => ⟨t, ht, rfl⟩, fun ⟨t', ht', heq⟩ => (hinj (u₀ + v₀) heq) ▸ ht'⟩
      simp only [Finset.mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨w₁, hw₁, rfl⟩
        rw [hiff, ← hh, Finset.mem_vadd_finset]
        exact ⟨u₀ + v₀ + w₁, (hiff w₁).mp hw₁,
          by simp only [AddSubgroup.coe_add, vadd_eq_add]; abel⟩
      · intro hw
        have hw' : u₀ + v₀ + (w : G) ∈ (h : G) +ᵥ
            (U' + V').image (fun k : H => u₀ + v₀ + (k : G)) := by
          rw [hh]; exact (hiff w).mp hw
        obtain ⟨z, hz, heq⟩ := Finset.mem_vadd_finset.mp hw'
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hz
        refine ⟨w₁, hw₁, ?_⟩
        apply Subtype.ext
        have h1 : (h : G) + (u₀ + v₀ + (w₁ : G)) = u₀ + v₀ + (w : G) := heq
        have h2 : (h : G) + (w₁ : G) = (w : G) := add_left_cancel (a := u₀ + v₀) (by
          calc u₀ + v₀ + ((h : G) + (w₁ : G)) = (h : G) + (u₀ + v₀ + (w₁ : G)) := by abel
            _ = u₀ + v₀ + (w : G) := h1)
        simpa [AddSubgroup.coe_add] using h2
  have hstab_sub : stab (U + V) ≤ H := by
    intro g hg
    obtain ⟨u, hu⟩ := hUne
    obtain ⟨v, hv⟩ := hVne
    have huv : u + v ∈ U + V := Finset.add_mem_add hu hv
    have hguv : g + (u + v) ∈ U + V := by
      rw [← (mem_stab.mp hg), Finset.mem_vadd_finset]
      exact ⟨u + v, huv, rfl⟩
    obtain ⟨u', hu', v', hv', heq⟩ := Finset.mem_add.mp hguv
    have h1 := H.add_mem (hUsub u' hu') (hVsub v' hv')
    have h2 := H.add_mem (hUsub u hu) (hVsub v hv)
    have h3 := H.sub_mem h1 h2
    have h4 : g = ((u' - u₀) + (v' - v₀)) - ((u - u₀) + (v - v₀)) := by
      have h5 : g + (u + v) = u' + v' := heq.symm
      have h6 : g = (u' + v') - (u + v) := eq_sub_of_add_eq h5
      rw [h6]; abel
    exact h4 ▸ h3
  have hih_H := hih U' V' hU'_ne hV'_ne
  have hcard_stab : Nat.card (stab (U' + V')) = Nat.card (stab (U + V)) := by
    let e : stab (U' + V') ≃ stab (U + V) :=
      { toFun := fun x => ⟨(x.1 : G), (hstab_map x.1).mp x.2⟩
        invFun := fun y => ⟨⟨y.1, hstab_sub y.2⟩, (hstab_map ⟨y.1, hstab_sub y.2⟩).mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  have hcard_UV : (U' + V').card = (U + V).card := by
    rw [← hUV'_img, Finset.card_image_of_injective _ (hinj (u₀ + v₀))]
  have hcard_U_stab :
      (U' + subFinset (stab (U' + V'))).card = (U + subFinset (stab (U + V))).card := by
    have himg : (U' + subFinset (stab (U' + V'))).image (fun h : H => u₀ + (h : G)) =
        U + subFinset (stab (U + V)) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_add, mem_subFinset, U',
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨h₁, hh₁, h₂, hh₂, rfl⟩, rfl⟩
        exact ⟨u₀ + h₁, hh₁, (h₂ : G), (hstab_map h₂).mp hh₂,
          by simp only [AddSubgroup.coe_add]; abel⟩
      · rintro ⟨u, hu, g, hg, rfl⟩
        refine ⟨⟨u - u₀, hUsub u hu⟩ + ⟨g, hstab_sub hg⟩,
          ⟨⟨u - u₀, hUsub u hu⟩, by simpa using hu,
           ⟨g, hstab_sub hg⟩, (hstab_map ⟨g, hstab_sub hg⟩).mpr hg, rfl⟩, ?_⟩
        simp only [AddSubgroup.coe_add]; abel
    rw [← himg, Finset.card_image_of_injective _ (hinj u₀)]
  have hcard_V_stab :
      (V' + subFinset (stab (U' + V'))).card = (V + subFinset (stab (U + V))).card := by
    have himg : (V' + subFinset (stab (U' + V'))).image (fun h : H => v₀ + (h : G)) =
        V + subFinset (stab (U + V)) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_add, mem_subFinset, V',
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨h₁, hh₁, h₂, hh₂, rfl⟩, rfl⟩
        exact ⟨v₀ + h₁, hh₁, (h₂ : G), (hstab_map h₂).mp hh₂,
          by simp only [AddSubgroup.coe_add]; abel⟩
      · rintro ⟨v, hv, g, hg, rfl⟩
        refine ⟨⟨v - v₀, hVsub v hv⟩ + ⟨g, hstab_sub hg⟩,
          ⟨⟨v - v₀, hVsub v hv⟩, by simpa using hv,
           ⟨g, hstab_sub hg⟩, (hstab_map ⟨g, hstab_sub hg⟩).mpr hg, rfl⟩, ?_⟩
        simp only [AddSubgroup.coe_add]; abel
    rw [← himg, Finset.card_image_of_injective _ (hinj v₀)]
  rw [hcard_U_stab, hcard_V_stab, hcard_UV, hcard_stab] at hih_H
  exact hih_H

/-- **Kneser's Addition Theorem** for finite abelian groups. -/
private theorem kneser_theorem :
    ∀ (n : ℕ) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G = n →
      ∀ (m : ℕ) (A B : Finset G),
        (A + B).card + A.card = m →
        A.Nonempty → B.Nonempty →
        (A + subFinset (stab (A + B))).card + (B + subFinset (stab (A + B))).card ≤
          (A + B).card + Nat.card (stab (A + B)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_G =>
    intro G _ _ _ hcardG m
    induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      classical
      intro A B hm hA hB
      let K := stab (A + B)
      -- Base cases: |A| = 1 or |B| = 1.
      by_cases hA1 : A.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
        have hAK : ({a} + subFinset K).card = Nat.card K := by
          rw [Finset.card_singleton_add, card_subFinset]
        have hBK : B + subFinset K = B := by
          have hK_eq : K = stab B := by
            ext g
            simp only [K, mem_stab, Finset.singleton_add]
            constructor
            · intro hg
              have h1 := congrArg ((-a) +ᵥ ·) hg
              simpa [← add_vadd, add_comm] using h1
            · intro hg
              rw [vadd_comm, hg]
          rw [hK_eq]
          exact add_subFinset_eq_self le_rfl
        rw [hAK, hBK, Finset.card_singleton_add, add_comm]
      by_cases hB1 : B.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
        have hBK : ({b} + subFinset K).card = Nat.card K := by
          rw [Finset.card_singleton_add, card_subFinset]
        have hAK : A + subFinset K = A := by
          have hK_eq : K = stab A := by
            ext g
            simp only [K, mem_stab, add_comm A {b}, Finset.singleton_add]
            constructor
            · intro hg
              have h1 := congrArg ((-b) +ᵥ ·) hg
              simpa [← add_vadd, add_comm] using h1
            · intro hg
              rw [vadd_comm, hg]
          rw [hK_eq]
          exact add_subFinset_eq_self le_rfl
        rw [hAK, hBK, Finset.card_add_singleton]
      -- Reduction if K = stab (A + B) is nontrivial: pass to G ⧸ K.
      by_cases hK : K ≠ ⊥
      · have hK_gt : 1 < Nat.card K := by
          have hne : ∃ g ∈ K, g ≠ (0 : G) := by
            by_contra hall; push Not at hall
            exact hK (le_antisymm (fun g hg => hall g hg) bot_le)
          obtain ⟨g, hg, hg0⟩ := hne
          have : 1 < Fintype.card K := Fintype.one_lt_card_iff.mpr
            ⟨⟨0, K.zero_mem⟩, ⟨g, hg⟩, fun h => hg0 (congrArg Subtype.val h).symm⟩
          rwa [Nat.card_eq_fintype_card]
        let π := QuotientAddGroup.mk' K
        have hcardQ : Fintype.card (G ⧸ K) < n := by
          rw [← hcardG]
          have hcard_mul : Fintype.card G = Fintype.card (G ⧸ K) * Nat.card K := by
            simpa [Nat.card_eq_fintype_card] using
              AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
          have hpos : 0 < Fintype.card (G ⧸ K) := Fintype.card_pos
          nlinarith
        have hq_ih := ih_G (Fintype.card (G ⧸ K)) hcardQ (G ⧸ K) rfl
          (((A.image π) + (B.image π)).card + (A.image π).card) (A.image π) (B.image π)
          rfl (hA.image π) (hB.image π)
        have hsum_img : A.image π + B.image π = (A + B).image π :=
          (Finset.image_add π).symm
        have hstab_bot : stab (A.image π + B.image π) = ⊥ := by
          rw [hsum_img]
          exact stab_quotient_image_eq_bot (A + B)
        rw [hstab_bot] at hq_ih
        have hbot_card : Nat.card (⊥ : AddSubgroup (G ⧸ K)) = 1 := by
          rw [Nat.card_eq_fintype_card]; exact Fintype.card_unique
        have hbot_add (S : Finset (G ⧸ K)) : S + subFinset (⊥ : AddSubgroup (G ⧸ K)) = S := by
          have : subFinset (⊥ : AddSubgroup (G ⧸ K)) = {0} := by
            ext x; simp [mem_subFinset]
          rw [this, add_comm, Finset.singleton_add, zero_vadd]
        rw [hbot_card, hbot_add, hbot_add, hsum_img] at hq_ih
        rw [card_add_subFinset_eq_mul_card_quotient A K,
          card_add_subFinset_eq_mul_card_quotient B K,
          card_eq_card_quotient_mul_of_le_stab (le_rfl : K ≤ stab (A + B))]
        have hmul := Nat.mul_le_mul_right (Nat.card K) hq_ih
        linarith
      -- Now K = ⊥, |A| ≥ 2, |B| ≥ 2.
      push Not at hK
      have hK_card : Nat.card K = 1 := by
        rw [hK, Nat.card_eq_fintype_card]; exact Fintype.card_unique
      have hK_add (S : Finset G) : S + subFinset K = S := by
        have : subFinset K = {0} := by ext x; simp [mem_subFinset, hK]
        rw [this, add_comm, Finset.singleton_add, zero_vadd]
      rw [hK_card, hK_add, hK_add]
      by_contra hcontra
      push Not at hcontra
      -- Find a₁, a₂ ∈ A and b₁ ∈ B such that (a₂ - a₁) + b₁ ∉ B.
      have hshift : ∃ g : G, (A ∩ (g +ᵥ B)).Nonempty ∧ ¬ A ⊆ g +ᵥ B := by
        have hA_gt1 : 1 < A.card := by
          have := Finset.card_pos.mpr hA; omega
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp hA_gt1
        have hnotstab : a₂ - a₁ ∉ stab B := by
          intro hmem
          have hAB : a₂ - a₁ ∈ stab (A + B) := by
            rw [mem_stab, ← add_vadd_comm, mem_stab.mp hmem]
          have : a₂ - a₁ ∈ K := hAB
          rw [hK, AddSubgroup.mem_bot] at this
          exact hne (sub_eq_zero.mp this).symm
        have hnot_sub : ¬ (a₂ - a₁) +ᵥ B ⊆ B := by
          intro hsub
          exact hnotstab (mem_stab.mpr (Finset.eq_of_subset_of_card_le hsub
            (Finset.card_vadd_finset _ _).ge))
        obtain ⟨x, hx, hxB⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_vadd_finset.mp hx
        refine ⟨a₁ - b₁, ⟨a₁, Finset.mem_inter.mpr ⟨ha₁, Finset.mem_vadd_finset.mpr
          ⟨b₁, hb₁, by simp [vadd_eq_add]⟩⟩⟩, fun hsub => ?_⟩
        obtain ⟨b₂, hb₂, hb₂eq⟩ := Finset.mem_vadd_finset.mp (hsub ha₂)
        apply hxB
        have : (a₂ - a₁) + b₁ = b₂ := by
          have : (a₁ - b₁) + b₂ = a₂ := hb₂eq
          abel_nf at this ⊢
          have h1 := congrArg (· + b₁ - a₁) this
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1.symm
        simpa [vadd_eq_add, this] using hb₂
      obtain ⟨g₀, hne_inter, hnot_sub⟩ := hshift
      let B₀ := g₀ +ᵥ B
      have hB₀_card : B₀.card = B.card := Finset.card_vadd_finset g₀ B
      have hAB₀_eq : A + B₀ = g₀ +ᵥ (A + B) := by
        simp only [B₀, add_vadd_comm]
      have hAB₀_card : (A + B₀).card = (A + B).card := by
        rw [hAB₀_eq, Finset.card_vadd_finset]
      have hAB₀_stab : stab (A + B₀) = ⊥ := by
        ext x
        simp only [mem_stab, hAB₀_eq, AddSubgroup.mem_bot]
        constructor
        · intro hx
          have : x ∈ K := by
            rw [mem_stab]
            have h1 := congrArg ((-g₀) +ᵥ ·) hx
            simpa [vadd_comm x g₀, ← add_vadd] using h1
          rwa [hK, AddSubgroup.mem_bot] at this
        · rintro rfl; exact zero_vadd G _
      -- Work with (A, B₀): X = A ∩ B₀, Y = A ∪ B₀.
      let X := A ∩ B₀
      let Y := A ∪ B₀
      have hX_ne : X.Nonempty := hne_inter
      have hY_ne : Y.Nonempty := hA.mono Finset.subset_union_left
      have hX_lt : X.card < A.card := by
        refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun hsub => hnot_sub ?_⟩
        exact hsub.trans Finset.inter_subset_right
      have hXY_sub : X + Y ⊆ A + B₀ := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
        obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp hy with hyA | hyB
        · exact Finset.mem_add.mpr ⟨y, hyA, x, hxB, add_comm y x⟩
        · exact Finset.add_mem_add hxA hyB
      have hXY_card : X.card + Y.card = A.card + B₀.card := by
        rw [Finset.card_inter_add_card_union]
      -- Define portions: Z ⊆ A + B₀ with X + Y ⊆ Z and |X| + |Y + H| ≤ |Z| + |H|.
      let isPortion (Z : Finset G) : Prop :=
        Z ⊆ A + B₀ ∧ X + Y ⊆ Z ∧
          X.card + (Y + subFinset (stab Z)).card ≤ Z.card + Nat.card (stab Z)
      have hZ₀_portion : isPortion (X + Y) := by
        refine ⟨hXY_sub, le_rfl, ?_⟩
        have hm' : (X + Y).card + X.card < m := by
          have h1 := Finset.card_le_card hXY_sub
          omega
        have hih := ih_m ((X + Y).card + X.card) hm' X Y rfl hX_ne hY_ne
        have hXle : X.card ≤ (X + subFinset (stab (X + Y))).card :=
          Finset.card_le_card (subset_add_subFinset X (stab (X + Y)))
        omega
      -- Choose a portion Z minimizing Nat.card (stab Z).
      let portions : Finset (Finset G) := Finset.univ.filter isPortion
      have hportions_ne : portions.Nonempty :=
        ⟨X + Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ₀_portion⟩⟩
      obtain ⟨Z, hZ_mem, hZ_min⟩ :=
        Finset.exists_min_image portions (fun Z => Nat.card (stab Z)) hportions_ne
      obtain ⟨hZ_sub, hZ_sup, hZ_ineq⟩ := (Finset.mem_filter.mp hZ_mem).2
      let H := stab Z
      -- If H = ⊥, we immediately get a contradiction with hcontra.
      by_cases hH_bot : H = ⊥
      · have hH_card : Nat.card H = 1 := by
          rw [hH_bot, Nat.card_eq_fintype_card]; exact Fintype.card_unique
        have hY_H : Y + subFinset H = Y := by
          have : subFinset H = {0} := by ext x; simp [mem_subFinset, hH_bot]
          rw [this, add_comm, Finset.singleton_add, zero_vadd]
        have hZ_le : Z.card ≤ (A + B₀).card := Finset.card_le_card hZ_sub
        rw [hH_card, hY_H] at hZ_ineq
        omega
      -- So H ≠ ⊥, and H ≠ ⊤ (since A + B₀ ≠ univ, otherwise stab (A + B₀) = ⊤ ≠ ⊥).
      have hH_top : H ≠ ⊤ := by
        intro htop
        have hZ_univ : Z = Finset.univ := by
          ext x
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨z, hz⟩ := (hX_ne.add hY_ne).mono hZ_sup
          have : x - z ∈ H := by rw [htop]; trivial
          rw [← (mem_stab.mp this), Finset.mem_vadd_finset]
          exact ⟨z, hz, by simp [vadd_eq_add]⟩
        have hAB₀_univ : A + B₀ = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun x => hZ_sub (hZ_univ ▸ Finset.mem_univ x)
        have hstab_top : stab (A + B₀) = ⊤ := by
          ext g; simp [mem_stab, hAB₀_univ]
        rw [hAB₀_stab] at hstab_top
        exact hH_bot (htop.trans hstab_top.symm)
      have hH_lt_n : Nat.card H < n := by
        rw [← hcardG]
        have hlag : Fintype.card G = Fintype.card (G ⧸ H) * Nat.card H := by
          simpa [Nat.card_eq_fintype_card] using
            AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
        have hq_gt : 1 < Fintype.card (G ⧸ H) := by
          rw [Fintype.one_lt_card_iff]
          have hne : ∃ g : G, g ∉ H := by
            by_contra hall; push Not at hall
            exact hH_top (le_antisymm le_top (fun g _ => hall g))
          obtain ⟨g, hg⟩ := hne
          exact ⟨0, QuotientAddGroup.mk' H g, fun h =>
            hg ((mk'_eq_zero_iff H g).mp h.symm)⟩
        have hpos : 0 < Nat.card H := Nat.card_pos
        nlinarith
      -- Since stab (A + B₀) = ⊥ and H ≠ ⊥, A + B₀ is not H-invariant:
      -- pick a ∈ A, b ∈ B₀ such that (a + b) + H ⊈ A + B₀.
      have hex_ab : ∃ a ∈ A, ∃ b ∈ B₀, ∃ x : G, x - (a + b) ∈ H ∧ x ∉ A + B₀ := by
        by_contra hall
        push Not at hall
        have hH_le : H ≤ stab (A + B₀) := by
          intro h hh
          rw [mem_stab]
          refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_vadd_finset h _).ge
          intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_vadd_finset.mp hy
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
          refine hall a ha b hb (h + (a + b)) ?_
          simpa [sub_eq_add_neg, add_assoc] using hh
        rw [hAB₀_stab] at hH_le
        exact hH_bot (le_antisymm hH_le bot_le)
      obtain ⟨a, ha, b, hb, x_miss, hx_miss_H, hx_miss_not⟩ := hex_ab
      let c := a + b
      -- c + H is disjoint from Z.
      have hZ_disj : ∀ z ∈ Z, z - c ∉ H := by
        intro z hz hzc
        have hxz : x_miss - z ∈ H := by
          have : x_miss - z = (x_miss - c) - (z - c) := by abel
          exact this ▸ H.sub_mem hx_miss_H hzc
        have hx_in_Z : x_miss ∈ Z := by
          rw [← (mem_stab.mp hxz), Finset.mem_vadd_finset]
          exact ⟨z, hz, by simp [vadd_eq_add]⟩
        exact hx_miss_not (hZ_sub hx_in_Z)
      -- Define A₁, B₁, A₂, B₂ in the cosets a + H and b + H.
      let A₁ := A.filter (fun u => u - a ∈ H)
      let B₁ := B₀.filter (fun u => u - b ∈ H)
      let A₂ := A.filter (fun u => u - b ∈ H)
      let B₂ := B₀.filter (fun u => u - a ∈ H)
      have hA₁_ne : A₁.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, by simp [H.zero_mem]⟩⟩
      have hB₁_ne : B₁.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, by simp [H.zero_mem]⟩⟩
      -- Helper: applying ih_G to subsets of a single H-coset (shifted into H).
      have hcoset_kneser : ∀ (U V : Finset G) (u₀ v₀ : G),
          U.Nonempty → V.Nonempty →
          (∀ u ∈ U, u - u₀ ∈ H) → (∀ v ∈ V, v - v₀ ∈ H) →
          (U + subFinset (stab (U + V))).card + (V + subFinset (stab (U + V))).card ≤
            (U + V).card + Nat.card (stab (U + V)) := fun U V u₀ v₀ hUne hVne hUsub hVsub =>
        kneser_in_coset H
          (fun U' V' hU' hV' => ih_G (Fintype.card H) (by rwa [← Nat.card_eq_fintype_card])
            H rfl ((U' + V').card + U'.card) U' V' rfl hU' hV')
          U V u₀ v₀ hUne hVne hUsub hVsub
      -- Helper: bounding |(Y + H) \ (Y + L)| on cosets a + H and b + H.
      have hdiff_coset (L : AddSubgroup G) (hLH : L ≤ H) (d : G) (hd : d ∈ Y) :
          (Y + subFinset H).card - (Y + subFinset L).card ≥
            Nat.card H - ((Y.filter (fun u => u - d ∈ H)) + subFinset L).card :=
        card_subFinset_diff_coset Y hLH d hd
      have hdiff_two_cosets (L : AddSubgroup G) (hLH : L ≤ H) (hab_disj : a - b ∉ H) :
          (Y + subFinset H).card - (Y + subFinset L).card ≥
            (Nat.card H - ((Y.filter (fun u => u - a ∈ H)) + subFinset L).card) +
            (Nat.card H - ((Y.filter (fun u => u - b ∈ H)) + subFinset L).card) :=
        card_subFinset_diff_two_cosets Y hLH (Finset.mem_union_left _ ha)
          (Finset.mem_union_right _ hb) hab_disj
      -- Helper to conclude contradiction once we construct W ⊆ (A + B₀) ∩ (c + H)
      -- making Z ∪ W a portion with strictly smaller stabilizer.
      have hfinish (W : Finset G) (hWne : W.Nonempty) (hWsubAB : W ⊆ A + B₀)
          (hWsubC : ∀ w ∈ W, w - c ∈ H)
          (hineq : Nat.card H ≤
            W.card + Nat.card (stab W) +
              ((Y + subFinset H).card - (Y + subFinset (stab W)).card)) : False := by
        have hWstrict : ∃ x : G, x - c ∈ H ∧ x ∉ W :=
          ⟨x_miss, hx_miss_H, fun hx => hx_miss_not (hWsubAB hx)⟩
        obtain ⟨hstab_eq, hstab_lt⟩ := stab_union_partial_coset le_rfl hWne hWsubC hWstrict hZ_disj
        have hZW_disj : Disjoint Z W := Finset.disjoint_left.mpr fun z hz hw =>
          hZ_disj z hz (hWsubC z hw)
        have hZW_portion : isPortion (Z ∪ W) := by
          refine ⟨Finset.union_subset hZ_sub hWsubAB,
            hZ_sup.trans Finset.subset_union_left, ?_⟩
          rw [hstab_eq, Finset.card_union_of_disjoint hZW_disj]
          have hYL_le : (Y + subFinset (stab W)).card ≤ (Y + subFinset H).card :=
            Finset.card_le_card (add_subFinset_mono Y hstab_lt.le)
          change X.card + (Y + subFinset H).card ≤ Z.card + Nat.card H at hZ_ineq
          omega
        have hmin := hZ_min (Z ∪ W) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZW_portion⟩)
        rw [hstab_eq] at hmin
        have hlt_card : Nat.card (stab W) < Nat.card H := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hstab_lt)
        change Nat.card H ≤ Nat.card (stab W) at hmin
        omega
      -- Split into Subcase 1 (a - b ∈ H or A₂ = ∅ or B₂ = ∅) and Subcase 2 (both A₂, B₂ nonempty).
      by_cases hcase1 : a - b ∈ H ∨ A₂ = ∅ ∨ B₂ = ∅
      · let W := A₁ + B₁
        have hWne : W.Nonempty := hA₁_ne.add hB₁_ne
        have hWsubAB : W ⊆ A + B₀ :=
          Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hWsubC : ∀ w ∈ W, w - c ∈ H := by
          intro w hw
          obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hw
          have huH := (Finset.mem_filter.mp hu).2
          have hvH := (Finset.mem_filter.mp hv).2
          simpa [c, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using H.add_mem huH hvH
        have hK1 := hcoset_kneser A₁ B₁ a b hA₁_ne hB₁_ne
          (fun u hu => (Finset.mem_filter.mp hu).2) (fun v hv => (Finset.mem_filter.mp hv).2)
        have hL_le : stab W ≤ H := (stab_union_partial_coset le_rfl hWne hWsubC
          ⟨x_miss, hx_miss_H, fun hx => hx_miss_not (hWsubAB hx)⟩ hZ_disj).2.le
        apply hfinish W hWne hWsubAB hWsubC
        rcases hcase1 with habH | hA₂e | hB₂e
        · -- Case a - b ∈ H: single coset a + H.
          have hYfilt : Y.filter (fun u => u - a ∈ H) = A₁ ∪ B₁ := by
            ext u
            simp only [Y, A₁, B₁, Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hu | hu, hua⟩
              · exact Or.inl ⟨hu, hua⟩
              · refine Or.inr ⟨hu, ?_⟩
                simpa [sub_eq_add_neg, add_assoc] using H.add_mem hua habH
            · rintro (⟨hu, hua⟩ | ⟨hu, hub⟩)
              · exact ⟨Or.inl hu, hua⟩
              · refine ⟨Or.inr hu, ?_⟩
                simpa [sub_eq_add_neg, add_assoc] using H.sub_mem hub habH
          have hdiff := hdiff_coset (stab W) hL_le a (Finset.mem_union_left _ ha)
          have hu_eq : (A₁ ∪ B₁) + subFinset (stab W) =
              (A₁ + subFinset (stab W)) ∪ (B₁ + subFinset (stab W)) := Finset.union_add
          rw [hYfilt, hu_eq] at hdiff
          have hu_card := Finset.card_union_le (A₁ + subFinset (stab W)) (B₁ + subFinset (stab W))
          change (A₁ + subFinset (stab W)).card + (B₁ + subFinset (stab W)).card ≤
            W.card + Nat.card (stab W) at hK1
          omega
        · -- Case A₂ = ∅ (and a - b ∉ H, or already handled).
          by_cases habH : a - b ∈ H
          · have hYfilt : Y.filter (fun u => u - a ∈ H) = A₁ ∪ B₁ := by
              ext u
              simp only [Y, A₁, B₁, Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hu | hu, hua⟩
                · exact Or.inl ⟨hu, hua⟩
                · exact Or.inr ⟨hu, by
                    have : u - b = (u - a) + (a - b) := by abel
                    exact this ▸ H.add_mem hua habH⟩
              · rintro (⟨hu, hua⟩ | ⟨hu, hub⟩)
                · exact ⟨Or.inl hu, hua⟩
                · exact ⟨Or.inr hu, by
                    have : u - a = (u - b) - (a - b) := by abel
                    exact this ▸ H.sub_mem hub habH⟩
            have hdiff := hdiff_coset (stab W) hL_le a (Finset.mem_union_left _ ha)
            have hu_eq : (A₁ ∪ B₁) + subFinset (stab W) =
                (A₁ + subFinset (stab W)) ∪ (B₁ + subFinset (stab W)) := Finset.union_add
            rw [hYfilt, hu_eq] at hdiff
            have hu_card := Finset.card_union_le (A₁ + subFinset (stab W)) (B₁ + subFinset (stab W))
            change (A₁ + subFinset (stab W)).card + (B₁ + subFinset (stab W)).card ≤
              W.card + Nat.card (stab W) at hK1
            omega
          · have hdiff := hdiff_two_cosets (stab W) hL_le habH
            have hYa : Y.filter (fun u => u - a ∈ H) = A₁ ∪ B₂ := by
              ext u; simp only [Y, A₁, B₂, Finset.mem_filter, Finset.mem_union]; exact or_and_right
            have hYb : Y.filter (fun u => u - b ∈ H) = B₁ := by
              ext u
              simp only [Y, B₁, Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hu | hu, hub⟩
                · exfalso
                  have : u ∈ A₂ := Finset.mem_filter.mpr ⟨hu, hub⟩
                  rw [hA₂e] at this; exact Finset.notMem_empty u this
                · exact ⟨hu, hub⟩
              · rintro ⟨hu, hub⟩; exact ⟨Or.inr hu, hub⟩
            have hu_eq : (A₁ ∪ B₂) + subFinset (stab W) =
                (A₁ + subFinset (stab W)) ∪ (B₂ + subFinset (stab W)) := Finset.union_add
            rw [hYa, hYb, hu_eq] at hdiff
            have hu1 := Finset.card_union_le (A₁ + subFinset (stab W)) (B₂ + subFinset (stab W))
            have hB₂_le : (B₂ + subFinset (stab W)).card ≤ Nat.card H := by
              have hsub : B₂ + subFinset (stab W) ⊆ a +ᵥ subFinset H := by
                intro z hz
                obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hz
                have huH := (Finset.mem_filter.mp hu).2
                have hlH := hL_le ((mem_subFinset (stab W)).mp hl)
                exact Finset.mem_vadd_finset.mpr
                  ⟨(u - a) + l, (mem_subFinset H).mpr (H.add_mem huH hlH),
                    by simp [vadd_eq_add]; abel⟩
              calc (B₂ + subFinset (stab W)).card ≤ (a +ᵥ subFinset H).card :=
                    Finset.card_le_card hsub
                _ = Nat.card H := by rw [Finset.card_vadd_finset, card_subFinset]
            change (A₁ + subFinset (stab W)).card + (B₁ + subFinset (stab W)).card ≤
              W.card + Nat.card (stab W) at hK1
            omega
        · -- Case B₂ = ∅.
          by_cases habH : a - b ∈ H
          · have hYfilt : Y.filter (fun u => u - a ∈ H) = A₁ ∪ B₁ := by
              ext u
              simp only [Y, A₁, B₁, Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hu | hu, hua⟩
                · exact Or.inl ⟨hu, hua⟩
                · exact Or.inr ⟨hu, by
                    have : u - b = (u - a) + (a - b) := by abel
                    exact this ▸ H.add_mem hua habH⟩
              · rintro (⟨hu, hua⟩ | ⟨hu, hub⟩)
                · exact ⟨Or.inl hu, hua⟩
                · exact ⟨Or.inr hu, by
                    have : u - a = (u - b) - (a - b) := by abel
                    exact this ▸ H.sub_mem hub habH⟩
            have hdiff := hdiff_coset (stab W) hL_le a (Finset.mem_union_left _ ha)
            have hu_eq : (A₁ ∪ B₁) + subFinset (stab W) =
                (A₁ + subFinset (stab W)) ∪ (B₁ + subFinset (stab W)) := Finset.union_add
            rw [hYfilt, hu_eq] at hdiff
            have hu_card := Finset.card_union_le (A₁ + subFinset (stab W)) (B₁ + subFinset (stab W))
            change (A₁ + subFinset (stab W)).card + (B₁ + subFinset (stab W)).card ≤
              W.card + Nat.card (stab W) at hK1
            omega
          · have hdiff := hdiff_two_cosets (stab W) hL_le habH
            have hYa : Y.filter (fun u => u - a ∈ H) = A₁ := by
              ext u
              simp only [Y, A₁, Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hu | hu, hua⟩
                · exact ⟨hu, hua⟩
                · exfalso
                  have : u ∈ B₂ := Finset.mem_filter.mpr ⟨hu, hua⟩
                  rw [hB₂e] at this; exact Finset.notMem_empty u this
              · rintro ⟨hu, hua⟩; exact ⟨Or.inl hu, hua⟩
            have hYb : Y.filter (fun u => u - b ∈ H) = A₂ ∪ B₁ := by
              ext u; simp only [Y, A₂, B₁, Finset.mem_filter, Finset.mem_union]; exact or_and_right
            have hu_eq : (A₂ ∪ B₁) + subFinset (stab W) =
                (A₂ + subFinset (stab W)) ∪ (B₁ + subFinset (stab W)) := Finset.union_add
            rw [hYa, hYb, hu_eq] at hdiff
            have hu2 := Finset.card_union_le (A₂ + subFinset (stab W)) (B₁ + subFinset (stab W))
            have hA₂_le : (A₂ + subFinset (stab W)).card ≤ Nat.card H := by
              have hsub : A₂ + subFinset (stab W) ⊆ b +ᵥ subFinset H := by
                intro z hz
                obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.mp hz
                have huH := (Finset.mem_filter.mp hu).2
                have hlH := hL_le ((mem_subFinset (stab W)).mp hl)
                exact Finset.mem_vadd_finset.mpr
                  ⟨(u - b) + l, (mem_subFinset H).mpr (H.add_mem huH hlH),
                    by simp [vadd_eq_add]; abel⟩
              calc (A₂ + subFinset (stab W)).card ≤ (b +ᵥ subFinset H).card :=
                    Finset.card_le_card hsub
                _ = Nat.card H := by rw [Finset.card_vadd_finset, card_subFinset]
            change (A₁ + subFinset (stab W)).card + (B₁ + subFinset (stab W)).card ≤
              W.card + Nat.card (stab W) at hK1
            omega
      · -- Subcase 2: a - b ∉ H, A₂ ≠ ∅, B₂ ≠ ∅.
        push Not at hcase1
        obtain ⟨habH, hA₂_ne, hB₂_ne⟩ := hcase1
        let W := (A₁ + B₁) ∪ (A₂ + B₂)
        have hWne : W.Nonempty := (hA₁_ne.add hB₁_ne).mono Finset.subset_union_left
        have hWsubAB : W ⊆ A + B₀ := Finset.union_subset
          (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hWsubC : ∀ w ∈ W, w - c ∈ H := by
          intro w hw
          rcases Finset.mem_union.mp hw with hw1 | hw2
          · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hw1
            simpa [c, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
              H.add_mem (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
          · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hw2
            simpa [c, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
              H.add_mem (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        let L := stab W
        have hL_lt : L < H := (stab_union_partial_coset le_rfl hWne hWsubC
          ⟨x_miss, hx_miss_H, fun hx => hx_miss_not (hWsubAB hx)⟩ hZ_disj).2
        apply hfinish W hWne hWsubAB hWsubC
        -- Shift A₁, B₂ by -a and B₁, A₂ by -b into H, then project to H' = H ⧸ L'.
        let L' : AddSubgroup H := L.comap H.subtype
        let H' := H ⧸ L'
        let π' := QuotientAddGroup.mk' L'
        have hcardL' : Nat.card L' = Nat.card L := by
          let e : L' ≃ L :=
            { toFun := fun x => ⟨(x.1 : G), x.2⟩
              invFun := fun y => ⟨⟨y.1, hL_lt.le y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Nat.card_congr e
        have hcardH' : Fintype.card H' * Nat.card L = Nat.card H := by
          rw [← hcardL']
          have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L'
          simpa [H', Nat.card_eq_fintype_card] using hlag.symm
        have hH'_lt_n : Fintype.card H' < n := by
          have hpos : 0 < Nat.card L := Nat.card_pos
          nlinarith
        -- Helper: shift a subset of d + H into H and project to H'.
        let proj (d : G) (S : Finset G) : Finset H' :=
          (Finset.univ.filter (fun h : H => d + (h : G) ∈ S)).image π'
        have hproj_card (d : G) (S : Finset G) (hS : ∀ s ∈ S, s - d ∈ H) :
            (S + subFinset L).card = (proj d S).card * Nat.card L := by
          let S' : Finset H := Finset.univ.filter (fun h : H => d + (h : G) ∈ S)
          have hcard_S' : (S' + subFinset L').card = (S'.image π').card * Nat.card L' :=
            card_add_subFinset_eq_mul_card_quotient S' L'
          have hinj : Function.Injective (fun h : H => d + (h : G)) :=
            fun h₁ h₂ heq => Subtype.ext (add_left_cancel heq)
          have himg : (S' + subFinset L').image (fun h : H => d + (h : G)) = S + subFinset L := by
            ext z
            simp only [Finset.mem_image, Finset.mem_add, mem_subFinset, S',
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, ⟨h₁, hh₁, h₂, hh₂, rfl⟩, rfl⟩
              exact ⟨d + h₁, hh₁, (h₂ : G), hh₂, by simp only [AddSubgroup.coe_add]; abel⟩
            · rintro ⟨s, hs, l, hl, rfl⟩
              refine ⟨⟨s - d, hS s hs⟩ + ⟨l, hL_lt.le hl⟩,
                ⟨⟨s - d, hS s hs⟩, by simpa using hs,
                 ⟨l, hL_lt.le hl⟩, hl, rfl⟩, ?_⟩
              simp only [AddSubgroup.coe_add]; abel
          rw [← himg, Finset.card_image_of_injective _ hinj, hcard_S', hcardL']
        let A₁' := proj a A₁
        let B₁' := proj b B₁
        let A₂' := proj b A₂
        let B₂' := proj a B₂
        let W' := proj c W
        have hA₁'_ne : A₁'.Nonempty := by
          obtain ⟨u, hu⟩ := hA₁_ne
          exact ⟨π' ⟨u - a, (Finset.mem_filter.mp hu).2⟩, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩)⟩
        have hB₁'_ne : B₁'.Nonempty := by
          obtain ⟨u, hu⟩ := hB₁_ne
          exact ⟨π' ⟨u - b, (Finset.mem_filter.mp hu).2⟩, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩)⟩
        have hA₂'_ne : A₂'.Nonempty := by
          obtain ⟨u, hu⟩ := hA₂_ne
          exact ⟨π' ⟨u - b, (Finset.mem_filter.mp hu).2⟩, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩)⟩
        have hB₂'_ne : B₂'.Nonempty := by
          obtain ⟨u, hu⟩ := hB₂_ne
          exact ⟨π' ⟨u - a, (Finset.mem_filter.mp hu).2⟩, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩)⟩
        have hW'_eq : W' = (A₁' + B₁') ∪ (A₂' + B₂') := by
          ext q
          simp only [W', A₁', B₁', A₂', B₂', proj, Finset.mem_union, Finset.mem_add,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h, hh, rfl⟩
            rcases Finset.mem_union.mp hh with h1 | h2
            · obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_add.mp h1
              left
              refine ⟨π' ⟨u - a, (Finset.mem_filter.mp hu).2⟩,
                ⟨⟨u - a, (Finset.mem_filter.mp hu).2⟩, by simpa using hu, rfl⟩,
                π' ⟨v - b, (Finset.mem_filter.mp hv).2⟩,
                ⟨⟨v - b, (Finset.mem_filter.mp hv).2⟩, by simpa using hv, rfl⟩, ?_⟩
              rw [← map_add]; congr 1; apply Subtype.ext
              have h1 : (h : G) = (u + v) - c := eq_sub_of_add_eq' heq.symm
              change (u - a) + (v - b) = (h : G)
              rw [h1]; simp only [c]; abel
            · obtain ⟨u, hu, v, hv, heq⟩ := Finset.mem_add.mp h2
              right
              refine ⟨π' ⟨u - b, (Finset.mem_filter.mp hu).2⟩,
                ⟨⟨u - b, (Finset.mem_filter.mp hu).2⟩, by simpa using hu, rfl⟩,
                π' ⟨v - a, (Finset.mem_filter.mp hv).2⟩,
                ⟨⟨v - a, (Finset.mem_filter.mp hv).2⟩, by simpa using hv, rfl⟩, ?_⟩
              rw [← map_add]; congr 1; apply Subtype.ext
              have h1 : (h : G) = (u + v) - c := eq_sub_of_add_eq' heq.symm
              change (u - b) + (v - a) = (h : G)
              rw [h1]; simp only [c]; abel
          · rintro (⟨_, ⟨h₁, hh₁, rfl⟩, _, ⟨h₂, hh₂, rfl⟩, rfl⟩ |
                    ⟨_, ⟨h₁, hh₁, rfl⟩, _, ⟨h₂, hh₂, rfl⟩, rfl⟩)
            · refine ⟨h₁ + h₂, Finset.mem_union_left _ ?_, map_add π' h₁ h₂⟩
              have heq : c + ((h₁ + h₂ : H) : G) = (a + h₁) + (b + h₂) := by
                simp only [c, AddSubgroup.coe_add]; abel
              rw [heq]; exact Finset.add_mem_add hh₁ hh₂
            · refine ⟨h₁ + h₂, Finset.mem_union_right _ ?_, map_add π' h₁ h₂⟩
              have heq : c + ((h₁ + h₂ : H) : G) = (b + h₁) + (a + h₂) := by
                simp only [c, AddSubgroup.coe_add]; abel
              rw [heq]; exact Finset.add_mem_add hh₁ hh₂
        have hW'_ne_univ : W' ≠ Finset.univ := by
          intro huniv
          have hW_card : W.card = Nat.card H := by
            have := hproj_card c W hWsubC
            change (W + subFinset L).card = W'.card * Nat.card L at this
            rw [add_subFinset_eq_self (le_rfl : L ≤ stab W), huniv, Finset.card_univ,
              hcardH'] at this
            exact this
          have hW_eq_C : W = c +ᵥ subFinset H := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro w hw
              exact Finset.mem_vadd_finset.mpr
                ⟨w - c, (mem_subFinset H).mpr (hWsubC w hw), by simp [vadd_eq_add]⟩
            · rw [Finset.card_vadd_finset, card_subFinset, hW_card]
          have : x_miss ∈ W := by
            rw [hW_eq_C, Finset.mem_vadd_finset]
            exact ⟨x_miss - c, (mem_subFinset H).mpr hx_miss_H, by simp [vadd_eq_add]⟩
          exact hx_miss_not (hWsubAB this)
        have hW'_stab : stab W' = ⊥ := by
          let W_H : Finset H := Finset.univ.filter (fun h : H => c + (h : G) ∈ W)
          have hL'_eq : L' = stab W_H := by
            ext h
            simp only [L', AddSubgroup.mem_comap, AddSubgroup.coe_subtype, L, mem_stab]
            constructor
            · intro hh
              ext w
              simp only [Finset.mem_vadd_finset, W_H, Finset.mem_filter, Finset.mem_univ,
                true_and, vadd_eq_add]
              constructor
              · rintro ⟨w₁, hw₁, rfl⟩
                rw [← hh, Finset.mem_vadd_finset]
                exact ⟨c + w₁, hw₁, by simp only [AddSubgroup.coe_add, vadd_eq_add]; abel⟩
              · intro hw
                have hw' : c + (w : G) ∈ (h : G) +ᵥ W := by rwa [hh]
                obtain ⟨z, hz, heq⟩ := Finset.mem_vadd_finset.mp hw'
                refine ⟨⟨z - c, hWsubC z hz⟩, by simpa using hz, ?_⟩
                apply Subtype.ext
                have := congrArg (· - c) heq
                simpa [vadd_eq_add, AddSubgroup.coe_add, sub_eq_add_neg, add_assoc, add_comm,
                  add_left_comm] using this
            · intro hh
              ext z
              simp only [Finset.mem_vadd_finset, vadd_eq_add]
              constructor
              · rintro ⟨w, hw, rfl⟩
                have hw' : ⟨w - c, hWsubC w hw⟩ ∈ W_H :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw⟩
                have hhw : h + ⟨w - c, hWsubC w hw⟩ ∈ W_H := by
                  rw [← hh, Finset.mem_vadd_finset]
                  exact ⟨⟨w - c, hWsubC w hw⟩, hw', rfl⟩
                have := (Finset.mem_filter.mp hhw).2
                simpa [AddSubgroup.coe_add, sub_eq_add_neg, add_assoc, add_comm,
                  add_left_comm] using this
              · intro hz
                have hz' : ⟨z - c, hWsubC z hz⟩ ∈ h +ᵥ W_H := by
                  rw [hh]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩
                obtain ⟨w, hw, heq⟩ := Finset.mem_vadd_finset.mp hz'
                refine ⟨c + (w : G), (Finset.mem_filter.mp hw).2, ?_⟩
                have hval : (h : G) + (w : G) = z - c := congrArg Subtype.val heq
                have := congrArg (· + c) hval
                simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
          have hbot_aux : ∀ (K₀ : AddSubgroup H) [DecidableEq (H ⧸ K₀)],
              K₀ = stab W_H → stab (W_H.image (QuotientAddGroup.mk' K₀)) = ⊥ := by
            intro K₀ _ hK₀; subst hK₀; exact stab_quotient_image_eq_bot W_H
          exact hbot_aux L' hL'_eq
        -- Apply ih_G in H' to (A₁', B₁') and (A₂', B₂').
        have hih1 := ih_G (Fintype.card H') hH'_lt_n H' rfl
          ((A₁' + B₁').card + A₁'.card) A₁' B₁' rfl hA₁'_ne hB₁'_ne
        have hih2 := ih_G (Fintype.card H') hH'_lt_n H' rfl
          ((A₂' + B₂').card + A₂'.card) A₂' B₂' rfl hA₂'_ne hB₂'_ne
        have hA₁'_le : A₁'.card ≤ (A₁' + subFinset (stab (A₁' + B₁'))).card :=
          Finset.card_le_card (subset_add_subFinset _ _)
        have hB₁'_le : B₁'.card ≤ (B₁' + subFinset (stab (A₁' + B₁'))).card :=
          Finset.card_le_card (subset_add_subFinset _ _)
        have hA₂'_le : A₂'.card ≤ (A₂' + subFinset (stab (A₂' + B₂'))).card :=
          Finset.card_le_card (subset_add_subFinset _ _)
        have hB₂'_le : B₂'.card ≤ (B₂' + subFinset (stab (A₂' + B₂'))).card :=
          Finset.card_le_card (subset_add_subFinset _ _)
        have hdisj_stab : stab (A₁' + B₁') ⊓ stab (A₂' + B₂') = ⊥ := by
          refine le_antisymm ?_ bot_le
          intro g ⟨hg1, hg2⟩
          rw [← hW'_stab, mem_stab, hW'_eq, Finset.vadd_finset_union,
            mem_stab.mp hg1, mem_stab.mp hg2]
        have hgrid := card_union_add_one_add_card_ge (A₁' + B₁') (A₂' + B₂')
          (stab (A₁' + B₁')) (stab (A₂' + B₂')) le_rfl le_rfl hdisj_stab
          (hW'_eq ▸ hW'_ne_univ)
        rw [← hW'_eq] at hgrid
        have hsum_H' : A₁'.card + B₁'.card + A₂'.card + B₂'.card ≤
            W'.card + 1 + Fintype.card H' := by omega
        -- Translate back to G by multiplying by Nat.card L.
        have hdiff := hdiff_two_cosets L hL_lt.le habH
        have hYa : Y.filter (fun u => u - a ∈ H) = A₁ ∪ B₂ := by
          ext u; simp only [Y, A₁, B₂, Finset.mem_filter, Finset.mem_union]; exact or_and_right
        have hYb : Y.filter (fun u => u - b ∈ H) = A₂ ∪ B₁ := by
          ext u; simp only [Y, A₂, B₁, Finset.mem_filter, Finset.mem_union]; exact or_and_right
        have hu1_eq : (A₁ ∪ B₂) + subFinset L = (A₁ + subFinset L) ∪ (B₂ + subFinset L) :=
          Finset.union_add
        have hu2_eq : (A₂ ∪ B₁) + subFinset L = (A₂ + subFinset L) ∪ (B₁ + subFinset L) :=
          Finset.union_add
        rw [hYa, hYb, hu1_eq, hu2_eq] at hdiff
        have hu1 := Finset.card_union_le (A₁ + subFinset L) (B₂ + subFinset L)
        have hu2 := Finset.card_union_le (A₂ + subFinset L) (B₁ + subFinset L)
        have hcA₁ := hproj_card a A₁ (fun u hu => (Finset.mem_filter.mp hu).2)
        have hcB₁ := hproj_card b B₁ (fun u hu => (Finset.mem_filter.mp hu).2)
        have hcA₂ := hproj_card b A₂ (fun u hu => (Finset.mem_filter.mp hu).2)
        have hcB₂ := hproj_card a B₂ (fun u hu => (Finset.mem_filter.mp hu).2)
        have hcW : W.card = W'.card * Nat.card L := by
          have := hproj_card c W hWsubC
          rwa [add_subFinset_eq_self (le_rfl : L ≤ stab W)] at this
        have hmul : (A₁ + subFinset L).card + (B₁ + subFinset L).card +
            (A₂ + subFinset L).card + (B₂ + subFinset L).card ≤
            W.card + Nat.card L + Nat.card H := by
          have h1 := Nat.mul_le_mul_right (Nat.card L) hsum_H'
          change (A₁ + subFinset L).card = A₁'.card * Nat.card L at hcA₁
          change (B₁ + subFinset L).card = B₁'.card * Nat.card L at hcB₁
          change (A₂ + subFinset L).card = A₂'.card * Nat.card L at hcA₂
          change (B₂ + subFinset L).card = B₂'.card * Nat.card L at hcB₂
          rw [hcA₁, hcB₁, hcA₂, hcB₂, hcW, ← hcardH']
          linarith
        have hfin_arith : ∀ (nh nw nl nd u1 u2 a1 b1 a2 b2 : ℕ),
            (nh - u1) + (nh - u2) ≤ nd →
            u1 ≤ a1 + b2 → u2 ≤ a2 + b1 →
            a1 + b1 + a2 + b2 ≤ nw + nl + nh →
            nh ≤ nw + nl + nd := by intros; omega
        exact hfin_arith (Nat.card H) W.card (Nat.card L)
          ((Y + subFinset H).card - (Y + subFinset L).card)
          ((A₁ + subFinset L) ∪ (B₂ + subFinset L)).card
          ((A₂ + subFinset L) ∪ (B₁ + subFinset L)).card
          (A₁ + subFinset L).card (B₁ + subFinset L).card
          (A₂ + subFinset L).card (B₂ + subFinset L).card
          hdiff hu1 hu2 hmul

/-- Iterated Kneser theorem: for `t ≥ 1` and nonempty `B : Finset G`, letting
`H = stab (t • B)`, we have
`t * (B + subFinset H).card ≤ (t • B).card + (t - 1) * Nat.card H`. -/
private theorem kneser_nsmul
    {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∀ (t : ℕ), 1 ≤ t → ∀ (B : Finset G), B.Nonempty →
      t * (B + subFinset (stab (t • B))).card ≤
        (t • B).card + (t - 1) * Nat.card (stab (t • B)) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ B hB
    by_cases ht0 : t = 0
    · subst ht0
      simp only [zero_add, one_nsmul, one_mul, Nat.sub_self, zero_mul, add_zero]
      rw [add_subFinset_eq_self le_rfl]
    · have ht1 : 1 ≤ t := by omega
      let H := stab ((t + 1) • B)
      have hsucc : (t + 1) • B = t • B + B := succ_nsmul B t
      have h2 := kneser_theorem (Fintype.card G) G rfl
        ((t • B + B).card + (t • B).card) (t • B) B rfl (hB.nsmul) hB
      rw [← hsucc] at h2
      let B' := B + subFinset H
      have hB'_ne : B'.Nonempty := hB.mono (subset_add_subFinset B H)
      have hB'_nsmul : ∀ k : ℕ, 1 ≤ k → k • B' = k • B + subFinset H := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk0 : k = 0
          · subst hk0; simp [B']
          · rw [succ_nsmul B' k, succ_nsmul B k, ihk (by omega)]
            ext x
            simp only [B', Finset.mem_add, mem_subFinset]
            constructor
            · rintro ⟨_, ⟨s, hs, h₁, hh₁, rfl⟩, _, ⟨b, hb, h₂, hh₂, rfl⟩, rfl⟩
              exact ⟨s + b, ⟨s, hs, b, hb, rfl⟩, h₁ + h₂, H.add_mem hh₁ hh₂, by abel⟩
            · rintro ⟨_, ⟨s, hs, b, hb, rfl⟩, h, hh, rfl⟩
              exact ⟨s + h, ⟨s, hs, h, hh, rfl⟩, b + 0, ⟨b, hb, 0, H.zero_mem, rfl⟩, by abel⟩
      have hB'_nsmul_t : t • B' = t • B + subFinset H := hB'_nsmul t ht1
      have hH_le : H ≤ stab (t • B') := by
        rw [hB'_nsmul_t]; exact le_stab_add_subFinset (t • B) H
      have hstab_le : stab (t • B') ≤ H := by
        intro g hg
        change g ∈ stab ((t + 1) • B)
        rw [mem_stab]
        have h1 : (t + 1) • B = (t • B') + B := by
          rw [hB'_nsmul_t, add_right_comm, ← succ_nsmul, add_subFinset_eq_self le_rfl]
        rw [h1, ← vadd_add_assoc, mem_stab.mp hg]
      have hstab_eq : stab (t • B') = H := le_antisymm hstab_le hH_le
      have hih_B' := ih ht1 B' hB'_ne
      rw [hstab_eq, hB'_nsmul_t] at hih_B'
      have hB'_add : B' + subFinset H = B + subFinset H := add_subFinset_idem B H
      rw [hB'_add] at hih_B'
      change (t • B + subFinset H).card + (B + subFinset H).card ≤
        ((t + 1) • B).card + Nat.card H at h2
      change (t + 1) * (B + subFinset H).card ≤ ((t + 1) • B).card + t * Nat.card H
      have hmul1 : (t + 1) * (B + subFinset H).card =
          t * (B + subFinset H).card + (B + subFinset H).card := by ring
      have hmul2 : t * Nat.card H = (t - 1) * Nat.card H + Nat.card H := by
        rw [← add_one_mul, Nat.sub_add_cancel ht1]
      omega

end Kneser

/-! ### Part 2: Residue-sum lower bound in `ZMod a` -/

section ResidueSum

/-- For a generating subset `B ⊆ ZMod a` with `0 ∈ B` and `B.card = k - 1`, if `a ≥ k + ℓ`
and `ℓ + 3 ≤ min h k`, then `∑ t ∈ range (h + 1), (t • B).card ≥ h * (k + ℓ) - ℓ`. -/
private theorem sum_card_nsmul_zmod_ge
    (h k ℓ a : ℕ) [NeZero a] (hℓ : ℓ + 3 ≤ min h k) (ha : k + ℓ ≤ a)
    (B : Finset (ZMod a)) (h0 : (0 : ZMod a) ∈ B) (hBcard : B.card = k - 1)
    (hgen : AddSubgroup.closure (B : Set (ZMod a)) = ⊤) :
    h * (k + ℓ) - ℓ ≤ ∑ t ∈ Finset.range (h + 1), (t • B).card := by
  classical
  have hh3 : ℓ + 3 ≤ h := hℓ.trans (min_le_left h k)
  have hk3 : ℓ + 3 ≤ k := hℓ.trans (min_le_right h k)
  have hBne : B.Nonempty := ⟨0, h0⟩
  -- For any t ≥ 1 with t • B ≠ univ, its stabilizer H is proper, so B + H has ≥ 2 cosets of H.
  have hproper_bound (t : ℕ) (ht : 1 ≤ t) (hne : t • B ≠ Finset.univ) :
      ∃ c s : ℕ, 2 ≤ c ∧ 1 ≤ s ∧ k - 1 ≤ c * s ∧
        (t * (c - 1) + 1) * s ≤ (t • B).card ∧ (t • B).card + s ≤ a := by
    let H := stab (t • B)
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      apply hne
      ext x
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨y, hy⟩ := hBne.nsmul (n := t)
      have hmem : x - y ∈ H := by rw [htop]; trivial
      rw [← (mem_stab.mp hmem), Finset.mem_vadd_finset]
      exact ⟨y, hy, by simp [vadd_eq_add]⟩
    have hB_not_sub : ¬ (B : Set (ZMod a)) ⊆ H := by
      intro hsub
      have hcl : AddSubgroup.closure (B : Set (ZMod a)) ≤ H :=
        (AddSubgroup.closure_le H).mpr hsub
      rw [hgen] at hcl
      exact hH_ne_top (top_le_iff.mp hcl)
    let c := (B.image (QuotientAddGroup.mk' H)).card
    let s := Nat.card H
    have hs_pos : 1 ≤ s := Nat.card_pos
    have hc_ge2 : 2 ≤ c := by
      obtain ⟨b, hbB, hbH⟩ := Set.not_subset.mp hB_not_sub
      have h0_mem : QuotientAddGroup.mk' H 0 ∈ B.image (QuotientAddGroup.mk' H) :=
        Finset.mem_image_of_mem _ h0
      have hb_mem : QuotientAddGroup.mk' H b ∈ B.image (QuotientAddGroup.mk' H) :=
        Finset.mem_image_of_mem _ hbB
      have hne_q : QuotientAddGroup.mk' H 0 ≠ QuotientAddGroup.mk' H b := fun heq =>
        hbH ((QuotientAddGroup.eq_zero_iff b).mp heq.symm)
      exact Finset.one_lt_card.mpr ⟨_, h0_mem, _, hb_mem, hne_q⟩
    have hBH_card : (B + subFinset H).card = c * s :=
      card_add_subFinset_eq_mul_card_quotient B H
    have hcs_ge : k - 1 ≤ c * s := by
      rw [← hBcard, ← hBH_card]
      exact Finset.card_le_card (subset_add_subFinset B H)
    have hkn := kneser_nsmul t ht B hBne
    change t * (B + subFinset H).card ≤ (t • B).card + (t - 1) * s at hkn
    rw [hBH_card] at hkn
    have hlow : (t * (c - 1) + 1) * s ≤ (t • B).card := by
      have heq : (t * (c - 1) + 1) * s + (t - 1) * s = t * (c * s) := by
        zify [ht, (by omega : 1 ≤ c)]
        ring
      omega
    have hup : (t • B).card + s ≤ a := by
      have htB_eq : (t • B).card = ((t • B).image (QuotientAddGroup.mk' H)).card * s :=
        card_eq_card_quotient_mul_of_le_stab (le_rfl : H ≤ stab (t • B))
      have ha_eq : a = Fintype.card (ZMod a ⧸ H) * s := by
        have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
        simpa [ZMod.card, Nat.card_eq_fintype_card, s] using hlag
      have hlt_q : ((t • B).image (QuotientAddGroup.mk' H)).card < Fintype.card (ZMod a ⧸ H) := by
        by_contra hge
        push Not at hge
        have huniv : (t • B).card = a := by
          have h1 : (t • B).card ≤ a := by
            simpa [ZMod.card] using Finset.card_le_univ (t • B)
          have h2 : a ≤ (t • B).card := by
            calc a = Fintype.card (ZMod a ⧸ H) * s := ha_eq
              _ ≤ ((t • B).image (QuotientAddGroup.mk' H)).card * s := Nat.mul_le_mul_right s hge
              _ = (t • B).card := htB_eq.symm
          omega
        exact hne (Finset.eq_univ_of_card (t • B) (by simpa [ZMod.card] using huniv))
      have hle_q : ((t • B).image (QuotientAddGroup.mk' H)).card + 1 ≤
          Fintype.card (ZMod a ⧸ H) := hlt_q
      have hmul := Nat.mul_le_mul_right s hle_q
      rw [add_one_mul, ← htB_eq, ← ha_eq] at hmul
      exact hmul
    exact ⟨c, s, hc_ge2, hs_pos, hcs_ge, hlow, hup⟩
  -- For every t ≥ 3, (t • B).card ≥ min a (2 * (k - 1)).
  have hge3 (t : ℕ) (ht : 3 ≤ t) : min a (2 * (k - 1)) ≤ (t • B).card := by
    by_cases huniv : t • B = Finset.univ
    · rw [huniv, Finset.card_univ, ZMod.card]; exact min_le_left _ _
    · obtain ⟨c, s, hc2, hs1, hcs, hlow, _⟩ := hproper_bound t (by omega) huniv
      have h3c : 2 * c ≤ t * (c - 1) + 1 := by
        have h1 : 3 * (c - 1) ≤ t * (c - 1) := Nat.mul_le_mul_right (c - 1) ht
        omega
      have hmul : 2 * (c * s) ≤ (t * (c - 1) + 1) * s := by
        calc 2 * (c * s) = (2 * c) * s := by ring
          _ ≤ (t * (c - 1) + 1) * s := Nat.mul_le_mul_right s h3c
      exact (min_le_right _ _).trans (by omega)
  -- Split off t = 0, t = 1, t = 2 from ∑ t ∈ range (h + 1), (t • B).card.
  have h0_card : (0 • B).card = 1 := by simp
  have h1_card : (1 • B).card = k - 1 := by simpa using hBcard
  have hsum_split :
      ∑ t ∈ Finset.range (h + 1), (t • B).card =
        1 + (k - 1) + (2 • B).card + ∑ t ∈ Finset.Ico 3 (h + 1), (t • B).card := by
    have hsplit1 : Finset.range (h + 1) = Finset.range 3 ∪ Finset.Ico 3 (h + 1) := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range 3) (Finset.Ico 3 (h + 1)) := by
      refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2; omega
    rw [hsplit1, Finset.sum_union hdisj1]
    have hr3 : ∑ t ∈ Finset.range 3, (t • B).card = 1 + (k - 1) + (2 • B).card := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, h0_card, h1_card]
    rw [hr3]
  have hIco_card : (Finset.Ico 3 (h + 1)).card = h - 2 := by
    rw [Nat.card_Ico]; omega
  -- Split into Case A: (2 • B).card ≥ k + ℓ, and Case B: (2 • B).card < k + ℓ.
  by_cases h2ge : k + ℓ ≤ (2 • B).card
  · have htail : (h - 2) * (k + ℓ) ≤ ∑ t ∈ Finset.Ico 3 (h + 1), (t • B).card := by
      have hle : ∀ t ∈ Finset.Ico 3 (h + 1), k + ℓ ≤ (t • B).card := fun t ht => by
        have h3 := hge3 t (Finset.mem_Ico.mp ht).1
        have hmin : k + ℓ ≤ min a (2 * (k - 1)) := le_min ha (by omega)
        exact hmin.trans h3
      calc (h - 2) * (k + ℓ) = ∑ _t ∈ Finset.Ico 3 (h + 1), (k + ℓ) := by
            rw [Finset.sum_const, hIco_card, smul_eq_mul]
        _ ≤ ∑ t ∈ Finset.Ico 3 (h + 1), (t • B).card := Finset.sum_le_sum hle
    rw [hsum_split]
    have hmul : (h - 2) * (k + ℓ) + (k + ℓ) + (k + ℓ) = h * (k + ℓ) := by
      have : (h - 2) + 1 + 1 = h := by omega
      calc (h - 2) * (k + ℓ) + (k + ℓ) + (k + ℓ) = ((h - 2) + 1 + 1) * (k + ℓ) := by ring
        _ = h * (k + ℓ) := by rw [this]
    omega
  · -- Case B: (2 • B).card < k + ℓ ≤ a, so 2 • B ≠ univ.
    push Not at h2ge
    have h2ne : 2 • B ≠ Finset.univ := by
      intro huniv
      have : (2 • B).card = a := by rw [huniv, Finset.card_univ, ZMod.card]
      omega
    obtain ⟨c, s, hc2, hs1, hcs, hlow2, hup2⟩ := hproper_bound 2 (by omega) h2ne
    -- From hlow2 and hup2: 2 * (2 • B).card ≥ 3 * (k - 1) and a ≥ 2 * (k - 1).
    have h2_bound : 3 * (k - 1) ≤ 2 * (2 • B).card := by
      have h1 : 3 * c ≤ 2 * (2 * (c - 1) + 1) := by omega
      have h2 : 3 * (c * s) ≤ 2 * ((2 * (c - 1) + 1) * s) := by nlinarith
      omega
    have ha_ge : 2 * (k - 1) ≤ a := by
      have h1 : 2 * c ≤ (2 * (c - 1) + 1) + 1 := by omega
      have h2 : 2 * (c * s) ≤ (2 * (c - 1) + 1) * s + s := by nlinarith
      omega
    have htail : (h - 2) * (2 * (k - 1)) ≤ ∑ t ∈ Finset.Ico 3 (h + 1), (t • B).card := by
      have hle : ∀ t ∈ Finset.Ico 3 (h + 1), 2 * (k - 1) ≤ (t • B).card := fun t ht => by
        have h3 := hge3 t (Finset.mem_Ico.mp ht).1
        have hmin : 2 * (k - 1) ≤ min a (2 * (k - 1)) := le_min ha_ge le_rfl
        exact hmin.trans h3
      calc (h - 2) * (2 * (k - 1)) = ∑ _t ∈ Finset.Ico 3 (h + 1), (2 * (k - 1)) := by
            rw [Finset.sum_const, hIco_card, smul_eq_mul]
        _ ≤ ∑ t ∈ Finset.Ico 3 (h + 1), (t • B).card := Finset.sum_le_sum hle
    rw [hsum_split]
    -- Pure arithmetic: 2 * (k + |2B| + (h - 2)*(2k - 2)) ≥ 2 * (h*(k + ℓ) - ℓ).
    have hle_l : ℓ ≤ h * (k + ℓ) := by nlinarith
    have h2_le_h : 2 ≤ h := by omega
    have h1_le_k : 1 ≤ k := by omega
    zify [h2_le_h, h1_le_k, hle_l] at h2_bound htail ⊢
    nlinarith

end ResidueSum

/-! ### Part 3: Gap theorem for normalized `Finset ℕ` -/

section NormalizedNat

/-- If `E.gcd id = 1`, then the image of `E` in `ZMod a` generates `ZMod a`. -/
private lemma closure_zmod_eq_top_of_gcd_eq_one
    (a : ℕ) [NeZero a] (E : Finset ℕ) (hgcd : E.gcd id = 1) :
    AddSubgroup.closure
      ((E.image (Nat.cast : ℕ → ZMod a) : Finset (ZMod a)) : Set (ZMod a)) = ⊤ := by
  -- Show by induction on Finset ℕ that (S.gcd id : ZMod a) ∈ closure (S.image Nat.cast).
  have hmem_gcd : ∀ S : Finset ℕ,
      ((S.gcd id : ℕ) : ZMod a) ∈
        AddSubgroup.closure
          ((S.image (Nat.cast : ℕ → ZMod a) : Finset (ZMod a)) : Set (ZMod a)) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.gcd_empty, Nat.cast_zero]
      exact AddSubgroup.zero_mem _
    | @insert x S hx ih =>
      rw [Finset.gcd_insert]
      let H := AddSubgroup.closure
        (((insert x S).image (Nat.cast : ℕ → ZMod a) : Finset (ZMod a)) : Set (ZMod a))
      have hx_mem : (x : ZMod a) ∈ H :=
        AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_insert_self x S)))
      have hS_mem : ((S.gcd id : ℕ) : ZMod a) ∈ H := by
        have hmono : AddSubgroup.closure
            ((S.image (Nat.cast : ℕ → ZMod a) : Finset (ZMod a)) : Set (ZMod a)) ≤ H :=
          AddSubgroup.closure_mono (Finset.coe_subset.mpr
            (Finset.image_subset_image (Finset.subset_insert x S)))
        exact hmono ih
      -- Bezout identity: gcd x (S.gcd id) = x * gcdA + (S.gcd id) * gcdB in ℤ.
      have hbez : ((Nat.gcd x (S.gcd id) : ℕ) : ℤ) =
          (x : ℤ) * Nat.gcdA x (S.gcd id) + ((S.gcd id : ℕ) : ℤ) * Nat.gcdB x (S.gcd id) :=
        Nat.gcd_eq_gcd_ab x (S.gcd id)
      have hcast := congrArg (Int.cast : ℤ → ZMod a) hbez
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at hcast
      change ((Nat.gcd x (S.gcd id) : ℕ) : ZMod a) ∈ H
      rw [hcast]
      have h1 : (x : ZMod a) * (Nat.gcdA x (S.gcd id) : ZMod a) =
          (Nat.gcdA x (S.gcd id)) • (x : ZMod a) := by
        rw [zsmul_eq_mul, mul_comm]
      have h2 : ((S.gcd id : ℕ) : ZMod a) * (Nat.gcdB x (S.gcd id) : ZMod a) =
          (Nat.gcdB x (S.gcd id)) • ((S.gcd id : ℕ) : ZMod a) := by
        rw [zsmul_eq_mul, mul_comm]
      rw [h1, h2]
      exact H.add_mem (H.zsmul_mem hx_mem _) (H.zsmul_mem hS_mem _)
  have h1 : (1 : ZMod a) ∈
      AddSubgroup.closure ((E.image (Nat.cast : ℕ → ZMod a) : Finset (ZMod a)) : Set (ZMod a)) := by
    have := hmem_gcd E
    rwa [hgcd, Nat.cast_one] at this
  refine top_le_iff.mp fun z _ => ?_
  have hz : z = (z.val : ℕ) • (1 : ZMod a) := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hz]
  exact AddSubgroup.nsmul_mem _ h1 z.val

/-- Residue-class counting lower bound: if `0 ∈ E`, `a ∈ E`, `0 < a`, and
`B = E.image (Nat.cast : ℕ → ZMod a)`, then
`∑ t ∈ range (h + 1), (t • B).card ≤ (h • E).card`. -/
private lemma sum_card_nsmul_mod_le_card_nsmul
    (h a : ℕ) (ha_pos : 0 < a) (E : Finset ℕ) (h0 : 0 ∈ E) (ha : a ∈ E) :
    ∑ t ∈ Finset.range (h + 1), (t • E.image (Nat.cast : ℕ → ZMod a)).card ≤ (h • E).card := by
  classical
  let f : ℕ →+ ZMod a := Nat.castAddMonoidHom (ZMod a)
  let B : Finset (ZMod a) := E.image f
  have h0B : (0 : ZMod a) ∈ B := Finset.mem_image.mpr ⟨0, h0, map_zero f⟩
  have hnsmul_img (t : ℕ) : t • B = (t • E).image f := (Finset.image_nsmul f E t).symm
  have hmono_B : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → t₁ • B ⊆ t₂ • B := by
    intro t₁ t₂ hle
    have hdiff : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_of_le hle).symm
    rw [hdiff, add_nsmul]
    intro x hx
    have h0' : (0 : ZMod a) ∈ (t₂ - t₁) • B := by
      simpa [nsmul_zero] using Finset.nsmul_mem_nsmul h0B (n := t₂ - t₁)
    simpa [add_zero] using Finset.add_mem_add hx h0'
  -- For each r ∈ h • B, let τ r be the least t ≤ h with r ∈ t • B.
  let τ (r : ZMod a) : ℕ :=
    if hr : r ∈ h • B then
      Nat.find (⟨h, hr⟩ : ∃ t, r ∈ t • B)
    else h + 1
  have hτ_le (r : ZMod a) (hr : r ∈ h • B) : τ r ≤ h := by
    simp only [τ, dite_eq_left hr]
    exact Nat.find_min' _ hr
  have hτ_mem (r : ZMod a) (hr : r ∈ h • B) : r ∈ (τ r) • B := by
    simp only [τ, dite_eq_left hr]
    exact Nat.find_spec (⟨h, hr⟩ : ∃ t, r ∈ t • B)
  have hτ_iff (r : ZMod a) (hr : r ∈ h • B) (t : ℕ) : r ∈ t • B ↔ τ r ≤ t := by
    constructor
    · intro ht
      simp only [τ, dite_eq_left hr]
      exact Nat.find_min' _ ht
    · intro hle
      exact hmono_B hle (hτ_mem r hr)
  -- Helper: j * a ∈ m • E whenever j ≤ m (since 0, a ∈ E).
  have hmul_mem_nsmul (m j : ℕ) (hjm : j ≤ m) : j * a ∈ m • E := by
    have h1 : j * a ∈ j • E := by
      simpa [smul_eq_mul] using Finset.nsmul_mem_nsmul ha (n := j)
    have h2 : 0 ∈ (m - j) • E := by
      simpa [nsmul_zero] using Finset.nsmul_mem_nsmul h0 (n := m - j)
    have hm : m = j + (m - j) := (Nat.add_sub_of_le hjm).symm
    rw [hm, add_nsmul]
    simpa [add_zero] using Finset.add_mem_add h1 h2
  -- For each r ∈ h • B, the fiber (h • E).filter (fun y => f y = r) has size ≥ h + 1 - τ r.
  have hfiber (r : ZMod a) (hr : r ∈ h • B) :
      h + 1 - τ r ≤ ((h • E).filter (fun y => f y = r)).card := by
    have hr_img : r ∈ ((τ r) • E).image f := by
      rw [← hnsmul_img]; exact hτ_mem r hr
    obtain ⟨x₀, hx₀, hfx₀⟩ := Finset.mem_image.mp hr_img
    let g : ℕ → ℕ := fun j => x₀ + j * a
    have hg_inj : Function.Injective g := fun j₁ j₂ heq => by
      have : j₁ * a = j₂ * a := add_left_cancel heq
      exact Nat.eq_of_mul_eq_mul_right ha_pos this
    have hg_sub : (Finset.range (h + 1 - τ r)).image g ⊆
        (h • E).filter (fun y => f y = r) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj_le : j ≤ h - τ r := by
        have := Finset.mem_range.mp hj
        have := hτ_le r hr
        omega
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have hh_eq : h = τ r + (h - τ r) := (Nat.add_sub_of_le (hτ_le r hr)).symm
        rw [hh_eq, add_nsmul]
        exact Finset.add_mem_add hx₀ (hmul_mem_nsmul (h - τ r) j hj_le)
      · change ((x₀ + j * a : ℕ) : ZMod a) = r
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
        exact hfx₀
    calc h + 1 - τ r = (Finset.range (h + 1 - τ r)).card := (Finset.card_range _).symm
      _ = ((Finset.range (h + 1 - τ r)).image g).card :=
            (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ ((h • E).filter (fun y => f y = r)).card := Finset.card_le_card hg_sub
  -- Double-count: ∑ t ∈ range (h + 1), |t • B| = ∑ r ∈ h • B, (h + 1 - τ r).
  have hdouble :
      ∑ t ∈ Finset.range (h + 1), (t • B).card = ∑ r ∈ h • B, (h + 1 - τ r) := by
    have h1 : ∀ t ∈ Finset.range (h + 1),
        (t • B).card = ∑ r ∈ h • B, if r ∈ t • B then 1 else 0 := by
      intro t ht
      have hsub : t • B ⊆ h • B := hmono_B (by have := Finset.mem_range.mp ht; omega)
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h2 : ∑ t ∈ Finset.range (h + 1), (if r ∈ t • B then 1 else 0) =
        ((Finset.range (h + 1)).filter (fun t => τ r ≤ t)).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun t _ => by simp [hτ_iff r hr t]
    rw [h2]
    have hfilt : (Finset.range (h + 1)).filter (fun t => τ r ≤ t) =
        Finset.Ico (τ r) (h + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
    rw [hfilt, Nat.card_Ico]
  -- Combine via disjoint fibers of f on h • E.
  have hpart : ∑ r ∈ h • B, ((h • E).filter (fun y => f y = r)).card = (h • E).card := by
    rw [hnsmul_img]
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (h • E) ((h • E).image f) f
    rw [h1]
    have h2 : (h • E).filter (fun x => f x ∈ (h • E).image f) = h • E :=
      Finset.filter_true_of_mem fun x hx => Finset.mem_image_of_mem f hx
    rw [h2]
  calc ∑ t ∈ Finset.range (h + 1), (t • E.image (Nat.cast : ℕ → ZMod a)).card
      = ∑ t ∈ Finset.range (h + 1), (t • B).card := rfl
    _ = ∑ r ∈ h • B, (h + 1 - τ r) := hdouble
    _ ≤ ∑ r ∈ h • B, ((h • E).filter (fun y => f y = r)).card :=
          Finset.sum_le_sum fun r hr => hfiber r hr
    _ = (h • E).card := hpart

/-- Gap theorem for a normalized `Finset ℕ` with `0 ∈ E`, `E.card = k`, `E.gcd id = 1`. -/
private theorem card_nsmul_notMem_Icc_nat
    (h k ℓ : ℕ) (hℓ : ℓ + 3 ≤ min h k) (E : Finset ℕ)
    (h0 : 0 ∈ E) (hE : E.card = k) (hgcd : E.gcd id = 1) :
    (h • E).card ∉
      Set.Icc (h * k - h + 1 + ℓ * h + 1) (h * k - h + 1 + ℓ * h + (h - 2 - ℓ)) := by
  have hh3 : ℓ + 3 ≤ h := hℓ.trans (min_le_left h k)
  have hk3 : ℓ + 3 ≤ k := hℓ.trans (min_le_right h k)
  have hEne : E.Nonempty := ⟨0, h0⟩
  let a := E.max' hEne
  have ha_mem : a ∈ E := E.max'_mem hEne
  have ha_ge : ∀ x ∈ E, x ≤ a := fun x hx => E.le_max' x hx
  by_cases ha_le : a ≤ k + ℓ - 1
  · -- Case 1: a ≤ k + ℓ - 1, so h • E ⊆ range (h * a + 1).
    have hsub : h • E ⊆ Finset.range (h * a + 1) := by
      intro y hy
      rw [Finset.mem_range]
      obtain ⟨f, rfl⟩ := Finset.mem_nsmul.mp hy
      have hle_sum : (List.ofFn fun i : Fin h => (f i : ℕ)).sum ≤ h * a := by
        have h1 := List.sum_le_length_nsmul (List.ofFn fun i : Fin h => (f i : ℕ)) a
          (List.forall_mem_ofFn_iff.mpr fun i => ha_ge _ (f i).2)
        simpa [List.length_ofFn, smul_eq_mul] using h1
      omega
    have hcard_le : (h • E).card ≤ h * (k + ℓ - 1) + 1 := by
      calc (h • E).card ≤ (Finset.range (h * a + 1)).card := Finset.card_le_card hsub
        _ = h * a + 1 := Finset.card_range _
        _ ≤ h * (k + ℓ - 1) + 1 := by nlinarith
    rintro ⟨hlo, _⟩
    have hmul_eq : h * (k + ℓ - 1) + 1 = h * k - h + 1 + ℓ * h := by
      have hhk : h ≤ h * k := by
        calc h = h * 1 := (Nat.mul_one h).symm
          _ ≤ h * k := Nat.mul_le_mul_left h (by omega)
      zify [hhk, (by omega : 1 ≤ k + ℓ)]
      ring
    omega
  · -- Case 2: a ≥ k + ℓ.
    push Not at ha_le
    have ha_ge_kl : k + ℓ ≤ a := by omega
    have ha_pos : 0 < a := by omega
    have : NeZero a := ⟨by omega⟩
    let B : Finset (ZMod a) := E.image (Nat.cast : ℕ → ZMod a)
    have h0B : (0 : ZMod a) ∈ B := Finset.mem_image.mpr ⟨0, h0, Nat.cast_zero⟩
    have hB_eq : B = (E.erase a).image (Nat.cast : ℕ → ZMod a) := by
      ext z
      simp only [B, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxa : x = a
        · subst hxa
          refine ⟨0, ⟨by omega, h0⟩, ?_⟩
          simp
        · exact ⟨x, ⟨hxa, hx⟩, rfl⟩
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    have hB_card : B.card = k - 1 := by
      rw [hB_eq, Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem ha_mem, hE]
      · intro x hx y hy hxy
        have hxlt : x < a := lt_of_le_of_ne (ha_ge x (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx)
        have hylt : y < a := lt_of_le_of_ne (ha_ge y (Finset.mem_of_mem_erase hy))
          (Finset.ne_of_mem_erase hy)
        have h1 := congrArg ZMod.val hxy
        rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at h1
    have hgen : AddSubgroup.closure (B : Set (ZMod a)) = ⊤ :=
      closure_zmod_eq_top_of_gcd_eq_one a E hgcd
    have hlow1 := sum_card_nsmul_zmod_ge h k ℓ a hℓ ha_ge_kl B h0B hB_card hgen
    have hlow2 := sum_card_nsmul_mod_le_card_nsmul h a ha_pos E h0 ha_mem
    rintro ⟨_, hhi⟩
    have hhi_eq : h * k - h + 1 + ℓ * h + (h - 2 - ℓ) + 1 = h * (k + ℓ) - ℓ := by
      have hhk : h ≤ h * k := by
        calc h = h * 1 := (Nat.mul_one h).symm
          _ ≤ h * k := Nat.mul_le_mul_left h (by omega)
      have hle_ℓ : ℓ ≤ h * (k + ℓ) := by nlinarith
      have h2l : 2 + ℓ ≤ h := by omega
      have hsub2 : h - 2 - ℓ = h - (2 + ℓ) := by omega
      rw [hsub2]
      zify [hhk, hle_ℓ, h2l]
      ring
    have hlow2' : ∑ t ∈ Finset.range (h + 1), (t • B).card ≤ (h • E).card := hlow2
    omega

end NormalizedNat

/-! ### Part 4: Reduction from torsion-free abelian groups to normalized `Finset ℕ` -/

section Reduction

/-- Base-`N` encoding `(Fin r → ℤ) →+ ℤ` is injective on vectors whose coordinates have
`natAbs < N` (in particular, if `∑ N^i * v i = 0` and `(v i).natAbs < N`, then `v = 0`). -/
private lemma base_encoding_eq_zero_of_natAbs_lt (N : ℕ) (hN : 1 ≤ N) :
    ∀ (r : ℕ) (v : Fin r → ℤ),
      (∀ i, (v i).natAbs < N) →
      (∑ i : Fin r, (N : ℤ) ^ (i : ℕ) * v i = 0) →
      ∀ i, v i = 0 := by
  intro r
  induction r with
  | zero => intro v _ _ i; exact Fin.elim0 i
  | succ r ih =>
    intro v hlt hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ] at hsum
    have hmul_sum :
        ∑ i : Fin r, (N : ℤ) ^ ((i : ℕ) + 1) * v i.succ =
          (N : ℤ) * ∑ i : Fin r, (N : ℤ) ^ (i : ℕ) * v i.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', mul_assoc]
    rw [hmul_sum] at hsum
    have hdvd : (N : ℤ) ∣ v 0 := by
      refine ⟨-(∑ i : Fin r, (N : ℤ) ^ (i : ℕ) * v i.succ), ?_⟩
      linarith
    have hv0 : v 0 = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have hlt0 : (v 0).natAbs < N := hlt 0
      by_contra hne
      have hqne : q ≠ 0 := fun h0 => hne (by simp [hq, h0])
      have hqpos : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hqne
      have habs : (v 0).natAbs = N * q.natAbs := by
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : N ≤ (v 0).natAbs := by nlinarith
      omega
    rw [hv0, zero_add] at hsum
    have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum' : ∑ i : Fin r, (N : ℤ) ^ (i : ℕ) * v i.succ = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hN0
    have htail := ih (fun i => v i.succ) (fun i => hlt i.succ) hsum'
    intro i
    refine Fin.cases hv0 htail i

/-- Every finite set `A` of size `k ≥ 3` in a torsion-free abelian group has a normalized
model `E : Finset ℕ` with `0 ∈ E`, `E.card = k`, `E.gcd id = 1`, and
`(h • E).card = (h • A).card`. -/
private lemma exists_normalized_nat_model
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    (h k : ℕ) (hh : 1 ≤ h) (hk : 3 ≤ k) (A : Finset G) (hA : A.card = k) :
    ∃ E : Finset ℕ, 0 ∈ E ∧ E.card = k ∧ E.gcd id = 1 ∧ (h • E).card = (h • A).card := by
  classical
  let : HasUniqueDiv G := IsAddTorsionFree.hasUniqueDiv
  -- Step 1: Pass to the finitely generated free ℤ-module M = span ℤ A ≃ (Fin r → ℤ).
  let M := Submodule.span ℤ (A : Set G)
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  let e : M →+ (Fin r → ℤ) :=
    { toFun := fun x i => b.repr x i
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have he_inj : Function.Injective e := fun x y hxy => by
    apply b.repr.injective
    ext i
    exact congrFun hxy i
  let A_M : Finset M := A.subtype (· ∈ M)
  have hAM_img : A_M.image M.subtype = A := by
    change A_M.image (Function.Embedding.subtype _) = A
    rw [← Finset.map_eq_image]
    exact Finset.subtype_map_of_mem fun _ ha => Submodule.subset_span ha
  have hAM_card : A_M.card = k := by
    have hinj : Function.Injective M.subtype := Subtype.val_injective
    rwa [← hAM_img, Finset.card_image_of_injective _ hinj] at hA
  have hAM_nsmul : (h • A_M).card = (h • A).card := by
    have hinj : Function.Injective M.subtype := Subtype.val_injective
    rw [← hAM_img, ← Finset.image_nsmul, Finset.card_image_of_injective _ hinj]
  let B : Finset (Fin r → ℤ) := A_M.image e
  have hB_card : B.card = k := by
    rw [Finset.card_image_of_injective _ he_inj, hAM_card]
  have hB_nsmul : (h • B).card = (h • A).card := by
    rw [← Finset.image_nsmul, Finset.card_image_of_injective _ he_inj, hAM_nsmul]
  -- Step 2: Compress B : Finset (Fin r → ℤ) into ℤ via a base-N Freiman h-isomorphism.
  let bound : ℕ := B.sup (fun v => Finset.univ.sup (fun i => (v i).natAbs))
  let N : ℕ := 2 * h * bound + 1
  have hN_pos : 1 ≤ N := by omega
  let φ : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ i : Fin r, (N : ℤ) ^ (i : ℕ) * v i
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  have hB_bound (v : Fin r → ℤ) (hv : v ∈ B) (i : Fin r) : (v i).natAbs ≤ bound :=
    (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun w => Finset.univ.sup (fun j => (w j).natAbs)) hv)
  have hhB_bound (w : Fin r → ℤ) (hw : w ∈ h • B) (i : Fin r) : (w i).natAbs ≤ h * bound := by
    obtain ⟨f, rfl⟩ := Finset.mem_nsmul.mp hw
    have hsum_apply :
        (List.ofFn fun j : Fin h => (f j : Fin r → ℤ)).sum i =
          (List.ofFn fun j : Fin h => (f j : Fin r → ℤ) i).sum := by
      have : ∀ (L : List (Fin r → ℤ)), L.sum i = (L.map (fun v => v i)).sum := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih => simp [ih]
      rw [this, List.map_ofFn]; rfl
    rw [hsum_apply]
    have habs_list : ∀ (L : List ℤ), L.sum.natAbs ≤ (L.map Int.natAbs).sum := by
      intro L; induction L with
      | nil => simp
      | cons x xs ih =>
        calc (x + xs.sum).natAbs ≤ x.natAbs + xs.sum.natAbs := Int.natAbs_add_le x xs.sum
          _ ≤ x.natAbs + (xs.map Int.natAbs).sum := Nat.add_le_add_left ih _
    calc ((List.ofFn fun j : Fin h => (f j : Fin r → ℤ) i).sum).natAbs
        ≤ ((List.ofFn fun j : Fin h => (f j : Fin r → ℤ) i).map Int.natAbs).sum := habs_list _
      _ = (List.ofFn fun j : Fin h => ((f j : Fin r → ℤ) i).natAbs).sum := by
            rw [List.map_ofFn]; rfl
      _ ≤ h * bound := by
            have h1 := List.sum_le_length_nsmul
              (List.ofFn fun j : Fin h => ((f j : Fin r → ℤ) i).natAbs) bound
              (List.forall_mem_ofFn_iff.mpr fun j => hB_bound _ (f j).2 i)
            simpa [List.length_ofFn, smul_eq_mul] using h1
  have hφ_inj_B : Set.InjOn φ (B : Set (Fin r → ℤ)) := by
    intro x hx y hy hxy
    have hdiff : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hlt (i : Fin r) : ((x - y) i).natAbs < N := by
      have h1 := hB_bound x hx i
      have h2 := hB_bound y hy i
      have h3 : (x i - y i).natAbs ≤ (x i).natAbs + (y i).natAbs := Int.natAbs_sub_le (x i) (y i)
      have h4 : 2 * bound ≤ 2 * h * bound := by nlinarith
      change (x i - y i).natAbs < 2 * h * bound + 1
      omega
    have hzero := base_encoding_eq_zero_of_natAbs_lt N hN_pos r (x - y) hlt hdiff
    ext i
    exact sub_eq_zero.mp (hzero i)
  have hφ_inj_hB : Set.InjOn φ ((h • B : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) := by
    intro x hx y hy hxy
    have hdiff : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hlt (i : Fin r) : ((x - y) i).natAbs < N := by
      have h1 := hhB_bound x hx i
      have h2 := hhB_bound y hy i
      have h3 : (x i - y i).natAbs ≤ (x i).natAbs + (y i).natAbs := Int.natAbs_sub_le (x i) (y i)
      have h4 : 2 * h * bound = h * bound + h * bound := by ring
      change (x i - y i).natAbs < 2 * h * bound + 1
      omega
    have hzero := base_encoding_eq_zero_of_natAbs_lt N hN_pos r (x - y) hlt hdiff
    ext i
    exact sub_eq_zero.mp (hzero i)
  let C : Finset ℤ := B.image φ
  have hC_card : C.card = k := by
    rw [Finset.card_image_of_injOn hφ_inj_B, hB_card]
  have hC_nsmul : (h • C).card = (h • A).card := by
    rw [← Finset.image_nsmul, Finset.card_image_of_injOn hφ_inj_hB, hB_nsmul]
  -- Step 3: Translate C : Finset ℤ by -min' to D : Finset ℕ with 0 ∈ D.
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℤ := C.min' hC_ne
  let D : Finset ℕ := C.image (fun x => (x - m).toNat)
  have hD_img : D.image (Nat.cast : ℕ → ℤ) = (-m) +ᵥ C := by
    ext z
    simp only [D, Finset.mem_image, Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hge : 0 ≤ x - m := sub_nonneg.mpr (C.min'_le x hx)
      exact ⟨x, hx, by rw [Int.toNat_of_nonneg hge]; abel⟩
    · rintro ⟨x, hx, rfl⟩
      have hge : 0 ≤ x - m := sub_nonneg.mpr (C.min'_le x hx)
      exact ⟨(x - m).toNat, ⟨x, hx, rfl⟩, by rw [Int.toNat_of_nonneg hge]; abel⟩
  have h0D : 0 ∈ D := Finset.mem_image.mpr ⟨m, C.min'_mem hC_ne, by simp⟩
  have hD_card : D.card = k := by
    have h1 := Finset.card_image_of_injective D (Nat.cast_injective (R := ℤ))
    rw [hD_img, Finset.card_vadd_finset, hC_card] at h1
    exact h1.symm
  have hD_nsmul : (h • D).card = (h • A).card := by
    let fZ : ℕ →+ ℤ := Nat.castAddMonoidHom ℤ
    have hD_img' : D.image fZ = (-m) +ᵥ C := hD_img
    have h1 : (h • D).image fZ = h • ((-m) +ᵥ C) := by
      rw [Finset.image_nsmul, hD_img']
    have h2 : ∀ n : ℕ, n • ((-m) +ᵥ C) = (n • (-m)) +ᵥ (n • C) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [succ_nsmul, succ_nsmul, succ_nsmul, ihn, add_vadd, vadd_add_assoc, add_vadd_comm]
    have hfZ_inj : Function.Injective fZ := Nat.cast_injective
    have h3 : (h • D).card = ((h • D).image fZ).card :=
      (Finset.card_image_of_injective _ hfZ_inj).symm
    rw [h3, h1, h2 h, Finset.card_vadd_finset, hC_nsmul]
  -- Step 4: Divide D by g = D.gcd id to get E : Finset ℕ with E.gcd id = 1.
  let g : ℕ := D.gcd id
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    obtain ⟨x, hxD, hx0⟩ : ∃ x ∈ D, x ≠ 0 := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
      by_cases hx0 : x = 0
      · exact ⟨y, hy, fun hy0 => hxy (hx0.trans hy0.symm)⟩
      · exact ⟨x, hx, hx0⟩
    have hdvd : g ∣ x := Finset.gcd_dvd hxD
    rw [hg0, zero_dvd_iff] at hdvd
    exact hx0 hdvd
  let E : Finset ℕ := D.image (· / g)
  let mulg : ℕ →+ ℕ :=
    { toFun := fun n => n * g
      map_zero' := zero_mul g
      map_add' := fun x y => add_mul x y g }
  have hmulg_inj : Function.Injective mulg := fun x y hxy =>
    Nat.eq_of_mul_eq_mul_right hg_pos hxy
  have hE_img : E.image mulg = D := by
    ext x
    simp only [E, Finset.mem_image, mulg, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      have hdvd : g ∣ d := Finset.gcd_dvd hd
      rwa [Nat.div_mul_cancel hdvd]
    · intro hx
      have hdvd : g ∣ x := Finset.gcd_dvd hx
      exact ⟨x / g, ⟨x, hx, rfl⟩, Nat.div_mul_cancel hdvd⟩
  have h0E : 0 ∈ E := Finset.mem_image.mpr ⟨0, h0D, Nat.zero_div g⟩
  have hE_card : E.card = k := by
    have h1 := Finset.card_image_of_injective E hmulg_inj
    rw [hE_img, hD_card] at h1
    exact h1.symm
  have hE_nsmul : (h • E).card = (h • A).card := by
    have h1 : (h • E).card = ((h • E).image mulg).card :=
      (Finset.card_image_of_injective _ hmulg_inj).symm
    rw [h1, Finset.image_nsmul, hE_img, hD_nsmul]
  have hE_gcd : E.gcd id = 1 := by
    have hdvd1 : E.gcd id * g ∣ D.gcd id := by
      refine Finset.dvd_gcd fun d hd => ?_
      have hmem : d / g ∈ E := Finset.mem_image_of_mem _ hd
      have h1 : E.gcd id ∣ d / g := Finset.gcd_dvd hmem
      have h2 := mul_dvd_mul_right h1 g
      have hdvd : g ∣ d := Finset.gcd_dvd hd
      simpa [id, Nat.div_mul_cancel hdvd] using h2
    have hle : E.gcd id * g ≤ g := Nat.le_of_dvd hg_pos hdvd1
    have hpos : 0 < E.gcd id := by
      by_contra h0
      have he0 : E.gcd id = 0 := by omega
      obtain ⟨x, hxE, hx0⟩ : ∃ x ∈ E, x ≠ 0 := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
        by_cases hx0 : x = 0
        · exact ⟨y, hy, fun hy0 => hxy (hx0.trans hy0.symm)⟩
        · exact ⟨x, hx, hx0⟩
      have hdvd : E.gcd id ∣ x := Finset.gcd_dvd hxE
      rw [he0, zero_dvd_iff] at hdvd
      exact hx0 hdvd
    nlinarith
  exact ⟨E, h0E, hE_card, hE_gcd, hE_nsmul⟩

end Reduction

end SumsetSetsOfSizeKComplete

@[expose] public section

/-- **Rajagopal's family of missing sumset sizes.** Let $G$ be a torsion-free additive
commutative group and let $h$, $k$ and $\ell$ be natural numbers with $\ell + 3 \le \min(h, k)$.
For every $k$-element set $A \subseteq G$, the $h$-fold sumset $hA$ (the set of sums of $h$
elements of $A$) does not satisfy
$hk - h + 2 + \ell h \le |hA| \le hk - h + 1 + \ell h + (h - 2 - \ell)$.

Equivalently, writing $R_G(h, k)$ for the set of sizes $|hA|$ of $k$-element sets
$A \subseteq G$, $R_G(h, k)$ misses the interval
$[hk - h + 2 + \ell h, hk - h + 1 + \ell h + (h - 2 - \ell)]$ for each
$0 \le \ell \le \min(h, k) - 3$, stated here one $\ell$ at a time. The journal statement does
not name the group; torsion-freeness is the setting of Theorem 4 and Corollary 1, which this
generalizes ($\ell = 0$ is Theorem 4, here also for $k = 3$).

Source: Vincent Schinina, *On the Sumset of Sets of Size k*, INTEGERS 26 (2026),
Article A31, Theorem 6 (`integers-2026-A31-thm-6`, journal version; credited to Rajagopal,
Theorem 1.3). -/
public theorem card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree
    {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    (h k ℓ : ℕ) (hℓ : ℓ + 3 ≤ min h k) (A : Finset G) (hA : A.card = k) :
    (h • A).card ∉
      Set.Icc (h * k - h + 1 + ℓ * h + 1) (h * k - h + 1 + ℓ * h + (h - 2 - ℓ)) := by
  have hh1 : 1 ≤ h := by
    have := hℓ.trans (min_le_left h k); omega
  have hk3 : 3 ≤ k := by
    have := hℓ.trans (min_le_right h k); omega
  obtain ⟨E, h0, hE, hgcd, hcard⟩ :=
    SumsetSetsOfSizeKComplete.exists_normalized_nat_model h k hh1 hk3 A hA
  rw [← hcard]
  exact SumsetSetsOfSizeKComplete.card_nsmul_notMem_Icc_nat h k ℓ hℓ E h0 hE hgcd

end

end MetaMathlibExt
