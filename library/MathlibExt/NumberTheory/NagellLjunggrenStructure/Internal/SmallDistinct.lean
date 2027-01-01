/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPackingBound
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset NumberField InfinitePlace
open scoped ComplexConjugate

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

variable {r l X : ℕ}

private lemma all_chords (hl : l.Prime) :
    ∏ w ∈ primitiveRoots l ℂ, ‖1 - w‖ = (l : ℝ) := by
  have : Fact l.Prime := ⟨hl⟩
  have hp := Polynomial.eval_one_cyclotomic_prime (R := ℂ) (p := l)
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots
    (Complex.isPrimitiveRoot_exp l hl.ne_zero)] at hp
  change Polynomial.evalRingHom (1 : ℂ) _ = _ at hp
  rw [map_prod] at hp
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hp
  rw [← norm_prod, hp, Complex.norm_natCast]

private lemma chord_subset (hl : l.Prime) (hr : Odd r) (hrl : r < l) (ω : ℕ → ℂ)
    (hω : ∀ i ∈ Icc 1 (r / 2), ω i ^ l = 1) (hne : ∀ i ∈ Icc 1 (r / 2), ω i ≠ 1)
    (hinj : Set.InjOn ω ↑(Icc 1 (r / 2)))
    (hinv : ∀ i ∈ Icc 1 (r / 2), ∀ j ∈ Icc 1 (r / 2), ω i * ω j ≠ 1) :
    (l : ℝ) ≤ 2 ^ (l - r) * ∏ i ∈ Icc 1 (r / 2), ‖1 - ω i‖ ^ 2 := by
  classical
  let I := Icc 1 (r / 2)
  let ν i := (ω i)⁻¹
  let S := I.image ω ∪ I.image ν
  let P := primitiveRoots l ℂ
  have hw (i) (hi : i ∈ I) : IsPrimitiveRoot (ω i) l :=
    isPrimitiveRoot_of_mem_nthRootsFinset hl ((Polynomial.mem_nthRootsFinset hl.pos _).mpr
      (hω i hi)) (hne i hi)
  have hinj' : Set.InjOn ν ↑I := fun _ h₁ _ h₂ he => hinj h₁ h₂ (inv_inj.mp he)
  have hdis : Disjoint (I.image ω) (I.image ν) := by
    rw [disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw₁
    obtain ⟨j, hj, he⟩ := mem_image.mp hw₂
    apply hinv i hi j hj
    rw [← he]
    exact inv_mul_cancel₀ ((hw j hj).ne_zero hl.ne_zero)
  have hsub : S ⊆ P := by
    intro w h
    apply (mem_primitiveRoots hl.pos).mpr
    rcases mem_union.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact hw i hi
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (hw i hi).inv
  have hcard : (P \ S).card = l - r := by
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint hdis, card_image_iff.mpr hinj,
      card_image_iff.mpr hinj']
    unfold P I
    rw [(Complex.isPrimitiveRoot_exp l hl.ne_zero).card_primitiveRoots, Nat.totient_prime hl,
      Nat.card_Icc]
    obtain ⟨b, hb⟩ := hr
    omega
  have hrest : ∏ w ∈ P \ S, ‖1 - w‖ ≤ (2 : ℝ) ^ (l - r) := by
    rw [← hcard, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w hw' => ?_
    have hp := (mem_primitiveRoots hl.pos).mp (mem_sdiff.mp hw').1
    exact (norm_sub_le _ _).trans_eq (by rw [norm_one, hp.norm'_eq_one hl.ne_zero,
      one_add_one_eq_two])
  have hs : ∏ w ∈ S, ‖1 - w‖ = ∏ i ∈ I, ‖1 - ω i‖ ^ 2 := by
    rw [prod_union hdis, prod_image hinj, prod_image hinj', ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have he : 1 - ν i = conj (1 - ω i) := by
      rw [map_sub, map_one, ← Complex.inv_eq_conj ((hw i hi).norm'_eq_one hl.ne_zero)]
    rw [he, Complex.norm_conj, sq]
  rw [← hs, ← all_chords hl, ← prod_sdiff hsub]
  exact mul_le_mul_of_nonneg_right hrest (prod_nonneg fun _ _ => norm_nonneg _)

private lemma chord_near {u w : ℂ} (hl : 5 ≤ l) (hx : 256 ≤ X) (hw : w ^ l = 1)
    (hne : w ≠ 1) (hu : ‖u - w‖ ≤ 21 / (10 * (l : ℝ) * X)) :
    99 / 100 * ‖1 - w‖ ≤ ‖1 - u‖ := by
  have hl' : (0 : ℝ) < l := by positivity
  have hx' : (256 : ℝ) ≤ X := by exact_mod_cast hx
  have hsmall : 21 / (10 * (l : ℝ) * X) ≤ (28 / (5 * l)) / 100 := by
    field_simp
    linarith
  have hd := (hu.trans hsmall).trans (div_le_div_of_nonneg_right (chord hl hw hne)
    (by norm_num))
  have ht := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) u w
  linarith

private lemma chord_product (hr23 : r ≤ 23) (hl : 5 ≤ l) (hx : 256 ≤ X) (ω u : ℕ → ℂ)
    (hω : ∀ i ∈ Icc 1 (r / 2), ω i ^ l = 1 ∧ ‖u i - ω i‖ ≤ 21 / (10 * (l : ℝ) * X))
    (hne : ∀ i ∈ Icc 1 (r / 2), ω i ≠ 1) :
    ∏ i ∈ Icc 1 (r / 2), ‖1 - ω i‖ ^ 2 ≤ 2 * ∏ i ∈ Icc 1 (r / 2), ‖1 - u i‖ ^ 2 := by
  let I := Icc 1 (r / 2)
  have hh : 1 / 2 ≤ ((99 / 100 : ℝ) ^ 2) ^ I.card := by
    refine le_trans (b := ((99 / 100 : ℝ) ^ 2) ^ 11) (by norm_num) ?_
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold I
    rw [Nat.card_Icc]
    omega
  have h : (1 / 2 : ℝ) * (∏ i ∈ I, ‖1 - ω i‖ ^ 2) ≤ ∏ i ∈ I, ‖1 - u i‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hh (prod_nonneg fun i _ => sq_nonneg _)).trans ?_
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) ?_
    intro i hi
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (chord_near hl hx (hω i hi).1 (hne i hi) (hω i hi).2) _
  linarith only [h]

variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {r} ℚ L] {ζ U : L}

private lemma automorphisms (hr : r.Prime) (hz : IsPrimitiveRoot ζ r) :
    ∃ σ : ℕ → L ≃ₐ[ℚ] L, ∀ i ∈ Icc 1 (r / 2), σ i ζ = ζ ^ i := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have h (i) (hi : i ∈ Icc 1 (r / 2)) : ∃ σ : L ≃ₐ[ℚ] L, σ ζ = ζ ^ i := by
    obtain ⟨_, _⟩ := mem_Icc.mp hi
    have hi' : i < r := by omega
    have hcop := (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hi')).symm
    have hir := Polynomial.cyclotomic.irreducible_rat hr.pos
    refine ⟨(IsCyclotomicExtension.autEquivPow L hir).symm (ZMod.unitOfCoprime i hcop), ?_⟩
    rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L hir _ hz.pow_eq_one,
      MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi']
  choose! σ hσ using h
  exact ⟨σ, hσ⟩

omit [IsCyclotomicExtension {r} ℚ L] in
private lemma power_family_of_aut (σ : ℕ → L ≃ₐ[ℚ] L)
    (hσ : ∀ i ∈ Icc 1 (r / 2), σ i ζ = ζ ^ i)
    (hu : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) :
    ∀ i ∈ Icc 1 (r / 2), σ i U ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹) := by
  intro i hi
  rw [← map_pow, hu, map_div₀, map_sub, map_sub, map_natCast, map_inv₀, hσ i hi]

public lemma power_family (hr : r.Prime) (hz : IsPrimitiveRoot ζ r)
    (hu : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) :
    ∃ V : ℕ → L, ∀ i ∈ Icc 1 (r / 2), V i ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹) := by
  obtain ⟨σ, hσ⟩ := automorphisms hr hz
  exact ⟨fun i => σ i U, power_family_of_aut σ hσ hu⟩

private lemma places_norm (hr : r.Prime) (hr7 : 7 ≤ r) (hz : IsPrimitiveRoot ζ r)
    (φ : L →+* ℂ) (σ : ℕ → L ≃ₐ[ℚ] L) (hσ : ∀ i ∈ Icc 1 (r / 2), σ i ζ = ζ ^ i) (U : L) :
    ∏ i ∈ Icc 1 (r / 2), ‖1 - φ (σ i U)‖ ^ 2 = (↑|Algebra.norm ℚ (1 - U)| : ℝ) := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  have : IsTotallyComplex L := IsCyclotomicExtension.Rat.isTotallyComplex (n := r) L (by omega)
  let I := Icc 1 (r / 2)
  let ψ (i : ℕ) := φ.comp (σ i).toRingHom
  let v (i : ℕ) := InfinitePlace.mk (ψ i)
  have hz' : IsPrimitiveRoot (φ ζ) r := hz.map_of_injective φ.injective
  have he (i) (hi : i ∈ I) : ψ i ζ = φ ζ ^ i := by
    change φ (σ i ζ) = _
    rw [hσ i hi, map_pow]
  have hinj : Set.InjOn v ↑I := by
    intro i hi j hj hij
    obtain ⟨b, hb⟩ := hr.odd_of_ne_two (by omega)
    have hi' := mem_Icc.mp (show i ∈ I from hi)
    have hj' := mem_Icc.mp (show j ∈ I from hj)
    rcases (mk_eq_iff.mp hij) with h | h
    · exact hz'.pow_inj (by omega) (by omega) ((he i hi).symm.trans (by rw [h, he j hj]))
    have heq := DFunLike.congr_fun h ζ
    rw [ComplexEmbedding.conjugate_coe_eq, he i hi, he j hj,
      ← Complex.inv_eq_conj (by rw [norm_pow, hz'.norm'_eq_one hr.ne_zero, one_pow])] at heq
    have hpow : φ ζ ^ (i + j) = 1 := by
      rw [pow_add, ← heq, mul_inv_cancel₀ (pow_ne_zero _ (hz'.ne_zero hr.ne_zero))]
    exact (hz'.pow_ne_one_of_pos_of_lt (by omega : i + j ≠ 0) (by omega) hpow).elim
  have hall : I.image v = univ := by
    apply eq_univ_of_card
    have hdim := IsTotallyComplex.finrank L
    rw [IsCyclotomicExtension.Rat.finrank r L, Nat.totient_prime hr] at hdim
    rw [card_image_iff.mpr hinj, card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero]
    unfold I
    rw [Nat.card_Icc]
    obtain ⟨b, hb⟩ := hr.odd_of_ne_two (by omega)
    omega
  rw [← prod_eq_abs_norm, ← hall, prod_image hinj]
  refine prod_congr rfl fun i _ => ?_
  rw [IsTotallyComplex.mult_eq]
  change _ = ‖φ (σ i (1 - U))‖ ^ 2
  rw [map_sub, map_one, map_sub, map_one]

public theorem distinct_phases {r X W c l : ℕ} (hr : r.Prime) (hr7 : 7 ≤ r) (hr23 : r ≤ 23)
    (hx : 256 ≤ X) (hw : 1 ≤ W) (hc : c = 1 ∨ c = r) (hl : l.Prime) (hrl : r < l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {r} ℚ L] {ζ U : L} (hz : IsPrimitiveRoot ζ r)
    (hu : U ^ l = ((X : L) - ζ) / ((X : L) - ζ⁻¹)) :
    (1 ≤ (W : ℝ) ^ 2 * (42 / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3)) ∨
    (l : ℝ) ≤ 2 ^ (l - r + 1) * (↑|Algebra.norm ℚ (1 - U)| : ℝ) := by
  obtain ⟨σ, hσ⟩ := automorphisms hr hz
  let φ : L →+* ℂ := Classical.arbitrary _
  let V i := σ i U
  have hV := power_family_of_aut σ hσ hu
  obtain ⟨ω, hω⟩ := choose_phases hr hx hl.pos hz φ V hV
  refine or_iff_not_imp_left.mpr ?_
  intro hnot
  have hcol := mt (fun h => (pack_collision hr (by omega) hx hw hc hl (by omega) he hz φ V hV
    ω hω h).1) hnot
  push Not at hcol
  obtain ⟨hne, hinj, hinv⟩ := hcol
  have hsub := chord_subset hl (hr.odd_of_ne_two (by omega)) hrl ω (fun i hi => (hω i hi).1) hne
    (fun i hi j hj hij => by_contra fun ne => hinj i hi j hj ne hij) hinv
  have hb := chord_product hr23 (by omega : 5 ≤ l) hx ω (fun i => φ (σ i U)) hω hne
  rw [places_norm hr hr7 hz φ σ hσ U] at hb
  rw [pow_succ, mul_assoc]
  exact hsub.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
