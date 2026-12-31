/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.FunctionField.Multiplicity

/-!
# Translations by large irreducibles

A monic representative of a unit class can avoid all irreducibles of bounded degree
and have degree divisible by a prescribed positive integer.
-/

open Polynomial Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {F : Type*} [Field F] {m : F[X]}

private lemma unit_coprime {f : F[X]} (h : IsUnit (AdjoinRoot.mk m f)) : IsCoprime f m := by
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (g := m) (↑h.unit⁻¹ : AdjoinRoot m)
  have he : AdjoinRoot.mk m (g * f) = AdjoinRoot.mk m 1 := by
    rw [map_mul, hg, map_one]
    exact h.unit.inv_mul
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_eq_mk.mp he
  exact ⟨g, -b, by rw [neg_mul, ← sub_eq_add_neg, mul_comm b, ← hb]; ring⟩

private lemma large_representative [Finite F] (hm : m.Monic) (u : (AdjoinRoot m)ˣ)
    (N r : ℕ) (hr : 0 < r) :
    ∃ f : F[X], f.Monic ∧ AdjoinRoot.mk m f = u ∧ r ∣ f.natDegree ∧
      ∀ P : F[X], Monic P → Irreducible P → P ∣ f → N < P.natDegree := by
  classical
  let := Fintype.ofFinite F
  let S := ((range (N + 1)).biUnion (fixedDegreeMonic F)).filter fun P =>
    Irreducible P ∧ ¬ P ∣ m
  let H := ∏ P ∈ S, P
  have hmH : H.Monic := monic_prod_of_monic _ _ fun P hP => by
    obtain ⟨_, _, ht⟩ := mem_biUnion.mp (mem_filter.mp hP).1
    exact (mem_fixedDegreeMonic.mp ht).1
  have hcop : IsCoprime H m := IsCoprime.prod_left fun P hP =>
    (mem_filter.mp hP).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hP).2.2
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (g := m) u.val
  let t := 1 + a * H * (g - 1)
  have ht : AdjoinRoot.mk m t = u := by
    have ha := congrArg (AdjoinRoot.mk m) hab
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at ha
    simp only [t, map_add, map_one, map_mul, map_sub, hg, ha, one_mul, add_sub_cancel]
  let D := r * ((m * H).natDegree + t.natDegree + 1)
  have hD : (m * H).natDegree + t.natDegree + 1 ≤ D := Nat.le_mul_of_pos_left _ hr
  let L := m * H * X ^ (D - (m * H).natDegree)
  have hL : L.Monic := (hm.mul hmH).mul (monic_X_pow _)
  have hdeg : L.natDegree = D := by
    rw [show L = _ from rfl, natDegree_mul (hm.mul hmH).ne_zero (monic_X_pow _).ne_zero,
      natDegree_X_pow, Nat.add_sub_of_le (by omega)]
  have hlt : t.natDegree < L.natDegree := by omega
  have hf : AdjoinRoot.mk m (L + t) = u := by
    simp only [L, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, ht]
  refine ⟨L + t, hL.add_of_left (degree_lt_degree hlt), hf, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdeg]
    exact dvd_mul_right _ _
  intro P hp hi hpf
  by_contra! hd
  have hn : ¬ P ∣ m := hi.coprime_iff_not_dvd.mp
    ((unit_coprime (hf.symm ▸ u.isUnit)).of_isCoprime_of_dvd_left hpf)
  have hS : P ∈ S := mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨P.natDegree, mem_range.mpr (by omega), mem_fixedDegreeMonic.mpr ⟨hp, rfl⟩⟩, hi, hn⟩
  have hPH : P ∣ H := dvd_prod_of_mem _ hS
  have hPL : P ∣ L := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPH _) _
  have hpt := (dvd_add_right hPL).mp hpf
  have hpt' : P ∣ a * H * (g - 1) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPH _) _
  exact hi.not_isUnit (isUnit_of_dvd_one ((dvd_add_left hpt').mp hpt))

private lemma replace_factors (Q : AdjoinRoot m → Prop) (v : AdjoinRoot m) (N : ℕ)
    (step : ∀ P : F[X], Monic P → Irreducible P → N < P.natDegree →
      ∀ x, Q (x * AdjoinRoot.mk m P) → Q (x * v ^ P.natDegree))
    (f : F[X]) (hf : f.Monic)
    (hlarge : ∀ P : F[X], Monic P → Irreducible P → P ∣ f → N < P.natDegree) :
    ∀ x, Q (x * AdjoinRoot.mk m f) → Q (x * v ^ f.natDegree) := by
  by_cases hu : IsUnit f
  · simp [hf.eq_one_of_isUnit hu]
  obtain ⟨P, hp, hi, g, he⟩ := exists_monic_irreducible_factor f hu
  have hg := hp.of_mul_monic_left (he ▸ hf : (P * g).Monic)
  have hdeg := natDegree_mul hp.ne_zero hg.ne_zero
  rw [he] at hlarge ⊢
  intro x hx
  rw [map_mul, mul_comm (AdjoinRoot.mk m P), ← mul_assoc] at hx
  have hs := step P hp hi (hlarge P hp hi (dvd_mul_right _ _)) _ hx
  rw [mul_right_comm] at hs
  rw [hdeg, pow_add, ← mul_assoc]
  exact replace_factors Q v N step g hg
    (fun p a b c => hlarge p a b (dvd_mul_of_dvd_right c _)) _ hs
termination_by f.natDegree
decreasing_by rw [he, hdeg]; exact Nat.lt_add_of_pos_left hi.natDegree_pos

/-- Let `m` be monic over a finite field and `v` a unit modulo `m`. Suppose that a property
of residue classes holds at one and is preserved when a monic irreducible factor `P` of
degree greater than `N` is replaced by `v ^ P.natDegree`. Then it holds on every unit. -/
public theorem all_units_of_prime_translates [Finite F] (hm : m.Monic)
    (v : (AdjoinRoot m)ˣ) (Q : AdjoinRoot m → Prop) (h1 : Q 1) (N : ℕ)
    (step : ∀ P : F[X], Monic P → Irreducible P → N < P.natDegree →
      ∀ x, Q (x * AdjoinRoot.mk m P) → Q (x * (v : AdjoinRoot m) ^ P.natDegree))
    (u : (AdjoinRoot m)ˣ) : Q u := by
  let := hm.finite_adjoinRoot
  let := Module.finite_of_finite F (M := AdjoinRoot m)
  obtain ⟨f, hf, hfu, hfd, hfl⟩ := large_representative hm u⁻¹ N
    (Nat.card (AdjoinRoot m)ˣ) Nat.card_pos
  have hx : Q ((u : AdjoinRoot m) * AdjoinRoot.mk m f) := by
    rw [hfu, Units.mul_inv]; exact h1
  have hs := replace_factors Q v N step f hf hfl _ hx
  have hp : v ^ f.natDegree = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_natCard v).trans hfd)
  rwa [← Units.val_pow_eq_pow_val, hp, Units.val_one, mul_one] at hs

end MetaMathlibExt.PolynomialCharacter
