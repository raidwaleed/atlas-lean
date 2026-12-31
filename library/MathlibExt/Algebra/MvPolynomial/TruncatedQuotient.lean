/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_MvPolynomial_finite_and_natCard_quotient_truncatedDieudonneRelations_le_pow.lean`
and
`P2M/Sol/S_MvPolynomial_finite_and_natCard_quotient_truncatedDieudonneRelations_le_pow.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Quotient.Index

@[expose] public section

open MvPolynomial

/-- The three relations `xy - p`, `y ^ n` and `x ^ b - x ^ a` in
`ℤ[x, y]`, with the two variables indexed by `Bool`. -/
public noncomputable def truncatedDieudonneRelations (p n a b : ℕ) :
    Set (MvPolynomial Bool ℤ) :=
  {X true * X false - C (p : ℤ), X false ^ n, X true ^ b - X true ^ a}

/-- The relation set consists exactly of the three displayed polynomials. -/
public theorem truncatedDieudonneRelations_eq (p n a b : ℕ) :
    truncatedDieudonneRelations p n a b =
      {X true * X false - C (p : ℤ), X false ^ n,
        X true ^ b - X true ^ a} :=
  rfl

noncomputable section

namespace TruncatedDieudonneCount


private abbrev I (p n a b : ℕ) : Ideal (MvPolynomial Bool ℤ) :=
  Ideal.span (truncatedDieudonneRelations p n a b)

private abbrev E (p n a b : ℕ) : Type := MvPolynomial Bool ℤ ⧸ I p n a b

variable {p n a b : ℕ}

private abbrev mk : MvPolynomial Bool ℤ →+* E p n a b := Ideal.Quotient.mk (I p n a b)

private abbrev u : E p n a b := mk (X true)
private abbrev v : E p n a b := mk (X false)

/-- If the difference `x - y` is one of the three relations for `p`, `n`, `a` and `b`, then `x` and
`y` have the same class in the quotient. -/
private theorem mk_eq_mk {x y : MvPolynomial Bool ℤ}
    (h : x - y ∈ truncatedDieudonneRelations p n a b) : (mk x : E p n a b) = mk y :=
  Ideal.Quotient.eq.2 (Ideal.subset_span h)

private theorem u_mul_v : (u : E p n a b) * v = (p : E p n a b) := by
  rw [← map_mul, mk_eq_mk (y := C (p : ℤ)) (by simp [truncatedDieudonneRelations])]
  simp

private theorem v_pow_n : (v : E p n a b) ^ n = 0 := by
  simpa using mk_eq_mk (p := p) (n := n) (a := a) (b := b) (x := X false ^ n)
    (y := 0) (by simp [truncatedDieudonneRelations])

private theorem u_pow_b : (u : E p n a b) ^ b = u ^ a := by
  simpa using mk_eq_mk (p := p) (n := n) (a := a) (b := b) (x := X true ^ b)
    (y := X true ^ a) (by simp [truncatedDieudonneRelations])

/-- Let `0 < p` and `a < b`, and let `f` be a surjective ring homomorphism from `ℤ[x, y]`
(with `x = X true` and `y = X false`) to a commutative ring `A` in which `p = 0`, with `f y = 0`
and `f x ^ b = f x ^ a`. Then `A` is finite, of cardinality at most `p ^ b`: the powers `f x ^ i`
with `i < b` span `A` over `ℤ`. -/
private theorem finite_and_card_of_surjective {A : Type*} [CommRing A]
    (f : MvPolynomial Bool ℤ →+* A) (hf : Function.Surjective f) (hp : 0 < p) (hab : a < b)
    (hpA : (p : A) = 0) (hy : f (X false) = 0) (hx : f (X true) ^ b = f (X true) ^ a) :
    Finite A ∧ Nat.card A ≤ p ^ b := by
  classical
  let s := (Finset.range b).image fun i => f (X true) ^ i
  have hmem {i : ℕ} (hi : i < b) : f (X true) ^ i ∈ Submodule.span ℤ (s : Set A) :=
    Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  have hmul (z : A) (hz : z ∈ Submodule.span ℤ (s : Set A)) :
      z * f (X true) ∈ Submodule.span ℤ (s : Set A) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      rw [← pow_succ]
      obtain h | h := (Nat.add_one_le_iff.2 (Finset.mem_range.1 hi)).lt_or_eq
      · exact hmem h
      · rw [h, hx]
        exact hmem hab
    | zero => simp
    | add y z _ _ hy hz => simpa only [add_mul] using add_mem hy hz
    | smul c z _ hz => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c hz
  have hs : Submodule.span ℤ (s : Set A) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨P, rfl⟩ := hf z
    induction P using MvPolynomial.induction_on with
    | C z => simpa using Submodule.smul_mem _ z (hmem (i := 0) (by omega))
    | add P Q hP hQ => simpa only [map_add] using add_mem (hP trivial) (hQ trivial)
    | mul_X P t hP =>
      cases t
      · simp [hy]
      · simpa only [map_mul] using hmul _ (hP trivial)
  have hbot : Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ A) = ⊥ := by
    rw [Submodule.ideal_span_singleton_smul, eq_bot_iff]
    rintro _ ⟨z, _, rfl⟩
    simp [hpA]
  have hcard : (Ideal.span {(p : ℤ)}).toAddSubgroup.index = p :=
    (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
  have : NeZero p := ⟨hp.ne'⟩
  have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Finite.of_equiv _ (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  have hfin := Submodule.finite_quotient_smul (Ideal.span {(p : ℤ)}) ⟨s, hs⟩
  have hle := Submodule.index_smul_le (Ideal.span {(p : ℤ)}) s hs
  rw [hbot] at hfin hle
  refine ⟨Finite.of_equiv _ (Submodule.quotEquivOfEqBot (⊥ : Submodule ℤ A) rfl).toEquiv, ?_⟩
  simp only [Submodule.bot_toAddSubgroup, AddSubgroup.index_bot, Submodule.top_toAddSubgroup,
    AddSubgroup.index_top, mul_one, hcard] at hle
  exact hle.trans (Nat.pow_le_pow_right hp
    (Finset.card_image_le.trans_eq (Finset.card_range b)))

private theorem finite_and_card_E (hp : 0 < p) (hab : a < b) :
    Finite (E p n a b) ∧ Nat.card (E p n a b) ≤ p ^ (n * b) := by
  let q := Ideal.Quotient.mk (Ideal.span {(v : E p n a b)})
  have hv : (v : E p n a b) ∈ Ideal.span {(v : E p n a b)} := Ideal.mem_span_singleton_self _
  have hq : q (p : E p n a b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (u_mul_v (p := p) ▸ Ideal.mul_mem_left _ u hv)
  have hu : q u ^ b = q u ^ a := by simpa only [map_pow] using congrArg q u_pow_b
  obtain ⟨_, hcard⟩ := finite_and_card_of_surjective
    (A := E p n a b ⧸ Ideal.span {(v : E p n a b)}) (q.comp mk)
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective) hp hab
    ((map_natCast q p).symm.trans hq) (Ideal.Quotient.eq_zero_iff_mem.2 hv) hu
  have hfin := Ideal.finite_quotient_pow (Submodule.fg_span_singleton (v : E p n a b)) n
  have hle := Ideal.index_pow_le {(v : E p n a b)} (by rw [Finset.coe_singleton]) n
  rw [Ideal.span_singleton_pow, v_pow_n, Ideal.span_singleton_zero] at hfin hle
  refine ⟨Finite.of_equiv _ (RingEquiv.quotientBot _).toEquiv, ?_⟩
  simp only [Submodule.bot_toAddSubgroup, AddSubgroup.index_bot, Finset.card_singleton, one_pow,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
  rw [mul_comm, pow_mul]
  exact hle.trans (Nat.pow_le_pow_left hcard n)
end TruncatedDieudonneCount

end

/-- The quotient of `ℤ[x, y]` by the relations `xy - p`, `y ^ n` and
`x ^ b - x ^ a` is finite, of cardinality at most `p ^ (n * b)`, for
`0 < p` and `a < b`. -/
public theorem MvPolynomial.finite_and_natCard_quotient_truncatedDieudonneRelations_le_pow
    (p : ℕ) (hp : 0 < p) (n a b : ℕ) (hab : a < b) :
    Finite (MvPolynomial Bool ℤ ⧸ Ideal.span
        ({MvPolynomial.X true * MvPolynomial.X false - MvPolynomial.C (p : ℤ),
          MvPolynomial.X false ^ n,
          MvPolynomial.X true ^ b - MvPolynomial.X true ^ a} :
          Set (MvPolynomial Bool ℤ))) ∧
      Nat.card (MvPolynomial Bool ℤ ⧸ Ideal.span
        ({MvPolynomial.X true * MvPolynomial.X false - MvPolynomial.C (p : ℤ),
          MvPolynomial.X false ^ n,
          MvPolynomial.X true ^ b - MvPolynomial.X true ^ a} :
          Set (MvPolynomial Bool ℤ))) ≤ p ^ (n * b) :=
  TruncatedDieudonneCount.finite_and_card_E hp hab
