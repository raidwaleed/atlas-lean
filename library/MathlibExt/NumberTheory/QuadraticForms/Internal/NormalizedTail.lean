/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.DivisorSplit
public import MathlibExt.NumberTheory.QuadraticForms.Internal.HalfResidual
import Mathlib.Tactic.Ring

/-!
# Sharing the odd-prime tests for large targets

Divide the target term by the coefficient of the square modulo the product of the
remaining primes. The new test depends on each coefficient only up to multiplication
by a unit square. In particular, it can be checked once for several extensions.
The sign of a slot still controls whether the square may be zero.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

def AtTwo (k : ℕ) (direct : Bool) (g : ℤ) : Prop :=
  (direct = true ∧ Dyadic.Three g) ∨
  (k = 1 ∧ ((4 : ℤ) ∣ g ∨ (8 : ℤ) ∣ g - 1)) ∨
  (k = 2 ∧ (8 : ℤ) ∣ g - 1)

def NormalCover (P : Part) (r : List ℤ) (c : ℤ → ℤ) (us : List ℕ) : Prop :=
  ∀ a : ℕ, a < period (P.remaining r) → (∀ p ∈ P.omitted, ¬ p ∣ a) →
    ∃ u ∈ us, ∀ p ∈ P.remaining r, Pass p (c p * ((u : ℤ) ^ 2 - a))

/- Multiplying the residual by a unit square modulo the prime preserves its test. -/
theorem scale {p g h t : ℤ} (ht : IsCoprime t p) (he : p ∣ g - t ^ 2 * h)
    (hh : Pass p h) : Pass p g := by
  obtain ⟨hp,v,hv⟩ := hh
  refine ⟨hp.imp_right ?_, t * v, ?_⟩
  · intro hne hg
    apply hne
    apply (ht.pow_left (m := 2)).symm.dvd_of_dvd_mul_left
    simpa only [sub_sub_cancel] using dvd_sub hg he
  · convert dvd_add he (hv.mul_left (t ^ 2)) using 1
    ring

private theorem avoid {P : Part} {L m a : ℕ} {D d : ℤ} (hp : P.fits m)
    (hom : ∀ p ∈ P.omitted, p ∣ L) (hd : IsCoprime d (L : ℤ))
    (ha : (L : ℤ) ∣ D * a - d * m) : ∀ p ∈ P.omitted, ¬ p ∣ a := by
  intro p h hpa
  have hpl := Int.natCast_dvd_natCast.mpr (hom p h)
  apply hp.2 p h
  apply Int.natCast_dvd_natCast.mp
  apply (hd.of_isCoprime_of_dvd_right hpl).symm.dvd_of_dvd_mul_left
  simpa only [sub_sub_cancel] using dvd_sub ((Int.natCast_dvd_natCast.mpr hpa).mul_left D)
    (hpl.trans ha)

private theorem residue {D d t c v p m u a : ℤ}
    (ha : p ∣ D * t ^ 2 * a - d * m) (hc : p ∣ D - c * v ^ 2) :
    p ∣ D * (t * u) ^ 2 - d * m - (t * v) ^ 2 * (c * (u ^ 2 - a)) := by
  convert dvd_add ha (hc.mul_right (t ^ 2 * (u ^ 2 - a))) using 1
  ring

theorem normalized_tail {A : Extension} {m top k : ℕ} {s : ℤ} {direct : Bool}
    {P : Part} {r : List ℤ} {c : ℤ → ℤ} {us : List ℕ} {L : ℕ}
    (hd : 0 < A.T.det) (hp : P.fits m) (hm : top ≤ m)
    (hL : L = period (P.remaining r)) (hpos : 0 < L)
    (hom : ∀ p ∈ P.omitted, p ∣ L)
    (hu : IsCoprime (A.discriminant * (s * (P.factor : ℤ)) ^ 2) (L : ℤ))
    (hdL : IsCoprime (2 * A.T.det) (L : ℤ))
    (hc : ∀ p ∈ P.remaining r, ∃ v : ℤ, IsCoprime v p ∧ p ∣ A.discriminant - c p * v ^ 2)
    (hcov : NormalCover P r c us)
    (hside : ∀ u ∈ us,
      let w := s * (P.factor : ℤ) * (u : ℤ)
      startAt A w ≤ top ∧ A.locallySoluble m w ∧ A.uniqueMark w ∧
        AtTwo k direct (A.residual m w)) :
    ∃ w : ℤ, A.residual m w < 0 ∧ A.locallySoluble m w ∧ A.uniqueMark w ∧
      AtTwo k direct (A.residual m w) ∧ ∀ p ∈ r, Pass p (A.residual m w) := by
  subst L
  let t := s * (P.factor : ℤ)
  obtain ⟨a,ha,he⟩ := solve_congruence hu (Int.natCast_pos.mpr hpos) (2 * A.T.det * m)
  obtain ⟨u,hus,hpass⟩ := hcov a (by exact_mod_cast ha) (avoid hp hom hdL he)
  obtain ⟨hstart,hl,hmark,h2⟩ := hside u hus
  refine ⟨t * u, neg_of_start hd (hstart.trans hm), hl, hmark, h2, ?_⟩
  have hf : (P.factor : ℤ) ∣ (t * u : ℤ) := (dvd_mul_left _ s).mul_right _
  have hres : (P.factor : ℤ) ∣ A.residual m (t * u) :=
    dvd_sub ((dvd_pow hf (by decide : 2 ≠ 0)).mul_left _)
      ((Int.natCast_dvd_natCast.mpr hp.1).mul_left _)
  apply Part.complete hres
  intro p h
  obtain ⟨v,hv,hc'⟩ := hc p h
  have ht : IsCoprime t p := (hu.of_isCoprime_of_dvd_right (divides h)).of_isCoprime_of_dvd_left
    ((dvd_pow (dvd_refl t) (by decide : 2 ≠ 0)).mul_left _)
  exact scale (ht.mul_left hv) (residue ((divides h).trans he) hc') (hpass p h)

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
