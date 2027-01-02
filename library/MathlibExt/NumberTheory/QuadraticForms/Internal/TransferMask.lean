/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PeriodicMask
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TernaryStages
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Masks for the auxiliary-prime tests

For a progression of targets, the residual is an affine function `c + d i` of the
progression index. When the step is invertible, multiply the squares by its inverse and
rotate once by the product of that inverse and the intercept. A square-divisibility test
needs just the residue zero. The inverse is always checked before the mask contributes any
bits.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Mask

/- An inverse candidate for the step, reduced to a nonnegative residue. -/
def inv (p : ℕ) (d : ℤ) : ℤ := d.gcdA p % p

/- The residues which the linear part maps to squares, possibly excluding zero. -/
def squares (p : ℕ) (k : ℤ) (nonzero : Bool) : ℕ :=
  union (fun (t : ℕ) =>
    if nonzero && decide ((p : ℤ) ∣ (t : ℤ) ^ 2) then 0
    else one ((k * (t : ℤ) ^ 2 % p).toNat)) (List.range p)

/- An affine preimage, using either a set of squares or the singleton zero. -/
def affine (p : ℕ) (base : ℤ → ℕ) (d c : ℤ) (w : ℕ) : ℕ :=
  let k := inv p d
  if 0 < p ∧ (p : ℤ) ∣ d * k - 1 then shift (base k) p (k * c) w else 0

/- The periodic test associated to one signed prime. -/
def signed (s d c : ℤ) (w : ℕ) : ℕ :=
  affine s.natAbs (fun k => squares s.natAbs k (decide (¬0 < s))) d c w

/- The mask for a simultaneous rule. -/
def rule (r : List ℤ) (d c : ℤ) (w : ℕ) : ℕ := inter w (fun s => signed s d c w) r

/- The mask for square divisibility by an auxiliary prime. -/
def direct (D l d c : ℤ) (w : ℕ) : ℕ :=
  if 0 < l ∧ IsCoprime l D then affine (l ^ 2).natAbs (fun _ => one 0) d c w else 0

/- The arithmetic part of the transfer. Either some positive `l` on the direct list is coprime to
`D` with `l ^ 2 ∣ g`, or `g` passes every test of one of the rules. -/
def transfers (S : Stage) (D g : ℤ) : Prop :=
  ∃ l : ℤ, 0 < l ∧ IsCoprime l D ∧ l ^ 2 ∣ g ∧ S.allows g l

theorem affine_sound {p : ℕ} {base : ℤ → ℕ} {d c : ℤ} {w i : ℕ}
    (h : (affine p base d c w).testBit i = true) :
    0 < p ∧ (p : ℤ) ∣ d * inv p d - 1 ∧
      (base (inv p d)).testBit (((i : ℤ) + inv p d * c) % p).toNat = true := by
  unfold affine at h
  dsimp only at h
  split at h
  next hh => exact ⟨hh.1, hh.2, of_shift hh.1 h⟩
  next => simp at h

private theorem reverse_affine {p : ℕ} {d k c i y : ℤ} (hu : (p : ℤ) ∣ d * k - 1)
    (he : (k * y) % p = (i + k * c) % p) : (p : ℤ) ∣ c + d * i - y := by
  have hr := Int.modEq_iff_dvd.mp (show k * y ≡ i + k * c [ZMOD (p : ℤ)] from he)
  convert dvd_sub (hr.mul_left d) (hu.mul_right (c-y)) using 1
  ring

theorem square_hit {p : ℕ} {k z : ℤ} {nonzero : Bool} (hp : 0 < p)
    (h : (squares p k nonzero).testBit (z % p).toNat = true) :
    ∃ t : ℤ, k * t ^ 2 ≡ z [ZMOD (p : ℤ)] ∧ (nonzero = true → ¬ (p : ℤ) ∣ t ^ 2) := by
  obtain ⟨t, _, ht⟩ := of_union h
  split at ht
  next => simp at ht
  next hn =>
    have hpos : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
    have he := congrArg (fun a : ℕ => (a : ℤ)) (one_iff.mp ht)
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos)] at he
    exact ⟨t, he, fun hflag hd => hn (by simp [hflag, hd])⟩

theorem signed_square {s z t : ℤ} (hd : (s.natAbs : ℤ) ∣ z - t ^ 2)
    (hn : decide (¬0 < s) = true → ¬ (s.natAbs : ℤ) ∣ t ^ 2) : Pass s z := by
  refine ⟨or_iff_not_imp_left.mpr fun hs hbad => hn (decide_eq_true hs) ?_, t, by simpa using hd⟩
  have hh : (s.natAbs : ℤ) ∣ z := by simpa using hbad
  simpa using dvd_sub hh hd

/- A hit on the affine progression gives a square, nonzero for a negative slot. -/
theorem signed_sound {s d c : ℤ} {w i : ℕ} (h : (signed s d c w).testBit i = true) :
    Pass s (c + d * i) := by
  obtain ⟨hp, hu, hbit⟩ := affine_sound h
  obtain ⟨t, he, hn⟩ := square_hit hp hbit
  exact signed_square (t := t) (reverse_affine hu he) hn

/- A direct hit supplies the square divisor of the residual. -/
theorem direct_sound {S : Stage} {l : ℤ} (hl : l ∈ S.direct) {D d c : ℤ} {w i : ℕ}
    (h : (direct D l d c w).testBit i = true) : transfers S D (c + d * i) := by
  unfold direct at h
  split at h
  next hh =>
    obtain ⟨hp, hu, hbit⟩ := affine_sound h
    rw [one_iff] at hbit
    have he : (inv (l^2).natAbs d * 0) % ((l^2).natAbs : ℤ) =
        ((i : ℤ) + inv (l^2).natAbs d * c) % ((l^2).natAbs : ℤ) := by
      have hz := congrArg (fun a : ℕ => (a : ℤ)) hbit
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne'))] at hz
      simpa only [mul_zero, Int.zero_emod, Nat.cast_zero] using hz
    refine ⟨l, hh.1, hh.2, ?_, Or.inl hl⟩
    simpa using reverse_affine hu he
  next => simp at h

end NumberTheory.QuadraticForms.Internal.Mask
