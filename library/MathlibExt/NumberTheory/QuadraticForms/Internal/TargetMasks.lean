/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalBlock
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Masking out the exempt targets

We remove the multiples of a square from a periodic mask only when that square divides the
period, which is enough for this to be safe. In a finite interval we instead remove exact
multiples and the specified critical numbers. The cutoff for a trial coordinate is the
first target at which the residual is negative, so it leaves out a residual of zero.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

local notation "Vec3" => Fin 3 → ℤ

/- The finite exceptions, listed here for arithmetic on masks. -/
def exceptions : List ℕ :=
  [1, 2, 3, 5, 6, 7, 10, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 34, 35,
   37, 42, 58, 93, 110, 145, 203, 290]

/- All primes needed for the short initial intervals. Completeness of the list is not used. -/
def factors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def squareMultiples (width p : ℕ) : ℕ :=
  if 1 < p then Mask.repeatFrom (Mask.one 0) (p * p) 0 width else 0

private theorem square_of_bit {width p i : ℕ}
    (h : (squareMultiples width p).testBit i = true) : 1 < p ∧ p * p ∣ i := by
  unfold squareMultiples at h
  split at h
  next hp =>
    have hz := Mask.one_iff.mp (Mask.of_repeatFrom h)
    rw [zero_add] at hz
    exact ⟨hp, Nat.dvd_of_mod_eq_zero hz.symm⟩
  next => simp at h

private theorem impossible {p m : ℕ} (hm : Squarefree m) (hp : 1 < p) (hd : p * p ∣ m) : False :=
  hp.ne' (Nat.isUnit_iff.mp (hm p hd))

/- Eligible bits of an initial interval. -/
def initial (width : ℕ) : ℕ :=
  Mask.exclude (Mask.interval width)
    (Mask.union Mask.one exceptions ||| Mask.union (squareMultiples width) factors)

/- Eligible bits of one period; the exceptional integers cannot be discarded here. -/
def recurring (width : ℕ) (ps : List ℕ) : ℕ :=
  Mask.exclude (Mask.interval width)
    (Mask.union (fun p => if p * p ∣ width then squareMultiples width p else 0) ps)

theorem initial_bit {m width : ℕ} (hm : Squarefree m) (hc : m ∉ exceptions) (hw : m < width) :
    (initial width).testBit m = true := by
  refine Mask.exclude_iff.mpr ⟨Mask.interval_iff.mpr hw, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x,hx,hb⟩ := Mask.of_union h
    exact hc ((Mask.one_iff.mp hb) ▸ hx)
  · obtain ⟨p,_,hb⟩ := Mask.of_union h
    exact impossible hm (square_of_bit hb).1 (square_of_bit hb).2

theorem recurring_bit {m width : ℕ} (hm : Squarefree m) (hw : 0 < width) (ps : List ℕ) :
    (recurring width ps).testBit (m % width) = true := by
  refine Mask.exclude_iff.mpr ⟨Mask.interval_iff.mpr (Nat.mod_lt _ hw), ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p,_,hb⟩ := Mask.of_union h
  split at hb
  next hd =>
    obtain ⟨hp, hres⟩ := square_of_bit hb
    apply impossible hm hp
    have hsum := dvd_add hres (hd.mul_right (m / width))
    rwa [Nat.mod_add_div] at hsum
  next => simp at hb

/- Expanded determinant of the bordered matrix. -/
def disc (A : Extension) : ℤ :=
  2 * A.t * Receiver.det A.T - Keys.dot A.b (Keys.shift A.T A.b)

theorem disc_eq (A : Extension) : disc A = A.discriminant := by
  rw [disc, Extension.discriminant, Receiver.det_eq, Keys.dot_eq, Keys.shift, Receiver.row_fun,
    Keys.adj_eq]

/- First positive target strictly past the zero of the signed residual. -/
def startAt (A : Extension) (w : ℤ) : ℕ :=
  (disc A * w ^ 2 / (2 * Receiver.det A.T)).toNat + 1

theorem neg_of_start {A : Extension} (hd : 0 < A.T.det) {w : ℤ} {m : ℕ}
    (h : startAt A w ≤ m) : A.residual m w < 0 := by
  rw [startAt, disc_eq, Receiver.det_eq] at h
  unfold Extension.residual
  apply sub_neg.mpr
  by_contra! hh
  have hle : (m : ℤ) ≤ A.discriminant * w ^ 2 / (2 * A.T.det) := by
    rw [Int.le_ediv_iff_mul_le (by linarith : 0 < 2 * A.T.det), mul_comm]
    exact hh
  omega

/- The bit of an explicit vector, if its value lies in the requested interval. -/
def explicit (A : Extension) (x : Vec3) (w : ℤ) (width : ℕ) : ℕ :=
  let v : ℤ := Receiver.val A.T x + 2 * w * Keys.dot A.b x + 2 * A.t * w ^ 2
  let m := (v / 2).toNat
  if m < width ∧ v = 2 * (m : ℤ) then Mask.one m else 0

theorem explicit_sound {A : Extension} {x : Vec3} {w : ℤ} {width m : ℕ}
    (h : (explicit A x w width).testBit m = true) : A.represents m := by
  unfold explicit at h
  dsimp only at h
  split at h
  next hh =>
    have hv := hh.2
    rw [Mask.one_iff.mp h] at hv
    refine ⟨x,w,?_⟩
    simpa only [Extension.value, Keys.dot, Receiver.val, Receiver.row, dotProduct, mulVec,
      Fin.sum_univ_three] using hv
  next => simp at h

end NumberTheory.QuadraticForms.Internal.Sieve
