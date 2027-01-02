/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TargetMasks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Covering the periodic tail with a single auxiliary rule

One auxiliary mask is rotated for each possible fourth coordinate. The local and
auxiliary periods can be quite different. We retain pairs of masks for the remaining
rectangles rather than enumerating residues modulo the product of the two periods.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

/- The second coordinate is a residue modulo the product of the auxiliary primes. -/
def period (r : List ℤ) : ℕ := (r.map Int.natAbs).prod

theorem divides {r : List ℤ} {s : ℤ} (hs : s ∈ r) : s ∣ (period r : ℤ) := by
  have hd : s.natAbs ∣ period r := List.dvd_prod (List.mem_map.mpr ⟨s, hs, rfl⟩)
  simpa only [Int.natCast_natAbs, abs_dvd] using Int.natCast_dvd_natCast.mpr hd

/- A mask of residues `m` modulo the period at which `v + d m` passes the rule. The common auxiliary
mask, for `v = 0`, is rotated by the product of `v` and the inverse of `d`. -/
def rotate (r : List ℤ) (d v : ℤ) : ℕ :=
  Mask.affine (period r) (fun _ => Mask.rule r d 0 (period r)) d v (period r)

private theorem congruence {L m : ℕ} {k d v : ℤ} (hp : 0 < L)
    (hinv : (L : ℤ) ∣ d * k - 1) :
    (L : ℤ) ∣ v + d * m - d * (((((m % L : ℕ) : ℤ) + k * v) % L).toNat : ℤ) := by
  have he : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ he), Int.natCast_emod]
  have ha (a : ℤ) : (L : ℤ) ∣ a - a % L := by
    rw [Int.emod_def, sub_sub_cancel]
    exact dvd_mul_right _ _
  convert dvd_sub ((dvd_add (ha (m : ℤ)) (ha ((m : ℤ) % L + k * v))).mul_left d)
    (hinv.mul_right v) using 1
  ring

theorem rotate_sound {S : Stage} {r : List ℤ} (hr : r ∈ S.rules)
    {d v : ℤ} {m : ℕ} (h : (rotate r d v).testBit (m % period r) = true) (D : ℤ) :
    Mask.transfers S D (v + d * m) := by
  obtain ⟨hp, hinv, hb⟩ := Mask.affine_sound h
  refine ⟨1, by decide, isCoprime_one_left, by simp, Or.inr ⟨rfl, r, hr, ?_⟩⟩
  intro s hs
  obtain ⟨hpos, a, ha⟩ := Mask.signed_sound (Mask.of_inter hb s hs)
  rw [zero_add] at hpos ha
  have hd := (divides hs).trans (congruence (m := m) (v := v) hp hinv)
  have hop : 0 < s ∨ ¬ s ∣ v + d * m := by
    refine hpos.imp_right ?_
    intro hn hz
    exact hn (by simpa only [sub_sub_cancel] using dvd_sub hz hd)
  exact ⟨hop, a, by simpa only [sub_add_sub_cancel] using dvd_add hd ha⟩

/- The two residue sets in a rectangle of possible targets. -/
structure Rect where
  localBits : ℕ
  auxBits : ℕ

def Rect.holds (R : Rect) (i j : ℕ) : Prop :=
  R.localBits.testBit i = true ∧ R.auxBits.testBit j = true

def rect (a b : ℕ) : List Rect := if a = 0 ∨ b = 0 then [] else [⟨a,b⟩]

/- Remove a rectangular set, separating the two possible reasons for surviving. -/
def Rect.cut (R : Rect) (a b : ℕ) : List Rect :=
  rect (Mask.exclude R.localBits a) R.auxBits ++
    rect (R.localBits &&& a) (Mask.exclude R.auxBits b)

private theorem survives {a b i j : ℕ} (ha : a.testBit i = true) (hb : b.testBit j = true) :
    ∃ Q ∈ rect a b, Q.holds i j := by
  have hne : ¬ (a = 0 ∨ b = 0) := by
    rintro (rfl | rfl)
    · simp at ha
    · simp at hb
  rw [rect, ite_eq_right hne]
  exact ⟨_, List.mem_cons_self, ha, hb⟩

theorem Rect.cut_sound {R : Rect} {i j : ℕ} (h : R.holds i j) (a b : ℕ) :
    (a.testBit i = true ∧ b.testBit j = true) ∨ ∃ Q ∈ R.cut a b, Q.holds i j := by
  cases ha : a.testBit i with
  | false =>
    obtain ⟨Q,hQ,hq⟩ := survives (Mask.exclude_iff.mpr ⟨h.1, ha⟩) h.2
    exact Or.inr ⟨Q, List.mem_append_left _ hQ, hq⟩
  | true =>
    cases hb : b.testBit j with
    | true => exact Or.inl ⟨rfl,rfl⟩
    | false =>
      have hh : (R.localBits &&& a).testBit i = true := by rw [Nat.testBit_and, h.1, ha]; rfl
      obtain ⟨Q,hQ,hq⟩ := survives hh (Mask.exclude_iff.mpr ⟨h.2, hb⟩)
      exact Or.inr ⟨Q, List.mem_append_right _ hQ, hq⟩

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
