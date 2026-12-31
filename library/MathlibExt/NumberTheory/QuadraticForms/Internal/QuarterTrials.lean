/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.Quarter
public import MathlibExt.NumberTheory.QuadraticForms.Internal.PlanMasks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Covering a finite progression with a selected list of coordinates

At each trial the first admissible index is obtained from the affine residual.
Its slope is a multiple of sixteen, so the level at two is fixed on the entire
progression. Any targets not covered by these trials need explicit vectors.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail.Quarter

open Neighbour

variable {Q : Quarter} {B : LocalBlock} {P : Plan} {q j L : ℕ} {A : Extension} {w : ℤ}

def intercept (Q : Quarter) (A : Extension) (w : ℤ) : ℤ :=
  disc A * w ^ 2 - 2 * Receiver.det A.T * Q.factor * Q.base

def stride (Q : Quarter) (A : Extension) : ℤ := 8 * Receiver.det A.T * Q.factor

def first (Q : Quarter) (A : Extension) (w : ℤ) : ℕ :=
  let c := Q.intercept A w
  if c < 0 then 0 else (c / Q.stride A).toNat + 1

private theorem residual_eq (Q : Quarter) (A : Extension) (w : ℤ) (j : ℕ) :
    A.residual (Q.value j) w = Q.intercept A w + (-Q.stride A) * j := by
  rw [Extension.residual, value, intercept, stride, Receiver.det_eq, disc_eq]
  push_cast
  ring

private theorem neg (hd : 0 < A.T.det) (hf : 0 < Q.factor) (hj : Q.first A w ≤ j) :
    A.residual (Q.value j) w < 0 := by
  have hpos : 0 < Q.stride A := by rw [stride, Receiver.det_eq]; positivity
  rw [residual_eq, neg_mul, ← sub_eq_add_neg]
  apply sub_neg.mpr
  by_contra! h
  have hh : (j : ℤ) ≤ Q.intercept A w / Q.stride A := by
    rw [Int.le_ediv_iff_mul_le hpos, mul_comm]; exact h
  have hle : 0 ≤ Q.intercept A w := (mul_nonneg hpos.le (Int.natCast_nonneg _)).trans h
  simp only [first, ite_eq_right (not_lt.mpr hle)] at hj
  omega

private theorem fixed (hd : 2 ∣ A.T.det) (direct : Bool) :
    level (Q.intercept A w) direct = level (A.residual (Q.value j) w) direct := by
  have hh : (16 : ℤ) ∣ Q.intercept A w - A.residual (Q.value j) w := by
    obtain ⟨k,hk⟩ := hd
    rw [residual_eq, stride, Receiver.det_eq, hk]
    exact ⟨k * Q.factor * j, by ring⟩
  generalize Q.intercept A w = c at hh ⊢
  generalize A.residual (Q.value j) w = g at hh ⊢
  rw [level, level, show c % 16 = g % 16 by omega, show c % 8 = g % 8 by omega,
    show c % 4 = g % 4 by omega]

def trial (Q : Quarter) (B : LocalBlock) (P : Plan) (q : ℕ) (A : Extension) (L : ℕ) (w : ℤ) : ℕ :=
  let usable := Mask.exclude (Q.localBits B q A L w) (Mask.interval (Q.first A w))
  if usable = 0 then 0 else
    let c := Q.intercept A w
    usable &&& transferBits B.keys.stage P (level c P.directTwo) Q.width (-Q.stride A) c

theorem trial_sound (hb : Ready B P q) (ha : A.T = B.keys.stage.T) (hf : 0 < Q.factor)
    (hs : Squarefree (Q.value j)) (h : (Q.trial B P q A L w).testBit j = true) :
    A.represents (Q.value j) := by
  simp only [trial] at h
  split at h
  next => simp at h
  next =>
    rw [Nat.testBit_and, Bool.and_eq_true, Mask.exclude_iff] at h
    have hj : Q.first A w ≤ j := le_of_not_gt fun hlt =>
      Bool.false_ne_true (h.1.2.symm.trans (Mask.interval_iff.mpr hlt))
    obtain ⟨hp,hu⟩ := localBits_sound hb ha hs h.1.1
    have hn := neg (LocalBlock.basic_sound hb.valid.1 ha).1 hf hj
    have he : 2 ∣ A.T.det := by rw [ha]; exact hb.even
    exact hb.represents ha hn hp hu (transferBits_sound h.2 (residual_eq Q A w j) (fixed he _).le)

def mark (Q : Quarter) (A : Extension) (u : ℕ) : ℕ :=
  let x : Fin 3 → ℤ := ![(u % 8192 : ℕ), (((u >>> 13) % 64 : ℕ) : ℤ) - 32,
    (((u >>> 19) % 64 : ℕ) : ℤ) - 32]
  let w : ℤ := ((u >>> 25) % 32 : ℕ)
  let v := Receiver.val A.T x + 2 * w * Keys.dot A.b x + 2 * A.t * w ^ 2
  let i := (v.toNat / (2 * Q.factor) - Q.base) / 4
  if i < Q.width ∧ v = 2 * (Q.value i : ℤ) then Mask.one i else 0

private theorem mark_sound {u : ℕ} (h : (Q.mark A u).testBit j = true) :
    A.represents (Q.value j) := by
  simp only [mark] at h
  split at h
  next hh =>
    have hv := hh.2
    rw [Mask.one_iff.mp h, Receiver.val_eq, Keys.dot_eq] at hv
    exact ⟨_, _, hv⟩
  next => simp at h

def check (Q : Quarter) (B : LocalBlock) (P : Plan) (q : ℕ) (A : Extension) (L : ℕ)
    (R : Part) (ws vs : List ℕ) : Bool :=
  let hits := Mask.union (fun (w : ℕ) => Q.trial B P q A L w) ws
  Mask.includes (hits ||| Mask.union (Q.mark A) vs) (Q.need R)

theorem check_sound {R : Part} {ws vs : List ℕ} (hb : Ready B P q) (ha : A.T = B.keys.stage.T)
    (hf : 0 < Q.factor) (hj : j < Q.width) (hp : R.fits (Q.value j)) (hs : Squarefree (Q.value j))
    (hc : Q.check B P q A L R ws vs = true) : A.represents (Q.value j) := by
  have h := Mask.includes.get hc (need_bit hj hp hs)
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with hh | hh
  · obtain ⟨_, _, hw⟩ := Mask.of_union hh
    exact trial_sound hb ha hf hs hw
  · obtain ⟨_, _, hu⟩ := Mask.of_union hh
    exact mark_sound hu

end NumberTheory.QuadraticForms.Internal.Sieve.Tail.Quarter
