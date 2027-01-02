/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TailDirectory
public import MathlibExt.NumberTheory.QuadraticForms.Internal.QuarterTrials

/-!
# Joining the finite progression to the periodic check

A branch with no finite section starts its periodic test at the first integer
past the initial interval. Otherwise recover the proposed threshold from one
coordinate. Whether or not that proposal is optimal, the two tests must meet at
this same threshold. A nonzero reference selects a checked shared schedule.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open Neighbour

structure BranchJob where
  ref : ℕ
  fallback : List ℕ
  last : ℕ
  ws : List ℕ
  vectors : List ℕ

namespace BranchJob

def top (J : BranchJob) (R : Part) (A : Extension) (s : ℤ) : ℕ :=
  if J.last = 0 then 5001 else startAt A (s * R.factor * J.last)

def tail (J : BranchJob) (D : Directory) (B : LocalBlock) (P : Plan) (q : ℕ) (A : Extension)
    (R : Part) (r : List ℤ) (k L a n : ℕ) (s : ℤ) : Bool :=
  if J.ref = 0 then R.fallback B P A r k L a n s J.fallback
  else decide (J.ref - 1 < D.count) && (D.get (J.ref-1)).applies B P q A R r k L a n s

def check (J : BranchJob) (D : Directory) (B : LocalBlock) (P : Plan) (q : ℕ) (A : Extension)
    (R : Part) (r : List ℤ) (k L a : ℕ) (s : ℤ) : Bool :=
  let n := J.top R A s
  J.tail D B P q A R r k L a n s &&
    (decide (n ≤ 5001) || (decide (0 < R.factor ∧ R.factor * R.factor % 4 = 1) &&
      (Quarter.slice R.factor a n).check B P q A L R J.ws J.vectors))

theorem sound {J : BranchJob} {D : Directory} {B : LocalBlock} {P : Plan} {q : ℕ} {A : Extension}
    {R : Part} {r : List ℤ} {k L a m : ℕ} {s : ℤ} (hD : D.check = true) (hb : Ready B P q)
    (ha : A.T = B.keys.stage.T) (hr : R.fits m) (ht : ticket P k r = true) (hm : Squarefree m)
    (hres : m % 4 = a) (hlo : 5000 < m) (hc : J.check D B P q A R r k L a s = true) :
    A.represents m := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases le_or_gt (J.top R A s) m with h | h
  · have htail := hc.1
    unfold tail at htail
    split at htail
    · exact Part.fallback_sound hb ha hr ht hm hres h htail
    · rw [Bool.and_eq_true, decide_eq_true_eq] at htail
      exact Shared.represents (Directory.valid hD htail.1) hb ha hr ht hm hres h htail.2
  · obtain ⟨⟨hf, ho⟩, hfin⟩ := hc.2.resolve_left (by omega)
    obtain ⟨j, hj, he⟩ := Quarter.index hf ho hr.1 hres hlo h
    rw [← he] at hm hr ⊢
    exact Quarter.check_sound hb ha hf hj hr hm hfin

/- Read one variable-length record and return the unused part of the stream. -/
def unpack (n : ℕ) : BranchJob × ℕ :=
  let ref := n % 512
  let count := (n >>> 10) % 256
  let us := if ref = 0 then fields (n >>> 18) 8 count else []
  let z := n >>> (if ref = 0 then 18 + 8 * count else 10)
  if n.testBit 9 then
    let nw := (z >>> 8) % 256
    let nv := (z >>> 16) % 256
    let coords := z >>> 24
    let vectors := coords >>> (12 * nw)
    (⟨ref, us, z % 256, fields coords 12 nw, fields vectors 30 nv⟩, vectors >>> (30 * nv))
  else (⟨ref, us, 0, [], []⟩, z)

end BranchJob

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
