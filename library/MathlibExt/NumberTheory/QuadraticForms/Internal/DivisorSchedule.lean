/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.BranchCoverage

/-!
# Divisor-branch schedules

One record specifies a signed-prime rule and the positions of the primes on which to
split the target. Each branch then records the last periodic trial, the length of the
finite search and whether that search also tries multiples of the divisor. The decoder
need not be injective: each individual check uses the original form and the actual list
of required branches.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

namespace BranchData

/- Return the decoded schedule and the unused end of the stream. Bit three is not used. -/
def unpack (n : ℕ) : BranchData × ℕ :=
  let x := match n % 4 with
    | 0 => 4
    | 1 => 6
    | 2 => 7
    | _ => 9
  let last := (n >>> 4) % (1 <<< x)
  let trials := (n >>> (4+x)) % (1 <<< (x+1))
  (⟨last, trials, n.testBit 2⟩, n >>> (5 + 2*x))

def splitPrimes (r : List ℤ) (n : ℕ) : List ℕ :=
  ((r.zipIdx.filter fun p => n.testBit p.2).map fun p => p.1.natAbs)

structure Certificate where
  rule : List ℤ
  stride : ℕ
  primes : List ℕ
  data : ℕ

def read (S : Stage) (n : ℕ) : Certificate :=
  let r := S.rules[n % 128 - 1]?.getD []
  ⟨r, 1 + (n >>> 7) % 4, splitPrimes r (n >>> 9), n >>> 15⟩

def Certificate.branches (c : Certificate) : List (Tail.Part × BranchData) :=
  (Tail.collect unpack (Tail.parts c.primes) c.data).1

def Certificate.next (c : Certificate) : ℕ :=
  (Tail.collect unpack (Tail.parts c.primes) c.data).2

def Certificate.check (c : Certificate) (B : LocalBlock) (A : Extension) (L : ℕ) : Bool :=
  B.keys.stage.rules.contains c.rule &&
    c.branches.all fun pd => pd.2.check pd.1 B A c.rule L c.stride

theorem Certificate.sound {c : Certificate} {B : LocalBlock} {A : Extension} {L m : ℕ}
    (hb : B.valid) (ha : A.T = B.keys.stage.T) (h : c.check B A L = true)
    (hm : 5000 < m) (hs : Squarefree m) : Extension.covered B.keys.stage A m := by
  rw [Certificate.check, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨P,hP,hp⟩ := Tail.parts_cover c.primes m
  obtain ⟨d,hd⟩ := Tail.collect_mem (read := unpack) hP c.data
  exact BranchData.sound hb ha h.1 (List.all_eq_true.mp h.2 (P,d) hd) hp hm hs

end BranchData

end NumberTheory.QuadraticForms.Internal.Sieve
