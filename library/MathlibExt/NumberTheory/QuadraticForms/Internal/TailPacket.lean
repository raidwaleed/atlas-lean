/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.BranchJob

/-!
# Decoding a block of target classes

Each canonical row contributes the three nonzero residues modulo four. A class
selects one signed rule and a subset of its primes at which to split by
divisibility. Rule index zero instead selects the direct move at two, with no
rule and no split. Every resulting branch is checked; a malformed stream cannot
reduce the number of branches or the range of target classes to be covered.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open Neighbour

structure ClassData where
  k : ℕ
  r : List ℤ
  s : ℤ
  primes : List ℕ
  data : ℕ

namespace ClassData

def read (P : Plan) (n : ℕ) : ClassData :=
  let idx := n % 128
  let rule := if idx = 0 then [] else P.rules[idx-1]?.getD []
  let k := if idx = 0 then 3 else if rule.head? = some 2 then 1 else 2
  let r := rule.tail
  let ps := (r.zipIdx.filter fun t => n.testBit (8+t.2)).map fun t => t.1.natAbs
  ⟨k, r, if n.testBit 7 then 3 else 1, ps, n >>> 12⟩

def jobs (C : ClassData) := collect BranchJob.unpack (parts C.primes) C.data

def check (C : ClassData) (D : Directory) (B : LocalBlock) (P : Plan) (q L i : ℕ) : Bool :=
  let A := B.keys.row (i / 3)
  ticket P C.k C.r && C.jobs.1.all fun x =>
    x.2.check D B P q A x.1 C.r C.k L (i % 3 + 1) C.s

variable {D : Directory} {B : LocalBlock} {P : Plan} {q L i m : ℕ}

theorem sound {C : ClassData} (hD : D.check = true) (hb : Ready B P q)
    (hc : C.check D B P q L i = true) (hm : 5000 < m) (hs : Squarefree m)
    (ha : m % 4 = i % 3 + 1) : (B.keys.row (i / 3)).represents m := by
  rw [check, Bool.and_eq_true] at hc
  obtain ⟨R, hR, hr⟩ := parts_cover C.primes m
  obtain ⟨J, hJ⟩ := collect_mem (read := BranchJob.unpack) hR C.data
  exact BranchJob.sound hD hb rfl hr hc.1 hs ha hm (List.all_eq_true.mp hc.2 (R,J) hJ)

def run (D : Directory) (B : LocalBlock) (P : Plan) (q L : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | i, len+1, n =>
    let C := read P n
    C.check D B P q L i && run D B P q L (i+1) len C.jobs.2

def Covers (D : Directory) (B : LocalBlock) (P : Plan) (q lo len : ℕ) : Prop :=
  D.check = true → Ready B P q → ∀ i, lo ≤ i → i < lo + len →
    ∀ m : ℕ, 5000 < m → Squarefree m → m % 4 = i % 3 + 1 → (B.keys.row (i / 3)).represents m

theorem of_run {lo len n : ℕ} (h : run D B P q L lo len n = true) : Covers D B P q lo len := by
  induction len generalizing lo n with
  | zero => intro _ _ i hlo hhi; omega
  | succ len ih =>
    intro hD hb i hlo hhi m hm hs ha
    rw [run, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hi
    · exact sound hD hb h.1 hm hs ha
    · exact ih h.2 hD hb i hi (by omega) m hm hs ha

theorem Covers.append {lo n m : ℕ} (h : Covers D B P q lo n) (h' : Covers D B P q (lo + n) m) :
    Covers D B P q lo (n + m) := by
  intro hd hb i hlo hhi
  rcases lt_or_ge i (lo + n) with hi | hi
  · exact h hd hb i hlo hi
  · exact h' hd hb i hi (by omega)

theorem Covers.all (h : Covers D B P q 0 (3 * B.keys.count)) (hd : D.check = true)
    (hb : Ready B P q) (hi : i < B.keys.count) (hm : 5000 < m) (hs : Squarefree m) :
    (B.keys.row i).represents m := by
  have hne : m % 4 ≠ 0 := by
    intro he
    have hf := hs 2 (show 2 * 2 ∣ m from Nat.dvd_of_mod_eq_zero he)
    have := Nat.isUnit_iff.mp hf
    contradiction
  let j := 3 * i + (m % 4 - 1)
  have hv := h hd hb j (Nat.zero_le _) (by unfold j; omega) m hm hs (by unfold j; omega)
  rwa [show j / 3 = i by unfold j; omega] at hv

end ClassData

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
