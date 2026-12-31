/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Databases.BagRelationalAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Cslib.Databases

open Classical in
/-- **Grouped output and standard aggregates.** The output contains one copy of $(g,F(B_g))$
for each occurring key $g$ and no other rows. The bag $B_g$ contains one copy of $t[A]$ for
each occurrence of an input row $t$ with $t|_G=g$. For a nonempty bag of one-entry real
tuples, let $U$ be the set of occurring entries and $m_x$ the multiplicity of $(x)$.
Count and sum are $N=\sum_{x\in U}m_x$ and $T=\sum_{x\in U}m_x\,x$, respectively;
minimum and maximum are $\min U$ and $\max U$, and average is $T/N$. -/
structure GroupByAttributesResult {I D E : Type*} {S G : Finset I} (hG : G ⊆ S)
    (args : List {a : I // a ∈ S}) (R : BagRelation D S)
    (F : {b : (Fin args.length → D) →₀ ℕ // b.support.Nonempty} → E) where
  grouped :
    {out : (Tuple.Over D G × E) →₀ ℕ //
      ∀ g : Tuple.Over D G,
        if g ∈ ((bagRelationalAlgebra I D).project hG R).support then
          ∃ B : {b : (Fin args.length → D) →₀ ℕ // b.support.Nonempty},
            (∀ x : Fin args.length → D,
              B.val x = R.sum (fun t n =>
                if Tuple.Over.restrict hG t = g ∧
                    (∀ i : Fin args.length, t.val (args.get i).val = some (x i))
                then n else 0)) ∧
            (∀ e : E, out (g, e) = if e = F B then 1 else 0)
        else
          ∀ e : E, out (g, e) = 0 }
  count : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty} → ℕ
  sum : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty} → ℝ
  min : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty} → ℝ
  max : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty} → ℝ
  avg : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty} → ℝ
  count_eq (B : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty}) : count B = B.val.sum (fun _ n => n)
  sum_eq (B : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty}) :
      sum B = B.val.sum (fun x n => (n : ℝ) * x 0)
  min_eq (B : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty}) :
      min B = B.val.support.inf' B.property (fun x => x 0)
  max_eq (B : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty}) :
      max B = B.val.support.sup' B.property (fun x => x 0)
  avg_eq (B : {b : (Fin 1 → ℝ) →₀ ℕ // b.support.Nonempty}) : avg B = sum B / (count B : ℝ)

end Cslib.Databases
