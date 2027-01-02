/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Word
public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.NPComplete.HPFolding.Lengths
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Tactic

/-!
# The string is written in polynomial time

The numbers of a 3-PARTITION instance are cut at a bound that is given in unary, so all lengths in
the string are polynomial.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open HPFolding HPFolding.Strips

/- A bound in unary, and a 3-PARTITION instance. -/
abbrev Bounded := List Bool × ThreePartition.ThreePartitionInstance

/- The packing problem of a 3-PARTITION instance. The number added to every item is so large that a
full bin has exactly three items. -/
def data (x : Bounded) : Data where
  p := x.2.1.length / 3
  target := min x.2.2 x.1.length + 3 * (4 * x.1.length + 1)
  items := x.2.1.map fun a => min a x.1.length + (4 * x.1.length + 1)

/- The folding instance of a 3-PARTITION instance. -/
def build (x : Bounded) : HPFoldingInstance :=
  if x.2.1.length = 0 then ([], 0)
  else if x.2.1.length % 3 = 0 ∧ x.2.1.sum = x.2.1.length / 3 * x.2.2 then (data x).problem
  else ([], 1)

private theorem beads_eq (n : ℕ) :
    beads n = (List.replicate n [false, true, false]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ← ih]; rfl

section

variable {α : Type} [BitstringEncoding α]

private theorem poly_beads {f : α → ℕ} (hf : Unary f) : PolyRaw fun x => beads (f x) :=
  ((hf.replicate (PolyRaw.const [false, true, false])).comp PolyRaw.flatten).congr
    fun _ => (beads_eq _).symm

private theorem poly_polar {f : α → ℕ} (hf : Unary f) :
    PolyRaw fun x => List.replicate (f x) false := hf.replicate (PolyRaw.const false)

private theorem poly_problem {q : α → Data} (hp : Unary fun x => (q x).p)
    (ht : Unary fun x => (q x).target) (hi : Lengths fun x => (q x).items) :
    PolyRaw fun x => (q x).problem := by
  have hH : Unary fun x => (q x).depth := (hp.add hi.length).add (.C 8)
  have hS : Unary fun x => (q x).scale := ((Unary.C 2).mul hH).add (.C 4)
  have hU : Unary fun x => (q x).inner :=
    ((Unary.C 2).mul (hp.add (.C 1))).add (hS.mul hi.sum)
  have hm : Unary fun x => (q x).side := hU.add (.C 2)
  have hfar : Unary fun x => (q x).far := ((Unary.C 2).mul hH).add ((Unary.C 4).mul hm)
  have hentry : Unary fun x => (q x).entry := ((Unary.C 2).mul hH).add hU
  have hgap : Unary fun x => (q x).gap :=
    (((Unary.C 2).mul hH).add (hS.mul ht)).sub (PolyRaw.const 2)
  have hR : Unary fun x => (q x).solid := by
    have := (hm.add (.C 4)).mul (hU.mul hU)
    simpa only [Data.solid, sq] using this
  have items : PolyRaw fun x => (q x).items.flatMap fun a =>
      beads ((q x).scale * a) ++ List.replicate (q x).far false :=
    hi.loop (op := fun x a => beads ((q x).scale * a) ++ List.replicate (q x).far false)
      ((poly_beads ((hS.lift PolyRaw.fst).mul (Unary.length PolyRaw.snd))).append
        (poly_polar (hfar.lift PolyRaw.fst)))
  have separators : PolyRaw fun x => (List.replicate (q x).p
      (beads 2 ++ List.replicate (q x).gap false)).flatten :=
    (hp.replicate ((PolyRaw.const (beads 2)).append (poly_polar hgap))).comp PolyRaw.flatten
  have long := poly_beads (((Unary.C 3).mul hU).add (.C 2))
  have chain : PolyRaw fun x => (q x).chain := by
    refine (((((items.append (long.append (poly_polar hentry))).append separators).append
      (((PolyRaw.const (beads 2)).append (poly_polar hentry)).append
        ((long.append (poly_polar hU)).append
          ((poly_beads (((Unary.C 5).mul hU).add (.C 4))).append (PolyRaw.const [false]))))).append
            (hR.replicate (PolyRaw.const true)))).congr fun x => ?_
    simp only [Data.chain, Data.blocks, Data.word, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.flatMap_map, List.append_assoc, List.append_nil,
      List.flatMap_replicate]
    rfl
  refine chain.pair (Unary.num ?_)
  have h3 := hU.mul (hU.mul hU)
  have h2 := hU.mul hU
  have := ((((Unary.C 2).mul h3).add ((Unary.C 9).mul h2)).add ((Unary.C 24).mul hU)).add (.C 13)
  exact PolyRaw.congr this fun x => congrArg ones (by ring)

end

/- The string is computed in polynomial time. -/
theorem poly_build : PolyRaw build := by
  have hu : Unary fun x : Bounded => x.1.length := Unary.length PolyRaw.fst
  have hK : Unary fun x : Bounded => 4 * x.1.length + 1 := ((Unary.C 4).mul hu).add (.C 1)
  have hmin {β : Type} [BitstringEncoding β] {f : β → ℕ} {v : β → Bounded} (hf : PolyRaw f)
      (hv : PolyRaw v) : Unary fun y => min (f y) (v y).1.length := by
    refine Unary.bounded ?_ (hu.lift hv) fun y => min_le_right _ _
    refine ((((hf.pair ((hu.lift hv).num)).comp PolyRaw.natLt).ite hf (hu.lift hv).num)).congr
      fun y => ?_
    by_cases h : f y < (v y).1.length
    · simp [h, h.le]
    · simp [h, not_lt.mp h]
  have hp : Unary fun x => (data x).p :=
    Unary.bounded (f := fun x : Bounded => x.2.1.length / 3) (by fun_prop)
      (Unary.length PolyRaw.snd_fst) fun x => Nat.div_le_self _ _
  have ht : Unary fun x => (data x).target :=
    (hmin PolyRaw.snd_snd PolyRaw.id).add ((Unary.C 3).mul hK)
  have hi : Lengths fun x => (data x).items := by
    refine (PolyRaw.snd_fst.listMap (f := fun (x : Bounded) a =>
      ones (min a x.1.length + (4 * x.1.length + 1)))
        ((hmin PolyRaw.snd PolyRaw.fst).add (hK.lift PolyRaw.fst))).congr fun x => ?_
    simp [data]
  have hc := poly_problem hp ht hi
  unfold build
  refine PolyRaw.ite_comp (by fun_prop) (PolyRaw.const _) (PolyRaw.ite_comp ?_ hc (PolyRaw.const _))
  have hsum : PolyRaw fun x : Bounded => x.2.1.sum := PolyRaw.snd_fst.comp PolyRaw.sum
  have hmod : PolyRaw fun x : Bounded => x.2.1.length % 3 :=
    ((PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.const 3)).comp BinaryNatArith.natMod_raw
  fun_prop

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
