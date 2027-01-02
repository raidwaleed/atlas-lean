/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PolarityTriangleFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesMemNP
import CSLibExt.Complexity.NPComplete.TriangleFreeKColorabilityMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.ProdSigma

/-!
# POLARITY ON TRIANGLE-FREE GRAPHS belongs to NP

List the edge endpoints on the multipartite side. Put all isolated vertices on the cluster
side without enumerating them: a binary vertex count can describe exponentially many.
For each oriented edge `ab` and each endpoint `c` not adjacent to `a`, reject two obstructions:

* On the multipartite side, `c` is nonadjacent to `b` too.
* On the cluster side, `c` is a neighbour of `b` distinct from `a`.

The first test is transitivity of nonadjacency. The second allows every walk between
distinct vertices on the cluster side to be shortened to an edge. The graph and triangle
checks are on the entire input, independently of the partition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PartitionIntoTriangles (graphCheck graphCheck_iff polyGraphCheck)
open TriangleFreeKColorability (hasTriangle noTriangle_iff polyHasTriangle)

private abbrev Edges := List (ℕ × ℕ)

private def Arc (E : Edges) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

private def Conflict (E : Edges) (W : List ℕ) : Prop :=
  ∃ a b, Arc E a b ∧ ∃ c d, Arc E c d ∧ ¬ Arc E a c ∧
    ((a ∈ W ∧ b ∈ W ∧ c ∈ W ∧ ¬ Arc E b c) ∨
      (a ∉ W ∧ b ∉ W ∧ c ∉ W ∧ b = d ∧ a ≠ c))

private theorem liftArc {n : ℕ} {E : Edges} (hw : PartitionIntoTriangles.WellFormed (n, E))
    {a b : ℕ} (h : Arc E a b) :
    ∃ x y : Fin n, x.val = a ∧ y.val = b ∧ (Graph (n, E)).Adj x y := by
  have hb : a < n ∧ b < n ∧ a ≠ b := by
    rcases h with e | e
    · obtain ⟨ha, hb, hn, -⟩ := hw.2 _ e
      exact ⟨ha, hb, hn⟩
    · obtain ⟨hb, ha, hn, -⟩ := hw.2 _ e
      exact ⟨ha, hb, hn.symm⟩
  exact ⟨⟨a, hb.1⟩, ⟨b, hb.2.1⟩, rfl, rfl, fun e => hb.2.2 (congrArg Fin.val e), h⟩

private theorem sound {n : ℕ} {E : Edges} {W : List ℕ}
    (hw : PartitionIntoTriangles.WellFormed (n, E)) (h : ¬ Conflict E W) :
    IsPolar (Graph (n, E)) := by
  let G := Graph (n, E)
  let A : Set (Fin n) := {x | x.val ∈ W ∧ ∃ y, G.Adj x y}
  have adj {x y : Fin n} (he : Arc E x.val y.val) : G.Adj x y := by
    obtain ⟨u, v, hu, hv, huv⟩ := liftArc hw he
    rwa [← Fin.ext hu, ← Fin.ext hv]
  refine ⟨A, ⟨?_⟩, ?_⟩
  · intro x y z hxy hyz hxz
    obtain ⟨t, hyt⟩ := y.property.2
    exact h ⟨x.val.val, z.val.val, hxz.2, y.val.val, t.val, hyt.2, fun e => hxy (adj e),
      Or.inl ⟨x.property.1, z.property.1, y.property.1, fun e => hyz (adj e).symm⟩⟩
  · intro x z hne hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact (hne rfl).elim
    | @cons x y z hxy _ ih =>
      by_cases hyz : y = z
      · exact hyz ▸ hxy
      have eyz := ih hyz
      by_contra hxz
      exact h ⟨x.val.val, y.val.val, hxy.2, z.val.val, y.val.val, eyz.symm.2,
        fun e => hxz (adj e), Or.inr ⟨fun m => x.property ⟨m, y.val, hxy⟩,
          fun m => y.property ⟨m, z.val, eyz⟩, fun m => z.property ⟨m, y.val, eyz.symm⟩,
          rfl, fun e => hne (Subtype.ext (Fin.ext e))⟩⟩

private theorem complete {n : ℕ} {E : Edges}
    (hw : PartitionIntoTriangles.WellFormed (n, E)) (hp : IsPolar (Graph (n, E))) :
    ∃ W : List ℕ, ¬ Conflict E W ∧ (bitEncode W).length ≤ (bitEncode (n, E)).length ^ 2 := by
  classical
  obtain ⟨A, hA, hB⟩ := hp
  let ends := E.map Prod.fst ++ E.map Prod.snd
  let W := ends.filter fun a => decide (∃ u : Fin n, u.val = a ∧ u ∈ A)
  have mem {u v : Fin n} (huv : (Graph (n, E)).Adj u v) : u.val ∈ W ↔ u ∈ A := by
    simp only [W, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun ⟨_, t, ht, h⟩ => Fin.ext ht ▸ h, fun hu => ⟨?_, u, rfl, hu⟩⟩
    rcases huv.2 with e | e
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, e, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, e, rfl⟩)
  refine ⟨W, ?_, ?_⟩
  · rintro ⟨a, b, hab, c, d, hcd, hac, bad⟩
    obtain ⟨u, v, rfl, rfl, huv⟩ := liftArc hw hab
    obtain ⟨w, t, rfl, rfl, hwt⟩ := liftArc hw hcd
    rw [mem huv, mem huv.symm, mem hwt] at bad
    rcases bad with ⟨hu, hv, hw', hvw⟩ | ⟨hu, hv, hw', hvt, huw⟩
    · exact hA.trans ⟨u, hu⟩ ⟨w, hw'⟩ ⟨v, hv⟩ (fun e => hac e.2)
        (fun e => hvw e.symm.2) huv
    · obtain rfl : v = t := Fin.ext hvt
      have e₁ : ((Graph (n, E)).induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      have e₂ : ((Graph (n, E)).induce Aᶜ).Adj ⟨w, hw'⟩ ⟨v, hv⟩ := hwt
      exact hac (hB _ _ (fun e => huw (congrArg (fun p => p.val.val) e))
        (e₁.reachable.trans e₂.symm.reachable)).2
  · have hl : W.length ≤ 2 * (bitEncode E).length := by
      refine List.filter_sublist.length_le.trans ?_
      simp only [ends, List.length_append, List.length_map, ← two_mul]
      exact Nat.mul_le_mul_left 2 (PolyRaw.length_le_encode_list E)
    refine (PolyRaw.length_encode_list_le W (bitEncode n).length ?_).trans ?_
    · intro a ha
      obtain ⟨u, rfl, -⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
      exact PolyRaw.length_encode_nat_mono u.isLt.le
    · rw [PolyRaw.length_encode_prod]
      exact (Nat.mul_le_mul_right _ hl).trans (by nlinarith)

private def conflictB (E : Edges) (W : List ℕ) : Bool :=
  let arcs := E ++ E.map Prod.swap
  arcs.any fun e => arcs.any fun f =>
    decide ((e.1, f.1) ∉ arcs ∧
      ((e.1 ∈ W ∧ e.2 ∈ W ∧ f.1 ∈ W ∧ (e.2, f.1) ∉ arcs) ∨
        (e.1 ∉ W ∧ e.2 ∉ W ∧ f.1 ∉ W ∧ e.2 = f.2 ∧ e.1 ≠ f.1)))

private theorem conflictB_iff (E : Edges) (W : List ℕ) : conflictB E W = true ↔ Conflict E W := by
  simp only [conflictB, List.any_eq_true, Prod.exists, List.mem_append, List.mem_map_swap,
    decide_eq_true_eq, Conflict, Arc]

private def verify (p : PolarityTriangleFreeInstance × List ℕ) : Bool :=
  let es := bitEncode p.1.2
  graphCheck (bitEncode p.1.1) es && !hasTriangle es && !conflictB p.1.2 p.2

private theorem verify_iff {n : ℕ} {E : Edges} {W : List ℕ} :
    verify ((n, E), W) = true ↔ WellFormed (n, E) ∧ ¬ Conflict E W := by
  have he := bitDecode_bitEncode E
  simp only [verify, Bool.and_eq_true, graphCheck_iff he, PolyRaw.encode_nat, decode_encodeNat]
  refine and_congr (and_congr_right fun hs => noTriangle_iff (i := (n, E, n)) he hs) ?_
  rw [Bool.not_eq_true', ← Bool.not_eq_true, conflictB_iff]

private theorem polyVerify : PolyRaw verify := by
  have hg : PolyRaw (fun i : PolarityTriangleFreeInstance =>
      graphCheck (bitEncode i.1) (bitEncode i.2)) := by
    refine ⟨_, polyBit (polyGraphCheck polyFirstFrame polyAfterFrame), fun i => ?_⟩
    simp only [PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit, PolyRaw.encode_bool]
  have ht : PolyRaw (fun E : Edges => hasTriangle (bitEncode E)) :=
    ⟨_, polyBit polyHasTriangle, fun _ => rfl⟩
  refine PolyRaw.and_comp (PolyRaw.and_comp (PolyRaw.fst.comp hg)
    (PolyRaw.not_comp ((PolyRaw.fst.comp PolyRaw.snd).comp ht))) (PolyRaw.not_comp ?_)
  have hs : PolyRaw (@Prod.swap ℕ ℕ) := PolyRaw.pair PolyRaw.snd PolyRaw.fst
  simp only [conflictB, ne_eq, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **POLARITY ON TRIANGLE-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem polarityTriangleFree_mem_NP :
    polarityTriangleFreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PolarityTriangleFreeFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyVerify ?_ (Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := PolarityTriangleFreeInstance) x <;>
      simp [polarityTriangleFreeDec, hx]
  · rintro ⟨n, E⟩ W hv
    obtain ⟨hw, hW⟩ := verify_iff.mp hv
    exact ⟨hw, sound hw.1 hW⟩
  · rintro ⟨n, E⟩ ⟨hw, hp⟩
    obtain ⟨W, hW, hl⟩ := complete hw.1 hp
    exact ⟨W, verify_iff.mpr ⟨hw, hW⟩, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree
