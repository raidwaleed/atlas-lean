/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityMonopolarSat3DecPolyManyOneRedThreeColorabilityMonopolar
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.Flatten
import Mathlib.Tactic.Linarith

/-!
# 3-colorability of monopolar graphs belongs to NP

Alongside the sparse GRAPH COLORING certificate, give a list `B` of vertices on the cluster
side. Its complement is independent if every edge meets `B`. On `B`, equality or adjacency
must be transitive: this is enough to collapse every walk to equality or a single edge.

We can put every isolated vertex on the independent side, so the list need only be a sublist
of the edge endpoints. In particular the verifier never counts up to the binary vertex count.

The verifier is derived here. For the underlying results:

* M. Barbato and D. Bezzi, *Monopolar graphs: complexity of computing classical graph
  parameters*, Discrete Applied Mathematics 291 (2021), 277-285, doi:10.1016/j.dam.2020.12.023
  (Section 2.1, Proposition 2.8 in the authors' version) (not read; unverified);
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the parent
  problem) (not read; unverified);
* ISGCI, *Information System on Graph Classes and their Inclusions*, class "monopolar"
  (gc_1272), problem 3-Colourability (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityMonopolar

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open GraphColoring.Verification (gcCheck ok)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)
open GraphColoring.EdgeListCheck (joinsRaw anyF_joinsRaw isPolyTime_joinsRaw)

/-! ### A sparse monopolar partition -/

private abbrev Linked (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a = b ∨ (a, b) ∈ es ∨ (b, a) ∈ es

private def PartitionOK (es : List (ℕ × ℕ)) (B : List ℕ) : Prop :=
  (∀ e ∈ es, e.1 ∈ B ∨ e.2 ∈ B) ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, Linked es a b → Linked es b c → Linked es a c

private theorem partition_sound {n : ℕ} {es : List (ℕ × ℕ)} {B : List ℕ}
    (h : PartitionOK es B) : IsMonopolar (edgeGraph n es) := by
  let A : Set (Fin n) := {v | v.val ∉ B}
  refine ⟨A, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv _ hadj
    rcases hadj.2 with he | he
    · exact (h.1 _ he).elim hu hv
    · exact (h.1 _ he).elim hv hu
  · let H := (edgeGraph n es).induce Aᶜ
    have mem (v : ↥(Aᶜ)) : v.val.val ∈ B := not_not.mp v.property
    intro u v hne hr
    have link (a b : ↥(Aᶜ)) (p : H.Reachable a b) : Linked es a.val.val b.val.val := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at p
      induction p with
      | refl => exact Or.inl rfl
      | @tail x y _ hxy ih =>
        exact h.2 _ (mem a) _ (mem x) _ (mem y) ih (Or.inr hxy.2)
    have hval : u.val ≠ v.val := fun he => hne (Subtype.ext he)
    exact ⟨hval, (link u v hr).resolve_left (fun he => hval (Fin.ext he))⟩

private theorem partition_complete {n : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, es, 3)) (hm : IsMonopolar (edgeGraph n es)) :
    ∃ B, B.Sublist (es.map Prod.fst ++ es.map Prod.snd) ∧ PartitionOK es B := by
  classical
  obtain ⟨A, hi, hc⟩ := hm
  let H := (edgeGraph n es).induce Aᶜ
  let ends := es.map Prod.fst ++ es.map Prod.snd
  let B := ends.filter fun a => decide (∃ v : ↥(Aᶜ), v.val.val = a)
  have of_mem (a) (ha : a ∈ B) : ∃ v : ↥(Aᶜ), v.val.val = a :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  have reach (u v : ↥(Aᶜ)) (h : Linked es u.val.val v.val.val) : H.Reachable u v := by
    by_cases he : u.val = v.val
    · rw [Subtype.ext he]
    · exact SimpleGraph.Adj.reachable (G := H) ⟨he, h.resolve_left (fun e => he (Fin.ext e))⟩
  refine ⟨B, List.filter_sublist, ?_, ?_⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hab, -⟩ := hw.2 (a, b) he
    let u : Fin n := ⟨a, ha⟩
    let v : Fin n := ⟨b, hb⟩
    have hadj : (edgeGraph n es).Adj u v := ⟨fun e => hab (congrArg Fin.val e), Or.inl he⟩
    by_cases hu : u ∈ A
    · rw [SimpleGraph.isIndepSet_iff] at hi
      have hv : v ∉ A := fun hv => hi hu hv hadj.ne hadj
      exact Or.inr (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem he),
        decide_eq_true ⟨⟨v, hv⟩, rfl⟩⟩)
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem he),
        decide_eq_true ⟨⟨u, hu⟩, rfl⟩⟩)
  · intro a ha b hb c hcMem
    obtain ⟨u, rfl⟩ := of_mem a ha
    obtain ⟨v, rfl⟩ := of_mem b hb
    obtain ⟨w, rfl⟩ := of_mem c hcMem
    intro huv hvw
    by_cases he : u = w
    · exact Or.inl (by rw [he])
    · exact Or.inr (hc u w he ((reach u v huv).trans (reach v w hvw))).2

/-! ### Checking the partition on raw frames -/

private def linkedRaw (E u v : List Bool) : Bool :=
  decide (decodeNat u = decodeNat v) || anyF joinsRaw (delimit u ++ v) E

-- The context contains the two previous vertices followed by the raw edge list.
private def checkTriple (p w : List Bool) : Bool :=
  let u := firstFrame p
  let v := firstFrame (afterFrame p)
  let E := afterFrame (afterFrame p)
  !(linkedRaw E u v && linkedRaw E v w) || linkedRaw E u w

private def checkRow (g v : List Bool) : Bool :=
  allF checkTriple (delimit (firstFrame g) ++ (delimit v ++ firstFrame (afterFrame g)))
    (afterFrame (afterFrame g))

private def checkFrom (g u : List Bool) : Bool :=
  allF checkRow (delimit u ++ g) (afterFrame g)

private def checkPartition (E V : List Bool) : Bool :=
  allF (fun t e => natMemRaw t (firstFrame e) || natMemRaw t (afterFrame e)) V E &&
    allF checkFrom (delimit E ++ V) V

private theorem checkPartition_iff {E V : List Bool} {es : List (ℕ × ℕ)} {B : List ℕ}
    (he : bitDecode E = some es) (hv : bitDecode V = some B) :
    checkPartition E V = true ↔ PartitionOK es B := by
  classical
  have cover : allF (fun t e => natMemRaw t (firstFrame e) || natMemRaw t (afterFrame e)) V E =
      es.all fun e => B.contains e.1 || B.contains e.2 := by
    refine allF_decode he fun e ⟨a, b⟩ h => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    rw [natMemRaw_eq hv, natMemRaw_eq hv, Option.some.inj ha, Option.some.inj hb]
  have cluster : allF checkFrom (delimit E ++ V) V = B.all fun a => B.all fun b => B.all fun c =>
      decide (Linked es a b → Linked es b c → Linked es a c) := by
    refine allF_decode hv fun u a ha => ?_
    rw [checkFrom, afterFrame_delimit]
    refine allF_decode hv fun v b hb => ?_
    simp only [checkRow, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hv fun w c hc => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [checkTriple, firstFrame_delimit, afterFrame_delimit, linkedRaw, anyF_joinsRaw he,
      Option.some.inj ha, Option.some.inj hb, Option.some.inj hc, Linked, Bool.or_eq_true,
      Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    tauto
  simp only [checkPartition, cover, cluster, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, decide_eq_true_eq, PartitionOK]

private theorem polyLinked {E u v : List Bool → List Bool} (he : IsPolyTime E)
    (hu : IsPolyTime u) (hv : IsPolyTime v) : IsPolyTime fun s => linkedRaw (E s) (u s) (v s) :=
  combine Bool.or (polyNatEq hu hv) (polyAnyF isPolyTime_joinsRaw (polyPack hu hv) he)

private theorem polyCheckPartition {E V : List Bool → List Bool} (he : IsPolyTime E)
    (hv : IsPolyTime V) : IsPolyTime fun s => checkPartition (E s) (V s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := f.comp f
  have v := (f.comp a).comp f
  have es := (f.comp a).comp a
  have triple : IsPolyTime fun s => checkTriple (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (combine Bool.and (polyLinked es u v) (polyLinked es v a)))
      (polyLinked es u a)
  have row : IsPolyTime fun s => checkRow (firstFrame s) (afterFrame s) :=
    polyAllF triple (polyPack u (polyPack a v)) es
  have fromVertex : IsPolyTime fun s => checkFrom (firstFrame s) (afterFrame s) :=
    polyAllF row (polyPack a f) (f.comp a)
  exact combine Bool.and (polyAllF
    (P := fun t e => natMemRaw t (firstFrame e) || natMemRaw t (afterFrame e))
    (combine Bool.or (polyNatMemRaw f (a.comp f)) (polyNatMemRaw f (a.comp a))) hv he)
    (polyAllF fromVertex (polyPack he hv) hv)

/-! ### Combining the partition and coloring certificates -/

private abbrev Certificate := List ℕ × List (ℕ × ℕ)

private def verify (q : List Bool × List Bool) : Bool :=
  let E := afterFrame q.1
  (bitDecode (α := ThreeColorabilityMonopolarInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkPartition E (firstFrame q.2) &&
    gcCheck (delimit (firstFrame q.1) ++ (delimit E ++ bitEncode (3 : ℕ))) (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have edges := x.comp polyAfterFrame
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have guards := combine Bool.and ((polyDecodable_prod polyDecodable_nat pairs) _ x)
    ((polyDecodable_prod (polyDecodable_list polyDecodable_nat) pairs) _ w)
  have part := polyCheckPartition edges (w.comp polyFirstFrame)
  have instance3 := polyPack (x.comp polyFirstFrame)
    (polyPack edges (polyConst (bitEncode (3 : ℕ))))
  have colors := (polyPair instance3 (w.comp polyAfterFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  refine polyFromRaw (combine Bool.and (combine Bool.and guards part) colors) fun ⟨s, t⟩ => ?_
  simp only [Function.comp_apply, show bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem verify_iff {x w : List Bool} {n : ℕ} {es cs : List (ℕ × ℕ)} {B : List ℕ}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some (B, cs)) :
    verify (x, w) = true ↔ PartitionOK es B ∧ ok n 3 es cs = true := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨hb, hc⟩ := decode_pair_fields hw
  have h3 : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode (3 : ℕ))) =
      some (n, es, 3) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hn, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, he, bitDecode_bitEncode, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    checkPartition_iff he hb, gcCheck, h3, hc]

private theorem partition_length {E : List Bool} {es : List (ℕ × ℕ)} {B : List ℕ}
    (he : bitDecode E = some es) (hb : B.Sublist (es.map Prod.fst ++ es.map Prod.snd)) :
    (bitEncode B).length ≤ 4 * E.length := by
  have h := ListNatPair.projection_length_le he
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap] at h ⊢
  refine (hb.flatMap fun a => delimit (bitEncode a)).length_le.trans ?_
  rw [List.flatMap_append, List.length_append]
  exact h

/-- **3-COLORABILITY OF MONOPOLAR GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityMonopolar_mem_NP :
    threeColorabilityMonopolarDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  unfold threeColorabilityMonopolarDec
  cases hx : bitDecode (α := ThreeColorabilityMonopolarInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, es⟩ := i
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨⟨hw, hm⟩, hf⟩
      obtain ⟨B, hb, hp⟩ := partition_complete (n := n) (es := es) hw hm
      obtain ⟨cs, hc, hl, hs⟩ := GraphColoring.Verification.complete
        (n := n) (es := es) (K := 3) hw hf
      refine ⟨bitEncode (B, cs), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr ⟨hp, hc⟩⟩
      have hB := partition_length (decode_pair_fields hx).2 hb
      have hE := length_afterFrame_le x
      have hm' := decoded_snd_list_length_le hx
      have hcs := GraphColoring.Verification.witness_length_le cs _ hs
      rw [hl] at hcs
      change (delimit (bitEncode B) ++ bitEncode cs).length ≤ _
      simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        obtain ⟨B, cs⟩ := cert
        obtain ⟨hp, hc⟩ := (verify_iff hx hw).mp hv
        obtain ⟨hg, hf⟩ := GraphColoring.Verification.sound hc
        exact ⟨⟨hg, partition_sound hp⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityMonopolar
