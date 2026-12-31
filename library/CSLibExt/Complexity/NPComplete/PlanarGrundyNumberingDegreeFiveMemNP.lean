/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeFiveDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphGrundyNumberingMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.NPClosure
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# GRAPH GRUNDY NUMBERING for planar digraphs with in- and out-degrees at most 5 belongs to NP

INSTANCE: a directed graph `G = (V, A)` whose underlying graph is planar and in which no vertex
has in-degree or out-degree exceeding `5`.
QUESTION: does `G` have a Grundy numbering, i.e., a function `f : V → ℤ₀⁺` such that, for each
`v ∈ V`, `f(v)` is the least nonnegative integer not contained in the set
`{f(u) : u ∈ V, (v, u) ∈ A}`?

The decision problem is the conjunction of three problems on the same bit string: GRAPH GRUNDY
NUMBERING itself, which belongs to NP (`GraphGrundyNumbering.graphGrundyNumbering_mem_NP`);
recognition of a well-formed arc list whose underlying undirected graph is planar, which belongs
to NP (`PlanarKernelDegreeBounded.planar_mem_np`); and the degree bounds, which are decided in
polynomial time. A vertex of positive out-degree is the tail of some arc, and a vertex of
positive in-degree the head of some arc, so the degree test only counts, for each arc, the arcs
with the same tail and the arcs with the same head. NP is closed under conjunction and under
intersection with P.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT56] GRAPH GRUNDY NUMBERING,
comment: "Remains NP-complete when restricted to planar graphs in which no vertex has in- or
out-degree exceeding 5 [Fraenkel and Yesha, 1977]".
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeFive

open GraphGrundyNumbering (GraphGrundyNumberingInstance GraphGrundyNumberingFeasible
  graphGrundyNumberingDec graphGrundyNumbering_mem_NP)
open PlanarGrundyNumberingDegreeBounded (inDegree outDegree)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := GraphGrundyNumberingInstance

/-- For every arc, at most `5` arcs share its tail and at most `5` share its head. -/
private def degreeTest (i : Inst) : Bool :=
  i.2.all fun a => decide ((i.2.filter fun b => decide (b.1 = a.1)).length ≤ 5) &&
    decide ((i.2.filter fun b => decide (b.2 = a.2)).length ≤ 5)

attribute [local fun_prop] PolyRaw.le in
private theorem polyDegreeTest : PolyRaw degreeTest := by
  unfold degreeTest
  fun_prop

/-- The degree bounds as a decision problem over bit strings. -/
private def degreeDec : DecisionProblem := fun x => (bitDecode (α := Inst) x).elim false degreeTest

private theorem degreeDec_mem_P : degreeDec ∈ Cslib.Complexity.P :=
  PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    polyDegreeTest false

/-- On a well-formed instance, the out-degree of `v` is the number of arcs with tail `v`. -/
private theorem outDegree_eq {i : Inst} (hw : GraphGrundyNumbering.WellFormed i) (v : Fin i.1) :
    outDegree i v = (i.2.filter fun b => decide (b.1 = (v : ℕ))).length := by
  rw [outDegree, ← List.toFinset_card_of_nodup (hw.1.filter _)]
  refine Finset.card_bij (fun u _ => ((v : ℕ), (u : ℕ))) (fun u hu => ?_)
    (fun u _ w _ h => Fin.ext (Prod.ext_iff.mp h).2) (fun b hb => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [hu]
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hb
    exact ⟨⟨b.2, (hw.2 b hb.1).2.1⟩, by simpa [← hb.2] using hb.1, by simp [← hb.2]⟩

/-- On a well-formed instance, the in-degree of `v` is the number of arcs with head `v`. -/
private theorem inDegree_eq {i : Inst} (hw : GraphGrundyNumbering.WellFormed i) (v : Fin i.1) :
    inDegree i v = (i.2.filter fun b => decide (b.2 = (v : ℕ))).length := by
  rw [inDegree, ← List.toFinset_card_of_nodup (hw.1.filter _)]
  refine Finset.card_bij (fun u _ => ((u : ℕ), (v : ℕ))) (fun u hu => ?_)
    (fun u _ w _ h => Fin.ext (Prod.ext_iff.mp h).1) (fun b hb => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [hu]
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hb
    exact ⟨⟨b.1, (hw.2 b hb.1).1⟩, by simpa [← hb.2] using hb.1, by simp [← hb.2]⟩

/-- An empty filter has length `0`. -/
private theorem length_filter_eq_zero {l : List (ℕ × ℕ)} {p : ℕ × ℕ → Bool}
    (h : ∀ b ∈ l, p b = false) : (l.filter p).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact fun b hb => by simp [h b hb]

/-- On a well-formed instance, the degree test decides the degree bounds. -/
private theorem degreeTest_iff {i : Inst} (hw : GraphGrundyNumbering.WellFormed i) :
    degreeTest i = true ↔ ∀ v, inDegree i v ≤ 5 ∧ outDegree i v ≤ 5 := by
  simp only [degreeTest, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h v
    rw [inDegree_eq hw, outDegree_eq hw]
    constructor
    · by_cases hv : ∃ a ∈ i.2, a.2 = (v : ℕ)
      · obtain ⟨a, ha, hav⟩ := hv
        simpa only [hav] using (h a ha).2
      · rw [length_filter_eq_zero fun b hb => by simpa using fun e => hv ⟨b, hb, e⟩]
        omega
    · by_cases hv : ∃ a ∈ i.2, a.1 = (v : ℕ)
      · obtain ⟨a, ha, hav⟩ := hv
        simpa only [hav] using (h a ha).1
      · rw [length_filter_eq_zero fun b hb => by simpa using fun e => hv ⟨b, hb, e⟩]
        omega
  · intro h a ha
    obtain ⟨h1, h2, -⟩ := hw.2 a ha
    have ho := (h ⟨a.1, h1⟩).2
    have hi := (h ⟨a.2, h2⟩).1
    rw [outDegree_eq hw] at ho
    rw [inDegree_eq hw] at hi
    exact ⟨ho, hi⟩

/-- The decision problem is the conjunction of GRAPH GRUNDY NUMBERING, planarity of a
well-formed arc list, and the degree bounds. -/
private theorem dec_eq :
    planarGrundyNumberingDegreeFiveDec =
      (fun x => graphGrundyNumberingDec x && PlanarKernelDegreeBounded.planarDec x) ⊓
        degreeDec := by
  funext x
  change _ = ((graphGrundyNumberingDec x && PlanarKernelDegreeBounded.planarDec x) &&
    degreeDec x)
  cases h : bitDecode (α := Inst) x with
  | none =>
    simp [planarGrundyNumberingDegreeFiveDec, graphGrundyNumberingDec,
      PlanarKernelDegreeBounded.planarDec, degreeDec, h]
  | some i =>
    have hk : PlanarKernelDegreeBounded.planarDec x = true ↔
        GraphGrundyNumbering.WellFormed i ∧
          (SimpleGraph.fromRel (GraphGrundyNumbering.Graph i).Adj).IsPlanar := by
      simp only [PlanarKernelDegreeBounded.planarDec, h, decide_eq_true_eq]
      exact Iff.rfl
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, hk]
    simp only [planarGrundyNumberingDegreeFiveDec, graphGrundyNumberingDec, degreeDec, h,
      Option.elim_some, decide_eq_true_eq]
    unfold WellFormed
    constructor
    · rintro ⟨⟨hw, hp, hd⟩, hf⟩
      exact ⟨⟨⟨hw, hf⟩, hw, hp⟩, (degreeTest_iff hw).mpr hd⟩
    · rintro ⟨⟨⟨hw, hf⟩, -, hp⟩, hd⟩
      exact ⟨⟨hw, hp, (degreeTest_iff hw).mp hd⟩, hf⟩

/-- **GRAPH GRUNDY NUMBERING for planar digraphs with in- and out-degrees at most `5` belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem planarGrundyNumberingDegreeFive_mem_NP :
    planarGrundyNumberingDegreeFiveDec ∈ Cslib.Complexity.NP := by
  rw [dec_eq]
  exact inf_mem_NP_of_mem_P
    (Cslib.Complexity.and_mem_NP graphGrundyNumbering_mem_NP
      PlanarKernelDegreeBounded.planar_mem_np)
    degreeDec_mem_P

end MetaMathlibExt.Complexity.NPComplete.PlanarGrundyNumberingDegreeFive
