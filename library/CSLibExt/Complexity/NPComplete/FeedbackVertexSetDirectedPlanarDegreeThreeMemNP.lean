/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDirectedDegreeTwoMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.Preimage

/-!
# FEEDBACK VERTEX SET on planar digraphs with in- and out-degree at most three belongs to NP

The problem is the conjunction of two problems in NP:

* **All conditions except planarity.** As for degree two, a certificate consists of the deleted
  vertices and of ranks that increase along every arc that does not start at a deleted vertex
  (`FeedbackVertexSetDirectedDegreeTwo.Covered`). This needs no bound on the degrees. The degrees
  are tested only at the ends of the arcs, because the number of vertices is written in binary.
* **Planarity.** The test reads the number of vertices and the list of arcs, without the bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyEncode)
open FeedbackVertexSetDirectedDegreeTwo (FeedbackVertexSetDirectedInstance SimpleArcs DegreeAtMost
  FeedbackVertexSetDirectedFeasible Covered feasible_of_ranks ranks_of_feasible)
open PlanarKernelDegreeBounded (planarDec planar_mem_np)

/-! ### All conditions except planarity -/

/-- All conditions on a yes-instance except planarity. -/
private def Holds (i : FeedbackVertexSetDirectedInstance) : Prop :=
  SimpleArcs i ∧ DegreeAtMost i 3 ∧ (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧ FeedbackVertexSetDirectedFeasible i

/-- The conditions on an instance `i` and a certificate `c`, which lists the deleted vertices and
the ranks. The degrees are bounded only at the ends of the arcs. -/
private def Checks (i : FeedbackVertexSetDirectedInstance) (c : List ℕ × List (ℕ × ℕ)) : Prop :=
  SimpleArcs i ∧ (∀ a ∈ i.2.1, (i.2.1.filter fun b => b.2 = a.2).length ≤ 3 ∧
    (i.2.1.filter fun b => b.1 = a.1).length ≤ 3) ∧ (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧
    c.1.length ≤ i.2.2 ∧ ∀ a ∈ i.2.1, Covered c.1 c.2 a

/-- If each entry of a list agrees with at most `d` entries in the value of `f`, then `f` takes
every value on at most `d` entries. -/
private theorem length_filter_le {l : List (ℕ × ℕ)} (f : ℕ × ℕ → ℕ) {d : ℕ}
    (h : ∀ a ∈ l, (l.filter fun b => f b = f a).length ≤ d) (v : ℕ) :
    (l.filter fun b => f b = v).length ≤ d := by
  by_cases hv : ∃ a ∈ l, f a = v
  · obtain ⟨a, ha, rfl⟩ := hv
    exact h a ha
  · rw [List.filter_eq_nil_iff.mpr (by simpa using hv)]
    exact d.zero_le

private theorem Checks.holds {i : FeedbackVertexSetDirectedInstance} {c : List ℕ × List (ℕ × ℕ)}
    (h : Checks i c) : Holds i :=
  ⟨h.1, fun v _ => ⟨length_filter_le Prod.snd (fun a ha => (h.2.1 a ha).1) v,
    length_filter_le Prod.fst (fun a ha => (h.2.1 a ha).2) v⟩, h.2.2.1,
    feasible_of_ranks h.2.2.2.1 h.2.2.2.2⟩

/-- A bound on the length of the certificates in the length of the instance. -/
private noncomputable def bound : Polynomial ℕ :=
  2 * (.X * (2 * .X + 1)) + 1 + .X * (2 * (2 * .X + 1 + .X) + 1)

private theorem Holds.exists_checks {i : FeedbackVertexSetDirectedInstance} (h : Holds i) :
    ∃ c, Checks i c ∧ (bitEncode c).length ≤ bound.eval (bitEncode i).length := by
  obtain ⟨hi, hd, hK, hf⟩ := h
  obtain ⟨D, R, hD, hc, lD, bD, lR, bR⟩ := ranks_of_feasible hi hf
  refine ⟨(D, R), ⟨hi, fun a ha => ⟨(hd _ (hi.2 a ha).2.1).1, (hd _ (hi.2 a ha).1).2⟩, hK, hD, hc⟩,
    ?_⟩
  have hA : i.2.1.length ≤ (bitEncode i).length := (PolyRaw.length_le_encode_list _).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hn {v : ℕ} (hv : v < i.1) : (bitEncode v).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_nat_mono hv.le).trans (PolyRaw.length_encode_fst_le i)
  have h₁ := (PolyRaw.length_encode_list_le D _ fun v hv => hn (bD v hv)).trans
    (Nat.mul_le_mul_right _ (lD.trans hA))
  have h₂ := (PolyRaw.length_encode_list_le R (2 * (bitEncode i).length + 1 + (bitEncode i).length)
    fun a ha => by
      rw [PolyRaw.length_encode_prod]
      have := hn (bR a ha).1
      have := hn (bR a ha).2
      omega).trans (Nat.mul_le_mul_right _ (lR.trans hA))
  rw [PolyRaw.length_encode_prod]
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

open Classical in
attribute [local fun_prop] PolyRaw.le in
private theorem polyChecks :
    PolyRaw fun z : FeedbackVertexSetDirectedInstance × List ℕ × List (ℕ × ℕ) =>
      decide (Checks z.1 z.2) := by
  simp only [Checks, SimpleArcs, Covered, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### Membership in NP -/

/-- The digraph of an instance as a bit string, without the bound. -/
private def digraphBits (x : List Bool) : List Bool :=
  (bitDecode x).elim [] fun i : FeedbackVertexSetDirectedInstance => bitEncode (i.1, i.2.1)

/-- **FEEDBACK VERTEX SET belongs to NP on planar digraphs with in- and out-degree at most 3.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetDirectedPlanarDegreeThree_mem_NP :
    feedbackVertexSetDirectedPlanarDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  have ca := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have da := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have ci := polyCanonical_prod polyCanonical_nat (polyCanonical_prod ca polyCanonical_nat)
  have di := polyDecodable_prod polyDecodable_nat (polyDecodable_prod da polyDecodable_nat)
  let A : DecisionProblem := fun x => (bitDecode x).any fun i => decide (Holds i)
  have hA : A ∈ NP := mem_NP_of_polyRaw ci di
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) ca)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) da)
    (P := Holds) (fun x => by simp [A, Option.any_eq_true]) polyChecks
    (fun i c h => (of_decide_eq_true h).holds) bound fun i h =>
      h.exists_checks.imp fun c hc => ⟨decide_eq_true hc.1, hc.2⟩
  have hp : IsPolyTime digraphBits := PolyRaw.decodeElim ci di
    (.comp (.pair .fst (.comp .snd .fst)) ⟨bitEncode, polyEncode, fun _ => rfl⟩) []
  have h : feedbackVertexSetDirectedPlanarDegreeThreeDec =
      fun x => A x && (planarDec ∘ digraphBits) x := by
    funext x
    cases hx : bitDecode (α := FeedbackVertexSetDirectedInstance) x with
    | none => simp [feedbackVertexSetDirectedPlanarDegreeThreeDec, A, hx]
    | some i =>
      rw [Bool.eq_iff_iff]
      simp only [feedbackVertexSetDirectedPlanarDegreeThreeDec, planarDec, A, Function.comp_apply,
        digraphBits, hx, Option.any_some, Option.elim_some, bitDecode_bitEncode, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨fun ⟨⟨hw, hp, hd, hK⟩, hf⟩ => ⟨⟨hw, hd, hK, hf⟩, hw, hp⟩,
        fun ⟨⟨hw, hd, hK, hf⟩, _, hp⟩ => ⟨⟨hw, hp, hd, hK⟩, hf⟩⟩
  rw [h]
  exact Cslib.Complexity.and_mem_NP hA (comp_mem_NP planar_mem_np hp)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetDirectedPlanarDegreeThree
