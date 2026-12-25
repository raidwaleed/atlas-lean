/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KColorabilityC4TriangleFreeSatDecPolyManyOneRedKColorabilityC4TriangleFree
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC5FreeSatDecPolyManyOneRedThreeColorabilityC5Free
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Reductions for forbidden graphs with short cycles

Filter the outputs of two existing reductions. Testing the source restrictions is
necessary: the witness of a many-one reduction need not return a well-formed instance
on a no-input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

open SimpleGraph Cslib.Complexity
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring (Graph GraphColoringInstance GraphColoringFeasible)

private theorem restrict {h : ℕ} (H : SimpleGraph (Fin h))
    (P : GraphColoringInstance → Prop) (t : List Bool → Bool) (ht : IsPolyTime t)
    (correct : ∀ x (i : GraphColoringInstance), bitDecode x = some i →
      GraphColoring.WellFormed i → (t x = true ↔ P i))
    (avoid : ∀ i, P i → ¬ H.IsIndContained (Graph i)) :
    PolyManyOneRed (fun x =>
      match bitDecode (α := GraphColoringInstance) x with
      | some i => @decide (GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ P i ∧ GraphColoringFeasible i)
          (Classical.propDecidable _)
      | none => false) (chromaticNumberHFreeGraphsDec H) := by
  let bad : GraphColoringInstance := (0, [], 0)
  have no : chromaticNumberHFreeGraphsDec H (bitEncode bad) = false := by
    simp [chromaticNumberHFreeGraphsDec, bitDecode_bitEncode, WellFormed, bad]
  refine ⟨fun x => if t x then x else bitEncode bad,
    polyIte ht (show IsPolyTime (fun x : List Bool => x) from ⟨Turing.idComputableInPolyTime _⟩)
      (polyConst (bitEncode bad)), fun x => ?_⟩
  dsimp only
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none =>
    by_cases h : t x = true
    · simp [h, chromaticNumberHFreeGraphsDec, hd]
    · simp [h, no]
  | some i =>
    apply Bool.eq_iff_iff.mpr
    by_cases hw : GraphColoring.WellFormed i
    · have eq := correct x i hd hw
      by_cases h : t x = true
      · have hp := eq.mp h
        simp only [h, ↓reduceIte, chromaticNumberHFreeGraphsDec, hd]
        simp only [decide_eq_true_eq]
        simp [hw, hp, WellFormed, avoid i hp]
      · simp [h, no, mt eq.mpr h]
    · by_cases h : t x = true
      · simp [h, chromaticNumberHFreeGraphsDec, hd, WellFormed, hw]
      · simp [h, hw, no]

/-- If a fixed finite graph `H` contains an induced triangle or four-cycle, SAT reduces
in polynomial time by a many-one reduction to coloring `H`-free graphs. -/
public theorem shortCycle {h : ℕ} (H : SimpleGraph (Fin h))
    (hc : (⊤ : SimpleGraph (Fin 3)).IsIndContained H ∨ (cycleGraph 4).IsIndContained H) :
    PolyManyOneRed Cslib.CookLevin.satDec (chromaticNumberHFreeGraphsDec H) := by
  obtain ⟨tri, ht, st⟩ := GraphColoring.exists_isPolyTime_isIndContained
    (⊤ : SimpleGraph (Fin 3)) (by decide)
  obtain ⟨sq, hq, sqspec⟩ := GraphColoring.exists_isPolyTime_isIndContained (cycleGraph 4)
    (by decide)
  let P (i : GraphColoringInstance) := ¬ (cycleGraph 4).IsIndContained (Graph i) ∧
    (Graph i).CliqueFree 3
  have source := KColorabilityC4TriangleFree.satDec_polyManyOneRed_kColorabilityC4TriangleFree
  apply source.trans
  have hh := IsPolyTime.combine Bool.and (polyNotB hq) (polyNotB ht)
  have red := restrict H P _ hh (by
    intro x i hd hw
    have htri : tri x = true ↔ ¬ (Graph i).CliqueFree 3 :=
      (st x i hd hw).trans (top_isIndContained_iff_top_isContained.trans
        (not_cliqueFree_iff_top_isContained 3).symm)
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, htri,
      sqspec x i hd hw, not_not, P]) (by
    intro i hi he
    rcases hc with h | h
    · exact (not_cliqueFree_iff_top_isContained 3).mpr (h.trans he).isContained hi.2
    · exact hi.1 (h.trans he))
  obtain ⟨f, hf, h⟩ := red
  refine ⟨f, hf, fun x => ?_⟩
  rw [← h x]
  unfold KColorabilityC4TriangleFree.kColorabilityC4TriangleFreeDec
  dsimp only
  apply Bool.eq_iff_iff.mpr
  cases bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    dsimp only
    simp only [decide_eq_true_eq]
    simp only [KColorabilityC4TriangleFree.WellFormed, WellFormed, P, and_assoc]

/-- If a fixed finite graph `H` contains an induced five-cycle, SAT reduces in polynomial
time by a many-one reduction to coloring `H`-free graphs. -/
public theorem fiveCycle {h : ℕ} (H : SimpleGraph (Fin h)) (hc : (cycleGraph 5).IsIndContained H) :
    PolyManyOneRed Cslib.CookLevin.satDec (chromaticNumberHFreeGraphsDec H) := by
  obtain ⟨pent, ht, spec⟩ := GraphColoring.exists_isPolyTime_isIndContained (cycleGraph 5)
    (by decide)
  let P (i : GraphColoringInstance) := ¬ (cycleGraph 5).IsIndContained (Graph i) ∧ i.2.2 = 3
  apply ThreeColorabilityC5Free.satDec_polyManyOneRed_threeColorabilityC5Free.trans
  have hk := polyNatEq (polyAfterFrame.comp polyAfterFrame) (polyConst (encodeNat 3))
  have hh := IsPolyTime.combine Bool.and (polyNotB ht) hk
  have red := restrict H P _ hh (by
    intro x i hd hw
    have he : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hd).2).2
    simp only [P, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, spec x i hd hw,
      Function.comp_apply, he, decide_eq_true_eq]
    rfl) (by intro i hi he; exact hi.1 (hc.trans he))
  obtain ⟨f, hf, h⟩ := red
  refine ⟨f, hf, fun x => ?_⟩
  rw [← h x]
  unfold ThreeColorabilityC5Free.threeColorabilityC5FreeDec
  dsimp only
  apply Bool.eq_iff_iff.mpr
  cases bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    dsimp only
    simp only [decide_eq_true_eq]
    simp only [ThreeColorabilityC5Free.WellFormed, WellFormed, P, and_assoc]

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
