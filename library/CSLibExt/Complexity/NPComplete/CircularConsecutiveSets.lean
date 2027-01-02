/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularConsecutiveSetsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConsecutiveSetsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to CIRCULAR CONSECUTIVE SETS

This module proves `satDec_polyManyOneRed_circularConsecutiveSets`: SAT has a polynomial-time
many-one reduction to CIRCULAR CONSECUTIVE SETS. The proof below is derived here. It composes the
reduction from SAT to CONSECUTIVE SETS with the following map from linear to circular instances.

Shift every symbol `x` to `x + 1`, which frees the symbol `0`, and add the subset `{0}`. An
instance with alphabet size `s`, subsets `C` and bound `K > 0` becomes the instance with alphabet
size `s + 1`, subsets `{0}` and `{x + 1 : x ∈ S}` for `S ∈ C`, and bound `K + 1`.

* A linear solution `w` gives the circular solution `0 (w + 1)`, where `w + 1` is the shifted
  string.
* A circular solution contains `0`, so it is `u 0 v`. No shifted subset contains `0`, so each of
  its blocks in `u 0 v u 0 v` lies in `u`, in `v u` or in `v`, hence in `v u`, whose length is at
  most `K`. Removing any further `0` from `v u` and shifting back gives a linear solution.

Instances with `K = 0` and bitstrings that do not decode are mapped to a fixed no-instance.

## References

* K. S. Booth, *PQ-Tree Algorithms*, Ph.D. thesis, University of California, Berkeley (1975)
  (not read; unverified).
* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [SR18] CONSECUTIVE SETS, comment (not read;
  unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyDecodable_nat polyDecodable_prod
  polyDecodable_list)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open ConsecutiveSets (ConsecutiveSetsInstance ConsecutiveSetsFeasible consecutiveSetsDec
  satDec_polyManyOneRed_consecutiveSets)

/-! ### The map on instances -/

-- A fixed ill-formed instance: its bound is `0`.
private def noInst : CircularConsecutiveSetsInstance := (0, [], 0)

private def shift (S : List ℕ) : List ℕ := S.map (· + 1)

private def toCircular (i : ConsecutiveSetsInstance) : CircularConsecutiveSetsInstance :=
  if 0 < i.2.2 then (i.1 + 1, [0] :: i.2.1.map shift, i.2.2 + 1) else noInst

private theorem poly_toCircular : PolyRaw toCircular := by
  have hs : PolyRaw (fun i : ConsecutiveSetsInstance => i.1 + 1) := PolyRaw.fst.comp PolyRaw.succ
  have hC : PolyRaw (fun i : ConsecutiveSetsInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hK : PolyRaw (fun i : ConsecutiveSetsInstance => i.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hS : PolyRaw shift :=
    PolyRaw.id.listMap (f := fun _ x => x + 1) (PolyRaw.snd.comp PolyRaw.succ)
  have hm : PolyRaw (fun i : ConsecutiveSetsInstance => i.2.1.map shift) :=
    hC.listMap (f := fun _ S => shift S) (PolyRaw.snd.comp hS)
  have hp : PolyRaw (fun i : ConsecutiveSetsInstance => decide (0 < i.2.2)) :=
    ((PolyRaw.const 0).pair hK).comp PolyRaw.natLt
  exact (PolyRaw.ite hp (hs.pair (((PolyRaw.const [0]).cons hm).pair (hK.comp PolyRaw.succ)))
    (PolyRaw.const noInst)).congr fun i => by simp [toCircular]

/-! ### Correctness on instances -/

-- A block that avoids the symbol `a` does not cross an occurrence of `a`.
private theorem infix_of_append_cons {b x y : List ℕ} {a : ℕ} (hb : a ∉ b)
    (h : b <:+: x ++ a :: y) : b <:+: x ∨ b <:+: y := by
  obtain ⟨p, q, h⟩ := h
  rcases List.append_eq_append_iff.mp h with ⟨c, rfl, -⟩ | ⟨c, hc, hq⟩
  · exact Or.inl ⟨p, c, rfl⟩
  · cases c with
    | nil => exact Or.inl ⟨p, [], by simpa using hc⟩
    | cons e c =>
      simp only [List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      rcases List.append_eq_append_iff.mp hc with ⟨d, -, rfl⟩ | ⟨d, -, hd⟩
      · exact absurd (by simp) hb
      · cases d with
        | nil =>
          rw [List.nil_append] at hd
          exact absurd (by simp [← hd]) hb
        | cons e d =>
          simp only [List.cons_append, List.cons.injEq] at hd
          exact Or.inr ⟨d, q, by rw [hd.2]⟩

private theorem zero_notMem_shift (S : List ℕ) : 0 ∉ shift S := by simp [shift]

private theorem map_sub_one_shift (S : List ℕ) : (shift S).map (· - 1) = S := by
  have h : Function.comp (fun x : ℕ => x - 1) (fun x : ℕ => x + 1) = id :=
    funext fun x => by
      change x + 1 - 1 = x
      omega
  rw [shift, List.map_map, h, List.map_id]

private theorem wellFormed_iff {s K : ℕ} {C : List (List ℕ)} (hK : 0 < K) :
    ConsecutiveSets.WellFormed (s, C, K) ↔
      WellFormed (s + 1, [0] :: C.map shift, K + 1) := by
  simp [ConsecutiveSets.WellFormed, WellFormed, hK, shift,
    List.nodup_map_iff (add_left_injective 1)]

private theorem circular_of_linear {s K : ℕ} {C : List (List ℕ)}
    (h : ConsecutiveSetsFeasible (s, C, K)) :
    CircularConsecutiveSetsFeasible (s + 1, [0] :: C.map shift, K + 1) := by
  obtain ⟨w, hl, hw, hC⟩ := h
  refine ⟨0 :: shift w, by simpa [shift] using hl, fun x hx => ?_, fun S hS => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.succ_pos s
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact Nat.succ_lt_succ (hw y hy)
  · rcases List.mem_cons.1 hS with rfl | hS
    · exact ⟨[0], ⟨[], shift w ++ 0 :: shift w, by simp⟩, .refl _⟩
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hS
      obtain ⟨b, hb, hp⟩ := hC T hT
      exact ⟨shift b, ((hb.map _).trans (List.suffix_cons 0 _).isInfix).trans
        (List.prefix_append _ _).isInfix, hp.map _⟩

private theorem linear_of_circular {s K : ℕ} {C : List (List ℕ)}
    (h : CircularConsecutiveSetsFeasible (s + 1, [0] :: C.map shift, K + 1)) :
    ConsecutiveSetsFeasible (s, C, K) := by
  obtain ⟨w, hl, hw, hC⟩ := h
  have h0 : 0 ∈ w := by
    obtain ⟨b, hb, hp⟩ := hC [0] List.mem_cons_self
    simpa using hb.subset (hp.mem_iff.2 (List.mem_singleton_self 0))
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h0
  refine ⟨((v ++ u).filter (· ≠ 0)).map (· - 1), ?_, fun x hx => ?_, fun S hS => ?_⟩
  · rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_append, List.length_cons] at hl ⊢
    omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hy, hy0⟩ := List.mem_filter.1 hy
    have hlt : y < s + 1 := hw y (by
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      tauto)
    have hy0 : y ≠ 0 := by simpa using hy0
    change y - 1 < s
    omega
  · obtain ⟨b, hb, hp⟩ := hC (shift S) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨S, hS, rfl⟩))
    have hb0 : 0 ∉ b := fun h => zero_notMem_shift S (hp.mem_iff.1 h)
    have hz : b <:+: v ++ u := by
      have hb' : b <:+: u ++ 0 :: ((v ++ u) ++ 0 :: v) := by simpa using hb
      rcases infix_of_append_cons hb0 hb' with h | h
      · exact h.trans (List.suffix_append v u).isInfix
      · rcases infix_of_append_cons hb0 h with h | h
        · exact h
        · exact h.trans (List.prefix_append v u).isInfix
    have hf : b.filter (· ≠ 0) = b :=
      List.filter_eq_self.2 fun x hx => by simpa using ne_of_mem_of_not_mem hx hb0
    refine ⟨(b.filter (· ≠ 0)).map (· - 1), (hz.filter _).map _, ?_⟩
    have hp' := hp.map (· - 1)
    rwa [map_sub_one_shift, ← hf] at hp'

private theorem not_wellFormed_noInst : ¬ WellFormed noInst := fun h => Nat.lt_irrefl 0 h.2

private theorem toCircular_correct (i : ConsecutiveSetsInstance) :
    ConsecutiveSets.WellFormed i ∧ ConsecutiveSetsFeasible i ↔
      WellFormed (toCircular i) ∧ CircularConsecutiveSetsFeasible (toCircular i) := by
  obtain ⟨s, C, K⟩ := i
  by_cases hK : 0 < K
  · simp only [toCircular, hK, ↓reduceIte]
    exact and_congr (wellFormed_iff hK) ⟨circular_of_linear, linear_of_circular⟩
  · simp only [toCircular, hK, ↓reduceIte]
    exact ⟨fun h => absurd h.1.2 hK, fun h => absurd h.1 not_wellFormed_noInst⟩

/-! ### The reduction on bit strings -/

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ConsecutiveSetsInstance) x).elim noInst toCircular)

private theorem polyReduce : ComplexityTheory.IsPolyTime reduce :=
  (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
        polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat))
    poly_toCircular noInst).comp polyEncode

private theorem reduce_correct (x : List Bool) :
    consecutiveSetsDec x = circularConsecutiveSetsDec (reduce x) := by
  simp only [consecutiveSetsDec, circularConsecutiveSetsDec, reduce, bitDecode_bitEncode]
  cases bitDecode (α := ConsecutiveSetsInstance) x with
  | none => simp [not_wellFormed_noInst]
  | some i => exact decide_eq_decide.2 (toCircular_correct i)

/-- **SAT reduces to CIRCULAR CONSECUTIVE SETS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR18], comment; Booth (1975). -/
public theorem satDec_polyManyOneRed_circularConsecutiveSets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec circularConsecutiveSetsDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_consecutiveSets
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets
