/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.List

/-!
# A path certificate for PATH PUZZLE

The certificate lists the visited cells in order, including both door cells. The verifier `Check`
runs on the decoded instance and certificate. It checks that the instance is well formed, that the
listed cells lie in the grid and are pairwise distinct, that consecutive ones are adjacent, that the
first and the last are the cells of the first and the second door, and that every row and every
column contains as many of them as its clue says.

The grid area enters only the proof of the certificate bound, not the verifier. In particular
no loop runs for a number of steps given by a binary clue.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathPuzzle

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded values -/

-- The cells `p` and `q` are orthogonal neighbours.
private def Linked (p q : ℕ × ℕ) : Prop :=
  (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2 ∨ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1

private instance instDecidableRelLinked : DecidableRel Linked := fun p q => by
  unfold Linked
  infer_instance

-- The list `l` is a simple path of grid cells from the first door cell to the second one that meets
-- every row clue and every column clue, and the instance is well formed.
private def Check (i : PathPuzzleInstance) (l : List (ℕ × ℕ)) : Prop :=
  WellFormed i ∧ (∀ p ∈ l, p.1 < i.1.length ∧ p.2 < i.2.1.length) ∧ l.Nodup ∧ l.IsChain Linked ∧
    l.take 1 = [i.2.2.1.1] ∧ l.drop (l.length - 1) = [i.2.2.2.1] ∧
    ((List.range i.1.length).map fun r => l.countP fun p => p.1 = r) = i.1 ∧
    ((List.range i.2.1.length).map fun c => l.countP fun p => p.2 = c) = i.2.1

private instance instDecidableCheck (i : PathPuzzleInstance) (l : List (ℕ × ℕ)) :
    Decidable (Check i l) := by
  unfold Check WellFormed IsDoor
  infer_instance

private theorem isChain_iff_zip {α : Type} {R : α → α → Prop} :
    ∀ l : List α, l.IsChain R ↔ ∀ q ∈ l.zip (l.drop 1), R q.1 q.2
  | [] | [_] => by simp
  | _ :: b :: l => by simp [isChain_iff_zip (b :: l)]

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck :
    PolyRaw fun z : PathPuzzleInstance × List (ℕ × ℕ) => decide (Check z.1 z.2) := by
  simp only [Check, WellFormed, IsDoor, Linked, isChain_iff_zip, ← List.dedup_eq_self, ne_eq,
    List.countP_eq_length_filter, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem]
  fun_prop

/-! ### Accepted lists are the supports of the solutions -/

variable {i : PathPuzzleInstance}

private def xy (a : Cell i) : ℕ × ℕ := (a.1.val, a.2.val)

private theorem xy_injective : Function.Injective (xy (i := i)) := fun _ _ h =>
  Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

private theorem map_range_iff {f : ℕ → ℕ} {R : List ℕ} :
    (List.range R.length).map f = R ↔ ∀ r : Fin R.length, f r = R[r] := by
  simp [List.ext_getElem_iff (l₂ := R), Fin.forall_iff]

private theorem check_map_iff (l : List (Cell i)) : Check i (l.map xy) ↔
    WellFormed i ∧ l.Nodup ∧ l.IsChain (gridGraph i).Adj ∧
      (l.take 1).map xy = [i.2.2.1.1] ∧ (l.drop (l.length - 1)).map xy = [i.2.2.2.1] ∧
      (∀ r : Fin i.1.length, l.countP (fun v => v.1 = r) = i.1[r]) ∧
      ∀ c : Fin i.2.1.length, l.countP (fun v => v.2 = c) = i.2.1[c] := by
  have hb : ∀ p ∈ l.map xy, p.1 < i.1.length ∧ p.2 < i.2.1.length := by
    simp only [List.forall_mem_map]
    exact fun a _ => ⟨a.1.isLt, a.2.isLt⟩
  have ha (a b : Cell i) : Linked (xy a) (xy b) ↔ (gridGraph i).Adj a b := by
    simp [Linked, xy, gridGraph, SimpleGraph.pathGraph_adj, Fin.ext_iff]
  have hr (r : Fin i.1.length) :
      (l.map xy).countP (fun p => p.1 = r.val) = l.countP fun v => v.1 = r := by
    simp [List.countP_map, Function.comp_def, xy, Fin.val_inj]
  have hc (c : Fin i.2.1.length) :
      (l.map xy).countP (fun p => p.2 = c.val) = l.countP fun v => v.2 = c := by
    simp [List.countP_map, Function.comp_def, xy, Fin.val_inj]
  simp only [Check, iff_true_intro hb, true_and, List.nodup_map_iff xy_injective, List.isChain_map,
    ha, List.length_map, List.map_take, List.map_drop, map_range_iff, hr, hc]

private theorem sound {l : List (ℕ × ℕ)} (h : Check i l) :
    WellFormed i ∧ PathPuzzleFeasible i := by
  obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map (xy (i := i))) := by
    rw [Set.range_list_map]
    exact fun p hp => ⟨(⟨p.1, (h.2.1 p hp).1⟩, ⟨p.2, (h.2.1 p hp).2⟩), rfl⟩
  obtain ⟨hi, hd, hl, ha, hb, hr, hc⟩ := (check_map_iff l).mp h
  have hn : l ≠ [] := by
    rintro rfl
    simp at ha
  rw [List.drop_length_sub_one hn] at hb
  rw [List.take_one, List.head?_eq_some_head hn] at ha
  exact ⟨hi, _, _, (List.cons.inj ha).1, (List.cons.inj hb).1, .ofSupport l hn hl,
    .mk' (by simpa using hd), by simpa using hr, by simpa using hc⟩

-- For a well-formed feasible instance, the cells of a solution form an accepted certificate of
-- encoded length at most `m * m * (6 * m + 3)`, where `m` is the encoded length of the instance.
private theorem complete (hi : WellFormed i) (hf : PathPuzzleFeasible i) :
    ∃ l, Check i l ∧ (bitEncode l).length ≤
      (bitEncode i).length * (bitEncode i).length * (6 * (bitEncode i).length + 3) := by
  obtain ⟨a, b, ha, hb, W, hp, hr, hc⟩ := hf
  refine ⟨W.support.map xy, (check_map_iff _).mpr
    ⟨hi, hp.support_nodup, W.isChain_adj_support, ?_, ?_, hr, hc⟩, ?_⟩
  · simp [List.take_one, List.head?_eq_some_head W.support_ne_nil, xy, ha]
  · rw [List.drop_length_sub_one W.support_ne_nil]
    simp [xy, hb]
  have hR : i.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le i)
  have hC : i.2.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hs {n k : ℕ} (h : k < n) : (bitEncode k).length ≤ n := by
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    exact h.trans Nat.lt_two_pow_self
  refine (PolyRaw.length_encode_list_le _ (3 * (bitEncode i).length + 1) ?_).trans
    (Nat.mul_le_mul ?_ (by omega))
  · rw [List.forall_mem_map]
    intro v _
    have h₁ := hs v.1.isLt
    have h₂ := hs v.2.isLt
    rw [PolyRaw.length_encode_prod]
    simp only [xy]
    omega
  · rw [List.length_map]
    refine hp.support_nodup.length_le_card.trans ?_
    simpa [Cell] using Nat.mul_le_mul hR hC

/-- **PATH PUZZLE with complete row and column information belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem pathPuzzle_mem_NP :
    pathPuzzleDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  have cd := polyCanonical_prod cp cn
  have dd := polyDecodable_prod dp dn
  refine mem_NP_of_polyRaw (α := PathPuzzleInstance) (β := List (ℕ × ℕ))
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cd cd)))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dd dd)))
    (polyCanonical_list cp) (polyDecodable_list dp)
    (P := fun i => WellFormed i ∧ PathPuzzleFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * Polynomial.X * (6 * Polynomial.X + 3)) fun i h => ?_
  · cases h : bitDecode (α := PathPuzzleInstance) x <;> simp [pathPuzzleDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.PathPuzzle
