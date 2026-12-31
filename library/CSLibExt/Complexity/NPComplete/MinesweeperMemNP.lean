/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinesweeperDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Minesweeper consistency belongs to NP

The board dimensions are binary, so a bitmap of the whole board need not be short.
For a well-formed feasible board, concatenate the lists of mines counted by the clues.
This gives a witness with at most eight pairs of coordinates per clue. The verifier
removes repeated coordinates before counting the neighbours of each clue.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Minesweeper

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Cell := ℕ × ℕ
private abbrev Clue := ℕ × ℕ × ℕ

private def neighbour (c : Clue) (m : Cell) : Bool :=
  decide (m.1 ≤ c.1 + 1) && decide (c.1 ≤ m.1 + 1) &&
    decide (m.2 ≤ c.2.1 + 1) && decide (c.2.1 ≤ m.2 + 1) && !(m == (c.1, c.2.1))

private def fits (i : MinesweeperInstance) (ms : List Cell) : Prop :=
  (∀ m ∈ ms, m.1 < i.1 ∧ m.2 < i.2.1) ∧
    ∀ c ∈ i.2.2, (c.1, c.2.1) ∉ ms ∧ (ms.filter (neighbour c)).length = c.2.2

private def check (i : MinesweeperInstance) (ms : List Cell) : Bool :=
  let mines := ms.dedup
  i.2.2.all (fun c => decide (c.1 < i.1 ∧ c.2.1 < i.2.1 ∧ c.2.2 ≤ 8)) &&
    (mines.all (fun m => decide (m.1 < i.1 ∧ m.2 < i.2.1)) &&
      i.2.2.all fun c => !decide ((c.1, c.2.1) ∈ mines) &&
        decide ((mines.filter (neighbour c)).length = c.2.2))

private theorem check_iff (i : MinesweeperInstance) (ms : List Cell) :
    check i ms = true ↔ WellFormed i ∧ fits i ms.dedup := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, WellFormed, fits]

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : MinesweeperInstance × List Cell => check z.1 z.2) := by
  delta check neighbour
  simp only [beq_eq_decide]
  fun_prop

private theorem short_mines {i : MinesweeperInstance} (hw : WellFormed i)
    (hf : MinesweeperFeasible i) :
    ∃ ms : List Cell, fits i ms.dedup ∧ ms.length ≤ 8 * i.2.2.length := by
  obtain ⟨M, hM, hb, hc⟩ := hf
  let localMines := fun c : Clue => M.filter (neighbour c)
  have hsub : i.2.2.flatMap localMines ⊆ M := by
    intro m hm
    obtain ⟨c, -, hm⟩ := List.mem_flatMap.mp hm
    exact (List.mem_filter.mp hm).1
  refine ⟨i.2.2.flatMap localMines, ⟨fun m hm => hb m (hsub (List.mem_dedup.mp hm)), ?_⟩, ?_⟩
  · intro c h
    refine ⟨fun hm => (hc c h).1 (hsub (List.mem_dedup.mp hm)), ?_⟩
    -- The shortened placement keeps exactly the same neighbours of this clue.
    refine Eq.trans (List.Perm.length_eq ?_) (hc c h).2
    refine (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) (hM.filter _)).2 ?_
    intro m
    simp only [List.mem_filter, List.mem_dedup]
    exact ⟨fun hm => ⟨hsub hm.1, hm.2⟩, fun hm =>
      ⟨List.mem_flatMap.mpr ⟨c, h, List.mem_filter.mpr hm⟩, hm.2⟩⟩
  · rw [List.length_flatMap, Nat.mul_comm]
    have hsum := List.sum_le_length_nsmul (i.2.2.map fun c => (localMines c).length) 8 (by
      intro n hn
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp hn
      exact (hc c h).2.trans_le (hw c h).2.2)
    simpa [smul_eq_mul, Function.comp_def] using hsum

private theorem certificate_bound {i : MinesweeperInstance} {ms : List Cell}
    (hf : fits i ms.dedup) (hl : ms.length ≤ 8 * i.2.2.length) :
    (bitEncode ms).length ≤ 8 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hlen : i.2.2.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have he : ∀ m ∈ ms, (bitEncode m).length ≤ (bitEncode i).length := by
    intro m hm
    obtain ⟨ha, hb⟩ := hf.1 m (List.mem_dedup.mpr hm)
    have ha' := PolyRaw.length_encode_nat_mono ha.le
    have hb' := PolyRaw.length_encode_nat_mono hb.le
    rw [PolyRaw.length_encode_prod m, PolyRaw.length_encode_prod i, PolyRaw.length_encode_prod i.2]
    omega
  exact (PolyRaw.length_encode_list_le _ _ he).trans
    (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 8 hlen)))

/-- **MINESWEEPER CONSISTENCY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minesweeper_mem_NP :
    minesweeperDec ∈ Cslib.Complexity.NP := by
  have hc : PolyCanonical Cell := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd : PolyDecodable Cell := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyCanonical MinesweeperInstance := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat hc)))
  have hi' : PolyDecodable MinesweeperInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hd)))
  open Polynomial in
    refine mem_NP_of_polyRaw hi hi' (polyCanonical_list hc) (polyDecodable_list hd)
      (P := fun i => WellFormed i ∧ MinesweeperFeasible i) ?_ polyCheck ?_
      (C 8 * X * (C 2 * X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := MinesweeperInstance) x <;> simp [minesweeperDec, hx]
  · intro i ms h
    obtain ⟨hw, hf⟩ := (check_iff i ms).mp h
    exact ⟨hw, ms.dedup, List.nodup_dedup _, hf⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨ms, hms, hl⟩ := short_mines hw hf
    refine ⟨ms, (check_iff i ms).mpr ⟨hw, hms⟩, ?_⟩
    simpa using certificate_bound hms hl

end MetaMathlibExt.Complexity.NPComplete.Minesweeper
