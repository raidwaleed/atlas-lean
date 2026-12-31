/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsHardness
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to `1|chains(l)|Cmax`

`satDec_polyManyOneRed_singleMachineChainsTimeLagMakespan`: a polynomial-time many-one reduction
from SAT to single-machine scheduling with chains, one common time lag `l` and a makespan bound.

The reduction goes through PARTITION. Numbers with total `b` are doubled to items `xs` with total
`2 * b`, and the question becomes whether some of the items total `b`. The scheduling instance has
one chain of three jobs with processing times `0`, `1`, `0`, one job outside the chain per item,
whose processing time is that item, time lag `b` and bound `2 * b + 1`. The chain needs the whole
time up to the bound, so its middle job runs exactly in `[b, b + 1)`. The other jobs have total
length `2 * b` and run in the two windows `[0, b)` and `[b + 1, 2 * b + 1)`, so the jobs of either
window total `b`.

The numbers are written in binary. Since PARTITION is NP-hard only for binary numbers unless
P = NP, this reduction does not show that the scheduling problem is NP-hard in the strong sense.

This reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan

open BitstringEncoding ComplexityTheory Partition
open Computability (encodeNat)

/-! ### The scheduling instance -/

-- From items `xs` and a target `b`: the chain `0 → 1 → 2` of jobs with processing times `0`, `1`,
-- `0`, a job `j + 3` with processing time `xs.getD j 0` per item, time lag `b`, bound `2 * b + 1`.
private def inst (b : ℕ) (xs : List ℕ) : SingleMachineChainsTimeLagMakespanInstance :=
  (0 :: 1 :: 0 :: xs, [[0, 1, 2]], b, 2 * b + 1)

private theorem wellFormed_inst (b : ℕ) (xs : List ℕ) : WellFormed (inst b xs) := by
  simp [WellFormed, inst]

private theorem pt_item (b : ℕ) (xs : List ℕ) (j : ℕ) : pt (inst b xs) (j + 3) = xs.getD j 0 :=
  rfl

-- Place the items of a sublist with total `b` before the middle job of the chain and the others
-- after it.
private theorem feasible_of_sublist {b : ℕ} {xs T : List ℕ} (hsum : xs.sum = 2 * b)
    (hT : T.Sublist xs) (hTb : T.sum = b) :
    SingleMachineChainsTimeLagMakespanFeasible (inst b xs) := by
  obtain ⟨t, -, win, sep⟩ := FlowShop.placeSublist hT (l := 0) (r := b + 1) (b := b)
    (d := 2 * b + 1) (by omega) (by omega) (by omega)
  let S : ℕ → ℕ
    | 0 => 0
    | 1 => b
    | 2 => 2 * b + 1
    | j + 3 => t.getD j 0
  have p₀ : pt (inst b xs) 0 = 0 := rfl
  have p₁ : pt (inst b xs) 1 = 1 := rfl
  have p₂ : pt (inst b xs) 2 = 0 := rfl
  have len : (inst b xs).1.length = xs.length + 3 := rfl
  have order (j k : ℕ) (hjk : j < k) (hk : k < xs.length + 3) :
      S j + pt (inst b xs) j ≤ S k ∨ S k + pt (inst b xs) k ≤ S j := by
    match j, k with
    | 0, k => exact .inl (by simp [S, p₀])
    | 1, 2 => simp only [S, p₁, p₂]; omega
    | 1, k + 3 =>
      have := win k (by omega)
      simp only [S, p₁, pt_item]
      omega
    | 2, k + 3 =>
      have := win k (by omega)
      simp only [S, p₂, pt_item]
      omega
    | j + 3, k + 3 => exact sep j (by omega) k (by omega) (by omega)
  refine ⟨S, fun j hj => ?_, fun j hj k hk hne => ?_, fun c hc k hk => ?_⟩
  · change S j + pt (inst b xs) j ≤ 2 * b + 1
    rw [len] at hj
    match j with
    | 0 => simp [S, p₀]
    | 1 => simp only [S, p₁]; omega
    | 2 => simp [S, p₂]
    | j + 3 =>
      have := win j (by omega)
      simp only [S, pt_item]
      omega
  · rw [len] at hj hk
    exact (lt_or_gt_of_ne hne).elim (fun h => order j k h hk) fun h => (order k j h hj).symm
  · obtain rfl : c = [0, 1, 2] := List.mem_singleton.mp hc
    match k with
    | 0 => change 0 + 0 + b ≤ b; omega
    | 1 => change b + 1 + b ≤ 2 * b + 1; omega
    | k + 2 => change k + 2 + 1 < 3 at hk; omega

-- The lags and the bound fix the middle job of the chain in `[b, b + 1)`, so every item runs
-- entirely before or entirely after it.
private theorem sublist_of_feasible {b : ℕ} {xs : List ℕ} (hsum : xs.sum = 2 * b)
    (h : SingleMachineChainsTimeLagMakespanFeasible (inst b xs)) :
    ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  obtain ⟨S, fin, sep, lag⟩ := h
  have len : (inst b xs).1.length = xs.length + 3 := rfl
  have first : S 0 + 0 + b ≤ S 1 := lag [0, 1, 2] (List.mem_singleton_self _) 0 (by simp)
  have second : S 1 + 1 + b ≤ S 2 := lag [0, 1, 2] (List.mem_singleton_self _) 1 (by simp)
  have last : S 2 + 0 ≤ 2 * b + 1 := fin 2 (by omega)
  refine FlowShop.sublist_of_two_windows (r := b + 1) hsum (fun j => S (j + 3)) ?_ ?_ ?_
  · intro j hj
    have := sep (j + 3) (by omega) 1 (by omega) (by omega)
    change S (j + 3) + xs.getD j 0 ≤ S 1 ∨ S 1 + 1 ≤ S (j + 3) at this
    change S (j + 3) + xs.getD j 0 ≤ b ∨ b + 1 ≤ S (j + 3)
    omega
  · intro j hj
    have : S (j + 3) + xs.getD j 0 ≤ 2 * b + 1 := fin (j + 3) (by omega)
    change S (j + 3) + xs.getD j 0 ≤ b + 1 + b
    omega
  · intro j hj k hk hjk
    exact sep (j + 3) (by omega) (k + 3) (by omega) (by omega)

private theorem inst_iff {b : ℕ} {xs : List ℕ} (hsum : xs.sum = 2 * b) :
    (WellFormed (inst b xs) ∧ SingleMachineChainsTimeLagMakespanFeasible (inst b xs)) ↔
      ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  rw [and_iff_right (wellFormed_inst b xs)]
  exact ⟨sublist_of_feasible hsum, fun ⟨_, hT, hTb⟩ => feasible_of_sublist hsum hT hTb⟩

/-! ### Writing the instance -/

section Writing

open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.Emit3 (encodeNat_bit1)

-- The input frames `b` and then lists the items; the list of processing times is the item list
-- behind three fixed entries, and `2 * b + 1` is `b` with the bit `true` in front.
private def writer (z : List Bool) : List Bool :=
  delimit (bitEncode ([0, 1, 0] : List ℕ) ++ afterFrame z) ++
    (delimit (bitEncode ([[0, 1, 2]] : List (List ℕ))) ++
      (delimit (firstFrame z) ++ ([true] ++ firstFrame z)))

private theorem writer_spec (xs : List ℕ) (b : ℕ) :
    writer (encodeSS xs b) = bitEncode (inst b xs) := by
  have hb : firstFrame (encodeSS xs b) = encodeNat b := by simp [encodeSS]
  have hxs : afterFrame (encodeSS xs b) = bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    simp [encodeSS]
  unfold writer
  rw [hb, hxs, List.singleton_append, ← encodeNat_bit1]
  simp only [inst, PolyTime.bitEncode_pair, bitEncode_cons, PolyTime.bitEncode_nil,
    List.append_nil, List.append_assoc, BinaryNatEncoding.bitEncode_nat]

private theorem polyWriter : IsPolyTime writer :=
  polyPack (polyAppend (polyConst _) polyAfterFrame) (polyPack (polyConst _)
    (polyPack polyFirstFrame (polyAppend (polyConst _) polyFirstFrame)))

end Writing

private theorem partitionDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed partitionDec singleMachineChainsTimeLagMakespanDec := by
  refine polyManyOneRed_of_writer polyWriter rfl fun xs b hsum => ?_
  simp only [writer_spec, singleMachineChainsTimeLagMakespanDec, bitDecode_bitEncode,
    decide_eq_true_eq, inst_iff hsum]

/-- **SAT reduces to `1|chains(l)|Cmax`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Wikum, Llewellyn, and Nemhauser (1994); Brucker and Knust.
-/
public theorem satDec_polyManyOneRed_singleMachineChainsTimeLagMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleMachineChainsTimeLagMakespanDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partitionDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan
