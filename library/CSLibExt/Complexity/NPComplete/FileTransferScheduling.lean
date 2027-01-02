/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FileTransferSchedulingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to FILE TRANSFER SCHEDULING

This module proves `satDec_polyManyOneRed_fileTransferScheduling`: SAT has a polynomial-time
many-one reduction to FILE TRANSFER SCHEDULING.

The last step starts from MULTIPROCESSOR SCHEDULING, to which PARTITION reduces
(`partitionDec_polyManyOneRed_multiprocessorScheduling`). Tasks of lengths `l₁, …, lₙ` on `m`
processors with deadline `D` become `n` parallel files of these lengths between two computer
centers with `m` ports each, with makespan bound `D`. Every file uses a port at both centers, so
at each time and at each center the number of ports in use is the number of tasks running then.
The start times that solve one instance are those that solve the other.

Source: derived here. For the underlying NP-hardness result: E. G. Coffman, Jr., M. R. Garey,
D. S. Johnson and A. S. LaPaugh, "Scheduling file transfers", SIAM Journal on Computing 14(3)
(1985), 744-780, doi:10.1137/0214054 (not read).
-/

namespace MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling

open BitstringEncoding
open MultiprocessorScheduling (MultiprocessorSchedulingInstance MultiprocessorSchedulingFeasible
  multiprocessorSchedulingDec running taskLength)
open Cslib.Complexity.PolynomialEncoding

-- One file between the centers `0` and `1` for each task, and one port per processor at each of
-- the two centers.
private def twoCenters (i : MultiprocessorSchedulingInstance) : FileTransferSchedulingInstance :=
  (2, i.1.map fun l => (0, 1, l), [i.2.1, i.2.1], i.2.2)

private theorem wellFormed_twoCenters (i : MultiprocessorSchedulingInstance) :
    WellFormed (twoCenters i) ↔ MultiprocessorScheduling.WellFormed i := by
  simp [WellFormed, twoCenters, MultiprocessorScheduling.WellFormed]

private theorem feasible_twoCenters (i : MultiprocessorSchedulingInstance) :
    FileTransferSchedulingFeasible (twoCenters i) ↔ MultiprocessorSchedulingFeasible i := by
  let e : Fin (twoCenters i).2.1.length ≃ Fin i.1.length := finCongr (List.length_map _)
  have hfile (j) : (twoCenters i).2.1[j] = (0, 1, taskLength i (e j)) := List.getElem_map _
  refine (e.arrowCongr (Equiv.refl ℕ)).exists_congr fun s => ?_
  rw [and_comm]
  refine and_congr ?_ (e.forall_congr fun j => by rw [hfile]; exact Iff.rfl)
  -- At either center the files in transfer correspond to the running tasks.
  have hcard (v : ℕ) (hv : v < 2) (t : ℕ) :
      (Finset.univ.filter fun j : Fin (twoCenters i).2.1.length =>
        ((twoCenters i).2.1[j].1 = v ∨ (twoCenters i).2.1[j].2.1 = v) ∧
          s j ≤ t ∧ t < s j + (twoCenters i).2.1[j].2.2).card =
        (running i (e.arrowCongr (Equiv.refl ℕ) s) t).card := by
    refine Finset.card_equiv e fun j => ?_
    have hv' : 0 = v ∨ 1 = v := by omega
    simp [running, hfile, hv']
  have hports (v : ℕ) (hv : v < 2) : (twoCenters i).2.2.1.getD v 0 = i.2.1 := by
    interval_cases v <;> rfl
  constructor
  · intro h t
    rw [← hcard 0 two_pos t, ← hports 0 two_pos]
    exact h 0 two_pos t
  · intro h v hv t
    rw [hcard v hv t, hports v hv]
    exact h t

private theorem multiprocessorSchedulingDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed multiprocessorSchedulingDec fileTransferSchedulingDec := by
  classical
  have hpoly : PolyRaw twoCenters := by
    unfold twoCenters
    fun_prop
  -- An input that decodes to no instance goes to one without vertices and with bound `0`.
  refine ⟨fun x => bitEncode ((bitDecode (α := MultiprocessorSchedulingInstance) x).elim
      ((0, [], [], 0) : FileTransferSchedulingInstance) twoCenters),
    (PolyRaw.decodeElim
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
      hpoly _).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MultiprocessorSchedulingInstance) x with
  | none =>
    simp [multiprocessorSchedulingDec, fileTransferSchedulingDec, hx, bitDecode_bitEncode,
      WellFormed]
  | some i =>
    simp only [multiprocessorSchedulingDec, fileTransferSchedulingDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr
      (and_congr (wellFormed_twoCenters i) (feasible_twoCenters i)).symm

/-- **SAT reduces to FILE TRANSFER SCHEDULING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Coffman, Garey, Johnson and LaPaugh (1985); Crescenzi and
Kann, MINIMUM FILE TRANSFER SCHEDULING. -/
public theorem satDec_polyManyOneRed_fileTransferScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fileTransferSchedulingDec :=
  (Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    MultiprocessorScheduling.partitionDec_polyManyOneRed_multiprocessorScheduling).trans
    multiprocessorSchedulingDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling
