/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.PipelineTiming
import Mathlib.Tactic.NormNum

/-!
# Pipeline timing examples

* Four instructions, two stages, logic delay six, latch overhead one, two instructions per busy
  step and one half-stall give a stage delay of four and time per instruction three.
* With the same delays, four instructions, two stages, scalar execution and no hazards, both the
  mean stalled fraction and stall time are zero and the time per instruction is four.
* With the same delays, two stages, scalar execution, four instructions and two full stalls,
  the mean stalled fraction is one and the stall time is sixteen.
-/

namespace Cslib.ComputerScience.ProcessorPipelines

example : (pipelineTiming 4 1 2 6 1 2 (fun _ => 1 / 2)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by intro _; norm_num [Set.mem_Icc])).val = (4, 8, 1 / 2, 4, 12, 3) := by
  norm_num [pipelineTiming]

example : (pipelineTiming 4 0 2 6 1 1 (fun _ => 1)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (fun i => Fin.elim0 i)).val = (4, 16, 0, 0, 16, 4) := by
  norm_num [pipelineTiming]

example : (pipelineTiming 4 2 2 6 1 1 (fun _ => 1)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by intro _; norm_num [Set.mem_Icc])).val = (4, 16, 1, 16, 32, 8) := by
  norm_num [pipelineTiming]

end Cslib.ComputerScience.ProcessorPipelines
