/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Alignment.LexicographicBucketing

/-! # Tests for lexicographic bucket numbers -/

open Cslib.Bioinformatics.Alignment.SensitiveBucketing
open Cslib.Bioinformatics.Alignment.SensitiveBucketing.LexicographicBucketing

namespace CSLibExtTest.Bioinformatics.Alignment.LexicographicBucketing

-- Words of length one: the word `0` opens the only bucket, and every letter lies in it.
example : (bucketNumbers 3 [0]).ret = [1] ∧ (bucketNumbers 3 [2]).ret = [1] := by decide

-- Over two letters `00` opens the buckets 1 and 2, `01` opens 3, `10` opens 4 and `11` none.
example : (bucketNumbers 2 [0, 0]).ret = [1, 2] ∧ (bucketNumbers 2 [0, 1]).ret = [3, 2] ∧
    (bucketNumbers 2 [1, 0]).ret = [1, 4] ∧ (bucketNumbers 2 [1, 1]).ret = [3, 4] := by decide

-- Over three letters `00, 01, 02, 10, 20` open the buckets 1–2, 3, 4, 5 and 6.
example : (bucketNumbers 3 [2, 1]).ret = [3, 6] ∧ (bucketNumbers 3 [1, 2]).ret = [4, 5] := by decide

-- The last of the `3 * 4 ^ 2` buckets is opened by `330`.
example : (bucketNumbers 4 [3, 3, 3]).ret.getLast? = some 48 := by decide

-- The numbers returned for one letter are the opening numbers of the definition.
example : openingNumber (zeroAt (fun _ : Fin 1 ↦ (2 : Fin 3)) 0) 0 = 1 := by
  have h := ((lexicographic_optimal_bucketing.{0, 0, 0}.2 3 1 (by decide) (by decide)).2.2.1 fun _ ↦ 2).1
  exact (List.cons.inj ((show (bucketNumbers 3 [2]).ret = [1] by decide).symm.trans h)).1.symm

end CSLibExtTest.Bioinformatics.Alignment.LexicographicBucketing
