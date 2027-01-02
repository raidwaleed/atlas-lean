/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallCertificate
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist7Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist7Part2
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist11Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist11Part2
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist13Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist13Part2
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist17Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist17Part2
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist19Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist19Part2
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist23Part1
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallTwist23Part2

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

public theorem twist_certificates {r m : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23])
    (hm : m = r - 1 ∨ m = r - 2) : diagCertified r m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hm with rfl | rfl
  · exact check_twist_7_6
  · exact check_twist_7_5
  · exact check_twist_11_10
  · exact check_twist_11_9
  · exact check_twist_13_12
  · exact check_twist_13_11
  · exact check_twist_17_16
  · exact check_twist_17_15
  · exact check_twist_19_18
  · exact check_twist_19_17
  · exact check_twist_23_22
  · exact check_twist_23_21

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
