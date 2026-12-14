/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.DvirKakeya
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Dvir's finite-field Kakeya bound

1. **Positive nonzero test**: for $d = 2$ over $\mathbb{F}_3 = \mathrm{ZMod}\ 3$,
   `dvir_kakeya_bound` supplies a constant $C > 0$ such that every Kakeya set $K \subseteq
   \mathbb{F}_3^2$ (including $K = \mathrm{Finset.univ}$ of size $9$) satisfies
   $C \cdot 3^2 \le |K|$ and $\binom{3 + 2 - 2}{2} = 3 \le |K|$.
2. **Genuine negative boundary test**: dropping only `IsKakeya K` on the same valid
   $d = 2$ and $\mathbb{F}_3$ by taking a single line $K = \{(t, 0) : t \in \mathbb{F}_3\}$
   minus one point (cardinality $2$), the explicit bound $\binom{3 + 2 - 2}{2} = 3 \le |K|$
   fails ($3 \not\le 2$).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.Analysis.DvirKakeya

open MathlibExt.Combinatorics.FraserKakeyaWanted.Combinatorics.FraserKakeyaProblem
open MathlibExt.Analysis.DvirKakeyaWanted.Analysis.DvirKakeya

/-- Positive nonzero test: for $d = 2$ and $F = \mathbb{F}_3$, `dvir_kakeya_bound` gives
$C > 0$ with $C \cdot 3^2 \le 9$ and $\binom{3}{2} = 3 \le 9$ for the full Kakeya set
$K = \mathbb{F}_3^2$. -/
theorem dvir_kakeya_bound_zmod3_positive :
    ∃ C : ℝ, 0 < C ∧
      C * (Fintype.card (ZMod 3) : ℝ) ^ 2 ≤ (Finset.univ : Finset (Space (ZMod 3) 2)).card ∧
      3 ≤ (Finset.univ : Finset (Space (ZMod 3) 2)).card := by
  obtain ⟨C, hC_pos, hbound⟩ := dvir_kakeya_bound (d := 2) (by norm_num)
  have hK : IsKakeya ((Finset.univ : Finset (Space (ZMod 3) 2)) : Set (Space (ZMod 3) 2)) := by
    intro v
    exact ⟨0, fun _ _ => by simp⟩
  obtain ⟨hC_le, hchoose_le⟩ := hbound (ZMod 3) Finset.univ hK
  have hch : Nat.choose (Fintype.card (ZMod 3) + 2 - 2) 2 = 3 := by decide
  rw [hch] at hchoose_le
  exact ⟨C, hC_pos, hC_le, hchoose_le⟩

/-- Genuine negative boundary test: dropping only `IsKakeya K` on $d = 2$, $F = \mathbb{F}_3$
(taking a 2-point set $K = \{0, (1, 0)\}$), the stated lower bound
$\binom{q + d - 2}{d} = 3 \le |K|$ fails. -/
theorem dvir_kakeya_bound_non_kakeya_fails :
    ∃ K : Finset (Space (ZMod 3) 2),
      ¬ IsKakeya (K : Set (Space (ZMod 3) 2)) ∧
      ¬ (Nat.choose (Fintype.card (ZMod 3) + 2 - 2) 2 ≤ K.card) := by
  let p₀ : Space (ZMod 3) 2 := ![0, 0]
  let p₁ : Space (ZMod 3) 2 := ![1, 0]
  let K : Finset (Space (ZMod 3) 2) := {p₀, p₁}
  have hcard : K.card ≤ 2 := Finset.card_le_two
  have hch : Nat.choose (Fintype.card (ZMod 3) + 2 - 2) 2 = 3 := by decide
  refine ⟨K, ?_, ?_⟩
  · intro hK
    obtain ⟨_, _, hbound⟩ := dvir_kakeya_bound (d := 2) (by norm_num)
    have hle := (hbound (ZMod 3) K hK).2
    rw [hch] at hle
    omega
  · rw [hch]
    omega

end MathlibExtTest.Analysis.DvirKakeya
