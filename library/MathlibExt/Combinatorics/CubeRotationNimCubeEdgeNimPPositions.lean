/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CubeNim
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# P-positions of edge Nim on a cube

No edge move connects two positions with equal Nim-sums on all three opposite pairs.
Every other position has an edge move to one of these positions.

Source: Balaji R. Kadam and A. J. Shaiju, *Variations of the Nim Game Played on a Cube*,
INTEGERS 25 (2025), Article G2, Theorem 3.
-/

namespace MetaMathlibExt

private theorem pair_value {p : Fin 6 → ℕ}
    (hp : p 0 ^^^ p 3 = p 1 ^^^ p 4 ∧ p 1 ^^^ p 4 = p 2 ^^^ p 5)
    (k : Fin 6) : p k ^^^ p (k + 3) = p 0 ^^^ p 3 := by
  fin_cases k
  · rfl
  · exact hp.1.symm
  · exact (hp.1.trans hp.2).symm
  · exact Nat.xor_comm _ _
  · exact (Nat.xor_comm _ _).trans hp.1.symm
  · exact (Nat.xor_comm _ _).trans (hp.1.trans hp.2).symm

/-- Let opposite faces `i` and `i + 3` carry `a` and `b` tokens, and let `t ≤ a ^^^ b`. Then there
are counts `a' ≤ a` and `b' ≤ b` with `a' ^^^ b' = t` and a face `x` with the same residue modulo 3
as `i` such that a face of the pair other than `x` keeps its count. If `t = a ^^^ b`, both faces
keep their counts. -/
private theorem reduce_pair (a b t : ℕ) (i : Fin 6) (ht : t ≤ a ^^^ b) :
    ∃ a' b', ∃ x : Fin 6, a' ≤ a ∧ b' ≤ b ∧ a' ^^^ b' = t ∧ x.val % 3 = i.val % 3 ∧
      (i ≠ x → a' = a) ∧ (i + 3 ≠ x → b' = b) ∧ (t = a ^^^ b → a' = a ∧ b' = b) := by
  rcases eq_or_lt_of_le ht with h | h
  · exact ⟨a, b, i, by simp [h]⟩
  · rcases Nat.lt_xor_cases h with ha | hb
    · exact ⟨t ^^^ b, b, i, by simp [ha.le, h.ne, Nat.xor_assoc]⟩
    · rw [Nat.xor_comm] at hb
      exact ⟨a, a ^^^ t, i + 3, by simp [hb.le, h.ne, ← Nat.xor_assoc, Fin.val_add]⟩

/-- **P-positions of edge Nim on a cube.** Write positions of the game $C_E$ as tuples
$(a, b, c, A, B, C)$ of numbers of tokens on the faces $f_a, f_b, f_c, f_A, f_B, f_C$, where
$f_A$, $f_B$, $f_C$ are opposite $f_a$, $f_b$, $f_c$, and let $\oplus$ be the Nim-sum (bitwise
exclusive or) of natural numbers. Let $\mathcal P$ be the set of positions with
$a \oplus A = b \oplus B = c \oplus C$. Then no edge move leads from a position in $\mathcal P$
to a position in $\mathcal P$, and from every position outside $\mathcal P$ there is an edge
move to a position in $\mathcal P$.

Every move removes a token, so the game terminates and $\mathcal P$ is exactly the set of
P-positions (second-player wins) under normal play.

Source: Balaji R. Kadam and A. J. Shaiju, *Variations of the Nim Game Played on a Cube*,
INTEGERS 25 (2025), Article G2, Theorem 3 (`integers-2025-G2-thm-3`). -/
public theorem cubeEdgeNim_pPositions :
    let P : Set (Fin 6 → ℕ) := {p | p 0 ^^^ p 3 = p 1 ^^^ p 4 ∧ p 1 ^^^ p 4 = p 2 ^^^ p 5}
    (∀ p q, p ∈ P → CubeEdgeMove p q → q ∉ P) ∧
      ∀ p, p ∉ P → ∃ q, CubeEdgeMove p q ∧ q ∈ P
    := by
  constructor
  · rintro p q hp ⟨x, y, hxy, -, hne, hfix⟩ hq
    have untouched : ∀ x y : Fin 6, x.val % 3 ≠ y.val % 3 →
        ∃ i : Fin 6, i ≠ x ∧ i ≠ y ∧ i + 3 ≠ x ∧ i + 3 ≠ y := by decide
    obtain ⟨i, hix, hiy, hix', hiy'⟩ := untouched x y hxy
    have common : q 0 ^^^ q 3 = p 0 ^^^ p 3 := by
      calc
        q 0 ^^^ q 3 = q i ^^^ q (i + 3) := (pair_value hq i).symm
        _ = p i ^^^ p (i + 3) := by rw [hfix i hix hiy, hfix (i + 3) hix' hiy']
        _ = p 0 ^^^ p 3 := pair_value hp i
    apply hne
    funext k
    have untouched_pair : ∀ x y k : Fin 6, x.val % 3 ≠ y.val % 3 →
        (k ≠ x ∧ k ≠ y) ∨ (k + 3 ≠ x ∧ k + 3 ≠ y) := by decide
    rcases untouched_pair x y k hxy with ⟨hkx, hky⟩ | ⟨hkx, hky⟩
    · exact hfix k hkx hky
    · have hs : q k ^^^ q (k + 3) = p k ^^^ p (k + 3) :=
        (pair_value hq k).trans (common.trans (pair_value hp k).symm)
      rw [hfix (k + 3) hkx hky] at hs
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using
        congrArg (fun n => n ^^^ p (k + 3)) hs
  · intro p hp
    let t := min (p 0 ^^^ p 3) (min (p 1 ^^^ p 4) (p 2 ^^^ p 5))
    obtain ⟨a, A, x, ha, hA, hax, hx, keepa, keepA, heqA⟩ :=
      reduce_pair (p 0) (p 3) t 0 (Nat.min_le_left _ _)
    obtain ⟨b, B, y, hb, hB, hbx, hy, keepb, keepB, heqB⟩ :=
      reduce_pair (p 1) (p 4) t 1 ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _))
    obtain ⟨c, C, z, hc, hC, hcx, hz, keepc, keepC, heqC⟩ :=
      reduce_pair (p 2) (p 5) t 2 ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))
    let q : Fin 6 → ℕ := ![a, b, c, A, B, C]
    have hq : q 0 ^^^ q 3 = q 1 ^^^ q 4 ∧ q 1 ^^^ q 4 = q 2 ^^^ q 5 :=
      ⟨hax.trans hbx.symm, hbx.trans hcx.symm⟩
    have hle : q ≤ p := by
      intro k
      fin_cases k <;> assumption
    have hne : q ≠ p := fun h => hp (h ▸ hq)
    refine ⟨q, ?_, hq⟩
    -- The pair attaining the minimum is unchanged; the move uses the faces chosen in the other two.
    rcases min_choice (p 0 ^^^ p 3) (min (p 1 ^^^ p 4) (p 2 ^^^ p 5)) with h | h
    · obtain ⟨_, _⟩ := heqA h
      refine ⟨y, z, by simp [hy, hz], hle, hne, fun k _ _ => ?_⟩
      fin_cases k <;> first | assumption | (apply_assumption; assumption)
    · rcases min_choice (p 1 ^^^ p 4) (p 2 ^^^ p 5) with h' | h'
      · obtain ⟨_, _⟩ := heqB (h.trans h')
        refine ⟨x, z, by simp [hx, hz], hle, hne, fun k _ _ => ?_⟩
        fin_cases k <;> first | assumption | (apply_assumption; assumption)
      · obtain ⟨_, _⟩ := heqC (h.trans h')
        refine ⟨x, y, by simp [hx, hy], hle, hne, fun k _ _ => ?_⟩
        fin_cases k <;> first | assumption | (apply_assumption; assumption)

end MetaMathlibExt
