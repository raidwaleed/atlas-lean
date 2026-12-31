/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.RankDecoding

/-!
# Regression checks for integer rank decoding

* A depth-2 tree with masses `4 = 1 + 3`, `1 = 0 + 1` and `3 = 2 + 1`: the decoder sends the
  ranks `0, 1, 2, 3` to `01, 10, 10, 11`, so the leaf `10` receives `m 10 = 2` ranks.
* The same tree: a uniform rank in `{0, 1, 2, 3}` outputs `10` with probability `2 / 4`.
* The same tree, with `m [] = 2 ^ 2`: two independent fair bits output `10` with probability
  `2 / 2 ^ 2`.
* The same tree: the rank `0` reaches a leaf of positive mass.
* Replacing every mass other than those at the two strings `0` and `10` read for the rank `1`
  by `7` does not change its output.
* The same tree, through the statement of all six properties together: every rank `ρ < 4` is
  decoded to a string of length `2`, and the leaf `11` receives `m 11 = 1` rank.
* The same tree: the traced walk of the rank `1` records `2` strings, and its entry `1` is `10`.
* Additivity cannot be dropped: with depth `1`, `m [] = 1` and `m 0 = m 1 = 0`, the rank `0` is
  decoded to `1`, so the leaf `1` receives one rank, and this count is not its mass `0`.
-/

open Cslib.Algorithms.Lean.Sampling
open scoped ENNReal

-- Masses of a depth-2 tree: `4 = 1 + 3`, `1 = 0 + 1`, `3 = 2 + 1`.
private def ex : List Bool → ℕ
  | [] => 4
  | [false] => 1
  | [true] => 3
  | [false, false] => 0
  | [false, true] => 1
  | [true, false] => 2
  | [true, true] => 1
  | _ => 0

private theorem ex_add :
    ∀ v : List Bool, v.length < 2 → ex v = ex (v ++ [false]) + ex (v ++ [true]) := by
  intro v hv
  rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
  · rfl
  · cases b <;> rfl
  · simp at hv

-- The decoder on the four ranks.
example : (List.range 4).map (rankDecode ex 2 []) =
    [[false, true], [true, false], [true, false], [true, true]] := by decide

-- The leaf `10` receives its mass `2` in ranks.
example : ((Finset.range 4).filter (fun ρ => rankDecode ex 2 [] ρ = [true, false])).card = 2 :=
  card_rankDecode_eq ex 2 ex_add [true, false] rfl

-- A uniform rank in `{0, 1, 2, 3}` outputs `10` with probability `2 / 4`.
example : (PMF.uniformFinset (Finset.range (ex [])) (Finset.nonempty_range_iff.mpr (by decide))).map
    (rankDecode ex 2 []) [true, false] = (2 : ℝ≥0∞) / 4 := by
  rw [uniformFinset_map_rankDecode ex 2 ex_add (by decide) [true, false] rfl]
  rfl

-- Two independent fair bits output `10` with probability `2 / 2 ^ 2`.
example : (PMF.uniformFintype (Fin 2 → Bool)).map
    (fun b => rankDecode ex 2 [] (∑ i : Fin 2, (b i).toNat * 2 ^ (i : ℕ))) [true, false] =
      (2 : ℝ≥0∞) / 2 ^ 2 := by
  rw [uniformFintype_map_rankDecode ex 2 2 ex_add rfl [true, false] rfl]
  rfl

-- The rank `0` reaches a leaf of positive mass.
example : 0 < ex (rankDecode ex 2 [] 0) := rankDecode_pos ex 2 ex_add (by decide)

-- Replacing every mass other than those at `0` and `10` by `7` does not change the output of
-- the rank `1`.
example : rankDecode (fun v => if v = [false] ∨ v = [true, false] then ex v else 7) 2 [] 1 =
    rankDecode ex 2 [] 1 :=
  rankDecode_congr ex _ 2 1 (by decide)

-- The statement of all six properties, applied to the same tree: every rank `ρ < 4` is decoded
-- to a string of length `2`, and the leaf `11` receives `m 11 = 1` rank.
example : (∀ ρ < 4, (rankDecode ex 2 [] ρ).length = 2) ∧
    ((Finset.range 4).filter (fun ρ => rankDecode ex 2 [] ρ = [true, true])).card = 1 :=
  ⟨(rankDecode_exact_sampling ex 2 ex_add).1,
    (rankDecode_exact_sampling ex 2 ex_add).2.1 [true, true] rfl⟩

-- The traced walk of the rank `1` records `2` strings, and its entry `1` is `10`.
example : (rankDecodeTrace ex 2 [] 1).2.length = 2 ∧
    (rankDecodeTrace ex 2 [] 1).2[1]? = some [true, false] :=
  ⟨length_rankDecodeTrace_snd ex 2 [] 1, by
    rw [getElem?_rankDecodeTrace_snd ex 2 [] 1 (by decide)]
    decide⟩

-- Without additivity the count can fail: depth `1`, `m [] = 1` and `m 0 = m 1 = 0`.
private def bad : List Bool → ℕ
  | [] => 1
  | _ => 0

example : rankDecode bad 1 [] 0 = [true] := rfl

example : ((Finset.range (bad [])).filter (fun ρ => rankDecode bad 1 [] ρ = [true])).card = 1 := by
  decide

example : ((Finset.range (bad [])).filter (fun ρ => rankDecode bad 1 [] ρ = [true])).card ≠
    bad [true] := by decide
