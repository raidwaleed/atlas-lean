/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RightTrominoTilingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TILING A REGION WITH RIGHT TROMINOES belongs to NP

TILING A REGION WITH RIGHT TROMINOES, `rightTrominoTilingDec`, belongs to `Cslib.Complexity.NP`
(`rightTrominoTiling_mem_NP`). A certificate is a list of placed trominoes, each a rotation and the
lower left cell of a block. The verifier checks that the cells of the region are distinct, that
every rotation is less than `4`, that every cell of the region is a cell of some listed tromino, and
that the cells of the listed trominoes, counted with multiplicity, are as many as those of the
region.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The block with lower left cell `t.2` without its cell number `t.1`. For `t.1 < 4` this is the
right tromino in rotation `t.1`; for `t.1 ≥ 4` it is the whole block. -/
private def cells (t : ℕ × ℕ × ℕ) : List (ℕ × ℕ) :=
  (blockCells t.2).take t.1 ++ (blockCells t.2).drop (t.1 + 1)

/-- The check of a list `T` of placed trominoes against a region `i`: the cells of `i` are
distinct, every rotation in `T` is less than `4`, and the cells of `T`, counted with multiplicity,
include every cell of `i` and are as many as those of `i`. -/
private def check (i : RightTrominoTilingInstance) (T : List (ℕ × ℕ × ℕ)) : Bool :=
  decide i.Nodup && (T.all fun t => decide (t.1 < 4)) &&
    (i.all fun c => decide (c ∈ T.flatMap cells)) && decide ((T.flatMap cells).length = i.length)

/-- For `t.1 < 4`, `cells t` lists the cells of the right tromino in rotation `t.1` in the block
with lower left cell `t.2`. -/
private theorem trominoCells_eq_cells {t : ℕ × ℕ × ℕ} (ht : t.1 < 4) :
    trominoCells ⟨t.1, ht⟩ t.2 = cells t := by
  rw [trominoCells_eq, List.eraseIdx_eq_take_drop_succ, cells]

/-- A passing certificate gives a well-formed, tileable region. -/
private theorem check_sound {i : RightTrominoTilingInstance} {T : List (ℕ × ℕ × ℕ)}
    (h : check i T = true) : WellFormed i ∧ RightTrominoTilingFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hnd, ho⟩, hcov⟩, hlen⟩ := h
  refine ⟨(wellFormed_iff i).mpr hnd, (rightTrominoTilingFeasible_iff i).mpr
    ⟨T.map fun t => (Fin.ofNat 4 t.1, t.2), ?_⟩⟩
  rw [List.flatMap_map, List.flatMap_congr fun t ht => (?_ : _ = cells t)]
  · exact ((hnd.subperm hcov).perm_of_length_le hlen.le).symm
  · rw [← trominoCells_eq_cells (ho t ht)]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (ho t ht))

/-- A tiling `tiles` of a well-formed region `i`, written with rotations in `ℕ`, is a passing
certificate, and its encoding has length at most `n * (2 * (n + 5) + 1)`, where `n` is the length of
the encoding of `i`. -/
private theorem check_complete {i : RightTrominoTilingInstance} (hw : WellFormed i)
    {tiles : List (Fin 4 × (ℕ × ℕ))} (hp : (tiles.flatMap fun t => trominoCells t.1 t.2).Perm i) :
    check i (tiles.map fun t => ((t.1 : ℕ), t.2)) = true ∧
      (bitEncode (tiles.map fun t => ((t.1 : ℕ), t.2))).length ≤
        (bitEncode i).length * (2 * ((bitEncode i).length + 5) + 1) := by
  have hc : (tiles.map fun t => ((t.1 : ℕ), t.2)).flatMap cells =
      tiles.flatMap fun t => trominoCells t.1 t.2 := by
    rw [List.flatMap_map]
    exact List.flatMap_congr fun t _ => (trominoCells_eq_cells t.1.2).symm
  constructor
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hc]
    exact ⟨⟨⟨(wellFormed_iff i).mp hw, by grind⟩, fun c h => hp.mem_iff.mpr h⟩, hp.length_eq⟩
  · have hl : tiles.length ≤ i.length := by
      rw [← hp.length_eq, List.length_flatMap]
      simp [trominoCells_eq, blockCells_eq, List.length_eraseIdx, Nat.le_mul_of_pos_right]
    refine (PolyRaw.length_encode_list_le _ ((bitEncode i).length + 5) fun e he => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨⟨o, p⟩, ht, rfl⟩ := List.mem_map.mp he
      -- some cell of the tile lies in the region, and no cell of the block is before its corner
      obtain ⟨c, hcm, hx, hy⟩ : ∃ c ∈ trominoCells o p, p.1 ≤ c.1 ∧ p.2 ≤ c.2 := by
        fin_cases o <;> simp [trominoCells_eq, blockCells_eq]
      have hci := PolyRaw.length_encode_mem_le (hp.subset (List.mem_flatMap.mpr ⟨_, ht, hcm⟩))
      have h1 := PolyRaw.length_encode_nat_mono hx
      have h2 := PolyRaw.length_encode_nat_mono hy
      have h3 := PolyRaw.length_encode_nat_mono (Nat.le_of_lt_succ o.2)
      have h4 : (bitEncode 3).length = 2 := by decide
      simp only [PolyRaw.length_encode_prod] at hci ⊢
      omega
    · rw [List.length_map]
      exact hl.trans (PolyRaw.length_le_encode_list i)

/-- The check is polynomial-time on encoded pairs. -/
private theorem polyCheck : PolyRaw fun q : RightTrominoTilingInstance × List (ℕ × ℕ × ℕ) =>
    check q.1 q.2 := by
  have h : PolyRaw cells := by
    unfold cells
    simp only [blockCells_eq]
    fun_prop
  simp only [check, ← List.dedup_eq_self]
  fun_prop

/-- **TILING A REGION WITH RIGHT TROMINOES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem rightTrominoTiling_mem_NP :
    rightTrominoTilingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cc := polyCanonical_prod cn cn
  have dc := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (α := RightTrominoTilingInstance) (polyCanonical_list cc)
    (polyDecodable_list dc) (polyCanonical_list (polyCanonical_prod cn cc))
    (polyDecodable_list (polyDecodable_prod dn dc)) rightTrominoTilingDec_eq_true_iff polyCheck
    (fun _ _ h => check_sound h) (Polynomial.X * (2 * (Polynomial.X + 5) + 1)) fun i h => ?_
  obtain ⟨tiles, hp⟩ := (rightTrominoTilingFeasible_iff i).mp h.2
  exact ⟨_, by simpa using check_complete h.1 hp⟩

end MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling
