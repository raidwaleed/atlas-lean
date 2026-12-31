/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HiroimonoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm

/-!
# HIROIMONO belongs to NP

The verifier checks that the proposed pickup order has the input's length, uses only input
codes and has no repeated stone, even under different codes. It compares signed coordinates
by moving the negative parts to opposite sides of each comparison. For a well-formed puzzle,
a legal pickup order lifts to a permutation of the input codes, giving an accepted witness
whose encoding is as long as the canonical input encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Hiroimono

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GeometricTravelingSalesman (point toInt)

private abbrev Moves (i : HiroimonoInstance) (order : List (ℤ × ℤ)) : Prop :=
  ∀ k ∈ List.range order.length, k + 1 < order.length →
    let a := order.getD k (point default)
    let b := order.getD (k + 1) (point default)
    let prev := order.getD (k - 1) (point default)
    (a.1 = b.1 ∨ a.2 = b.2) ∧
      (∀ c ∈ stones i, StrictlyBetween a b c → c ∈ order.take k) ∧
      (0 < k → direction prev a ≠ -direction a b)

private abbrev Check (i l : HiroimonoInstance) : Prop :=
  i ≠ [] ∧ l.length = i.length ∧ (∀ p ∈ l, p ∈ i) ∧ (stones l).Nodup ∧ Moves i (stones l)

local instance decidableStrictlyBetween (a b c : ℤ × ℤ) : Decidable (StrictlyBetween a b c) := by
  unfold StrictlyBetween
  infer_instance

private theorem moves_iff (i : HiroimonoInstance) (order : List (ℤ × ℤ)) :
    Moves i order ↔ ∀ k, ∀ hk : k + 1 < order.length,
      (order[k].1 = order[k + 1].1 ∨ order[k].2 = order[k + 1].2) ∧
      (∀ c ∈ stones i, StrictlyBetween order[k] order[k + 1] c → c ∈ order.take k) ∧
      (0 < k → direction order[k - 1] order[k] ≠ -direction order[k] order[k + 1]) := by
  unfold Moves
  refine forall_congr' fun k => ?_
  by_cases hk : k + 1 < order.length
  · simp [hk, show k < order.length by omega, show k - 1 < order.length by omega]
  · simp [hk]

private theorem checkSound {i l : HiroimonoInstance} (h : Check i l) :
    WellFormed i ∧ HiroimonoFeasible i := by
  obtain ⟨hne, hlen, hsub, nd, moves⟩ := h
  have perm : (stones l).Perm (stones i) :=
    (List.subperm_of_subset nd (List.map_subset point (fun _ hp => hsub _ hp))).perm_of_length_le
      (by simpa [stones] using hlen.ge)
  exact ⟨⟨hne, perm.nodup_iff.mp nd⟩, stones l, perm, (moves_iff _ _).mp moves⟩

-- Opposite consecutive displacements have equal signs when both are directed into the
-- middle point. This includes a zero displacement along one axis.
private theorem sign_iff (x y z : ℤ) :
    (y - x).sign = -(z - y).sign ↔
      (x < y ∧ z < y) ∨ (y < x ∧ y < z) ∨ (x = y ∧ z = y) := by
  rcases lt_trichotomy x y with h | h | h <;> rcases lt_trichotomy z y with k | k | k <;>
    simp [h, k, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg] <;> omega

private theorem coordEq (a b : ℕ × ℕ) : toInt a = toInt b ↔ a.1 + b.2 = b.1 + a.2 := by
  simp only [toInt]
  omega

private theorem coordLt (a b : ℕ × ℕ) : toInt a < toInt b ↔ a.1 + b.2 < b.1 + a.2 := by
  simp only [toInt]
  omega

private theorem polyNodup : PolyRaw fun l : HiroimonoInstance => decide (stones l).Nodup := by
  refine (PolyRaw.listPairwise (R := fun _ a b => decide (point a ≠ point b))
    PolyRaw.id ?_).congr fun l => ?_
  · simp only [point, ne_eq, Prod.mk.injEq, coordEq, decide_not, Bool.decide_and]
    fun_prop
  · rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, stones, List.nodup_iff_pairwise_ne, List.pairwise_map]

private theorem polyMoves : PolyRaw fun z : HiroimonoInstance × HiroimonoInstance =>
    decide (Moves z.1 (stones z.2)) := by
  simp only [Moves, stones, List.length_map, List.getD_map, List.forall_mem_map, ← List.map_take]
  simp only [StrictlyBetween, min_lt_iff, lt_max_iff, direction, Prod.neg_mk, ne_eq,
    Prod.mk.injEq, sign_iff, point, coordEq, coordLt, List.mem_map]
  have imp (p q : Prop) [dp : Decidable p] [dq : Decidable q] [di : Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by
    rw [Bool.eq_iff_iff]
    simp [Decidable.imp_iff_not_or]
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, imp]
  fun_prop

private theorem polyCheck : PolyRaw fun z : HiroimonoInstance × HiroimonoInstance =>
    decide (Check z.1 z.2) := by
  have hn : PolyRaw fun z : HiroimonoInstance × HiroimonoInstance => decide (stones z.2).Nodup :=
    PolyRaw.comp PolyRaw.snd polyNodup
  have hm := polyMoves
  simp only [Check, Bool.decide_and, ne_eq, decide_not, List.decide_forall_mem] at hm ⊢
  fun_prop

/-- **HIROIMONO (Goishi Hiroi) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hiroimono_mem_NP :
    hiroimonoDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have can := polyCanonical_list (polyCanonical_prod hc hc)
  have dec := polyDecodable_list (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw can dec can dec (P := fun i => WellFormed i ∧ HiroimonoFeasible i)
    (fun x => ?_) polyCheck (fun _ _ h => checkSound (of_decide_eq_true h)) Polynomial.X ?_
  · cases hx : bitDecode (α := HiroimonoInstance) x <;> simp [hiroimonoDec, hx]
  · rintro i ⟨⟨hne, nd⟩, order, perm, legal⟩
    obtain ⟨l, rfl, hl⟩ := (congrFun₂ (List.eq_map_comp_perm point) order i).mpr perm
    refine ⟨l, decide_eq_true ⟨hne, hl.length_eq, fun _ hp => hl.subset hp, perm.nodup_iff.mpr nd,
      (moves_iff _ _).mpr legal⟩, ?_⟩
    rw [Polynomial.eval_X]
    exact ((hl.map bitEncode).map delimit).flatten.length_eq.le

end MetaMathlibExt.Complexity.NPComplete.Hiroimono
