/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Norinori.Verifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Norinori belongs to NP

The verifier is a Boolean check on a decoded board and a decoded certificate; the shared
theorem `mem_NP_of_polyRaw` deals with the encodings, canonical or not. The check asks for a
nonempty rectangular board and for a certificate that lists the cells in order, each with a
colour bit and a rank. It tests the colouring, and it asks that of any two distinct cells with
the same label at least one has a neighbour with that label and a smaller rank. The rooms are
then connected.

For completeness, take a well-formed board that has a solution. The ranks given by
`exists_ranks` are bounded by the area, so the certificate built from them is no longer than
one that a polynomial-time map writes down from the board.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Verifier

open MetaMathlibExt BitstringEncoding ComplexityTheory Board Tile
open BkVPGRecognition (GridAdj)
open EyeWitless renaming eye → label
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- An accepted certificate lists the cells in order, each with a colour bit and a rank.
private abbrev Certificate := List (Cell × Bool × ℕ)

variable {i : NorinoriInstance}

private def cells (i : NorinoriInstance) : List Cell :=
  (List.range (rows i)).flatMap fun r => (List.range (cols i)).map fun c => (r, c)

private theorem mem_cells {p : Cell} : p ∈ cells i ↔ On i p :=
  List.pair_mem_product.trans (and_congr List.mem_range List.mem_range)

private def side (p q : Cell) : Bool :=
  (decide (p.1 = q.1) && (decide (p.2 + 1 = q.2) || decide (q.2 + 1 = p.2))) ||
    (decide (p.2 = q.2) && (decide (p.1 + 1 = q.1) || decide (q.1 + 1 = p.1)))

-- Some neighbour with the label of `x` has a smaller rank.
private def descends (i : NorinoriInstance) (w : Certificate) (x : Cell × Bool × ℕ) : Bool :=
  w.any fun y => side x.1 y.1 && (decide (label i y.1 = label i x.1) && decide (y.2.2 < x.2.2))

-- The board is nonempty and rectangular, and `w` lists its cells in order. Of any two distinct
-- cells with the same label at least one descends. Every black cell has exactly one black
-- neighbour, and exactly two cells with each label that occurs are black.
private def check (i : NorinoriInstance) (w : Certificate) : Bool :=
  decide (w.map (fun x => x.1) = cells i) &&
    ((decide (0 < rows i) && (decide (0 < cols i) && i.all fun r => decide (r.length = cols i))) &&
      w.all fun x => (w.all fun y => !decide (label i x.1 = label i y.1) ||
          (decide (x.1 = y.1) || (descends i w x || descends i w y))) &&
        ((!x.2.1 || decide ((w.filter fun y => side x.1 y.1 && y.2.1).length = 1)) &&
          decide ((w.filter fun y => decide (label i y.1 = label i x.1) && y.2.1).length = 2)))

private theorem polyRaw_check : PolyRaw fun z : NorinoriInstance × Certificate =>
    check z.1 z.2 := by
  have h {α : Type} [BitstringEncoding α] {i : α → NorinoriInstance} {w : α → Certificate}
      {x : α → Cell × Bool × ℕ} (hi : PolyRaw i) (hw : PolyRaw w) (hx : PolyRaw x) :
      PolyRaw fun a => descends (i a) (w a) (x a) := by
    unfold descends side label
    fun_prop
  unfold check side cells label rows cols
  fun_prop

private theorem nodup_cells : (cells i).Nodup := List.nodup_range.product List.nodup_range

private theorem check_iff (f : Cell → Bool × ℕ) :
    check i ((cells i).map fun p => (p, f p)) = true ↔
      (0 < rows i ∧ 0 < cols i ∧ ∀ row ∈ i, row.length = cols i) ∧
        Ranked i (fun p => (f p).2) ∧ Solution i (fun p => (f p).1 = true) := by
  have adj (p q : Cell) : side p q = true ↔ GridAdj p q := by
    simp only [side, GridAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have card (P : Cell → Bool) : ((cells i).filter P).toFinset.card = ((cells i).filter P).length :=
    List.toFinset_card_of_nodup (nodup_cells.filter P)
  have mem (P : Cell → Bool) (p : Cell) :
      p ∈ ((cells i).filter P).toFinset ↔ On i p ∧ P p = true := by
    rw [List.mem_toFinset, List.mem_filter, mem_cells]
  have one (P : Cell → Bool) : ((cells i).filter P).length = 1 ↔ ∃! p, On i p ∧ P p = true := by
    simp only [← card, Finset.card_eq_one_iff_existsUnique, mem]
  have two (P : Cell → Bool) :
      ((cells i).filter P).length = 2 ↔ Two fun p => On i p ∧ P p = true := by
    rw [← card, Finset.card_eq_two]
    refine exists₂_congr fun a b => and_congr_right fun _ => ?_
    simp only [Finset.ext_iff, mem, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => ⟨(h a).2 (.inl rfl), (h b).2 (.inr rfl), fun c => (h c).1⟩,
      fun ⟨ha, hb, h⟩ c => ⟨h c, fun hc => hc.elim (· ▸ ha) (· ▸ hb)⟩⟩
  have sol (d : Cell → ℕ) (B : Cell → Prop) : Ranked i d ∧ Solution i B ↔
      ∀ p, On i p → _ ∧ _ ∧ _ :=
    ⟨fun h p hp => ⟨h.1 p hp, h.2.mate p hp, h.2.pair p hp⟩,
      fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2.1, fun p hp => (h p hp).2.2⟩⟩
  simp only [check, descends, List.map_map, List.all_map, List.any_map, List.filter_map,
    List.length_map, Function.comp_def, List.map_id', List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
    ← imp_iff_not_or, true_and, and_assoc, mem_cells, adj, one, two, sol, Lower]

private theorem sound {w : Certificate} (h : check i w = true) :
    WellFormed i ∧ NorinoriFeasible i := by
  have hw : w.map (fun x => x.1) = cells i := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  let f (p : Cell) : Bool × ℕ := (w.getD ((cells i).idxOf p) default).2
  have e : w = (cells i).map fun p => (p, f p) := by
    refine List.ext_getElem (by rw [List.length_map, ← hw, List.length_map]) fun k hk _ => ?_
    simp only [List.getElem_map, f, nodup_cells.idxOf_getElem, List.getD_eq_getElem _ _ hk]
    simp only [← hw, List.getElem_map]
  obtain ⟨⟨ha, hb, hr⟩, hc, sol⟩ := (check_iff f).mp (e ▸ h)
  exact ⟨⟨ha, hb, hr, ranked_connected hc⟩, feasible_iff.mpr ⟨_, sol⟩⟩

private theorem complete : ∃ q : Polynomial ℕ, ∀ i, WellFormed i ∧ NorinoriFeasible i →
    ∃ w, check i w = true ∧ (bitEncode w).length ≤ q.eval (bitEncode i).length := by
  -- The certificate built below is no longer than the one whose ranks are all the area of `i`.
  have hg : PolyRaw fun i => (cells i).map fun p => (p, true, rows i * cols i) := by
    unfold cells rows cols
    fun_prop
  obtain ⟨q, hq⟩ := hg.length_bound
  refine ⟨q, fun i ⟨hw, hf⟩ => ?_⟩
  obtain ⟨B, sol⟩ := feasible_iff.mp hf
  obtain ⟨d, hr, hd⟩ := exists_ranks hw
  have := Classical.decPred B
  refine ⟨_, (check_iff fun p => (decide (B p), d p)).mpr ⟨⟨hw.1, hw.2.1, hw.2.2.1⟩, hr,
    by simpa only [decide_eq_true_eq] using sol⟩, le_trans ?_ (hq i)⟩
  induction cells i with
  | nil => exact le_rfl
  | cons p l ih =>
    simp only [List.map_cons, length_bitEncode_cons, length_bitEncode_prod, length_bitEncode_bool]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
      (Nat.add_le_add_left (PolyRaw.length_encode_nat_mono (hd p)) _) _)) 1) ih

public theorem membership : norinoriDec ∈ NP := by
  obtain ⟨q, hq⟩ := complete
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ NorinoriFeasible i)
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat) (polyCanonical_prod polyCanonical_bool polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat) (polyDecodable_prod polyDecodable_bool polyDecodable_nat)))
    (fun x => ?_) polyRaw_check (fun _ _ => sound) q hq
  cases hx : bitDecode (α := NorinoriInstance) x <;> simp [norinoriDec, hx]

end MetaMathlibExt.Complexity.NPComplete.Norinori.Verifier
