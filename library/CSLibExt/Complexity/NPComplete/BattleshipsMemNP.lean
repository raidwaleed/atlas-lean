/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BattleshipsDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Enum

/-!
# Battleships belongs to NP

The certificate is the list of placements itself. The first cells are distinct and lie on
the board, so their number is at most the product of the lengths of the two tally lists.
The fleet list bounds the length of each ship, even though the multiplicities are binary.

The verifier indexes lists by pairing each entry with its position. To compute a tally it
lists the positions of the occupied cells in the row or column and takes the length of the
result. No loop uses a binary input number as its running time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Battleships

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### A Boolean check on a decoded placement -/

-- On long ships we deliberately list only as many cells as the fleet list has entries.
-- The check independently rejects every ship longer than the fleet list.
private def cells (F : List ℕ) (s : Ship) : List (ℕ × ℕ) :=
  ((List.range F.length).filter fun t => t < s.2.2).map fun t =>
    if s.2.1 then (s.1.1 + t, s.1.2) else (s.1.1, s.1.2 + t)

private def filled (F : List ℕ) (P : List Ship) : List (ℕ × ℕ) := P.flatMap (cells F)

-- The clauses say, in order, that the instance is well formed, the placed ships are the fleet and
-- lie in the grid, the given cells are respected, no two ships touch, and the tallies are right.
private def check (i : BattleshipsInstance) (P : List Ship) : Bool :=
  (i.2.2.2.all (fun c => decide (c.1.1 < i.1.length ∧ c.1.2 < i.2.1.length)) &&
    decide ((i.2.2.2.map Prod.fst).dedup = i.2.2.2.map Prod.fst)) &&
  (P.all (fun s => decide (s.2.2 ≤ i.2.2.1.length)) &&
    i.2.2.1.zipIdx.all fun n => decide ((P.filter fun s => s.2.2 = n.2 + 1).length = n.1)) &&
  P.all (fun s => decide (0 < s.2.2) &&
    (cells i.2.2.1 s).all fun p => decide (p.1 < i.1.length ∧ p.2 < i.2.1.length)) &&
  i.2.2.2.all (fun c => decide (decide (c.1 ∈ filled i.2.2.1 P) = c.2)) &&
  P.zipIdx.all (fun a => P.zipIdx.all fun b => decide (a.2 = b.2) ||
    (cells i.2.2.1 a.1).all fun p => (cells i.2.2.1 b.1).all fun q =>
      !decide (p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1)) &&
  i.1.zipIdx.all (fun n => decide
    (((List.range i.2.1.length).filter fun c => (n.2, c) ∈ filled i.2.2.1 P).length = n.1)) &&
  i.2.1.zipIdx.all fun n => decide
    (((List.range i.1.length).filter fun r => (r, n.2) ∈ filled i.2.2.1 P).length = n.1)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check :
    PolyRaw fun z : BattleshipsInstance × List Ship => check z.1 z.2 := by
  unfold check filled cells
  fun_prop

private theorem mem_cells {F : List ℕ} {s : Ship} (h : s.2.2 ≤ F.length) {p : ℕ × ℕ} :
    p ∈ cells F s ↔ p ∈ shipCells s := by
  simp only [cells, shipCells, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Set.mem_ofPred_eq, eq_comm (a := p)]
  exact exists_congr fun t => and_congr_left fun _ => and_iff_right_of_imp fun ht => ht.trans_le h

private theorem fleet_iff (F : List ℕ) (P : List Ship) :
    ((∀ s ∈ P, s.2.2 ≤ F.length) ∧
      ∀ k, ∀ hk : k < F.length, P.countP (fun s => s.2.2 = k + 1) = F[k]) ↔
    ∀ k, P.countP (fun s => s.2.2 = k + 1) = F.getD k 0 := by
  constructor
  · rintro ⟨hb, h⟩ k
    by_cases hk : k < F.length
    · rw [List.getD_eq_getElem _ _ hk, h k hk]
    · rw [List.getD_eq_default _ _ (by omega), List.countP_eq_zero]
      intro s hs
      have := hb s hs
      simp only [decide_eq_true_eq]
      omega
  · refine fun h => ⟨fun s hs => ?_, fun k hk => by rw [h, List.getD_eq_getElem _ _ hk]⟩
    by_contra! he
    have hp : 0 < P.countP (fun a => a.2.2 = (s.2.2 - 1) + 1) :=
      List.countP_pos_iff.mpr ⟨s, hs, by simp only [decide_eq_true_eq]; omega⟩
    rw [h, List.getD_eq_default _ _ (by omega)] at hp
    exact lt_irrefl _ hp

private theorem length_filter_range (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range n).filter fun j => p j).length = {j | j < n ∧ p j}.ncard := by
  have h : {j | j < n ∧ p j} = ((Finset.range n).filter p : Set ℕ) := by ext; simp
  rw [h, Set.ncard_coe_finset]
  rfl

private theorem feasible_iff (i : BattleshipsInstance) :
    WellFormed i ∧ BattleshipsFeasible i ↔ ∃ P, check i P = true := by
  unfold BattleshipsFeasible
  rw [← exists_and_left]
  refine exists_congr fun P => ?_
  rw [← fleet_iff]
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, List.dedup_eq_self,
    List.forall_mem_zipIdx', Fin.forall_iff, length_filter_range, List.countP_eq_length_filter,
    and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hF =>
    and_congr_right fun _ => ?_
  have hc (s : Ship) (hs : s ∈ P) (p : ℕ × ℕ) := mem_cells (hF s hs) (p := p)
  have ho (p : ℕ × ℕ) : p ∈ filled i.2.2.1 P ↔ Occupied P p := by
    simp only [filled, Occupied, List.mem_flatMap]
    exact exists_congr fun s => and_congr_right fun hs => hc s hs p
  have hP (j : ℕ) (hj : j < P.length) := hc P[j] (List.getElem_mem hj)
  refine and_congr (forall₂_congr fun s hs => by simp only [hc s hs]) (and_congr
    (forall₂_congr fun c _ => by rw [← ho]; cases c.2 <;> simp) ?_)
  simp only [ho, hP, Fin.getElem_fin, ne_eq, Fin.mk.injEq, or_iff_not_imp_left, Near]

/-! ### The certificate bound -/

open Cslib.Complexity.PolyTimeKit in
private theorem certificate_bound {i : BattleshipsInstance} {P : List Ship}
    (h : check i P = true) :
    (bitEncode P).length ≤ 14 * ((bitEncode i).length + 1) ^ 3 := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, List.forall_mem_zipIdx', and_assoc] at h
  obtain ⟨-, -, hF, -, hin, -, hsep, -⟩ := h
  have hR := length_le_length_bitEncode i.1
  have hC := length_le_length_bitEncode i.2.1
  have hL := length_le_length_bitEncode i.2.2.1
  have hi := length_bitEncode_prod i
  have hi₂ := length_bitEncode_prod i.2
  have hi₃ := length_bitEncode_prod i.2.2
  have first (s : Ship) (hs : s ∈ P) : s.1 ∈ cells i.2.2.1 s :=
    (mem_cells (hF s hs)).mpr ⟨0, (hin s hs).1, by simp⟩
  -- Non-touching gives distinct first cells, even if the input asks for huge counts.
  have hd : (P.map Prod.fst).Nodup := by
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab he => ?_
    simp only [List.length_map, List.getElem_map] at ha hb he
    refine (hsep a ha b hb).elim hab.ne fun h => h _ (first _ (List.getElem_mem ha)) _
      (first _ (List.getElem_mem hb)) ?_
    simp [he]
  have hs : P.map Prod.fst ⊆ List.range i.1.length ×ˢ List.range i.2.1.length := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    exact List.mem_product.mpr (by simpa using (hin s hs).2 _ (first s hs))
  have hp := (hd.subperm hs).length_le
  simp only [List.length_map, List.length_product, List.length_range] at hp
  generalize (bitEncode i).length = n at *
  have hb (s : Ship) (hs : s ∈ P) : (bitEncode s).length ≤ 7 * n + 6 := by
    have h := (hin s hs).2 _ (first s hs)
    have := size_le_self s.1.1
    have := size_le_self s.1.2
    have := size_le_self s.2.2
    have := hF s hs
    simp only [length_bitEncode_prod, length_bitEncode_bool, BinaryNatEncoding.length_bitEncode]
    omega
  calc
    _ ≤ P.length * (2 * (7 * n + 6) + 1) := length_bitEncode_list_le hb
    _ ≤ n * n * (2 * (7 * n + 6) + 1) :=
      Nat.mul_le_mul_right _ (hp.trans (Nat.mul_le_mul (by omega) (by omega)))
    _ ≤ 14 * (n + 1) ^ 3 := by nlinarith

/-- **BATTLESHIPS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem battleships_mem_NP :
    battleshipsDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cc := polyCanonical_prod cn cn
  have dc := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BattleshipsFeasible i)
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list cn)
        (polyCanonical_list (polyCanonical_prod cc polyCanonical_bool)))))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list dn)
        (polyDecodable_list (polyDecodable_prod dc polyDecodable_bool)))))
    (polyCanonical_list (polyCanonical_prod cc (polyCanonical_prod polyCanonical_bool cn)))
    (polyDecodable_list (polyDecodable_prod dc (polyDecodable_prod polyDecodable_bool dn)))
    (fun x => ?_) polyRaw_check (fun i P h => (feasible_iff i).mpr ⟨P, h⟩)
    (Polynomial.C 14 * (Polynomial.X + 1) ^ 3) fun i hi => ?_
  · unfold battleshipsDec
    cases bitDecode (α := BattleshipsInstance) x <;> simp
  · obtain ⟨P, h⟩ := (feasible_iff i).mp hi
    exact ⟨P, h, by simpa using certificate_bound h⟩

end MetaMathlibExt.Complexity.NPComplete.Battleships
