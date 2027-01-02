/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeliveryVanRoutingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# DELIVERY VAN ROUTING belongs to NP

The certificate lists the arcs in tour order. The check runs on the decoded instance and
certificate. The arcs of a well-formed instance are pairwise distinct, so a list that contains all
of them and has the same length is a permutation of them. The positive and negative parts of the
weights are summed separately, so the prefix test compares natural numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeliveryVanRouting

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Arc := ℕ × ℕ × ℕ × ℕ

-- The arcs `as` form a nonempty walk from `s` to `s`, and every nonempty prefix has total weight at
-- most `0`. Being a walk means that `s` followed by the heads is the list of tails followed by `s`.
private def Tour (s : ℕ) (as : List Arc) : Prop :=
  0 < as.length ∧ s :: as.map (fun a => a.2.1) = as.map (fun a => a.1) ++ [s] ∧
    ∀ j < as.length, ((as.take (j + 1)).map fun a => a.2.2.1).sum ≤
      ((as.take (j + 1)).map fun a => a.2.2.2).sum

private theorem tour_iff (s : ℕ) (as : List Arc) : Tour s as ↔
    (∀ j (_h : j + 1 < as.length), as[j].2.1 = as[j + 1].1) ∧
      (∃ _h : 0 < as.length, as[0].1 = s ∧ as[as.length - 1].2.1 = s) ∧
      ∀ j ≤ as.length, ((as.take j).map weight).sum ≤ 0 := by
  have sums (l : List Arc) : (l.map weight).sum ≤ 0 ↔
      (l.map fun a => a.2.2.1).sum ≤ (l.map fun a => a.2.2.2).sum := by
    have h : (l.map weight).sum = (((l.map fun a => a.2.2.1).sum : ℕ) : ℤ) -
        ((l.map fun a => a.2.2.2).sum : ℕ) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih, weight]
        omega
    omega
  have walk (a : Arc) (l : List Arc) :
      a.2.1 :: l.map (fun a => a.2.1) = l.map (fun a => a.1) ++ [s] ↔
        (a :: l).IsChain (fun a b => a.2.1 = b.1) ∧ ((a :: l).getLast (by simp)).2.1 = s := by
    induction l generalizing a with
    | nil => simp
    | cons b l ih => simp [ih, and_assoc]
  have prefixes : (∀ j < as.length, ((as.take (j + 1)).map weight).sum ≤ 0) ↔
      ∀ j ≤ as.length, ((as.take j).map weight).sum ≤ 0 :=
    ⟨fun h => by rintro (_ | j) hj; exacts [by simp, h j hj], fun h j hj => h (j + 1) hj⟩
  simp only [Tour, ← sums, prefixes]
  rw [← List.isChain_iff_getElem (R := fun a b : Arc => a.2.1 = b.1)]
  cases as with
  | nil => simp
  | cons a l =>
    simp [walk, List.getLast_eq_getElem, eq_comm (a := s)]
    tauto

-- Tests that `i` is well-formed, that `as` contains all its arcs and has as many entries as `i` has
-- arcs, and that `as` satisfies `Tour` for the start vertex of `i`.
private def check (i : DeliveryVanRoutingInstance) (as : List Arc) : Bool :=
  decide (i.2.2 < i.1) && decide (i.2.1.map fun a => (a.1, a.2.1)).Nodup &&
    i.2.1.all (fun a => decide (a.1 < i.1) && decide (a.2.1 < i.1) && !decide (a.1 = a.2.1) &&
      decide (a ∈ as)) &&
    decide (as.length = i.2.1.length) && decide (0 < as.length) &&
    decide (i.2.2 :: as.map (fun a => a.2.1) = as.map (fun a => a.1) ++ [i.2.2]) &&
    (List.range as.length).all fun j => decide (((as.take (j + 1)).map fun a => a.2.2.1).sum ≤
      ((as.take (j + 1)).map fun a => a.2.2.2).sum)

private theorem check_iff (i : DeliveryVanRoutingInstance) (as : List Arc) :
    check i as = true ↔ WellFormed i ∧ as.Perm i.2.1 ∧ Tour i.2.2 as := by
  simp only [check, WellFormed, Tour, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hs, hd⟩, ha⟩, hl⟩, h⟩, hw⟩, hb⟩
    exact ⟨⟨hd, fun a h => ⟨(ha a h).1.1.1, (ha a h).1.1.2, (ha a h).1.2⟩, hs⟩,
      ((hd.of_map.subperm fun a h => (ha a h).2).perm_of_length_le hl.le).symm, h, hw, hb⟩
  · rintro ⟨⟨hd, ha, hs⟩, hp, h, hw, hb⟩
    exact ⟨⟨⟨⟨⟨⟨hs, hd⟩, fun a h => ⟨⟨⟨(ha a h).1, (ha a h).2.1⟩, (ha a h).2.2⟩, hp.symm.subset h⟩⟩,
      hp.length_eq⟩, h⟩, hw⟩, hb⟩

private theorem feasible_iff (i : DeliveryVanRoutingInstance) :
    DeliveryVanRoutingFeasible i ↔ ∃ as : List Arc, as.Perm i.2.1 ∧ Tour i.2.2 as := by
  have perm (as : List Arc) : as.Perm i.2.1 ↔ ∃ P, as = List.map i.2.1.get P ∧
      P.Perm (List.finRange i.2.1.length) := by
    change _ ↔ Relation.Comp (fun u p => u = List.map i.2.1.get p) List.Perm as _
    rw [List.eq_map_comp_perm]
    simp only [List.map_get_finRange]
  have spec (P : List (Fin i.2.1.length)) := tour_iff i.2.2 (P.map i.2.1.get)
  simp only [List.length_map, List.getElem_map, ← List.map_take, List.map_map,
    Function.comp_def] at spec
  simp only [perm, DeliveryVanRoutingFeasible]
  constructor
  · rintro ⟨P, hp, h⟩
    exact ⟨_, ⟨P, rfl, hp⟩, (spec P).2 h⟩
  · rintro ⟨_, ⟨P, rfl, hp⟩, h⟩
    exact ⟨P, hp, (spec P).1 h⟩

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck :
    PolyRaw fun z : DeliveryVanRoutingInstance × List Arc => check z.1 z.2 := by
  simp only [check, ← List.dedup_eq_self]
  fun_prop

/-- **DELIVERY VAN ROUTING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem deliveryVanRouting_mem_NP :
    deliveryVanRoutingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ca : PolyCanonical (List Arc) := polyCanonical_list
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn)))
  have da : PolyDecodable (List Arc) := polyDecodable_list
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn)))
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ca cn))
    (polyDecodable_prod dn (polyDecodable_prod da dn)) ca da
    (P := fun i => WellFormed i ∧ DeliveryVanRoutingFeasible i) (fun x => ?_) polyCheck
    (fun i as h => ?_) Polynomial.X fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := DeliveryVanRoutingInstance) x <;> simp [deliveryVanRoutingDec, hx]
  · have h := (check_iff i as).1 h
    exact ⟨h.1, (feasible_iff i).2 ⟨as, h.2⟩⟩
  · obtain ⟨as, hp, ht⟩ := (feasible_iff i).1 hf
    refine ⟨as, (check_iff i as).2 ⟨hw, hp, ht⟩, ?_⟩
    have he : (bitEncode as).length = (bitEncode i.2.1).length := by
      simpa only [PolyRaw.encode_list] using ((hp.map bitEncode).map delimit).flatten.length_eq
    rw [Polynomial.eval_X, he, PolyRaw.encode_prod i, PolyRaw.encode_prod i.2]
    simp only [List.length_append, length_delimit]
    omega

end MetaMathlibExt.Complexity.NPComplete.DeliveryVanRouting
