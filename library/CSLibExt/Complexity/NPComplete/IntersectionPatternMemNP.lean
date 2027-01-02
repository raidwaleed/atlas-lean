/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionPatternDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Nat

/-!
# INTERSECTION PATTERN belongs to NP

A certificate lists binary multiplicities and one bit mask per set. The verifier accepts a
decoded matrix and certificate exactly when the matrix equals the table of weighted overlaps
of the masks. Each overlap sums the multiplicities selected by both masks, without expanding
them into individual elements.

To construct a short certificate for a yes-instance, keep a smallest subset of the ground set on
which natural weights still realise the given intersections. Distinct subsets of this support
have different vectors of unweighted intersection counts: a collision would let us transfer
weight until a support point disappears. Each coordinate is bounded by the corresponding input
entry, so counting these vectors gives a polynomial bound on the support size.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionPattern

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### Compressing the ground set -/

-- Move the same number of copies from each point of `p` to each point of `q`.
-- The weight of every set meeting `p` and `q` equally often is unchanged.
private theorem transfer {s p q : Finset ℕ} (hp : p ⊆ s) (hq : q ⊆ s) (hne : ¬p ⊆ q)
    (w : ℕ → ℕ) : ∃ a ∈ s, ∃ v : ℕ → ℕ, ∀ e : Finset ℕ, (p ∩ e).card = (q ∩ e).card →
      ∑ x ∈ s.erase a ∩ e, v x = ∑ x ∈ s ∩ e, w x := by
  have hdiff : (p \ q).Nonempty := Finset.sdiff_nonempty.mpr hne
  obtain ⟨a, ha, hmin⟩ := (p \ q).exists_min_image w hdiff
  obtain ⟨hap, haq⟩ := Finset.mem_sdiff.mp ha
  let v := fun x => w x + (if x ∈ q then w a else 0) - (if x ∈ p then w a else 0)
  have hv : v a = 0 := by simp [v, hap, haq]
  refine ⟨a, hp hap, v, fun e he => ?_⟩
  have herase : ∑ x ∈ s.erase a ∩ e, v x = ∑ x ∈ s ∩ e, v x := by
    refine Finset.sum_subset (Finset.inter_subset_inter (Finset.erase_subset _ _) le_rfl) ?_
    intro x hx hnot
    by_cases h : x = a
    · exact h ▸ hv
    · exact False.elim (hnot (Finset.mem_inter.mpr
        ⟨Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hx).1⟩, (Finset.mem_inter.mp hx).2⟩))
  have count (r : Finset ℕ) (hr : r ⊆ s) :
      (∑ x ∈ s ∩ e, if x ∈ r then w a else 0) = (r ∩ e).card * w a := by
    have h : s ∩ e ∩ r = r ∩ e := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr h.1, h.2⟩, h.1⟩⟩
    rw [Finset.sum_ite_mem, h, Finset.sum_const, smul_eq_mul]
  rw [herase]
  apply Nat.add_right_cancel (m := (p ∩ e).card * w a)
  calc
    _ = ∑ x ∈ s ∩ e, (v x + if x ∈ p then w a else 0) := by
      rw [Finset.sum_add_distrib, count p hp]
    _ = ∑ x ∈ s ∩ e, (w x + if x ∈ q then w a else 0) := by
      refine Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel ?_
      by_cases hxp : x ∈ p
      · by_cases hxq : x ∈ q
        · simp [hxp, hxq]
        · simpa [hxp, hxq] using hmin x (Finset.mem_sdiff.mpr ⟨hxp, hxq⟩)
      · simp [hxp]
    _ = _ := by rw [Finset.sum_add_distrib, count q hq, he]

private theorem sparse {n b : ℕ} (C : Fin n → Finset ℕ)
    (bound : ∀ i j, (C i ∩ C j).card < 2 ^ b) :
    ∃ (s : Finset ℕ) (w : ℕ → ℕ), s.card ≤ b * (n * n) ∧ (∀ a ∈ s, (w a).size ≤ b) ∧
      ∀ i j, ∑ a ∈ s ∩ (C i ∩ C j), w a = (C i ∩ C j).card := by
  classical
  let U := Finset.univ.biUnion C
  let good := fun s : Finset ℕ => ∃ w : ℕ → ℕ,
    ∀ i j, ∑ a ∈ s ∩ (C i ∩ C j), w a = (C i ∩ C j).card
  have hU : good U := by
    refine ⟨fun _ => 1, fun i j => ?_⟩
    have hs : C i ∩ C j ⊆ U := fun a ha =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_inter.mp ha).1⟩
    simp [Finset.inter_eq_right.mpr hs]
  have hn : (U.powerset.filter good).Nonempty :=
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hU⟩⟩
  obtain ⟨s, hs, hmin⟩ := (U.powerset.filter good).exists_min_image Finset.card hn
  obtain ⟨hsU, w, hw⟩ := Finset.mem_filter.mp hs
  have hsub := Finset.mem_powerset.mp hsU
  refine ⟨s, w, ?_, ?_, hw⟩
  · let f : ↥s.powerset → Fin n × Fin n → Fin (2 ^ b) := fun p ij =>
      ⟨(p.val ∩ (C ij.1 ∩ C ij.2)).card,
        lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) (bound _ _)⟩
    have sub (p q : ↥s.powerset) (he : f p = f q) : p.val ⊆ q.val := by
      by_contra h
      obtain ⟨a, ha, v, hv⟩ := transfer (Finset.mem_powerset.mp p.property)
        (Finset.mem_powerset.mp q.property) h w
      have hg : good (s.erase a) := by
        refine ⟨v, fun i j => (hv _ ?_).trans (hw i j)⟩
        exact congrArg Fin.val (congrFun he (i, j))
      exact (Finset.card_erase_lt_of_mem ha).not_ge (hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a s).trans hsub), hg⟩))
    have inj : Function.Injective f := fun p q he =>
      Subtype.ext (Finset.Subset.antisymm (sub p q he) (sub q p he.symm))
    have hc := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe, Finset.card_powerset, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul] at hc
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  · intro a ha
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (hsub ha)
    apply Nat.size_le.mpr
    apply lt_of_le_of_lt _ (bound i i)
    rw [← hw]
    exact Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_inter.mpr ⟨ha, Finset.mem_inter.mpr ⟨hi, hi⟩⟩)

/-! ### Weighted intersections -/

private abbrev Bits := List Bool

private def overlap (weights : List ℕ) (u v : Bits) : ℕ :=
  ((weights.zip (u.zip v)).map fun t => if t.2.1 && t.2.2 then t.1 else 0).sum

-- One disjoint block of points per position, shared by all masks selecting that position.
private theorem realise (weights : List ℕ) :
    ∃ F : Bits → Finset ℕ, ∀ u v, (F u ∩ F v).card = overlap weights u v := by
  induction weights with
  | nil => exact ⟨fun _ => ∅, fun u v => by simp [overlap]⟩
  | cons w ws ih =>
    obtain ⟨F, hF⟩ := ih
    have inter (s t a b : Finset ℕ) :
        s.disjSum t ∩ a.disjSum b = (s ∩ a).disjSum (t ∩ b) := by
      ext x
      cases x <;> simp
    refine ⟨fun u => ((if u.headD false then Finset.range w else ∅).disjSum (F u.tail)).map
      Equiv.natSumNatEquivNat.toEmbedding, fun u v => ?_⟩
    rw [← Finset.map_inter, Finset.card_map, inter, Finset.card_disjSum, hF]
    cases u with
    | nil => simp [overlap]
    | cons x u =>
      cases v with
      | nil => simp [overlap]
      | cons y v => cases x <;> cases y <;> simp [overlap]

private theorem overlap_masks (s : Finset ℕ) (w : ℕ → ℕ) (p q : Finset ℕ) :
    overlap (s.toList.map w) (s.toList.map fun a => decide (a ∈ p))
      (s.toList.map fun a => decide (a ∈ q)) = ∑ a ∈ s ∩ (p ∩ q), w a := by
  rw [← Finset.sum_ite_mem]
  have aux (l : List ℕ) : overlap (l.map w) (l.map fun a => decide (a ∈ p))
      (l.map fun a => decide (a ∈ q)) = (l.map fun a => if a ∈ p ∩ q then w a else 0).sum := by
    unfold overlap
    induction l with
    | nil => rfl
    | cons a l ih => simpa using ih
  rw [aux, ← List.sum_toFinset _ s.nodup_toList, Finset.toList_toFinset]

/-! ### Checking the decoded weights and masks -/

private abbrev Certificate := List ℕ × List Bits

private def matrixOfMasks (ws : List ℕ) (ms : List Bits) : IntersectionPatternInstance :=
  ms.map fun u => ms.map fun v => overlap ws u v

attribute [local fun_prop] PolyRaw.listSum PolyRaw.zip in
private theorem checkPoly : PolyRaw (fun z : IntersectionPatternInstance × Certificate =>
    decide (z.1 = matrixOfMasks z.2.1 z.2.2)) := by
  unfold matrixOfMasks overlap
  fun_prop

private theorem sound {A : IntersectionPatternInstance} {ws : List ℕ} {ms : List Bits}
    (hv : A = matrixOfMasks ws ms) : WellFormed A ∧ IntersectionPatternFeasible A := by
  subst A
  obtain ⟨F, hF⟩ := realise ws
  constructor
  · simp [WellFormed, matrixOfMasks]
  · refine ⟨fun i => F (ms.getD i []), fun i j => ?_⟩
    have hi : i.val < ms.length := by simpa [matrixOfMasks] using i.isLt
    have hj : j.val < ms.length := by simpa [matrixOfMasks] using j.isLt
    simp [hF, matrixOfMasks, hi, hj]

/-! ### A short accepting certificate -/

private theorem certificate_length {ws : List ℕ} {ms : List Bits} {n : ℕ}
    (hn : ms.length ≤ n) (hw : ws.length ≤ (n + 1) ^ 3)
    (hb : ∀ w ∈ ws, w.size ≤ n + 1) (hm : ∀ m ∈ ms, m.length = ws.length) :
    (bitEncode (ws, ms)).length ≤ 10 * (n + 1) ^ 4 := by
  have hwc := list_nat_encode_length_le ws (n + 1) hb
  have hmc := length_bitEncode_list_le (l := ms) (m := 3 * ws.length) fun m h => by
    rw [length_bitEncode_bits, hm m h]
  rw [length_bitEncode_prod]
  calc
    _ ≤ 2 * ((n + 1) ^ 3 * (2 * (n + 1) + 1)) + 1 + n * (2 * (3 * (n + 1) ^ 3) + 1) := by
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (hwc.trans (Nat.mul_le_mul_right _ hw))) _) (hmc.trans (by gcongr))
    _ ≤ _ := by ring_nf; omega

private theorem complete {A : IntersectionPatternInstance}
    (hA : WellFormed A) (hf : IntersectionPatternFeasible A) :
    ∃ c : Certificate, A = matrixOfMasks c.1 c.2 ∧
      (bitEncode c).length ≤ 10 * ((bitEncode A).length + 1) ^ 4 := by
  obtain ⟨C, hC⟩ := hf
  have hn := length_le_length_bitEncode A
  have bound (i j : Fin A.length) : (C i ∩ C j).card < 2 ^ ((bitEncode A).length + 1) := by
    have hr := List.getElem_mem i.isLt
    have hj : j.val < A[i.val].length := by rw [hA _ hr]; exact j.isLt
    rw [hC, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ hj,
      ← Nat.size_le, ← BinaryNatEncoding.length_bitEncode]
    have := length_bitEncode_le_of_mem hr
    have := length_bitEncode_le_of_mem (List.getElem_mem hj)
    omega
  obtain ⟨s, w, hs, hw, hsum⟩ := sparse C bound
  let ws := s.toList.map w
  let mask := fun i : Fin A.length => s.toList.map fun a => decide (a ∈ C i)
  let ms := List.ofFn mask
  have hm : ms.length = A.length := List.length_ofFn
  refine ⟨(ws, ms), ?_, ?_⟩
  · unfold matrixOfMasks
    refine List.ext_getElem (by simp [hm]) fun i hi hi' => ?_
    rw [List.getElem_map]
    refine List.ext_getElem (by simp [hm, hA _ (List.getElem_mem hi)]) fun j hj hj' => ?_
    simp only [List.getElem_map, ms, List.getElem_ofFn, mask, ws, overlap_masks, hsum, hC]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  · refine certificate_length (hm.le.trans hn) ?_ ?_ ?_
    · simp only [ws, List.length_map, Finset.length_toList]
      apply hs.trans
      rw [pow_succ', sq]
      gcongr <;> omega
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact hw a (Finset.mem_toList.mp ha)
    · intro m h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      simp [mask, ws]

/-- **INTERSECTION PATTERN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem intersectionPattern_mem_NP :
    intersectionPatternDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_list hc) (polyDecodable_list hd)
    (polyCanonical_prod hc (polyCanonical_list (polyCanonical_list polyCanonical_bool)))
    (polyDecodable_prod hd (polyDecodable_list (polyDecodable_list polyDecodable_bool)))
    (P := fun A => WellFormed A ∧ IntersectionPatternFeasible A) (fun x => ?_) checkPoly
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 10 * (Polynomial.X + 1) ^ 4) ?_
  · cases hx : bitDecode (α := IntersectionPatternInstance) x <;> simp [intersectionPatternDec, hx]
  · rintro A ⟨hA, hf⟩
    simpa using complete hA hf

end MetaMathlibExt.Complexity.NPComplete.IntersectionPattern
