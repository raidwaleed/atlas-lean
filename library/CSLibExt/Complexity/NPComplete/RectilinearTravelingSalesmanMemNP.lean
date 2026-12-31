/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Rotate

/-!
# RECTILINEAR TRAVELING SALESMAN belongs to NP

For a well-formed instance with a feasible tour, the certificate records the number of points
and the tour of their indices. We label each visit with the remaining distance plus the number
of edges left, including the return edge. The verifier requires labels to decrease strictly,
even on a zero-cost edge. It checks that the number of visits equals the number of points,
that all indices are in range and that equal points have equal labels. Thus an accepted tour
visits each index once and the input points are distinct as integer points.

For coordinates `a - b` and `c - d`, the absolute difference is the sum of the two truncated
subtractions between `a + d` and `b + c`. This lets the verifier check distances and point
equality using natural numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open MetaMathlibExt BitstringEncoding
open GeometricTravelingSalesman (GeometricTravelingSalesmanInstance point toInt)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pair := ℕ × ℕ
private abbrev Site := Pair × Pair

/-! ### The labelled tour -/

private def visit (P : List Site) (v : ℕ) := point (P.getD v default)

private def dist (P : List Site) (u v : ℕ) := rectilinearDist (visit P u) (visit P v)

-- The final edge goes back to r, even for a one-point tour.
private def path (P : List Site) (r : ℕ) (t : List ℕ) : ℕ :=
  (List.zipWith (dist P) t (t.tail ++ [r])).sum

private theorem path_eq (P : List Site) (B r : ℕ) (t : List ℕ)
    (h : ∀ v ∈ r :: t, v < P.length) :
    path P r (r :: t) = Tsp.TourLength (toTspInstance (P, B)).2.1 (r :: t) := by
  have rot : (r :: t).tail ++ [r] = (r :: t).rotate 1 := by
    rw [List.rotate_cons_succ, List.rotate_zero]; rfl
  rw [path, rot, Tsp.TourLength]
  congr 1
  generalize r :: t = l at *
  refine List.ext_getElem (by simp) fun j hj hj' => ?_
  have h₁ : j < l.length := by simpa using hj'
  have h₂ := Nat.mod_lt (j + 1) (Nat.zero_lt_of_lt h₁)
  have hu := h _ (List.getElem_mem h₁)
  have hv := h _ (List.getElem_mem h₂)
  simp only [List.getElem_zipWith, List.getElem_rotate, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂, toTspInstance, dist, visit,
    List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv]
  rw [List.getD_eq_getElem _ [] (by simpa using hu), List.getElem_map, List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_map]

private theorem visits_perm {P : List Site} {t : List ℕ} (ht : t.Perm (List.range P.length)) :
    (t.map (visit P)).Perm (P.map point) := by
  have he : (List.range P.length).map (visit P) = P.map point := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < P.length := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, visit, List.getD_eq_getElem _ _ hj']
  exact he ▸ ht.map (visit P)

private def steps (P : List Site) (r : ℕ) (e : Pair) (L : List Pair) : Bool :=
  ((e :: L).zip (L ++ [(r, 0)])).all fun (a, b) => decide (dist P a.1 b.1 + b.2 < a.2)

private theorem steps_cons (P : List Site) (r : ℕ) (e f : Pair) (L : List Pair) :
    steps P r e (f :: L) = (decide (dist P e.1 f.1 + f.2 < e.2) && steps P r f L) := by
  simp only [steps, List.cons_append, List.zip_cons_cons, List.all_cons]

private theorem path_cons (P : List Site) (r u v : ℕ) (t : List ℕ) :
    path P r (u :: v :: t) = dist P u v + path P r (v :: t) := by
  simp [path]

private theorem steps_sound {P : List Site} {r : ℕ} {e : Pair} {L : List Pair}
    (hs : steps P r e L = true) :
    path P r (e.1 :: L.map Prod.fst) + (L.length + 1) ≤ e.2 ∧
    ((e :: L).map Prod.snd).Nodup ∧ ∀ f ∈ L, f.2 < e.2 := by
  induction L generalizing e with
  | nil =>
    simp [steps] at hs
    simp [path, hs]
  | cons f L ih =>
    rw [steps_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hp, hn, hb⟩ := ih hs.2
    have lt : ∀ a ∈ f :: L, a.2 < e.2 := by
      rintro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · omega
      · exact lt_trans (hb _ ha) (by omega)
    refine ⟨?_, List.nodup_cons.2 ⟨?_, hn⟩, lt⟩
    · rw [List.map_cons, path_cons, List.length_cons]; omega
    · intro h
      obtain ⟨a, ha, he⟩ := List.mem_map.1 h
      exact (lt a ha).ne he

private theorem label (P : List Site) (r u : ℕ) (t : List ℕ) :
    ∃ (b : ℕ) (L : List Pair), L.map Prod.fst = t ∧ steps P r (u, b) L = true ∧
      b = path P r (u :: t) + (t.length + 1) := by
  induction t generalizing u with
  | nil => exact ⟨dist P u r + 1, [], rfl, by simp [steps], by simp [path]⟩
  | cons v t ih =>
    obtain ⟨b, L, he, hs, hb⟩ := ih v
    refine ⟨dist P u v + b + 1, (v, b) :: L, by simp [he], ?_, ?_⟩
    · simp [steps_cons, hs]
    · rw [path_cons, List.length_cons]; omega

private def valid (P : List Site) (C : List Pair) (a : Pair) : Bool :=
  decide (a.1 < P.length) && C.all fun b =>
    !decide (visit P a.1 = visit P b.1) || decide (a.2 = b.2)

private def check (P : List Site) (B n : ℕ) (e : Pair) (L : List Pair) : Bool :=
  decide (P.length = n) && decide ((e :: L).length = n) && decide (0 < B) &&
    !decide (B + n < e.2) && (e :: L).all (valid P (e :: L)) && steps P e.1 e L

private theorem check_sound {P : List Site} {B n : ℕ} {e : Pair} {L : List Pair}
    (hc : check P B n e L = true) :
    GeometricTravelingSalesman.WellFormed (P, B) ∧ RectilinearTravelingSalesmanFeasible (P, B) := by
  simp only [check, valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hn, hl⟩, hB⟩, hcost⟩, hv⟩, hs⟩ := hc
  obtain ⟨hp, hd, -⟩ := steps_sound hs
  have hinj : ((e :: L).map (fun a => visit P a.1)).Nodup := by
    refine (hd.of_map _).map_on fun a ha b hb he => ?_
    have hh := ((hv a ha).2 b hb).resolve_left (not_not.mpr he)
    exact List.inj_on_of_nodup_map hd ha hb hh
  change ((e :: L).map (visit P ∘ Prod.fst)).Nodup at hinj
  rw [← List.map_map] at hinj
  have ht := hinj.of_map (visit P)
  have hlt : ∀ v ∈ (e :: L).map Prod.fst, v < P.length := by
    intro v hv'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv'
    exact (hv a ha).1
  have hperm := (ht.subperm (l₂ := List.range P.length)
    (fun _ h => List.mem_range.2 (hlt _ h))).perm_of_length_le (by rw [List.length_range,
      List.length_map, hl, hn])
  rw [List.length_cons] at hl
  refine ⟨⟨show 0 < P.length by omega, (visits_perm hperm).nodup_iff.mp hinj, hB⟩,
    (e :: L).map Prod.fst, ht, by simp [toTspInstance, hl, hn],
    fun v h => hperm.mem_iff.mpr (List.mem_range.mpr h), ?_⟩
  rw [List.map_cons, ← path_eq P B e.1 _ hlt]
  change _ ≤ B
  omega

private theorem check_complete {P : List Site} {B : ℕ}
    (hw : GeometricTravelingSalesman.WellFormed (P, B))
    (hf : RectilinearTravelingSalesmanFeasible (P, B)) :
    ∃ e L, check P B P.length e L = true := by
  obtain ⟨hP, hd, hB⟩ := hw
  obtain ⟨t, ht, hl, hmem, hcost⟩ := hf
  change t.length = P.length at hl
  change 0 < P.length at hP
  have hperm := ((List.nodup_range (n := P.length)).subperm
    (l₂ := t) (fun v hv => hmem v (List.mem_range.mp hv))).perm_of_length_le
      (by rw [List.length_range, hl])
  cases t with
  | nil => simp at hl; omega
  | cons r t =>
    have hlt : ∀ v ∈ r :: t, v < P.length := fun _ hv => List.mem_range.mp (hperm.mem_iff.mpr hv)
    rw [← path_eq P B r t hlt] at hcost
    change _ ≤ B at hcost
    obtain ⟨b, L, he, hs, hb⟩ := label P r r t
    have hmap : ((r, b) :: L).map Prod.fst = r :: t := by simp [he]
    have hlen := congrArg List.length hmap
    rw [List.length_map, hl] at hlen
    rw [List.length_cons] at hl
    refine ⟨(r, b), L, ?_⟩
    simp only [check, hlen, decide_true, hB, Bool.true_and, hs, Bool.and_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, valid, Bool.or_eq_true,
      decide_eq_true_eq]
    refine ⟨by omega, fun a ha => ⟨hlt a.1 (hmap ▸ List.mem_map_of_mem ha), fun d hd' => ?_⟩⟩
    have hn : (((r, b) :: L).map Prod.fst).Nodup := hmap.symm ▸ ht
    have hv : ((((r, b) :: L).map Prod.fst).map (visit P)).Nodup := by
      rw [hmap]; exact (visits_perm hperm.symm).nodup_iff.mpr hd
    apply or_iff_not_imp_left.mpr
    intro hne
    exact congrArg Prod.snd (List.inj_on_of_nodup_map hn ha hd'
      (List.inj_on_of_nodup_map hv (List.mem_map_of_mem ha) (List.mem_map_of_mem hd')
        (not_not.mp hne)))

/-! ### Checking a decoded certificate -/

private abbrev Certificate := ℕ × List Pair

private def verify (z : GeometricTravelingSalesmanInstance × Certificate) : Bool :=
  !z.2.2.isEmpty && check z.1.1 z.1.2 z.2.1 (z.2.2.headD default) z.2.2.tail

attribute [local fun_prop] PolyRaw.zip PolyRaw.tail in
private theorem polyVerify : PolyRaw verify := by
  have same (P : List Site) (u v : ℕ) :
      decide (visit P u = visit P v) = decide (dist P u v = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Prod.ext_iff, dist, rectilinearDist]
    omega
  have gap (a b : Pair) : (toInt a - toInt b).natAbs =
      (a.1 + b.2 - (a.2 + b.1)) + (a.2 + b.1 - (a.1 + b.2)) := by
    unfold toInt
    omega
  unfold verify check valid steps
  simp only [same]
  simp only [dist, visit, rectilinearDist, point, gap]
  fun_prop

/-! ### A quadratic bound and membership -/

private theorem short {P : List Site} {B : ℕ} {e : Pair} {L : List Pair}
    (hc : check P B P.length e L = true) :
    (bitEncode (P.length, e :: L)).length ≤ 10 * ((bitEncode (P, B)).length + 1) ^ 2 := by
  let k := (bitEncode (P, B)).length
  have hp := PolyRaw.length_le_encode_list P
  have hn : P.length ≤ k := hp.trans (PolyRaw.length_encode_fst_le (P, B))
  have hn' : (bitEncode P.length).length ≤ P.length := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hsum : (bitEncode (B + P.length)).length ≤ k := by
    apply (PolyRaw.length_encode_add_le B P.length).trans
    simp only [k, PolyRaw.length_encode_prod]
    omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, valid] at hc
  obtain ⟨⟨⟨⟨⟨-, hl⟩, -⟩, he⟩, hv⟩, hs⟩ := hc
  have hlist := PolyRaw.length_encode_list_le (e :: L) (3 * k + 1) fun a ha => by
    have hi := (PolyRaw.length_encode_nat_mono (hv a ha).1.le).trans hn'
    have hab : a.2 ≤ e.2 := by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_rfl
      · exact ((steps_sound hs).2.2 a ha).le
    have hb := (PolyRaw.length_encode_nat_mono (hab.trans (not_lt.mp he))).trans hsum
    rw [PolyRaw.length_encode_prod]
    omega
  rw [hl] at hlist
  have hlen := hlist.trans (Nat.mul_le_mul_right _ hn)
  rw [PolyRaw.length_encode_prod]
  change 2 * (bitEncode P.length).length + 1 + (bitEncode (e :: L)).length ≤ 10 * (k + 1) ^ 2
  ring_nf at hlen ⊢
  omega

/-- **RECTILINEAR TRAVELING SALESMAN belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem rectilinearTravelingSalesman_mem_NP :
    rectilinearTravelingSalesmanDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (α := GeometricTravelingSalesmanInstance) (β := Certificate)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cp cp)) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dp dp)) polyDecodable_nat)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list cp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list dp))
    (P := fun i => GeometricTravelingSalesman.WellFormed i ∧ RectilinearTravelingSalesmanFeasible i)
    ?_ polyVerify ?_ (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := GeometricTravelingSalesmanInstance) x <;>
      simp [rectilinearTravelingSalesmanDec, hx]
  · rintro ⟨P, B⟩ ⟨n, _ | ⟨e, L⟩⟩ h
    · contradiction
    · exact check_sound (P := P) (B := B) (n := n) (e := e) (L := L) h
  · rintro ⟨P, B⟩ ⟨hw, hf⟩
    obtain ⟨e, L, hc⟩ := check_complete hw hf
    exact ⟨(P.length, e :: L), hc, by simpa using short hc⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
