/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringPointsByLinesDefs
public import CSLibExt.Complexity.NPComplete.TwoDirRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Covering points by lines belongs to NP

A certificate lists pairs of points. Distinct endpoints specify the whole line and equal
endpoints certify just that point. Assigning each input point to one covering line leaves
at most as many used lines as input points, even when the binary budget is very large.
Each used line can be represented by two of its input points, with repetition allowed.

The verifier works with integer determinants. Both incidence and duplicate detection use
the values of the signed coordinates, not their possibly nonunique representations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines

open GeometricTravelingSalesman (point toInt)
open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pt := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Cert := List (Pt × Pt)
private abbrev Bits := List Bool

private def incident (q a b : ℤ × ℤ) : Bool :=
  decide (q = a) || (!decide (a = b) &&
    decide ((q.1 - a.1) * (b.2 - a.2) = (q.2 - a.2) * (b.1 - a.1)))

private def Covers (i : CoveringPointsByLinesInstance) (c : Cert) : Prop :=
  c.length ≤ i.2 ∧ ∀ q ∈ i.1, ∃ l ∈ c, incident (point q) (point l.1) (point l.2)

/-- The real point obtained by casting the two signed integer coordinates of `a`. -/
public abbrev realPt (a : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ × ℝ :=
  TwoDirRecognition.toPoint a

/-- Equality of the real points is equivalent to equality of the represented integer points,
not necessarily of their positive and negative parts. -/
public theorem realPt_eq {a b : (ℕ × ℕ) × (ℕ × ℕ)} :
    realPt a = realPt b ↔ point a = point b := by
  simp [realPt, Prod.ext_iff]

private theorem on_line {p a b : ℝ × ℝ} (hne : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ (p.1 - a.1) * (b.2 - a.2) = (p.2 - a.2) * (b.1 - a.1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply_module', Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  · intro h
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := fun h' => hne (Prod.ext (sub_eq_zero.mp hx).symm
        (sub_eq_zero.mp h').symm)
      refine ⟨(p.2 - a.2) / (b.2 - a.2), ?_⟩
      ext <;> simp [AffineMap.lineMap_apply_module', div_mul_cancel₀ _ hy]
      field_simp
      linear_combination -h
    · refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_⟩
      ext <;> simp [AffineMap.lineMap_apply_module', div_mul_cancel₀ _ hx]
      field_simp
      linear_combination h

private theorem incident_iff {q a b : Pt} (hne : point a ≠ point b) :
    incident (point q) (point a) (point b) ↔ realPt q ∈ line[ℝ, realPt a, realPt b] := by
  rw [on_line (mt realPt_eq.mp hne)]
  simp only [incident, hne, decide_false, Bool.not_false, Bool.true_and, Bool.or_eq_true,
    decide_eq_true_eq, realPt, TwoDirRecognition.toPoint, Function.comp_apply, Prod.map_fst,
    Prod.map_snd]
  norm_cast
  exact or_iff_right_of_imp fun e => by simp [e]

-- Extend a singleton to a genuine horizontal line. This also supplies a padding line.
private noncomputable def other (a b : Pt) : ℝ × ℝ :=
  if point a = point b then ((realPt a).1 + 1, (realPt a).2) else realPt b

private theorem feasible_of_covers {i : CoveringPointsByLinesInstance} {c : Cert}
    (hc : Covers i c) : CoveringPointsByLinesFeasible i := by
  let pick (j : Fin i.2) := c[j.val]?.getD default
  refine ⟨fun j => (realPt (pick j).1, other (pick j).1 (pick j).2), fun j => ?_, ?_⟩
  · dsimp only
    unfold other
    split
    · simp [Prod.ext_iff]
    · exact mt realPt_eq.mp ‹_›
  · intro q hq
    obtain ⟨⟨a, b⟩, hm, h⟩ := hc.2 q hq
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
    let j : Fin i.2 := ⟨k, hk.trans_le hc.1⟩
    have hp : pick j = (a, b) := by simp [pick, j, List.getElem?_eq_getElem hk, he]
    refine ⟨j, ?_⟩
    change realPt q ∈ line[ℝ, realPt (pick j).1, other (pick j).1 (pick j).2]
    rw [hp]
    by_cases hab : point a = point b
    · have e : point q = point a := by simpa [incident, hab] using h
      rw [realPt_eq.mpr e]
      exact left_mem_affineSpan_pair _ _ _
    · simpa only [other, ite_eq_right hab] using (incident_iff hab).mp h

private theorem short_cover {i : CoveringPointsByLinesInstance} (hk : 0 < i.2)
    (hf : CoveringPointsByLinesFeasible i) :
    ∃ c : Cert, Covers i c ∧ c.length ≤ i.1.length ∧ ∀ l ∈ c, l.1 ∈ i.1 ∧ l.2 ∈ i.1 := by
  classical
  obtain ⟨L, -, hL⟩ := hf
  let : Nonempty (Fin i.2) := ⟨⟨0, hk⟩⟩
  choose! j hj using hL
  change ∀ q ∈ i.1, realPt q ∈ line[ℝ, (L (j q)).1, (L (j q)).2] at hj
  let used := i.1.toFinset.image j
  have rep : ∀ k ∈ used, ∃ l : Pt × Pt, (l.1 ∈ i.1 ∧ l.2 ∈ i.1) ∧
      ∀ q ∈ i.1, j q = k → incident (point q) (point l.1) (point l.2) := by
    intro k h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    replace ha := List.mem_toFinset.mp ha
    by_cases hb : ∃ b ∈ i.1, j b = j a ∧ point a ≠ point b
    · obtain ⟨b, hb, he, hn⟩ := hb
      refine ⟨(a, b), ⟨ha, hb⟩, fun q hq hqa => (incident_iff hn).mpr ?_⟩
      have hbl := hj b hb
      rw [he] at hbl
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (hj a ha) hbl (mt realPt_eq.mp hn), ← hqa]
      exact hj q hq
    · refine ⟨(a, a), ⟨ha, ha⟩, fun q hq hqa => ?_⟩
      have e : point a = point q := by_contra fun hn => hb ⟨q, hq, hqa, hn⟩
      simp [incident, e]
  choose! f hmem hit using rep
  refine ⟨used.toList.map f, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa using Finset.card_le_univ used
  · intro q hq
    have hu : j q ∈ used := Finset.mem_image_of_mem j (List.mem_toFinset.mpr hq)
    exact ⟨f (j q), List.mem_map_of_mem (Finset.mem_toList.mpr hu), hit _ hu q hq rfl⟩
  · simpa using (Finset.card_image_le (s := i.1.toFinset) (f := j)).trans
      (List.toFinset_card_le _)
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact hmem k (Finset.mem_toList.mp hk)

/-! ### Checking decoded instances and covers -/

private def check (z : CoveringPointsByLinesInstance × Cert) : Bool :=
  let i := z.1
  let c := z.2
  (decide (i.1.map point).Nodup && decide (0 < i.2)) &&
    (decide (c.length ≤ i.2) && i.1.all fun q => c.any fun l =>
      incident (point q) (point l.1) (point l.2))

private theorem check_iff {i : CoveringPointsByLinesInstance} {c : Cert} :
    check (i, c) ↔ WellFormed i ∧ Covers i c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    WellFormed, Covers]

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  -- Keep signed quantities as differences of naturals until the final comparison.
  have eq (a b c d : ℕ) : (a : ℤ) - b = (c : ℤ) - d ↔ a + d = c + b := by omega
  have sub (a b c d : ℕ) : ((a : ℤ) - b) - ((c : ℤ) - d) =
      ((a + d : ℕ) : ℤ) - (b + c : ℕ) := by omega
  have mul (a b c d : ℕ) : ((a : ℤ) - b) * ((c : ℤ) - d) =
      ((a * c + b * d : ℕ) : ℤ) - (a * d + b * c : ℕ) := by push_cast; ring
  unfold check
  refine PolyRaw.and_comp (PolyRaw.and_comp ?_ (by fun_prop)) ?_
  · refine (PolyRaw.listPairwise (h := fun z : CoveringPointsByLinesInstance × Cert => z.1.1)
      (R := fun _ a b => !decide (point a = point b)) (by fun_prop) ?_).congr ?_
    · simp only [point, toInt, Prod.mk.injEq, eq]
      fun_prop
    · intro z
      rw [Bool.eq_iff_iff]
      simp [List.Nodup, List.pairwise_map]
  · simp only [incident, point, toInt, Prod.mk.injEq, sub, mul, eq]
    fun_prop

/-! ### Encoding lengths and NP membership -/

-- Normalizing each of four payloads adds at most one bit before framing.
private theorem point_length {w : Bits} {a : Pt} (h : bitDecode w = some a) :
    (bitEncode a).length ≤ w.length + 9 := by
  have hn {s : Bits} {m : ℕ} (e : bitDecode s = some m) :
      (bitEncode m).length ≤ s.length + 1 := by
    change some (decodeNat s) = some m at e
    rw [← Option.some.inj e, BinaryNatEncoding.bitEncode_nat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _
  have hz {s : Bits} {z : ℕ × ℕ} (e : bitDecode s = some z) :
      (bitEncode z).length ≤ s.length + 3 := by
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts e
    change (delimit (bitEncode z.1) ++ bitEncode z.2).length ≤ _
    simp only [List.length_append, length_delimit]
    have := hn hp
    have := hn hr
    omega
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  change (delimit (bitEncode a.1) ++ bitEncode a.2).length ≤ _
  simp only [List.length_append, length_delimit]
  have := hz hp
  have := hz hr
  omega

/-- For any word decoding to a list of pairs of signed coordinates and a natural bound,
the canonical encoding of each listed pair is at most nine bits longer than the input word. -/
public theorem input_point_length {x : List Bool} {i : CoveringPointsByLinesInstance}
    (hx : bitDecode x = some i) (a : (ℕ × ℕ) × (ℕ × ℕ)) (ha : a ∈ i.1) :
    (bitEncode a).length ≤ x.length + 9 := by
  let f (b : Pt) := (bitEncode b).length - 9
  have ht := sum_le_of_decode f (fun _ _ h => Nat.sub_le_iff_le_add.mpr (point_length h))
    (decode_pair_fields hx).1
  have h₁ := (List.le_sum_of_mem (List.mem_map_of_mem (f := f) ha)).trans ht
  have := length_frames x
  unfold f at h₁
  omega

/-- **COVERING POINTS BY LINES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem coveringPointsByLines_mem_NP :
    coveringPointsByLinesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dn := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CoveringPointsByLinesFeasible i)
    (polyCanonical_prod (polyCanonical_list cp) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list dp) polyDecodable_nat)
    (polyCanonical_list (polyCanonical_prod cp cp)) (polyDecodable_list (polyDecodable_prod dp dp))
    (fun x => ?_) polyCheck (fun i c h => ?_) (Polynomial.X * (3 * Polynomial.X)) ?_
  · cases hx : bitDecode (α := CoveringPointsByLinesInstance) x <;>
      simp [coveringPointsByLinesDec, hx]
  · obtain ⟨hw, hc⟩ := check_iff.mp h
    exact ⟨hw, feasible_of_covers hc⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hl, hm⟩ := short_cover hw.2 hf
    refine ⟨c, check_iff.mpr ⟨hw, hc⟩, ?_⟩
    -- Both endpoints of each pair chosen by `short_cover` occur in the input list.
    have hi := PolyRaw.length_encode_prod i
    have hlen := hl.trans (PolyRaw.length_le_encode_list i.1)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    refine (PolyRaw.length_encode_list_le c (3 * (bitEncode i.1).length + 1) ?_).trans
      (Nat.mul_le_mul (by omega) (by omega))
    intro l h
    rw [PolyRaw.length_encode_prod]
    have := PolyRaw.length_encode_mem_le (hm l h).1
    have := PolyRaw.length_encode_mem_le (hm l h).2
    omega

end MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines
