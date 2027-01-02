/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalColoringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TOTAL COLORING belongs to NP

The verifier checks well-formedness on the decoded instance, so duplicate edges are detected
regardless of their encodings. Each incidence `((u, v), a, c)` proposes distinct colors `a`
for vertex `u` and `c` for edge `{u, v}` from the given palette. The list of incidences must
cover every input edge, and each incidence must have a reverse with the same edge color and a
different vertex color. Comparing incidences at the same vertex checks that its color is
consistent and distinct incident edges have different colors.

A yes-instance has an accepted certificate with two incidences per edge. The palette is
nonempty, so isolated vertices can all use color zero and need no entries.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoring

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Incidence := (ℕ × ℕ) × ℕ × ℕ

private def covers (e : ℕ × ℕ) (r : Incidence) : Bool :=
  decide (r.1.1 = e.1) && decide (r.1.2 = e.2)

private def opposite (r t : Incidence) : Bool :=
  covers r.1.swap t && decide (r.2.2 = t.2.2) && !decide (r.2.1 = t.2.1)

private def compatible (r t : Incidence) : Bool :=
  !decide (r.1.1 = t.1.1) || (decide (r.2.1 = t.2.1) &&
    (decide (r.1.2 = t.1.2) || !decide (r.2.2 = t.2.2)))

private def colorsOk (K : ℕ) (r : Incidence) : Bool :=
  decide (r.2.1 < K) && decide (r.2.2 < K) && !decide (r.2.1 = r.2.2)

private def check (i : TotalColoringInstance) (R : List Incidence) : Bool :=
  decide (i.2.1.dedup = i.2.1) && i.2.1.all (fun e =>
    decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2.1)) && decide (0 < i.2.2) &&
    i.2.1.all (fun e => R.any (covers e)) && R.all (colorsOk i.2.2) &&
    R.all (fun r => R.any (opposite r)) && R.all (fun r => R.all (compatible r))

private theorem polyRaw_check : PolyRaw (fun z : TotalColoringInstance × List Incidence =>
    check z.1 z.2) := by
  unfold check colorsOk opposite compatible covers Prod.swap
  fun_prop

private theorem check_iff {i : TotalColoringInstance} {R : List Incidence} :
    check i R = true ↔ WellFormed i ∧ (∀ e ∈ i.2.1, ∃ r ∈ R, r.1 = e) ∧
      (∀ r ∈ R, r.2.1 < i.2.2 ∧ r.2.2 < i.2.2 ∧ r.2.1 ≠ r.2.2) ∧
      (∀ r ∈ R, ∃ t ∈ R, t.1 = r.1.swap ∧ r.2.2 = t.2.2 ∧ r.2.1 ≠ t.2.1) ∧
      (∀ r ∈ R, ∀ t ∈ R, r.1.1 = t.1.1 → r.2.1 = t.2.1 ∧
        (r.1.2 = t.1.2 ∨ r.2.2 ≠ t.2.2)) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    WellFormed, List.dedup_eq_self, List.all_eq_true, List.any_eq_true, opposite, covers, colorsOk,
    compatible, Bool.or_eq_true, decide_eq_true_eq, ← Prod.ext_iff, ← imp_iff_not_or,
    ne_eq, and_assoc]

private theorem check_sound {i : TotalColoringInstance} {R : List Incidence}
    (h : check i R = true) : WellFormed i ∧ TotalColoringFeasible i := by
  classical
  obtain ⟨hw, hc, hb, ho, hp⟩ := check_iff.mp h
  -- All incidences at a vertex agree; assign zero when there are none.
  have vertex (v : Fin i.1) : ∃ a : Fin i.2.2, ∀ r ∈ R, r.1.1 = v.val → a.val = r.2.1 := by
    by_cases hv : ∃ r ∈ R, r.1.1 = v.val
    · obtain ⟨r, hr, he⟩ := hv
      exact ⟨⟨_, (hb r hr).1⟩, fun t ht htv => (hp r hr t ht (he.trans htv.symm)).1⟩
    · exact ⟨⟨0, hw.2⟩, fun r hr he => (hv ⟨r, hr, he⟩).elim⟩
  choose cv hcv using vertex
  have oriented {u v : Fin i.1} (huv : (Graph i).Adj u v) :
      ∃ r ∈ R, r.1 = (u.val, v.val) := by
    change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) at huv
    rcases huv.2 with he | he
    · exact hc _ he
    · obtain ⟨r, hr, her⟩ := hc _ he
      obtain ⟨t, ht, het, -⟩ := ho r hr
      exact ⟨t, ht, het.trans (congrArg Prod.swap her)⟩
  have proper {u v : Fin i.1} (huv : (Graph i).Adj u v) : cv u ≠ cv v := by
    obtain ⟨r, hr, her⟩ := oriented huv
    obtain ⟨t, ht, het, -, hne⟩ := ho r hr
    apply mt (congrArg Fin.val)
    rwa [hcv u r hr (by rw [her]), hcv v t ht (by simp [het, her])]
  -- Choose the two opposite incidences together, hence one color for an unordered edge.
  have edge (e : (Graph i).edgeSet) : ∃ c : Fin i.2.2, ∀ v ∈ (e : Sym2 (Fin i.1)),
      ∃ r ∈ R, r.1.1 = v.val ∧ s(r.1.1, r.1.2) = e.val.map Fin.val ∧ c.val = r.2.2 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨r, hr, her⟩ := oriented (u := u) (v := v) he
      obtain ⟨t, ht, het, heq, -⟩ := ho r hr
      refine ⟨⟨_, (hb r hr).2.1⟩, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨r, hr, by rw [her], by rw [her]; rfl, rfl⟩
      · exact ⟨t, ht, by simp [het, her], by simp [het, her, Sym2.eq_swap], heq⟩
  choose ce hce using edge
  refine ⟨hw, SimpleGraph.Coloring.mk cv proper, SimpleGraph.Coloring.mk ce ?_, ?_⟩
  · intro e f hef heq
    obtain ⟨hne, v, hv, hw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
    obtain ⟨r, hr, hur, her, hcr⟩ := hce e v hv
    obtain ⟨t, ht, hut, het, hct⟩ := hce f v hw
    have hh := hur.trans hut.symm
    have hv' := (hp r hr t ht hh).2.resolve_right
      (not_not.mpr (hcr.symm.trans ((congrArg Fin.val heq).trans hct)))
    apply hne
    apply Subtype.ext
    apply Sym2.map.injective Fin.val_injective
    rw [← her, ← het, hh, hv']
  · intro e v hv
    obtain ⟨r, hr, hur, -, hcr⟩ := hce e v hv
    change ce e ≠ cv v
    exact fun heq => (hb r hr).2.2 ((hcv v r hr hur).symm.trans
      ((congrArg Fin.val heq).symm.trans hcr))

private theorem check_complete {i : TotalColoringInstance} (hw : WellFormed i)
    (hf : TotalColoringFeasible i) : ∃ R : List Incidence, check i R = true ∧
      R.length = 2 * i.2.1.length ∧ ∀ r ∈ R, r.1.1 < i.1 ∧ r.1.2 < i.1 := by
  obtain ⟨cv, ce, hce⟩ := hf
  let row (u v : Fin i.1) (e : (Graph i).edgeSet) : Incidence :=
    ((u.val, v.val), (cv u).val, (ce e).val)
  let U (p : {p // p ∈ i.2.1}) : Fin i.1 := ⟨p.val.1, (hw.1.2 p p.property).1⟩
  let V (p : {p // p ∈ i.2.1}) : Fin i.1 := ⟨p.val.2, (hw.1.2 p p.property).2.1⟩
  have adj (p : {p // p ∈ i.2.1}) : (Graph i).Adj (U p) (V p) :=
    ⟨fun h => (hw.1.2 p p.property).2.2.1 (congrArg Fin.val h), Or.inl p.property⟩
  let E (p : {p // p ∈ i.2.1}) : (Graph i).edgeSet := ⟨s(U p, V p), adj p⟩
  let R := i.2.1.attach.flatMap fun p => [row (U p) (V p) (E p), row (V p) (U p) (E p)]
  have rows (r : Incidence) (hr : r ∈ R) : ∃ (u v : Fin i.1) (e : (Graph i).edgeSet),
      e.val = s(u, v) ∧ r = row u v e ∧ row v u e ∈ R := by
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, _, E p, rfl, rfl, List.mem_flatMap.mpr ⟨p, hp, by simp⟩⟩
    · exact ⟨V p, U p, E p, Sym2.eq_swap, rfl, List.mem_flatMap.mpr ⟨p, hp, by simp⟩⟩
  refine ⟨R, check_iff.mpr ⟨hw, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    let q : {p // p ∈ i.2.1} := ⟨p, hp⟩
    exact ⟨row (U q) (V q) (E q), List.mem_flatMap.mpr ⟨q, by simp, by simp⟩, rfl⟩
  · intro r hr
    obtain ⟨u, v, e, he, rfl, -⟩ := rows r hr
    exact ⟨(cv u).isLt, (ce e).isLt, fun h => hce e u (by rw [he]; simp) (Fin.ext h.symm)⟩
  · intro r hr
    obtain ⟨u, v, e, he, rfl, ht⟩ := rows r hr
    have huv := e.property
    rw [he, SimpleGraph.mem_edgeSet] at huv
    exact ⟨_, ht, rfl, rfl, fun h => cv.valid huv (Fin.ext h)⟩
  · intro r hr t ht hu
    obtain ⟨u, v, e, he, rfl, -⟩ := rows r hr
    obtain ⟨w, z, f, hf, rfl, -⟩ := rows t ht
    have : u = w := Fin.ext hu
    subst w
    refine ⟨rfl, ?_⟩
    by_cases hv : v = z
    · exact Or.inl (congrArg Fin.val hv)
    · have hne : e ≠ f := by
        intro h
        have hs := he.symm.trans ((congrArg Subtype.val h).trans hf)
        exact hv ((Sym2.eq_iff.mp hs).elim And.right fun h => h.2.trans h.1)
      have hadj := SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hne, u, by rw [he]; simp, by rw [hf]; simp⟩
      exact Or.inr fun h => ce.valid hadj (Fin.ext h)
  · simp [R, List.length_flatMap, Nat.mul_comm]
  · intro r hr
    obtain ⟨u, v, e, -, rfl, -⟩ := rows r hr
    exact ⟨u.isLt, v.isLt⟩

/-- **TOTAL COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem totalColoring_mem_NP :
    totalColoringDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TotalColoringFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd)
      polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod hc hc)) (polyDecodable_list (polyDecodable_prod hd hd))
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound)
    (2 * .X * (2 * (3 * .X) + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := TotalColoringInstance) x <;> simp [totalColoringDec, h]
  obtain ⟨R, hR, hl, hv⟩ := check_complete hw hf
  -- Two rows per edge suffice, each with two vertex names and two colors in binary.
  refine ⟨R, hR, (PolyRaw.length_encode_list_le R (3 * (bitEncode i).length) ?_).trans ?_⟩
  · intro r hr
    obtain ⟨hu, hv'⟩ := hv r hr
    obtain ⟨ha, hc', -⟩ := (check_iff.mp hR).2.2.1 r hr
    have := PolyRaw.length_encode_nat_mono hu.le
    have := PolyRaw.length_encode_nat_mono hv'.le
    have := PolyRaw.length_encode_nat_mono ha.le
    have := PolyRaw.length_encode_nat_mono hc'.le
    simp only [PolyRaw.length_encode_prod]
    omega
  · have he := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    simp only [hl, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he)

end MetaMathlibExt.Complexity.NPComplete.TotalColoring
