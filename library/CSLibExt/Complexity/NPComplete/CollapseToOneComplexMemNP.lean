/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CollapseToOneComplexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Collapsing a 3-complex to a 1-complex is in NP

The certificate lists the free faces to remove, in order. The verifier first lists all faces of
the complex: a listed face of a well-formed instance has at most four vertices, so a fixed number
of doubling steps lists its subsets. It then goes through the certificate: a free face of the
current complex is removed together with every face containing it, and any other entry is skipped.
So every certificate describes a sequence of elementary collapses. The verifier accepts a
well-formed instance when each remaining face has at most two vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Face := List ℕ
private abbrev State := List Face
private abbrev Family := Finset (Finset ℕ)

private def faces (k : State) : Family := (k.map List.toFinset).toFinset

private theorem mem_faces {k : State} {s : Finset ℕ} :
    s ∈ faces k ↔ ∃ f ∈ k, f.toFinset = s := by
  simp [faces]

/-! ### The verifier -/

/-- All sublists of the first `n` entries of a list of vertices. -/
private def subfaces : ℕ → Face → State
  | 0, _ => [[]]
  | n + 1, s => subfaces n (s.drop 1) ++
      (s.take 1).flatMap fun a => (subfaces n (s.drop 1)).map (a :: ·)

private def allFaces (i : State) : State := i.flatMap (subfaces 4)

private def sub (s t : Face) : Bool := s.all fun v => decide (v ∈ t)

private def facet (k : State) (s : Face) : Bool := k.all fun t => !sub s t || sub t s

private def free (k : State) (s : Face) : Bool :=
  !s.isEmpty && decide (s ∈ k) && !facet k s &&
    k.any fun t => facet k t && sub s t && k.all fun u =>
      !(facet k u && sub s u) || (sub u t && sub t u)

/-- Remove `s` and every face containing it if `s` is free, and change nothing otherwise. -/
private def step (p : State × Face) : State :=
  if free p.1 p.2 then p.1.filter fun t => !sub p.2 t else p.1

private def reduce (k : State) (w : List Face) : State := w.foldl (fun k s => step (k, s)) k

private def low (k : State) : Bool := k.all fun s => decide (s.dedup.length < 3)

private def check (z : State × List Face) : Bool :=
  let wf : Decidable (WellFormed z.1) := by unfold WellFormed; infer_instance
  decide (WellFormed z.1) && low (reduce (allFaces z.1) z.2)

/-! ### Polynomial time -/

private theorem polyRaw_subfaces (n : ℕ) : PolyRaw (subfaces n) := by
  induction n with
  | zero => exact PolyRaw.const _
  | succ n ih =>
    have h : PolyRaw fun s : Face => subfaces n (s.drop 1) :=
      PolyRaw.comp (f := fun s : Face => s.drop 1) (by fun_prop) ih
    exact h.append (PolyRaw.listFlatMap (by fun_prop)
      (PolyRaw.listMap (PolyRaw.fst.comp h) (by fun_prop)))

private theorem polyRaw_allFaces : PolyRaw allFaces :=
  PolyRaw.listFlatMap PolyRaw.id (PolyRaw.snd.comp (polyRaw_subfaces 4))

private theorem polyRaw_step : PolyRaw step := by
  unfold step free facet sub
  fun_prop

private theorem reduce_sublist (w : List Face) (k : State) : (reduce k w).Sublist k := by
  induction w generalizing k with
  | nil => exact .refl _
  | cons s w ih =>
    refine (ih (step (k, s))).trans ?_
    unfold step
    split
    · exact List.filter_sublist
    · exact .refl _

open Polynomial in
private theorem exists_bound {α : Type} [BitstringEncoding α] {g : α → State} (hg : PolyRaw g) :
    ∃ q : Polynomial ℕ, ∀ (a : α) (l : List Face), l ⊆ g a → l.length ≤ (g a).length →
      (bitEncode l).length ≤ q.eval (bitEncode a).length := by
  obtain ⟨q, hq⟩ := hg.length_bound
  refine ⟨q * (2 * q + 1), fun a l hs hl => ?_⟩
  simp only [eval_mul, eval_add, eval_ofNat, eval_one]
  refine (PolyRaw.length_encode_list_le l (q.eval (bitEncode a).length) fun s h => ?_).trans ?_
  · exact (PolyRaw.length_encode_mem_le (hs h)).trans (hq a)
  · gcongr
    exact hl.trans ((PolyRaw.length_le_encode_list _).trans (hq a))

private theorem polyRaw_check : PolyRaw check := by
  have ha : PolyRaw fun z : State × List Face => allFaces z.1 := PolyRaw.fst.comp polyRaw_allFaces
  obtain ⟨q, hq⟩ := exists_bound ha
  have hr : PolyRaw fun z : State × List Face => reduce (allFaces z.1) z.2 :=
    ha.foldl_of_le PolyRaw.snd polyRaw_step q fun z j =>
      hq z _ (reduce_sublist _ _).subset (reduce_sublist _ _).length_le
  have hw : PolyRaw fun z : State × List Face =>
      (z.1.all fun s => decide (s.dedup = s) && decide (s.length < 5)) &&
        z.1.any fun s => decide (s.length = 4) := by fun_prop
  have hl : PolyRaw low := by unfold low; fun_prop
  exact (hw.and_comp (hr.comp hl)).congr fun z => by
    rw [Bool.eq_iff_iff]
    simp [check, WellFormed, List.dedup_eq_self, Nat.lt_succ_iff]

/-! ### Correctness -/

private theorem faces_subfaces (n : ℕ) (s : Face) (h : s.length ≤ n) :
    faces (subfaces n s) = s.toFinset.powerset := by
  induction n generalizing s with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h), subfaces, faces]
  | succ n ih =>
    cases s with
    | nil => simpa [subfaces] using ih [] (by simp)
    | cons a s =>
      have hs := ih s (by simpa using h)
      ext t
      simp only [List.toFinset_cons, Finset.powerset_insert, ← hs, Finset.mem_union,
        Finset.mem_image, mem_faces]
      simp [subfaces, or_and_right, exists_or]

private theorem faces_allFaces {i : State} (h : WellFormed i) : faces (allFaces i) = complex i := by
  ext t
  simp only [mem_faces, allFaces, List.mem_flatMap, complex, Finset.mem_biUnion,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨f, ⟨s, hs, hf⟩, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, faces_subfaces 4 s (h.1 s hs).2 ▸ mem_faces.mpr ⟨f, hf, rfl⟩⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, ht⟩
    rw [← faces_subfaces 4 s (h.1 s hs).2, mem_faces] at ht
    obtain ⟨f, hf, rfl⟩ := ht
    exact ⟨f, ⟨s, hs, hf⟩, rfl⟩

private theorem sub_iff {s t : Face} : sub s t = true ↔ s.toFinset ⊆ t.toFinset := by
  simp [sub, Finset.subset_iff]

private theorem facet_iff {k : State} {s : Face} (hs : s ∈ k) :
    facet k s = true ↔ IsFacet (faces k) s.toFinset := by
  simp only [facet, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    sub_iff, ← imp_iff_not_or, IsFacet, faces, List.mem_toFinset, List.forall_mem_map]
  exact ⟨fun h => ⟨List.mem_map_of_mem hs, fun t ht hst => (h t ht hst).antisymm hst⟩,
    fun h t ht hst => (h.2 t ht hst).le⟩

private theorem free_iff {k : State} {s : Face} :
    free k s = true ↔ s ∈ k ∧ IsFreeFace (faces k) s.toFinset := by
  by_cases hs : s ∈ k
  swap
  · simp [free, hs]
  have h (t : Face) (ht : t ∈ k) : (facet k t && sub s t && k.all fun u =>
      !(facet k u && sub s u) || (sub u t && sub t u)) = true ↔
      IsFacet (faces k) t.toFinset ∧ s.toFinset ⊆ t.toFinset ∧
        ∀ u ∈ k, IsFacet (faces k) u.toFinset → s.toFinset ⊆ u.toFinset →
          u.toFinset = t.toFinset := by
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, ← imp_iff_not_or, and_imp, and_assoc, sub_iff, facet_iff ht,
      Finset.Subset.antisymm_iff]
    exact and_congr_right' (and_congr_right' (forall₂_congr fun u hu => by rw [facet_iff hu]))
  rw [free, Bool.and_eq_true, List.any_eq_true, exists_congr fun t => and_congr_right (h t)]
  have hm : ∃ f ∈ k, f.toFinset = s.toFinset := ⟨s, hs, rfl⟩
  simp [IsFreeFace, hs, hm, ← facet_iff hs, mem_faces, and_assoc]

private theorem faces_step {k : State} {s : Face} (h : free k s = true) :
    faces (step (k, s)) = (faces k).filter fun t => ¬ s.toFinset ⊆ t := by
  ext t
  simp only [step, h, ite_true, mem_faces, List.mem_filter, Finset.mem_filter,
    Bool.not_eq_true', ← Bool.not_eq_true, sub_iff]
  exact ⟨fun ⟨f, ⟨hf, hs⟩, he⟩ => ⟨⟨f, hf, he⟩, he ▸ hs⟩,
    fun ⟨⟨f, hf, he⟩, hs⟩ => ⟨f, ⟨hf, he ▸ hs⟩, he⟩⟩

private theorem collapses_reduce (w : List Face) (k : State) :
    Collapses (faces k) (faces (reduce k w)) := by
  induction w generalizing k with
  | nil => exact .refl
  | cons s w ih =>
    by_cases h : free k s = true
    · exact .head ⟨_, (free_iff.mp h).2, faces_step h⟩ (ih _)
    · have he : step (k, s) = k := ite_eq_right h
      simpa [reduce, he] using ih k

private theorem exists_reduce {K L : Family} (hc : Collapses K L) (k : State) (hk : faces k = K) :
    ∃ w, w ⊆ k ∧ w.length ≤ k.length ∧ faces (reduce k w) = L := by
  induction hc using Relation.ReflTransGen.head_induction_on generalizing k with
  | refl => exact ⟨[], by simp, by simp, hk⟩
  | head h _ ih =>
    subst hk
    obtain ⟨_, hf, rfl⟩ := h
    obtain ⟨s, hs, rfl⟩ := mem_faces.mp hf.2.1
    have hfree := free_iff.mpr ⟨hs, hf⟩
    obtain ⟨w, hw, hl, he⟩ := ih _ (faces_step hfree)
    have hstep : step (k, s) = k.filter fun t => !sub s t := ite_eq_left hfree
    have hlt : (step (k, s)).length < k.length := by
      rw [hstep]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨s, hs, by simp [sub]⟩
    refine ⟨s :: w, List.cons_subset.mpr ⟨hs, fun f h => ?_⟩, hl.trans_lt hlt, he⟩
    have := hw h
    rw [hstep] at this
    exact List.mem_of_mem_filter this

private theorem low_iff (k : State) : low k = true ↔ topCard (faces k) ≤ 2 := by
  simp [low, topCard, faces, List.card_toFinset, Nat.lt_succ_iff]

private theorem check_iff (i : State) (w : List Face) : check (i, w) = true ↔
    WellFormed i ∧ topCard (faces (reduce (allFaces i) w)) ≤ 2 := by
  simp [check, low_iff]

/-- **COLLAPSE OF A 3-COMPLEX TO A 1-COMPLEX belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem collapseToOneComplex_mem_NP :
    collapseToOneComplexDec ∈ Cslib.Complexity.NP := by
  obtain ⟨q, hq⟩ := exists_bound polyRaw_allFaces
  have hc : PolyCanonical State := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd : PolyDecodable State := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw hc hd hc hd (P := fun i => WellFormed i ∧ CollapseToOneComplexFeasible i)
    (fun x => ?_) polyRaw_check (fun i w h => ?_) q ?_
  · cases h : bitDecode (α := State) x <;> simp [collapseToOneComplexDec, h]
  · obtain ⟨hw, hl⟩ := (check_iff i w).mp h
    exact ⟨hw, _, faces_allFaces hw ▸ collapses_reduce w _, hl⟩
  · rintro i ⟨hw, L, hL, ht⟩
    obtain ⟨w, hs, hl, rfl⟩ := exists_reduce hL _ (faces_allFaces hw)
    exact ⟨w, (check_iff i w).mpr ⟨hw, ht⟩, hq i w hs hl⟩

end MetaMathlibExt.Complexity.NPComplete.CollapseToOneComplex
