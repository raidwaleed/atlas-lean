/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# Hamiltonian path in grid graphs belongs to NP

For a yes-instance, reordering the decoded points into path order gives an accepted certificate
whose canonical encoding has the same length as the canonical encoding of the instance. The
verifier compares sites, not their encodings. It checks that the certificate lists distinct sites
from the input, that the two lists have the same positive length, and that consecutive sites are
neighbours. This also rules out repeated sites in the input.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath

open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance site gridEdges
  toHamiltonianInstance)
open HamiltonianPathUndirected (Graph HamiltonianPathUndirectedFeasible)
open StatMech.Lattice

private abbrev Grid := GridGraphHamiltonianCircuitInstance

private theorem mem_gridEdges {i : Grid} {u v : ℕ} : (u, v) ∈ gridEdges i ↔
    u < i.length ∧ v < i.length ∧ u < v ∧ (hypercubicLattice 2).Adj
      (site (i.getD u ((0, 0), (0, 0)))) (site (i.getD v ((0, 0), (0, 0)))) := by
  simp only [gridEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hu, _, ⟨hv, h⟩, rfl, rfl⟩
    exact ⟨hu, hv, h⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨_, hu, _, ⟨hv, h⟩, rfl, rfl⟩

private theorem graph_wellFormed {i : Grid} (hi : 0 < i.length) :
    HamiltonianPathUndirected.WellFormed (toHamiltonianInstance i) := by
  refine ⟨hi, List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩, ?_⟩
  · exact (List.nodup_range.filter _).map fun _ _ h => congrArg Prod.snd h
  · refine List.pairwise_lt_range.imp fun {u v} huv e he he' => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨_, _, h⟩ := List.mem_map.mp he'
    exact huv.ne (congrArg Prod.fst h.symm)
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, huv, _⟩ := mem_gridEdges.mp he
    exact ⟨hu, hv, huv.ne, fun h => huv.not_ge (mem_gridEdges.mp h).2.2.1.le⟩

private theorem graph_adj {i : Grid} (u v : Fin i.length) :
    (Graph (toHamiltonianInstance i)).Adj u v ↔
      (hypercubicLattice 2).Adj (site (i.get u)) (site (i.get v)) := by
  change u ≠ v ∧ ((u.val, v.val) ∈ gridEdges i ∨ (v.val, u.val) ∈ gridEdges i) ↔ _
  simp only [mem_gridEdges, u.isLt, v.isLt, true_and, List.getD_eq_getElem _ _ u.isLt,
    List.getD_eq_getElem _ _ v.isLt, List.get_eq_getElem]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have hne : u ≠ v := fun e => h.ne (by rw [e])
    exact ⟨hne, (lt_or_gt_of_ne hne).imp (fun hlt => ⟨hlt, h⟩) (fun hlt => ⟨hlt, h.symm⟩)⟩

-- Lift an ordering of the sites to indices, or to the original points, respectively.
private theorem reorder {α β : Type} {f : α → β} {xs : List α} {ys : List β}
    (h : ys.Perm (xs.map f)) : ∃ zs : List α, ys = zs.map f ∧ zs.Perm xs :=
  (congrFun (congrFun (List.eq_map_comp_perm f) ys) xs).mpr h

private theorem path_iff (i : Grid) :
    WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i) ↔
      0 < i.length ∧ ∃ s : List (Site 2),
        s.Perm (i.map site) ∧ s.Nodup ∧ s.IsChain (hypercubicLattice 2).Adj := by
  let f := site ∘ i.get
  have hmap : (List.finRange i.length).map f = i.map site := by
    rw [← List.map_map, List.map_get_finRange]
  constructor
  · rintro ⟨⟨hd, hw⟩, p, hp, _, hall, hc⟩
    have hperm : p.Perm (List.finRange i.length) :=
      (List.perm_ext_iff_of_nodup hp (List.nodup_finRange _)).mpr fun a =>
        iff_of_true (hall a) (List.mem_finRange a)
    have hs := hperm.map f
    rw [hmap] at hs
    exact ⟨hw.1, _, hs, hs.nodup_iff.mpr hd, List.isChain_map_of_isChain f
      (fun a b => (graph_adj a b).mp) (List.isChain_iff_getElem.mpr hc)⟩
  · rintro ⟨hn, s, hs, hd, hc⟩
    refine ⟨⟨hs.nodup_iff.mp hd, graph_wellFormed hn⟩, ?_⟩
    rw [← hmap] at hs
    obtain ⟨p, rfl, hp⟩ := reorder hs
    exact ⟨p, hp.nodup_iff.mpr (List.nodup_finRange _),
      hp.length_eq.trans List.length_finRange, fun v => hp.mem_iff.mpr (List.mem_finRange v),
      List.isChain_iff_getElem.mp (List.isChain_of_isChain_map f
        (fun a b => (graph_adj a b).mpr) hc)⟩

/-! ### Checking a list of decoded points -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def check (i w : Grid) : Bool :=
  decide (0 < i.length ∧ w.length = i.length ∧ w.map site ⊆ i.map site ∧
    (w.map site).Nodup ∧ (w.map site).IsChain (hypercubicLattice 2).Adj)

-- Move the negative parts to the opposite sides before comparing coordinates.
private theorem same_site (a b : (ℕ × ℕ) × (ℕ × ℕ)) :
    decide (site a = site b) = decide (a.1.1 + b.1.2 = b.1.1 + a.1.2 ∧
      a.2.1 + b.2.2 = b.2.1 + a.2.2) := by
  rw [Bool.eq_iff_iff]
  simp [site, funext_iff, Fin.forall_fin_two]
  omega

private theorem polyChain : PolyRaw (fun w : Grid =>
    decide ((w.map site).IsChain (hypercubicLattice 2).Adj)) := by
  have hz : PolyRaw (fun w : Grid => w.zip (w.drop 1)) :=
    PolyRaw.comp (f := fun w : Grid => (w, w.drop 1)) (by fun_prop) PolyRaw.zip
  have gap (a b c d : ℕ) : ((a : ℤ) - b - (c - (d : ℤ))).natAbs =
      (a + d - (c + b)) + (c + b - (a + d)) := by omega
  refine (PolyRaw.all_comp (p := fun _ p =>
    decide ((hypercubicLattice 2).Adj (site p.1) (site p.2))) hz ?_).congr fun w => ?_
  · simp only [hypercubicLattice_adj, Fin.sum_univ_two, site, Matrix.cons_val_zero,
      Matrix.cons_val_one, gap]
    fun_prop
  · induction w with
    | nil => rfl
    | cons a w ih =>
      cases w with
      | nil => rfl
      | cons b w => simp_all

private theorem polyCheck : PolyRaw (fun z : Grid × Grid => check z.1 z.2) := by
  have hs (w i : Grid) : decide (w.map site ⊆ i.map site) =
      w.all (fun a => i.any fun b => decide (site b = site a)) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_iff, List.all_eq_true, List.any_eq_true, ← List.mem_map]
    change (∀ a ∈ w.map site, a ∈ i.map site) ↔ _
    exact List.forall_mem_map
  unfold check
  repeat' apply PolyRaw.decide_and
  · fun_prop
  · fun_prop
  · simp only [hs, same_site]
    fun_prop
  · refine (PolyRaw.listPairwise (R := fun _ a b => !decide (site a = site b))
      PolyRaw.snd ?_).congr fun z => ?_
    · simp only [same_site]
      fun_prop
    · simp [List.Nodup, List.pairwise_map]
  · exact PolyRaw.snd.comp polyChain

/-- **HAMILTONIAN PATH IN GRID GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem gridGraphHamiltonianPath_mem_NP :
    gridGraphHamiltonianPathDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hcan : PolyCanonical Grid := polyCanonical_list (polyCanonical_prod hc hc)
  have hdec : PolyDecodable Grid := polyDecodable_list (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw hcan hdec hcan hdec
    (P := fun i => WellFormed i ∧ HamiltonianPathUndirectedFeasible (toHamiltonianInstance i))
    ?_ polyCheck ?_ Polynomial.X ?_
  · intro x
    cases h : bitDecode (α := Grid) x <;> simp [gridGraphHamiltonianPathDec, h]
  · intro i w hw
    obtain ⟨hn, hl, hs, hnd, hchain⟩ := of_decide_eq_true hw
    exact (path_iff i).mpr ⟨hn, _, (hnd.subperm hs).perm_of_length_le (by simpa using hl.ge),
      hnd, hchain⟩
  · intro i hi
    obtain ⟨hn, s, hs, hnd, hchain⟩ := (path_iff i).mp hi
    obtain ⟨w, rfl, hp⟩ := reorder hs
    refine ⟨w, decide_eq_true ⟨hn, hp.length_eq, hs.subset, hnd, hchain⟩, ?_⟩
    rw [Polynomial.eval_X, PolyRaw.encode_list, PolyRaw.encode_list]
    exact ((hp.map bitEncode).map delimit).flatten.length_eq.le

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianPath
