/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# Hamiltonian circuits in grid graphs of maximum degree three belong to NP

For a yes-instance, reordering the decoded points into a tour gives an accepted witness
whose encoding has the same length as the canonical encoding of the instance.
The verifier compares integer points, not their possibly nonunique encodings. For pairwise
distinct input points, a vertex has degree greater than three exactly when all four unit
displacements occur among its neighbours.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThree

open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance toHamiltonianInstance
  site gridEdges)

@[expose] public section

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT IN GRID GRAPHS instance
(pairwise distinct points) whose grid graph has every vertex of degree at most 3. -/
def WellFormed (i : GridGraphHamiltonianCircuitInstance) : Prop :=
  GridGraphHamiltonianCircuit.WellFormed i ∧
    ∀ v, (HamiltonianCycleUndirected.Graph (toHamiltonianInstance i)).degree v ≤ 3

open Classical in
/-- HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitGridGraphsMaxDegreeThreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GridGraphHamiltonianCircuitInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible
      (toHamiltonianInstance i))
  | none => false

end

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open HamiltonianCycleUndirected (Graph)
open GeometricTravelingSalesman (point toInt)

private abbrev Code := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Pt := ℤ × ℤ
private abbrev Inst := GridGraphHamiltonianCircuitInstance

private def dirs : List Pt := [(1, 0), (-1, 0), (0, 1), (0, -1)]
private def Near (a b : Pt) : Prop := a - b ∈ dirs
private def Subcubic (ps : List Pt) : Prop :=
  ∀ a ∈ ps, ¬∀ d ∈ dirs, ∃ b ∈ ps, a - b = d

private def Tour : List Pt → Prop
  | [] => False
  | a :: l => ((a :: l) ++ [a]).IsChain Near

/-! ### The grid graph on positions, labelled by integer points -/

private def pos (i : Inst) (u : Fin i.length) : Pt := point (i.get u)

private theorem positions (i : Inst) : (List.finRange i.length).map (pos i) = i.map point := by
  rw [show pos i = point ∘ i.get from rfl, ← List.map_map, List.map_get_finRange]

private theorem mem_points (i : Inst) (a : Pt) : a ∈ i.map point ↔ ∃ u, pos i u = a := by
  rw [← positions]
  simp [List.mem_map]

private theorem nodup_iff (i : Inst) :
    GridGraphHamiltonianCircuit.WellFormed i ↔ (i.map point).Nodup := by
  let f : Pt → StatMech.Lattice.Site 2 := fun a => ![a.1, a.2]
  have hf : Function.Injective f := fun _ _ h =>
    Prod.ext (congrFun h 0) (congrFun h 1)
  rw [GridGraphHamiltonianCircuit.WellFormed, show site = f ∘ point from rfl, ← List.map_map]
  exact ⟨List.Nodup.of_map f, fun h => h.map hf⟩

private theorem adj_iff (i : Inst) (u v : Fin i.length) :
    (Graph (toHamiltonianInstance i)).Adj u v ↔ Near (pos i u) (pos i v) := by
  let L := StatMech.Lattice.hypercubicLattice 2
  have edge (a b : Fin i.length) : (a.val, b.val) ∈ gridEdges i ↔
      a.val < b.val ∧ L.Adj (site (i.get a)) (site (i.get b)) := by
    simp [gridEdges, List.mem_flatMap, List.mem_filter, a.isLt, b.isLt, L]
  change u ≠ v ∧ ((u.val, v.val) ∈ gridEdges i ∨ (v.val, u.val) ∈ gridEdges i) ↔ _
  rw [edge, edge, L.adj_comm (site (i.get v))]
  have h : L.Adj (site (i.get u)) (site (i.get v)) ↔ Near (pos i u) (pos i v) := by
    rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
    change (pos i u - pos i v).1.natAbs + (pos i u - pos i v).2.natAbs = 1 ↔ _
    simp only [Near, dirs, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff]
    omega
  rw [← h]
  by_cases huv : u = v
  · subst v; simp
  · have := Fin.val_ne_of_ne huv
    exact ⟨fun h => h.2.elim And.right And.right, fun h =>
      ⟨huv, (lt_or_gt_of_ne this).imp (And.intro · h) (And.intro · h)⟩⟩

private theorem wellFormed_iff (i : Inst) :
    WellFormed i ↔ (i.map point).Nodup ∧ Subcubic (i.map point) := by
  classical
  rw [WellFormed, nodup_iff]
  apply and_congr_right
  intro hd
  have hinj : Function.Injective (pos i) := by
    rw [← positions, List.nodup_map_iff_inj_on (List.nodup_finRange _)] at hd
    exact fun a b => hd a (List.mem_finRange _) b (List.mem_finRange _)
  have deg (v : Fin i.length) : (Graph (toHamiltonianInstance i)).degree v ≤ 3 ↔
      ¬∀ d ∈ dirs, ∃ b ∈ i.map point, pos i v - b = d := by
    let N := (Graph (toHamiltonianInstance i)).neighborFinset v
    let S := N.image fun u => pos i v - pos i u
    have hc : S.card = (Graph (toHamiltonianInstance i)).degree v :=
      (Finset.card_image_of_injective N (sub_right_injective.comp hinj)).trans
        (SimpleGraph.card_neighborFinset_eq_degree _ _)
    have hs : S ⊆ dirs.toFinset := by
      intro d hm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      exact List.mem_toFinset.mpr ((adj_iff i v u).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hu))
    have full : dirs.toFinset ⊆ S ↔ ∀ d ∈ dirs, ∃ b ∈ i.map point, pos i v - b = d := by
      constructor
      · intro h d hd
        obtain ⟨u, -, he⟩ := Finset.mem_image.mp (h (List.mem_toFinset.mpr hd))
        exact ⟨_, (mem_points i _).mpr ⟨u, rfl⟩, he⟩
      · intro h d hd
        obtain ⟨b, hb, he⟩ := h d (List.mem_toFinset.mp hd)
        obtain ⟨u, rfl⟩ := (mem_points i b).mp hb
        refine Finset.mem_image.mpr ⟨u, ?_, he⟩
        apply (SimpleGraph.mem_neighborFinset _ _ _).mpr
        rw [adj_iff, Near, he]
        exact List.mem_toFinset.mp hd
    rw [← hc, ← full]
    have h4 : dirs.toFinset.card = 4 := by decide
    constructor
    · intro h hsub
      have := Finset.card_le_card hsub
      omega
    · intro h
      have := Finset.card_lt_card (show S ⊂ dirs.toFinset from ⟨hs, h⟩)
      omega
  constructor
  · intro h a ha
    obtain ⟨v, rfl⟩ := (mem_points i a).mp ha
    exact (deg v).mp (h v)
  · intro h v
    exact (deg v).mpr (h _ ((mem_points i _).mpr ⟨v, rfl⟩))

private theorem lift_perm {α : Type} {f : α → Pt} {xs : List α} {ps : List Pt}
    (h : ps.Perm (xs.map f)) : ∃ ys : List α, ps = ys.map f ∧ ys.Perm xs := by
  change Relation.Comp (· = List.map f ·) List.Perm ps xs
  rwa [List.eq_map_comp_perm]

private theorem tour_iff {i : Inst} (hn : 3 ≤ i.length) :
    (Graph (toHamiltonianInstance i)).IsHamiltonian ↔
      ∃ ps, ps.Perm (i.map point) ∧ Tour ps := by
  classical
  let G : SimpleGraph (Fin i.length) := Graph (toHamiltonianInstance i)
  change G.IsHamiltonian ↔ _
  rw [← positions]
  constructor
  · intro hG
    obtain ⟨z, p, hp⟩ := hG (by rw [Fintype.card_fin]; omega)
    have hh := hp.isHamiltonian_dropLast
    have hperm : p.dropLast.support.Perm (List.finRange i.length) :=
      (List.perm_ext_iff_of_nodup hh.isPath.support_nodup (List.nodup_finRange _)).mpr
        fun v => iff_of_true (hh.mem_support v) (List.mem_finRange v)
    refine ⟨_, hperm.map (pos i), ?_⟩
    have hc := List.isChain_map_of_isChain (S := Near) (pos i) (fun a b => (adj_iff i a b).mp)
      p.isChain_adj_support
    rw [← SimpleGraph.Walk.support_dropLast_concat hp.not_nil, List.map_append] at hc
    have he := p.dropLast.head_support
    cases hs : p.dropLast.support with
    | nil => exact (p.dropLast.support_ne_nil hs).elim
    | cons a l =>
      have ha : a = z := by simpa [hs] using he
      rw [hs, ← ha] at hc
      exact hc
  · rintro ⟨ps, hperm, ht⟩
    obtain ⟨l, rfl, hl⟩ := lift_perm hperm
    cases l with
    | nil => exact (show False from ht).elim
    | cons a l =>
      have ht' : (((a :: l) ++ [a]).map (pos i)).IsChain Near := by
        rw [List.map_append]
        exact ht
      have htail := (List.perm_append_singleton a l).trans hl
      apply SimpleGraph.IsHamiltonian.of_cyclic_list _ ((a :: l) ++ [a]) (by simp)
      · simp
      · exact List.isChain_of_isChain_map (pos i) (fun u v => (adj_iff i u v).mpr) ht'
      · exact htail.nodup_iff.mpr (List.nodup_finRange _)
      · exact fun v => htail.mem_iff.mpr (List.mem_finRange v)
      · simpa only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          hl.length_eq, List.length_finRange] using hn

/-! ### Checking the four directions and the cyclic order on decoded points -/

private def displaced (d : Pt) (a b : Code) : Bool := decide (point a - point b = d)

-- Cross-add the two parts of each coordinate and the fixed displacement. This also works
-- when the positive and negative parts are both nonzero.
private theorem polyPointDiff {α : Type} [BitstringEncoding α] (d : Pt) {f g : α → Code}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => displaced d (f x) (g x)) := by
  have coord (u v : ℕ × ℕ) (z : ℤ) :
      toInt u - toInt v = z ↔ u.1 + v.2 + (-z).toNat = u.2 + v.1 + z.toNat := by
    unfold toInt
    omega
  simp only [displaced, point, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, coord]
  fun_prop

attribute [local fun_prop] polyPointDiff PolyRaw.zip

private def distinct (i : Inst) : Bool := decide (i.map point).Nodup

private theorem polyDistinct : PolyRaw distinct := by
  refine (PolyRaw.listPairwise (h := fun i : Inst => i) (R := fun _ a b => !displaced 0 a b)
    PolyRaw.id (by fun_prop)).congr fun i => ?_
  rw [Bool.eq_iff_iff]
  simp [distinct, List.Nodup, List.pairwise_map, displaced, sub_eq_zero]

private def around (w : Inst) : Bool :=
  !w.isEmpty && (w.zip (w.drop 1 ++ w.take 1)).all fun p => dirs.any fun d => displaced d p.1 p.2

private def verify (q : Inst × Inst) : Bool :=
  let i := q.1
  let w := q.2
  decide (2 < i.length) && distinct i &&
    i.all (fun a => !(dirs.all fun d => i.any (displaced d a))) &&
    decide (i.length = w.length) && i.all (fun a => w.any (displaced 0 a)) && around w

attribute [local fun_prop] polyDistinct

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [around, dirs, List.all_cons, List.all_nil, Bool.and_true, List.any_cons, List.any_nil,
    Bool.or_false]
  fun_prop

private theorem around_iff (w : Inst) : around w = true ↔ Tour (w.map point) := by
  cases w with
  | nil => exact iff_of_false (by decide) id
  | cons a l =>
    change ((a :: l).zip (l ++ [a])).all (fun p => dirs.any fun d => displaced d p.1 p.2) =
      true ↔ ((point a :: l.map point) ++ [point a]).IsChain Near
    rw [List.isChain_cons_append_singleton_iff_forall₂]
    change _ ↔ List.Forall₂ Near ((a :: l).map point) (l.map point ++ [point a])
    rw [← List.map_singleton, ← List.map_append, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff, List.forall₂_iff_zip]
    simp [Prod.forall, displaced, Near]

private theorem verify_iff (i w : Inst) :
    verify (i, w) = true ↔ 3 ≤ i.length ∧ WellFormed i ∧
      (w.map point).Perm (i.map point) ∧ Tour (w.map point) := by
  have hdeg : i.all (fun a => !(dirs.all fun d => i.any (displaced d a))) = true ↔
      Subcubic (i.map point) := by
    simp [displaced, Subcubic, List.mem_map, -Prod.forall, -Prod.exists]
  have hcov : i.all (fun a => w.any (displaced 0 a)) = true ↔ i.map point ⊆ w.map point := by
    have h (a b : Code) : displaced 0 a b = true ↔ point b = point a := by
      rw [displaced, decide_eq_true_iff, sub_eq_zero, eq_comm]
    rw [List.subset_def, List.forall_mem_map]
    simp only [List.all_eq_true, List.any_eq_true, h, List.mem_map]
  simp only [verify, distinct, Bool.and_eq_true, decide_eq_true_iff, hdeg, hcov, around_iff,
    wellFormed_iff, and_assoc]
  refine and_congr_right' (and_congr_right fun hnd => and_congr_right' ?_)
  rw [← List.length_map (f := point) (as := i), ← List.length_map (f := point) (as := w)]
  exact ⟨fun ⟨hl, hc, ht⟩ => ⟨((hnd.subperm hc).perm_of_length_le hl.ge).symm, ht⟩,
    fun ⟨hp, ht⟩ => ⟨hp.symm.length_eq, hp.symm.subset, ht⟩⟩

/-- **HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitGridGraphsMaxDegreeThree_mem_NP :
    hamiltonianCircuitGridGraphsMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hcan : PolyCanonical Inst := polyCanonical_list (polyCanonical_prod hc hc)
  have hdec : PolyDecodable Inst := polyDecodable_list (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw hcan hdec hcan hdec (P := fun i => WellFormed i ∧
    HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible (toHamiltonianInstance i))
    ?_ polyVerify ?_ Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;>
      simp [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, hx]
  · intro i w hv
    obtain ⟨hn, hi, hp, ht⟩ := (verify_iff i w).mp hv
    exact ⟨hi, hn, (tour_iff hn).mpr ⟨_, hp, ht⟩⟩
  · rintro i ⟨hi, hn, hG⟩
    obtain ⟨ps, hp, ht⟩ := (tour_iff (i := i) hn).mp hG
    obtain ⟨w, rfl, hw⟩ := lift_perm hp
    refine ⟨w, (verify_iff i w).mpr ⟨hn, hi, hp, ht⟩, ?_⟩
    rw [Polynomial.eval_X]
    exact ((hw.map bitEncode).map delimit).flatten.length_eq.le

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThree
