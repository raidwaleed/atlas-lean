/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetGridGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DOMINATING SET for grid graphs belongs to NP

A certificate lists the points of a dominating set. The verifier checks that the points of the
instance name pairwise distinct sites, that the bound is positive and at most the number of points,
that the certificate has at most as many entries as the bound allows and takes them from the
instance, and that every point of the instance has a listed point at distance at most one.

The distance is `|x - x'| + |y - y'|`. It is computed on natural numbers: the difference of two
coordinates `a - b` and `a' - b'` is that of `a + b'` and `a' + b`. The verifier loops over listed
points only, never over the potentially exponential coordinate values.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GridGraphHamiltonianCircuit (site gridEdges)
open PlanarInterconnectionGrid (EncodedPoint)
open StatMech.Lattice (hypercubicLattice hypercubicLattice_adj)

private theorem grid_mem (P : List EncodedPoint) (u v : Fin P.length) :
    (u.val, v.val) ∈ gridEdges P ↔ u < v ∧
      (hypercubicLattice 2).Adj (site (P.get u)) (site (P.get v)) := by
  simp [gridEdges, List.mem_flatMap, List.mem_filter, List.mem_map, u.isLt, v.isLt]

public theorem graph_adj (P : List EncodedPoint) (k : ℕ) (u v : Fin P.length) :
    (DominatingSet.Graph (toDominatingSetInstance (P, k))).Adj u v ↔
      (hypercubicLattice 2).Adj (site (P.get u)) (site (P.get v)) := by
  change (Cslib.Complexity.Karp.edgeGraph P.length (gridEdges P)).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, grid_mem, grid_mem]
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    have hne : u ≠ v := fun he => h.ne (by rw [he])
    exact ⟨hne, (lt_or_gt_of_ne hne).imp (fun hl => ⟨hl, h⟩) (fun hl => ⟨hl, h.symm⟩)⟩

/-! ### Distances and the check of a certificate -/

-- The distance `|x - x'| + |y - y'|` between the sites of two encoded points: for each coordinate,
-- the two truncated differences add up to the absolute difference.
private def siteDist (p q : EncodedPoint) : ℕ :=
  (p.1.1 + q.1.2 - (q.1.1 + p.1.2)) + (q.1.1 + p.1.2 - (p.1.1 + q.1.2)) +
    ((p.2.1 + q.2.2 - (q.2.1 + p.2.2)) + (q.2.1 + p.2.2 - (p.2.1 + q.2.2)))

private theorem siteDist_eq (p q : EncodedPoint) :
    siteDist p q = ∑ j, (site p j - site q j).natAbs := by
  simp only [siteDist, site, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private theorem siteDist_eq_zero {p q : EncodedPoint} : siteDist p q = 0 ↔ site p = site q := by
  simp [siteDist_eq, funext_iff, sub_eq_zero]

private theorem siteDist_le_one {p q : EncodedPoint} : siteDist p q ≤ 1 ↔
    site p = site q ∨ (hypercubicLattice 2).Adj (site p) (site q) := by
  rw [← siteDist_eq_zero, hypercubicLattice_adj, ← siteDist_eq]
  omega

-- The instance is well formed, and `C` lists at most `i.2` of its points such that every point of
-- the instance names the site of a listed point or a neighbour of that site.
private def check (i : DominatingSetGridGraphsInstance) (C : List EncodedPoint) : Bool :=
  decide (i.1.Pairwise fun p q => decide (0 < siteDist p q) = true) && decide (0 < i.2) &&
    decide (i.2 ≤ i.1.length) && decide (C.length ≤ i.2) && C.all (fun c => decide (c ∈ i.1)) &&
    i.1.all fun p => C.any fun c => decide (siteDist c p ≤ 1)

private theorem check_iff {i : DominatingSetGridGraphsInstance} {C : List EncodedPoint} :
    check i C = true ↔ WellFormed i ∧ C.length ≤ i.2 ∧ C ⊆ i.1 ∧ ∀ p ∈ i.1, ∃ c ∈ C,
      site c = site p ∨ (hypercubicLattice 2).Adj (site c) (site p) := by
  simp only [check, WellFormed, GridGraphHamiltonianCircuit.WellFormed, List.Nodup,
    List.pairwise_map, List.subset_def, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, siteDist_le_one, Nat.pos_iff_ne_zero, ne_eq, siteDist_eq_zero, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyCheck : PolyRaw fun z : DominatingSetGridGraphsInstance × List EncodedPoint =>
    check z.1 z.2 := by
  unfold check siteDist
  fun_prop

/-! ### Certificates and dominating sets -/

private theorem feasible_of_check {i : DominatingSetGridGraphsInstance} {C : List EncodedPoint}
    (h : check i C = true) :
    WellFormed i ∧ DominatingSet.DominatingSetFeasible (toDominatingSetInstance i) := by
  obtain ⟨P, k⟩ := i
  obtain ⟨hw, hk, hsub, hdom⟩ := check_iff.mp h
  have hn : (P.map site).Nodup := hw.1
  have hinj : Function.Injective P.get := (hn.of_map site).injective_get
  let S : Finset (Fin P.length) := Finset.univ.filter fun u => P.get u ∈ C
  have hS {u : Fin P.length} : u ∈ S ↔ P.get u ∈ C := by simp [S]
  refine ⟨hw, S, ?_, fun u => ?_⟩
  · exact (Finset.card_le_card_of_injOn P.get (fun _ hu => List.mem_toFinset.mpr (hS.mp hu))
      hinj.injOn).trans ((List.toFinset_card_le C).trans hk)
  · obtain ⟨c, hc, h⟩ := hdom _ (P.get_mem u)
    obtain ⟨v, rfl⟩ := List.mem_iff_get.mp (hsub hc)
    refine h.imp (fun h => ?_) fun h => ⟨v, hS.mpr hc, (graph_adj P k v u).mpr h⟩
    exact hinj (List.inj_on_of_nodup_map hn (P.get_mem v) (P.get_mem u) h) ▸ hS.mpr hc

private theorem exists_check {i : DominatingSetGridGraphsInstance} (hw : WellFormed i)
    (hf : DominatingSet.DominatingSetFeasible (toDominatingSetInstance i)) :
    ∃ C, check i C = true := by
  obtain ⟨P, k⟩ := i
  obtain ⟨S, hS, hdom⟩ : ∃ S : Finset (Fin P.length), S.card ≤ k ∧ ∀ u : Fin P.length,
    u ∈ S ∨ ∃ v ∈ S, (DominatingSet.Graph (toDominatingSetInstance (P, k))).Adj v u := hf
  refine ⟨S.toList.map P.get, check_iff.mpr ⟨hw, by simpa using hS, ?_, fun p hp => ?_⟩⟩
  · intro c hc
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hc
    exact P.get_mem u
  · obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hp
    have hmem {v} (hv : v ∈ S) := List.mem_map_of_mem (f := P.get) (Finset.mem_toList.mpr hv)
    rcases hdom u with hu | ⟨v, hv, h⟩
    · exact ⟨_, hmem hu, Or.inl rfl⟩
    · exact ⟨_, hmem hv, Or.inr ((graph_adj P k v u).mp h)⟩

/-- **DOMINATING SET for grid graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominatingSetGridGraphs_mem_NP :
    dominatingSetGridGraphsDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod cp cp)
  have dl := polyDecodable_list (polyDecodable_prod dp dp)
  refine mem_NP_of_polyRaw (α := DominatingSetGridGraphsInstance)
    (polyCanonical_prod cl polyCanonical_nat) (polyDecodable_prod dl polyDecodable_nat) cl dl
    (P := fun i => WellFormed i ∧ DominatingSet.DominatingSetFeasible (toDominatingSetInstance i))
    (fun x => ?_) polyCheck (fun _ _ => feasible_of_check)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := DominatingSetGridGraphsInstance) x <;>
      simp [dominatingSetGridGraphsDec, h]
  · obtain ⟨C, hC⟩ := exists_check h.1 h.2
    obtain ⟨hw, hk, hsub, -⟩ := check_iff.mp hC
    have hP := PolyRaw.length_encode_fst_le i
    refine ⟨C, hC, ?_⟩
    simpa using (PolyRaw.length_encode_list_le C _ fun c hc =>
      (PolyRaw.length_encode_mem_le (hsub hc)).trans hP).trans (Nat.mul_le_mul_right _
        (hk.trans (hw.2.2.trans ((PolyRaw.length_le_encode_list _).trans hP))))

end MetaMathlibExt.Complexity.NPComplete.DominatingSetGridGraphs
