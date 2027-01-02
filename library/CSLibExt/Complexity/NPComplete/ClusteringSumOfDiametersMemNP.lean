/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusteringDefs
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# CLUSTERING with a bound on the sum of diameters belongs to NP

The certificate gives a list of labels in point order and a diameter bound for each label. The
verifier checks that the instance is well formed, that every label occurs, that the distance
between two points with the same label is at most the bound for that label, and that the sum of
the bounds is at most the budget. Its loops run over the rows of the matrix and over the entries
of the certificate, not up to the values of the numbers in the input. For completeness we use the
actual diameters as the bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters

open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance)

/-- The diameter `max {d(x, y) : x, y ∈ S}` of a set `S` of elements (`0` for `S = ∅`). -/
def diameter (i : ClusteringInstance) (S : Finset (Fin i.1.length)) : ℕ :=
  S.sup fun x => S.sup fun y => Clustering.distance i x y

/-- Some surjective assignment `c` of the `n` elements to `K` parts makes the sum, over the
parts `Xⱼ = {x : c x = j}`, of the diameters at most `B`. -/
def ClusteringSumOfDiametersFeasible (i : ClusteringInstance) : Prop :=
  ∃ c : Fin i.1.length → Fin i.2.1, Function.Surjective c ∧
    ∑ j : Fin i.2.1, diameter i (Finset.univ.filter fun x => c x = j) ≤ i.2.2

open Classical in
/-- CLUSTERING with the sum of cluster diameters as a decision problem over bitstrings. -/
noncomputable def clusteringSumOfDiametersDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ClusteringInstance) x with
  | some i => decide (Clustering.WellFormed i ∧ ClusteringSumOfDiametersFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate on decoded data -/

-- The labels `l` of the points in order, and a diameter bound for each label in `d`.
private abbrev Valid (i : ClusteringInstance) (l d : List ℕ) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧ (∀ row ∈ i.1, row.length = i.1.length) ∧
  l.length = i.1.length ∧ (∀ j ∈ l, j < i.2.1) ∧
  d.length = i.2.1 ∧ d.sum ≤ i.2.2 ∧ (∀ j ∈ List.range d.length, j ∈ l) ∧
  ∀ x ∈ List.range i.1.length, Clustering.distance i x x = 0 ∧
    ∀ y ∈ List.range i.1.length, Clustering.distance i x y = Clustering.distance i y x ∧
      (l.getD x 0 ≠ l.getD y 0 ∨ Clustering.distance i x y ≤ d.getD (l.getD x 0) 0)

private theorem Valid.sound {i : ClusteringInstance} {l d : List ℕ} (h : Valid i l d) :
    Clustering.WellFormed i ∧ ClusteringSumOfDiametersFeasible i := by
  obtain ⟨hk, hb, hrows, hl, hlabel, hd, hs, hcover, hp⟩ := h
  simp only [List.mem_range] at hcover hp
  have hget (x : Fin i.1.length) : l.getD x 0 = l[x.val]'(x.isLt.trans_eq hl.symm) :=
    List.getD_eq_getElem _ _ _
  let c : Fin i.1.length → Fin i.2.1 := fun x =>
    ⟨l.getD x 0, hlabel _ (hget x ▸ List.getElem_mem _)⟩
  refine ⟨⟨hrows, fun x hx y hy => ((hp x hx).2 y hy).1, fun x hx => (hp x hx).1, hk, hb⟩, c,
    fun j => ?_, le_trans (b := ∑ j : Fin i.2.1, d.getD j 0) (Finset.sum_le_sum fun j _ => ?_) ?_⟩
  · obtain ⟨x, hx, hxj⟩ := List.getElem_of_mem (hcover j (j.isLt.trans_eq hd.symm))
    exact ⟨⟨x, hx.trans_eq hl⟩, Fin.ext ((hget _).trans hxj)⟩
  · refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
    have hxj := (Finset.mem_filter.1 hx).2
    have hyj := (Finset.mem_filter.1 hy).2
    have hxy := ((hp x x.isLt).2 y y.isLt).2.resolve_left
      (not_not.2 (congrArg Fin.val (hxj.trans hyj.symm)))
    exact (congrArg Fin.val hxj : l.getD x 0 = j.val) ▸ hxy
  · have e (j : Fin d.length) : d.getD j 0 = d[j.val] := List.getD_eq_getElem _ _ j.isLt
    rwa [← hd, Fintype.sum_congr _ _ e, Fin.sum_univ_getElem]

private theorem valid_of_partition {i : ClusteringInstance} (hw : Clustering.WellFormed i)
    {c : Fin i.1.length → Fin i.2.1} (hc : Function.Surjective c)
    (hs : ∑ j, diameter i (Finset.univ.filter fun x => c x = j) ≤ i.2.2) :
    Valid i (List.ofFn fun x => (c x).val)
      (List.ofFn fun j => diameter i (Finset.univ.filter fun x => c x = j)) := by
  refine ⟨hw.2.2.2.1, hw.2.2.2.2, hw.1, List.length_ofFn, ?_, List.length_ofFn,
    by rwa [List.sum_ofFn], ?_, fun x hx => ?_⟩
  · intro j hj
    obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hj
    exact (c x).isLt
  · intro j hj
    obtain ⟨x, hx⟩ := hc ⟨j, by simpa using hj⟩
    exact List.mem_ofFn.2 ⟨x, congrArg Fin.val hx⟩
  · have ix := List.mem_range.1 hx
    refine ⟨hw.2.2.1 x ix, fun y hy => ?_⟩
    have iy := List.mem_range.1 hy
    refine ⟨hw.2.1 x ix y iy, or_iff_not_imp_left.2 fun hxy => ?_⟩
    have get (z : ℕ) (hz : z < i.1.length) :
        (List.ofFn fun x => (c x).val).getD z 0 = c ⟨z, hz⟩ := by simp [List.getD, hz]
    rw [not_not, get x ix, get y iy] at hxy
    rw [get x ix, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact le_trans (Finset.le_sup (f := fun z : Fin i.1.length => Clustering.distance i x z)
      (Finset.mem_filter.2 ⟨Finset.mem_univ ⟨y, iy⟩, (Fin.ext hxy).symm⟩))
      (Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_univ ⟨x, ix⟩, rfl⟩))

private theorem complete {i : ClusteringInstance} (hw : Clustering.WellFormed i)
    (hf : ClusteringSumOfDiametersFeasible i) :
    ∃ c : List ℕ × List ℕ, Valid i c.1 c.2 ∧
      (bitEncode c).length ≤ 6 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨c, hc, hs⟩ := hf
  obtain ⟨l, d, hv⟩ : ∃ l d, Valid i l d := ⟨_, _, valid_of_partition hw hc hs⟩
  refine ⟨(l, d), hv, ?_⟩
  obtain ⟨-, -, -, hl, hlabel, hd, hsum, -⟩ := hv
  have hkn : i.2.1 ≤ i.1.length := by simpa using Fintype.card_le_of_surjective c hc
  have hn := PolyRaw.length_le_encode_list i.1
  have hi := PolyRaw.length_encode_prod i
  have hb := PolyRaw.length_encode_snd_le i.2
  have hi' := PolyRaw.length_encode_snd_le i
  have bl := PolyRaw.length_encode_list_le _ (bitEncode i).length fun j hj => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.2 ((hlabel j hj).trans Nat.lt_two_pow_self)).trans (by omega)
  have bd := PolyRaw.length_encode_list_le _ (bitEncode i).length fun j hj =>
    (PolyRaw.length_encode_nat_mono ((List.le_sum_of_mem hj).trans hsum)).trans (hb.trans hi')
  rw [hl] at bl
  rw [hd] at bd
  have bn := Nat.mul_le_mul_right (2 * (bitEncode i).length + 1)
    (show i.1.length ≤ (bitEncode i).length by omega)
  have bk := Nat.mul_le_mul_right (2 * (bitEncode i).length + 1) hkn
  rw [PolyRaw.length_encode_prod]
  nlinarith

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyValid :
    PolyRaw fun q : ClusteringInstance × List ℕ × List ℕ => decide (Valid q.1 q.2.1 q.2.2) := by
  simp only [Valid, ne_eq, Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem]
  unfold Clustering.distance
  fun_prop

/-- **CLUSTERING with the sum of cluster diameters belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem clusteringSumOfDiameters_mem_NP :
    clusteringSumOfDiametersDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (α := ClusteringInstance) (β := List ℕ × List ℕ)
    (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod cn cn))
    (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod dn dn))
    (polyCanonical_prod cl cl) (polyDecodable_prod dl dl)
    (P := fun i => Clustering.WellFormed i ∧ ClusteringSumOfDiametersFeasible i) (fun x => ?_)
    polyValid (fun _ _ h => Valid.sound (of_decide_eq_true h))
    (6 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  · cases h : bitDecode (α := ClusteringInstance) x <;> simp [clusteringSumOfDiametersDec, h]
  · obtain ⟨c, hc, hl⟩ := complete h.1 h.2
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters
