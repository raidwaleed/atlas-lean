/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4FreeDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# EDGE PARTITION INTO TRIANGLES for K₄-free graphs belongs to NP

This module proves `edgePartitionIntoTrianglesK4Free_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free

open EdgePartitionIntoTriangles (EdgePartitionIntoTrianglesInstance Graph
  EdgePartitionIntoTrianglesFeasible)

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Edge := ℕ × ℕ

private abbrev Triple := ℕ × ℕ × ℕ

private def joins (es : List Edge) : ℕ → ℕ → Prop :=
  (SimpleGraph.fromRel fun a b => (a, b) ∈ es).Adj

private theorem graph_adj (i : EdgePartitionIntoTrianglesInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ joins i.2 u.val v.val := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, joins, SimpleGraph.fromRel_adj, ne_eq,
    Fin.ext_iff]

private def EndsOK (n : ℕ) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

private def NoCrossClique (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es,
    ¬ (joins es e.1 f.1 ∧ joins es e.1 f.2 ∧
      joins es e.2 f.1 ∧ joins es e.2 f.2)

private theorem noCrossClique_iff (i : EdgePartitionIntoTrianglesInstance)
    (hn : EndsOK i.1 i.2) : NoCrossClique i.2 ↔ (Graph i).CliqueFree 4 := by
  constructor
  · intro hc s hs
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hs.2
    have adj {u v : Fin i.1} (hu : u ∈ ({a, b, c, d} : Finset (Fin i.1)))
        (hv : v ∈ ({a, b, c, d} : Finset (Fin i.1))) (hne : u ≠ v) :
        joins i.2 u.val v.val := (graph_adj i u v).mp (hs.1 hu hv hne)
    have hab' := adj (by simp : a ∈ _) (by simp : b ∈ _) hab
    have hcd' := adj (by simp : c ∈ _) (by simp : d ∈ _) hcd
    have hac' := adj (by simp : a ∈ _) (by simp : c ∈ _) hac
    have had' := adj (by simp : a ∈ _) (by simp : d ∈ _) had
    have hbc' := adj (by simp : b ∈ _) (by simp : c ∈ _) hbc
    have hbd' := adj (by simp : b ∈ _) (by simp : d ∈ _) hbd
    rcases hab'.2 with h | h <;> rcases hcd'.2 with h' | h' <;>
      exact hc _ h _ h' (by exact ⟨by assumption, by assumption, by assumption, by assumption⟩)
  · intro hc e he f hf ⟨hac, had, hbc, hbd⟩
    obtain ⟨ha, hb, hab⟩ := hn e he
    obtain ⟨hc', hd, hcd⟩ := hn f hf
    let a : Fin i.1 := ⟨e.1, ha⟩
    let b : Fin i.1 := ⟨e.2, hb⟩
    let c : Fin i.1 := ⟨f.1, hc'⟩
    let d : Fin i.1 := ⟨f.2, hd⟩
    have ab := (graph_adj i a b).mpr ⟨hab, Or.inl he⟩
    have cd := (graph_adj i c d).mpr ⟨hcd, Or.inl hf⟩
    have ac := (graph_adj i a c).mpr hac
    have ad := (graph_adj i a d).mpr had
    have bc := (graph_adj i b c).mpr hbc
    have bd := (graph_adj i b d).mpr hbd
    have h₃ := SimpleGraph.is3Clique_triple_iff.mpr ⟨bc, bd, cd⟩
    refine hc {a, b, c, d} (h₃.insert ?_)
    simp [ab, ac, ad]

private def TriangleOK (es : List Edge) (t : Triple) : Prop :=
  joins es t.1 t.2.1 ∧ joins es t.1 t.2.2 ∧ joins es t.2.1 t.2.2

private def HasVertex (t : Triple) (a : ℕ) : Prop :=
  a = t.1 ∨ a = t.2.1 ∨ a = t.2.2

private def Covers (t : Triple) (a b : ℕ) : Prop :=
  HasVertex t a ∧ HasVertex t b

-- Test uniqueness of the covering triple, not of its position in the list.
private def Partition (es : List Edge) (ts : List Triple) : Prop :=
  (∀ t ∈ ts, TriangleOK es t) ∧
    ∀ e ∈ es, ∃ t ∈ ts, Covers t e.1 e.2 ∧ ∀ s ∈ ts, Covers s e.1 e.2 → s = t

open Classical in
private theorem polyCheck : PolyRaw fun z : EdgePartitionIntoTrianglesInstance × List Triple =>
    decide (EdgePartitionIntoTriangles.WellFormed z.1 ∧ NoCrossClique z.1.2 ∧
      Partition z.1.2 z.2) := by
  simp only [EdgePartitionIntoTriangles.WellFormed, NoCrossClique, Partition, TriangleOK, joins,
    SimpleGraph.fromRel_adj, Covers, HasVertex, ne_eq, ← List.dedup_eq_self, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not]
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, decide_not, Bool.decide_and]
  fun_prop

private theorem rawAdj_bounds {n : ℕ} {es : List Edge} (hn : EndsOK n es)
    {a b : ℕ} (h : joins es a b) : a < n ∧ b < n := by
  rcases h.2 with hab | hba
  · exact ⟨(hn _ hab).1, (hn _ hab).2.1⟩
  · exact ⟨(hn _ hba).2.1, (hn _ hba).1⟩

private theorem triangle_bounds {n : ℕ} {es : List Edge} (hn : EndsOK n es)
    {t : Triple} (h : TriangleOK es t) : t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n :=
  ⟨(rawAdj_bounds hn h.1).1, (rawAdj_bounds hn h.1).2, (rawAdj_bounds hn h.2.1).2⟩

private def vertices (n : ℕ) (t : Triple) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val = t.1 ∨ v.val = t.2.1 ∨ v.val = t.2.2)

private theorem mem_vertices {n : ℕ} {t : Triple} {v : Fin n} :
    v ∈ vertices n t ↔ HasVertex t v.val := by
  simp [vertices, HasVertex]

private theorem vertices_eq {n : ℕ} (a b c : Fin n) :
    vertices n (a.val, b.val, c.val) = {a, b, c} := by
  ext v
  simp [mem_vertices, HasVertex, Fin.ext_iff]

private theorem vertices_clique (i : EdgePartitionIntoTrianglesInstance) (hn : EndsOK i.1 i.2)
    {t : Triple} (h : TriangleOK i.2 t) : (Graph i).IsNClique 3 (vertices i.1 t) := by
  obtain ⟨ha, hb, hc⟩ := triangle_bounds hn h
  let a : Fin i.1 := ⟨t.1, ha⟩
  let b : Fin i.1 := ⟨t.2.1, hb⟩
  let c : Fin i.1 := ⟨t.2.2, hc⟩
  change (Graph i).IsNClique 3 (vertices i.1 (a.val, b.val, c.val))
  simp only [vertices_eq, SimpleGraph.is3Clique_triple_iff, graph_adj]
  exact h

private theorem triangle_of_clique {i : EdgePartitionIntoTrianglesInstance} {s : Finset (Fin i.1)}
    (h : (Graph i).IsNClique 3 s) :
    ∃ t, vertices i.1 t = s ∧ TriangleOK i.2 t := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp h
  exact ⟨(a.val, b.val, c.val), vertices_eq _ _ _, (graph_adj i a b).mp hab,
    (graph_adj i a c).mp hac, (graph_adj i b c).mp hbc⟩

private theorem feasible_of_partition (i : EdgePartitionIntoTrianglesInstance)
    (hn : EndsOK i.1 i.2) {ts : List Triple} (h : Partition i.2 ts) :
    EdgePartitionIntoTrianglesFeasible i := by
  classical
  refine ⟨ts.toFinset.image (vertices i.1), ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact vertices_clique i hn (h.1 _ (List.mem_toFinset.mp ht))
  · intro a b hab
    have hadj := (graph_adj i a b).mp hab
    obtain ⟨t, ht, hcov, hu⟩ : ∃ t ∈ ts, Covers t a.val b.val ∧
        ∀ s ∈ ts, Covers s a.val b.val → s = t := by
      rcases hadj.2 with h' | h'
      · exact h.2 _ h'
      · obtain ⟨t, ht, hcov, hu⟩ := h.2 _ h'
        exact ⟨t, ht, hcov.symm, fun s hs h => hu s hs h.symm⟩
    refine ⟨vertices i.1 t, ⟨Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩,
      mem_vertices.mpr hcov.1, mem_vertices.mpr hcov.2⟩, ?_⟩
    rintro s ⟨hs, hsa, hsb⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    congr 1
    exact hu q (List.mem_toFinset.mp hq) ⟨mem_vertices.mp hsa, mem_vertices.mp hsb⟩

private theorem short_partition (i : EdgePartitionIntoTrianglesInstance) (hn : EndsOK i.1 i.2)
    (hf : EdgePartitionIntoTrianglesFeasible i) :
    ∃ ts : List Triple, Partition i.2 ts ∧ ts.length ≤ i.2.length := by
  classical
  obtain ⟨T, hT, hcov⟩ := hf
  choose pick hp hq using (fun s : {s // s ∈ T} => triangle_of_clique (hT s.val s.property))
  -- Pick one ordering of each triangle, then list its triple once for each edge it covers.
  have cover (e : {e // e ∈ i.2}) : ∃ s : {s // s ∈ T},
      Covers (pick s) e.val.1 e.val.2 ∧
      ∀ r : {r // r ∈ T}, Covers (pick r) e.val.1 e.val.2 → r = s := by
    obtain ⟨ha, hb, hab⟩ := hn _ e.property
    let u : Fin i.1 := ⟨e.val.1, ha⟩
    let v : Fin i.1 := ⟨e.val.2, hb⟩
    obtain ⟨s, ⟨hs, hu, hv⟩, huq⟩ :=
      hcov u v ((graph_adj i u v).mpr ⟨hab, Or.inl e.property⟩)
    have iff_cov (r : {s // s ∈ T}) : Covers (pick r) e.val.1 e.val.2 ↔ u ∈ r.val ∧ v ∈ r.val := by
      rw [← hp r, mem_vertices, mem_vertices]
      rfl
    exact ⟨⟨s, hs⟩, (iff_cov _).mpr ⟨hu, hv⟩,
      fun r hr => Subtype.ext (huq _ ⟨r.property, (iff_cov r).mp hr⟩)⟩
  choose f hf hu using cover
  refine ⟨i.2.attach.map (fun e => pick (f e)), ⟨?_, ?_⟩, by simp⟩
  · exact List.forall_mem_map.mpr fun e _ => hq (f e)
  · intro e he
    let a : {e // e ∈ i.2} := ⟨e, he⟩
    refine ⟨pick (f a), List.mem_map.mpr ⟨a, by simp, rfl⟩, hf a, ?_⟩
    exact List.forall_mem_map.mpr fun b _ h => congrArg pick (hu a (f b) h)

/-- **EDGE PARTITION INTO TRIANGLES for `K₄`-free graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem edgePartitionIntoTrianglesK4Free_mem_NP :
    edgePartitionIntoTrianglesK4FreeDec ∈ Cslib.Complexity.NP
    := by
  classical
  have cn := polyCanonical_nat
  have cp := polyCanonical_prod cn cn
  have dn := polyDecodable_nat
  have dp := polyDecodable_prod dn dn
  have ends (i : EdgePartitionIntoTrianglesInstance) (h : EdgePartitionIntoTriangles.WellFormed i) :
      EndsOK i.1 i.2 := fun e he => ⟨(h.2 e he).1, (h.2 e he).2.1, (h.2 e he).2.2.1⟩
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ EdgePartitionIntoTrianglesFeasible i)
    (polyCanonical_prod cn (polyCanonical_list cp)) (polyDecodable_prod dn (polyDecodable_list dp))
    (polyCanonical_list (polyCanonical_prod cn cp)) (polyDecodable_list (polyDecodable_prod dn dp))
    (fun x => ?_) polyCheck (fun i ts h => ?_) (Polynomial.X * (Polynomial.C 5 * Polynomial.X))
    (fun i h => ?_)
  · cases hx : bitDecode (α := EdgePartitionIntoTrianglesInstance) x <;>
      simp [edgePartitionIntoTrianglesK4FreeDec, hx]
  · replace h := of_decide_eq_true h
    have he := ends i h.1
    exact ⟨⟨h.1, (noCrossClique_iff i he).mp h.2.1⟩, feasible_of_partition i he h.2.2⟩
  · have he := ends i h.1.1
    obtain ⟨ts, ht, hl⟩ := short_partition i he h.2
    refine ⟨ts, decide_eq_true ⟨h.1.1, (noCrossClique_iff i he).mpr h.1.2, ht⟩, ?_⟩
    have hentry (t) (hmem : t ∈ ts) : (bitEncode t).length ≤ 5 * i.1.size + 2 := by
      obtain ⟨ha, hb, hc⟩ := triangle_bounds he (ht.1 t hmem)
      have := Nat.size_le_size ha.le
      have := Nat.size_le_size hb.le
      have := Nat.size_le_size hc.le
      rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    refine (length_bitEncode_list_le hentry).trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, length_bitEncode_prod,
      BinaryNatEncoding.length_bitEncode]
    have := PolyRaw.length_le_encode_list i.2
    exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.EdgePartitionIntoTrianglesK4Free
