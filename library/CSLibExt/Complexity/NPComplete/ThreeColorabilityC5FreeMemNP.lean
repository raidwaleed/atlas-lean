/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC5FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.FinCases

/-!
# 3-COLORABILITY OF C5-FREE GRAPHS belongs to NP

This module proves `threeColorabilityC5Free_mem_NP`: the decision problem
`threeColorabilityC5FreeDec` belongs to `Cslib.Complexity.NP`.

The verifier lists the decoded edges in both orientations. Three oriented edges suffice to
supply the five vertices of a candidate induced cycle. For a well-formed instance with a proper
3-coloring, the colors it assigns to the first endpoints in this list give an accepted certificate
of encoded length at most ten times the canonical input length. Reading each vertex's color at its
first occurrence avoids enumerating isolated vertices.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring (GraphColoringInstance Graph)

/-! ### Induced 5-cycle test on decoded edge lists -/

-- Whether `(u, v)` or `(v, u)` occurs in the edge list `E`.
private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.contains (u, v) || E.contains (v, u)

-- Adjacency in the graph of a well-formed instance is `hasEdge`.
private theorem graph_adj_iff_hasEdge {i : GraphColoringInstance}
    (hw : GraphColoring.WellFormed i) (a b : Fin i.1) :
    (Graph i).Adj a b ↔ hasEdge i.2.1 a b = true := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hasEdge,
    Bool.or_eq_true, List.contains_iff_mem]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h
    · exact fun heq => (hw.2 _ h).2.2.1 (congrArg Fin.val heq)
    · exact fun heq => (hw.2 _ h).2.2.1 (congrArg Fin.val heq.symm)

-- Whether five vertices `(v₀, v₁, v₂, v₃, v₄)` form an induced 5-cycle in `E`.
private def c5At (E : List (ℕ × ℕ)) (v₀ v₁ v₂ v₃ v₄ : ℕ) : Bool :=
  hasEdge E v₀ v₁ && hasEdge E v₁ v₂ && hasEdge E v₂ v₃ && hasEdge E v₃ v₄ && hasEdge E v₄ v₀ &&
    !hasEdge E v₀ v₂ && !hasEdge E v₁ v₃ && !hasEdge E v₂ v₄ && !hasEdge E v₃ v₀ &&
    !hasEdge E v₄ v₁

private def orientations (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E ++ E.map Prod.swap

private theorem mem_orientations {E : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ orientations E ↔ hasEdge E a b = true := by
  simp [orientations, hasEdge]

-- Choose two oriented edges and the first endpoint of a third, then test all ten pairs.
private def hasC5 (E : List (ℕ × ℕ)) : Bool :=
  let L := orientations E
  L.any fun e => L.any fun f => L.any fun g => c5At E e.1 e.2 f.1 f.2 g.1

-- Five in-range vertices satisfying `c5At` yield an induced embedding of `C_5`.
private theorem isIndContained_of_c5At {i : GraphColoringInstance}
    (hw : GraphColoring.WellFormed i) {u₀ u₁ u₂ u₃ u₄ : Fin i.1}
    (h : c5At i.2.1 u₀ u₁ u₂ u₃ u₄ = true) :
    (SimpleGraph.cycleGraph 5).IsIndContained (Graph i) := by
  simp only [c5At, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h40⟩, h02⟩, h13⟩, h24⟩, h30⟩, h41⟩ := h
  have hlo : ∀ u : Fin i.1, hasEdge i.2.1 u u = false := fun u =>
    Bool.eq_false_iff.mpr fun hu =>
      (Graph i).loopless.irrefl u ((graph_adj_iff_hasEdge hw u u).mpr hu)
  have hsym : ∀ a b : ℕ, hasEdge i.2.1 a b = hasEdge i.2.1 b a := fun a b =>
    Bool.or_comm _ _
  have h10 : hasEdge i.2.1 u₁ u₀ = true := by rw [hsym]; exact h01
  have h21 : hasEdge i.2.1 u₂ u₁ = true := by rw [hsym]; exact h12
  have h32 : hasEdge i.2.1 u₃ u₂ = true := by rw [hsym]; exact h23
  have h43 : hasEdge i.2.1 u₄ u₃ = true := by rw [hsym]; exact h34
  have h04 : hasEdge i.2.1 u₀ u₄ = true := by rw [hsym]; exact h40
  have h20 : hasEdge i.2.1 u₂ u₀ = false := by rw [hsym]; exact h02
  have h31 : hasEdge i.2.1 u₃ u₁ = false := by rw [hsym]; exact h13
  have h42 : hasEdge i.2.1 u₄ u₂ = false := by rw [hsym]; exact h24
  have h03 : hasEdge i.2.1 u₀ u₃ = false := by rw [hsym]; exact h30
  have h14 : hasEdge i.2.1 u₁ u₄ = false := by rw [hsym]; exact h41
  let f : Fin 5 → Fin i.1
    | 0 => u₀
    | 1 => u₁
    | 2 => u₂
    | 3 => u₃
    | 4 => u₄
  have hmap : ∀ a b : Fin 5, (Graph i).Adj (f a) (f b) ↔ (SimpleGraph.cycleGraph 5).Adj a b := by
    intro a b
    rw [graph_adj_iff_hasEdge hw]
    fin_cases a <;> fin_cases b <;>
      simp only [f, hlo, h01, h10, h12, h21, h23, h32, h34, h43, h40, h04,
        h02, h20, h13, h31, h24, h42, h30, h03, h41, h14] <;>
      decide
  refine ⟨⟨⟨f, ?_⟩, fun {a b} => hmap a b⟩⟩
  have hsep : ∀ a b : Fin 5, a ≠ b → ∃ c : Fin 5,
      ¬ ((SimpleGraph.cycleGraph 5).Adj a c ↔ (SimpleGraph.cycleGraph 5).Adj b c) := by
    decide
  intro a b hab
  by_contra hne
  obtain ⟨c, hc⟩ := hsep a b hne
  exact hc (by rw [← hmap, ← hmap, hab])

-- On a well-formed instance, `hasC5` decides whether `C_5` is an induced subgraph of the graph.
private theorem hasC5_iff {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i) :
    hasC5 i.2.1 = true ↔ (SimpleGraph.cycleGraph 5).IsIndContained (Graph i) := by
  simp only [hasC5, List.any_eq_true]
  constructor
  · rintro ⟨e, he, f, hf, g, hg, hc⟩
    have bounds (p : ℕ × ℕ) (hp : p ∈ orientations i.2.1) : p.1 < i.1 ∧ p.2 < i.1 := by
      rcases List.mem_append.mp hp with h | h
      · exact ⟨(hw.2 _ h).1, (hw.2 _ h).2.1⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact ⟨(hw.2 _ hq).2.1, (hw.2 _ hq).1⟩
    exact isIndContained_of_c5At hw
      (u₀ := ⟨e.1, (bounds e he).1⟩) (u₁ := ⟨e.2, (bounds e he).2⟩)
      (u₂ := ⟨f.1, (bounds f hf).1⟩) (u₃ := ⟨f.2, (bounds f hf).2⟩) (u₄ := ⟨g.1, (bounds g hg).1⟩)
      hc
  · rintro ⟨f⟩
    have adj (a b : Fin 5) :
        hasEdge i.2.1 (f a) (f b) = decide ((SimpleGraph.cycleGraph 5).Adj a b) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← graph_adj_iff_hasEdge hw, f.map_rel_iff]
    have edge (a b : Fin 5) (hab : (SimpleGraph.cycleGraph 5).Adj a b) :
        ((f a : ℕ), (f b : ℕ)) ∈ orientations i.2.1 := by
      rw [mem_orientations, adj, decide_eq_true_eq]
      exact hab
    refine ⟨_, edge 0 1 (by decide), _, edge 2 3 (by decide), _, edge 4 0 (by decide), ?_⟩
    simp only [c5At, adj]
    decide

/-! ### A typed verifier for the coloring and the forbidden cycle -/

-- Read the entry at the vertex's first index (zero if out of bounds) and reduce it modulo three.
private def color (E : List (ℕ × ℕ)) (w : List ℕ) (v : ℕ) : ℕ :=
  w.getD (((orientations E).map Prod.fst).idxOf v) 0 % 3

private def check (z : GraphColoringInstance × List ℕ) : Bool :=
  let E := z.1.2.1
  decide (E.dedup = E) &&
    (E.all fun e => decide (e.1 < z.1.1) && (decide (e.2 < z.1.1) &&
      (!decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)))) &&
    (decide (z.1.2.2 = 3) && (!hasC5 E &&
      E.all fun e => !decide (color E z.2 e.1 = color E z.2 e.2)))

attribute [local fun_prop] BinaryNatGcd.mod2

private theorem polyCheck : PolyRaw check := by
  have hs : PolyRaw (Prod.swap : ℕ × ℕ → ℕ × ℕ) := PolyRaw.pair PolyRaw.snd PolyRaw.fst
  have hc : PolyRaw hasC5 := by
    unfold hasC5
    simp only [orientations, c5At, hasEdge, List.contains_eq_mem]
    fun_prop
  unfold check
  simp only [color, orientations]
  fun_prop

private theorem check_iff (i : GraphColoringInstance) (w : List ℕ) :
    check (i, w) = true ↔ WellFormed i ∧
      ∀ e ∈ i.2.1, color i.2.1 w e.1 ≠ color i.2.1 w e.2 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    Bool.not_eq_true', decide_eq_false_iff_not]
  rw [Bool.eq_false_iff]
  constructor
  · rintro ⟨hw, hk, hno, hp⟩
    exact ⟨⟨⟨hw, by rw [hk]; decide, (hasC5_iff (i := i) hw).not.mp hno⟩, hk⟩, hp⟩
  · rintro ⟨⟨⟨hw, -, hno⟩, hk⟩, hp⟩
    exact ⟨hw, hk, (hasC5_iff hw).not.mpr hno, hp⟩

/-- **3-COLORABILITY OF C5-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeColorabilityC5Free_mem_NP :
    threeColorabilityC5FreeDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck ?_ (Polynomial.C 10 * Polynomial.X) ?_
  · intro x
    cases h : bitDecode (α := GraphColoringInstance) x <;> simp [threeColorabilityC5FreeDec, h]
  · rintro ⟨n, E, k⟩ w h
    obtain ⟨hw, hp⟩ := (check_iff _ _).mp h
    obtain rfl : k = 3 := hw.2
    refine ⟨hw, ⟨SimpleGraph.Coloring.mk (fun v => ⟨color E w v, Nat.mod_lt _ (by decide)⟩) ?_⟩⟩
    intro u v huv heq
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with h | h
    · exact hp _ h (congrArg Fin.val heq)
    · exact hp _ h (congrArg Fin.val heq.symm)
  · rintro ⟨n, E, k⟩ ⟨hw, ⟨c⟩⟩
    obtain rfl : k = 3 := hw.2
    let vs := (orientations E).map Prod.fst
    let paint (v : ℕ) : Fin 3 := if h : v < n then c ⟨v, h⟩ else 0
    let w := vs.map fun v => (paint v).val
    refine ⟨w, (check_iff _ _).mpr ⟨hw, ?_⟩, ?_⟩
    · have lookup (v : ℕ) (hv : v ∈ vs) (hlt : v < n) : color E w v = (c ⟨v, hlt⟩).val := by
        change (vs.map _).getD (vs.idxOf v) 0 % 3 = _
        simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf hv, paint, hlt,
          Nat.mod_eq_of_lt (c ⟨v, hlt⟩).isLt]
      rintro ⟨a, b⟩ he
      obtain ⟨ha, hb, -⟩ := hw.1.1.2 _ he
      have hab : hasEdge E a b = true := by simp [hasEdge, he]
      have hba : hasEdge E b a = true := by simp [hasEdge, he]
      rw [lookup a (List.mem_map_of_mem (f := Prod.fst) (mem_orientations.mpr hab)) ha,
        lookup b (List.mem_map_of_mem (f := Prod.fst) (mem_orientations.mpr hba)) hb]
      exact fun h => c.valid ((graph_adj_iff_hasEdge hw.1.1 ⟨a, ha⟩ ⟨b, hb⟩).mpr hab) (Fin.ext h)
    · refine (PolyRaw.length_encode_list_le w 2 ?_).trans ?_
      · intro x hx
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact PolyRaw.length_encode_nat_mono (b := 2) (Nat.le_of_lt_succ (paint v).isLt)
      · have h := PolyRaw.length_le_encode_list E
        simp only [w, vs, orientations, List.length_map, List.length_append, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, PolyRaw.length_encode_prod]
        omega

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free
