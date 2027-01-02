/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.FinCases

/-!
# 5-COLORABILITY OF P6-FREE GRAPHS belongs to NP

* `fiveColorabilityP6Free_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

section Helpers

open BitstringEncoding Cslib.Complexity.PolynomialEncoding

-- The endpoints of the listed edges, in order. The vertex count is binary, so the verifier ranges
-- over these vertices only.
private def ends (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

-- Whether `E` lists the pair `(u, v)` or the pair `(v, u)`.
private def link (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ E) || decide ((v, u) ∈ E)

-- Whether, for all places `i, j < 6`, the entries of `p` at `i` and `j` are linked exactly when `i`
-- and `j` are consecutive.
private def isPath (E : List (ℕ × ℕ)) (p : List ℕ) : Bool :=
  (List.range 6).all fun i => (List.range 6).all fun j =>
    decide (link E (p.getD i 0) (p.getD j 0) = (decide (i + 1 = j) || decide (j + 1 = i)))

-- The color of `v` modulo 5, where the list `c` gives the colors of the entries of `ends E` in
-- order. The first place of `v` in `ends E` counts, and a missing color is 0.
private def color (E : List (ℕ × ℕ)) (c : List ℕ) (v : ℕ) : ℕ := c.getD ((ends E).idxOf v) 0 % 5

-- The verifier on an instance `(n, E, K)` and a list `c` of colors. It tests that `(n, E, K)` is a
-- well-formed instance of GRAPH K-COLORABILITY with `K = 5`, that the two ends of every edge have
-- different colors, and that no six edge endpoints, in any order, form an induced path.
private def check (z : GraphColoringInstance × List ℕ) : Bool :=
  let E := z.1.2.1
  let V := ends E
  decide (E.dedup = E) && (E.all fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) && decide (z.1.2.2 = 5) &&
    (E.all fun e => !decide (color E z.2 e.1 = color E z.2 e.2)) &&
    V.all fun u => V.all fun v => V.all fun w => V.all fun x => V.all fun y => V.all fun t =>
      !isPath E [u, v, w, x, y, t]

attribute [local fun_prop] BinaryNatGcd.mod2 in
private theorem polyCheck : PolyRaw check := by
  unfold check isPath color link ends
  dsimp only
  fun_prop

private theorem adj_iff {i : GraphColoringInstance} (h : GraphColoring.WellFormed i)
    (u v : Fin i.1) : (Graph i).Adj u v ↔ link i.2.1 u v = true := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, link, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  refine and_iff_right_of_imp ?_
  rintro (he | he) rfl <;> exact (h.2 _ he).2.2.1 rfl

private theorem mem_ends {E : List (ℕ × ℕ)} {v : ℕ} :
    v ∈ ends E ↔ ∃ e ∈ E, v = e.1 ∨ v = e.2 := by simp [ends]

private theorem lt_of_mem_ends {i : GraphColoringInstance} (h : GraphColoring.WellFormed i) {v : ℕ}
    (hv : v ∈ ends i.2.1) : v < i.1 := by
  obtain ⟨e, he, rfl | rfl⟩ := mem_ends.mp hv
  exacts [(h.2 e he).1, (h.2 e he).2.1]

private theorem isPath_iff {E : List (ℕ × ℕ)} {p : List ℕ} : isPath E p = true ↔ ∀ a b : Fin 6,
    link E (p.getD a 0) (p.getD b 0) = true ↔ (SimpleGraph.pathGraph 6).Adj a b := by
  simp only [isPath, List.all_eq_true, List.mem_range, decide_eq_true_eq, Fin.forall_iff]
  refine forall₄_congr fun a _ b _ => ?_
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    SimpleGraph.pathGraph_adj]

-- Every vertex of the path has a neighbor, so an induced path consists of endpoints. Conversely,
-- no two vertices of the path have the same neighbors, so six endpoints that pass are distinct.
private theorem pathFree_iff {i : GraphColoringInstance} (h : GraphColoring.WellFormed i) :
    (∀ u ∈ ends i.2.1, ∀ v ∈ ends i.2.1, ∀ w ∈ ends i.2.1, ∀ x ∈ ends i.2.1, ∀ y ∈ ends i.2.1,
      ∀ t ∈ ends i.2.1, ¬ isPath i.2.1 [u, v, w, x, y, t] = true) ↔
      ¬ (SimpleGraph.pathGraph 6).IsIndContained (Graph i) := by
  constructor
  · rintro hp ⟨g⟩
    have hg (a : Fin 6) : (g a).val ∈ ends i.2.1 := by
      have hn : ∀ a : Fin 6, ∃ b, (SimpleGraph.pathGraph 6).Adj a b := by
        simp only [SimpleGraph.pathGraph_adj]
        decide
      obtain ⟨b, hb⟩ := hn a
      exact mem_ends.mpr ((g.map_rel_iff.mpr hb).2.elim (fun he => ⟨_, he, .inl rfl⟩)
        fun he => ⟨_, he, .inr rfl⟩)
    refine hp _ (hg 0) _ (hg 1) _ (hg 2) _ (hg 3) _ (hg 4) _ (hg 5) (isPath_iff.mpr ?_)
    have hv (a : Fin 6) : [(g 0).val, (g 1).val, (g 2).val, (g 3).val, (g 4).val,
        (g 5).val].getD a 0 = g a := by fin_cases a <;> rfl
    intro a b
    rw [hv, hv, ← adj_iff h, g.map_rel_iff]
  · intro hp u hu v hv w hw x hx y hy t ht hq
    rw [isPath_iff] at hq
    have hm (a : Fin 6) : [u, v, w, x, y, t].getD a 0 < i.1 := by
      have hs : ∀ s ∈ [u, v, w, x, y, t], s ∈ ends i.2.1 := by simp [*]
      rw [List.getD_eq_getElem _ _ a.2]
      exact lt_of_mem_ends h (hs _ (List.getElem_mem _))
    have hd : ∀ a b : Fin 6, (∀ c, (SimpleGraph.pathGraph 6).Adj a c ↔
        (SimpleGraph.pathGraph 6).Adj b c) → a = b := by
      simp only [SimpleGraph.pathGraph_adj]
      decide
    exact hp ⟨⟨⟨fun a => ⟨_, hm a⟩, fun a b hab => hd a b fun c => by
      rw [← hq, ← hq, Fin.mk.inj hab]⟩, (adj_iff h _ _).trans (hq _ _)⟩⟩

private theorem check_iff (i : GraphColoringInstance) (c : List ℕ) : check (i, c) = true ↔
    WellFormed i ∧ ∀ e ∈ i.2.1, color i.2.1 c e.1 ≠ color i.2.1 c e.2 := by
  simp only [check, Bool.and_eq_true, Bool.not_iff_not, decide_eq_true_eq, List.all_eq_true,
    List.dedup_eq_self, and_assoc]
  constructor
  · rintro ⟨hE, hE', hK, hc, hp⟩
    exact ⟨⟨⟨hE, hE'⟩, hK, (pathFree_iff ⟨hE, hE'⟩).mp hp⟩, hc⟩
  · rintro ⟨⟨hw, hK, hp⟩, hc⟩
    exact ⟨hw.1, hw.2, hK, hc, (pathFree_iff hw).mpr hp⟩

private theorem sound (i : GraphColoringInstance) (c : List ℕ) (h : check (i, c) = true) :
    WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  obtain ⟨hw, hc⟩ := (check_iff i c).mp h
  refine ⟨hw, ?_⟩
  rw [GraphColoring.GraphColoringFeasible, hw.2.1]
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨color i.2.1 c v, Nat.mod_lt _ (by decide)⟩)
    fun {u v} huv he => ?_⟩
  exact huv.2.elim (fun h => hc _ h (Fin.mk.inj he)) fun h => hc _ h (Fin.mk.inj he).symm

-- A yes-instance `i` has an accepted certificate, with an encoding of length at most `14 s`, where
-- `s` is the length of the encoding of `i`.
private theorem complete (i : GraphColoringInstance)
    (h : WellFormed i ∧ GraphColoring.GraphColoringFeasible i) :
    ∃ c, check (i, c) = true ∧
      (bitEncode c).length ≤ (14 * Polynomial.X : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, hf⟩ := h
  rw [GraphColoring.GraphColoringFeasible, hw.2.1] at hf
  obtain ⟨C⟩ := hf
  let f (v : ℕ) : ℕ := if h : v < i.1 then C ⟨v, h⟩ else 0
  have hf (v : ℕ) : f v < 5 := by unfold f; split <;> omega
  have hc {v : ℕ} (hv : v ∈ ends i.2.1) : color i.2.1 ((ends i.2.1).map f) v = f v := by
    have hl := List.idxOf_lt_length_of_mem hv
    rw [color, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_idxOf,
      Nat.mod_eq_of_lt (hf v)]
  refine ⟨(ends i.2.1).map f, (check_iff _ _).mpr ⟨hw, fun e he => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.1.2 e he
    rw [hc (mem_ends.mpr ⟨e, he, .inl rfl⟩), hc (mem_ends.mpr ⟨e, he, .inr rfl⟩)]
    simp only [f, h₁, h₂, ↓reduceDIte]
    exact fun hC => C.valid (v := ⟨e.1, h₁⟩) (w := ⟨e.2, h₂⟩)
      ⟨fun h => h₃ (Fin.mk.inj h), .inl he⟩ (Fin.ext hC)
  · have hb := PolyRaw.length_encode_list_le ((ends i.2.1).map f) 3 fun x hx => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
      exact PolyRaw.length_encode_nat_mono (Nat.le_of_lt_succ (hf v))
    have he := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hl : (ends i.2.1).length = 2 * i.2.1.length := by
      simp [ends, List.length_flatMap, Nat.mul_comm]
    simp only [List.length_map, hl, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hb ⊢
    omega

end Helpers

/-- **5-COLORABILITY OF P6-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem fiveColorabilityP6Free_mem_NP :
    fiveColorabilityP6FreeDec ∈ Cslib.Complexity.NP := by
  open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop in
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn)) (polyCanonical_list cn)
    (polyDecodable_list dn) (P := fun i => WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
    (fun x => ?_) polyCheck sound _ complete
  cases h : bitDecode (α := GraphColoringInstance) x <;> simp [fiveColorabilityP6FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free
