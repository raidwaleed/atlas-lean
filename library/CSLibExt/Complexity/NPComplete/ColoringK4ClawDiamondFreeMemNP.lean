/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ColoringK4ClawDiamondFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fin.VecNotation

/-!
# GRAPH K-COLORABILITY on (K_4, claw, diamond)-free graphs belongs to NP

`coloringK4ClawDiamondFree_mem_NP`: GRAPH K-COLORABILITY restricted to `(K_4, claw, diamond)`-free
graphs belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)

/-! ### The verifier -/

-- The listed edges, each in both directions.
private def arcs (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E ++ E.map fun e => (e.2, e.1)

-- The colour of `v`, where the list `c` gives the colours of the first ends and then of the second
-- ends of the listed edges. The first place of `v` counts, and a missing colour is `0`.
private def color (E : List (ℕ × ℕ)) (c : List ℕ) (v : ℕ) : ℕ :=
  c.getD (((arcs E).map Prod.fst).idxOf v) 0

-- Whether exactly one pair is adjacent among any three different neighbours of a vertex, where `A`
-- lists every edge in both directions.
private def onePair (A : List (ℕ × ℕ)) : Bool :=
  A.all fun p => A.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2) || A.all fun r =>
    !decide (p.1 = r.1) || decide (p.2 = r.2) || decide (q.2 = r.2) ||
      !(decide ((p.2, q.2) ∈ A) && decide ((p.2, r.2) ∈ A)) &&
        (decide ((p.2, q.2) ∈ A) || decide ((p.2, r.2) ∈ A) || decide ((q.2, r.2) ∈ A))

-- The verifier on an instance `(n, E, K)` and a list `c` of colours. It tests that `(n, E, K)` is a
-- well-formed instance of GRAPH K-COLORABILITY with `0 < K`, that among any three different
-- neighbours of a vertex exactly one pair is adjacent, that the listed colours are below `K`, and
-- that the two ends of every edge have different colours. The vertex count is written in binary, so
-- the loops range over the listed edges only.
private def check (z : GraphColoringInstance × List ℕ) : Bool :=
  let E := z.1.2.1
  decide (E.dedup = E) && (E.all fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) && decide (0 < z.1.2.2) &&
    onePair (arcs E) && (z.2.all fun x => decide (x < z.1.2.2)) &&
    E.all fun e => !decide (color E z.2 e.1 = color E z.2 e.2)

private theorem polyCheck : PolyRaw check := by
  unfold check onePair color arcs
  dsimp only
  fun_prop

/-! ### The forbidden graphs -/

-- A graph has no `K_4`, no induced claw and no induced diamond exactly when, among any three
-- different neighbours of a vertex, exactly one pair is adjacent.
private theorem free_iff {V : Type} (G : SimpleGraph V) :
    (G.CliqueFree 4 ∧ ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained G ∧
      ¬ diamond.IsIndContained G) ↔
    ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (G.Adj b c ∧ G.Adj b d) ∧ (G.Adj b c ∨ G.Adj b d ∨ G.Adj c d) := by
  classical
  have emb {W : Type} {H : SimpleGraph W} (f : W → V) (hf : f.Injective)
      (h : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) : H.IsIndContained G := ⟨⟨⟨f, hf⟩, h _ _⟩⟩
  constructor
  · rintro ⟨hK, hC, hD⟩ a b c d hb hc hd hbc hbd hcd
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases h₃ : G.Adj c d
      · exact hK _ ((SimpleGraph.is3Clique_triple_iff.mpr ⟨h₁, h₂, h₃⟩).insert (a := a)
          (by simp [hb, hc, hd]))
      · have hf : [c, d, a, b].Nodup := by simp [hcd, hc.ne', hbc.symm, hd.ne', hbd.symm, hb.ne]
        exact hD (emb ![c, d, a, b] (List.nodup_ofFn.mp hf)
          (by simp [Fin.forall_fin_succ, G.adj_comm, *]))
    · by_contra! h
      have hf : [b, c, d].Nodup := by simp [hbc, hbd, hcd]
      exact hC (emb (Sum.elim ![a] ![b, c, d])
        (.sumElim (Function.injective_of_subsingleton _) (List.nodup_ofFn.mp hf)
          (by simp [Fin.forall_fin_succ, hb.ne, hc.ne, hd.ne]))
        (by simp [Fin.forall_fin_succ, G.adj_comm, *]))
  · refine fun h => ⟨by_contra fun hK => ?_, fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
    · obtain ⟨e⟩ := SimpleGraph.top_isIndContained_iff_top_isContained.mpr
        ((SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp hK)
      simpa [e.map_rel_iff, e.injective.eq_iff] using h (e 0) (e 1) (e 2) (e 3)
    · simpa [e.map_rel_iff, e.injective.eq_iff] using
        h (e (.inl 0)) (e (.inr 0)) (e (.inr 1)) (e (.inr 2))
    · simpa [e.map_rel_iff, e.injective.eq_iff] using h (e 2) (e 3) (e 0) (e 1)

private theorem mem_arcs {E : List (ℕ × ℕ)} {u v : ℕ} :
    (u, v) ∈ arcs E ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp [arcs]

private theorem adj_iff {i : GraphColoringInstance} (h : GraphColoring.WellFormed i)
    (u v : Fin i.1) : (Graph i).Adj u v ↔ (u.val, v.val) ∈ arcs i.2.1 := by
  rw [mem_arcs, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp ?_
  rintro (he | he) rfl <;> exact (h.2 _ he).2.2.1 rfl

private theorem onePair_iff {i : GraphColoringInstance} (h : GraphColoring.WellFormed i) :
    onePair (arcs i.2.1) = true ↔ (Graph i).CliqueFree 4 ∧
      ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained (Graph i) ∧
      ¬ diamond.IsIndContained (Graph i) := by
  have hlt {u v : ℕ} (hu : (u, v) ∈ arcs i.2.1) : u < i.1 ∧ v < i.1 := by
    rcases mem_arcs.mp hu with he | he
    exacts [⟨(h.2 _ he).1, (h.2 _ he).2.1⟩, ⟨(h.2 _ he).2.1, (h.2 _ he).1⟩]
  simp only [free_iff, adj_iff h, onePair, Bool.and_eq_true, Bool.or_eq_true, Bool.not_iff_not,
    decide_eq_true_eq, List.all_eq_true, Prod.forall, or_assoc]
  simp only [or_iff_not_imp_left, not_not]
  constructor
  · exact fun H a b c d hb hc hd hbc hbd hcd =>
      H _ _ hb _ _ hc rfl (mt Fin.ext hbc) _ _ hd rfl (mt Fin.ext hbd) (mt Fin.ext hcd)
  · rintro H a b hb _ c hc rfl hbc _ d hd rfl hbd hcd
    exact H ⟨a, (hlt hb).1⟩ ⟨b, (hlt hb).2⟩ ⟨c, (hlt hc).2⟩ ⟨d, (hlt hd).2⟩ hb hc hd
      (mt Fin.mk.inj hbc) (mt Fin.mk.inj hbd) (mt Fin.mk.inj hcd)

/-! ### Soundness and completeness -/

private theorem check_iff (i : GraphColoringInstance) (c : List ℕ) : check (i, c) = true ↔
    WellFormed i ∧ (∀ x ∈ c, x < i.2.2) ∧
      ∀ e ∈ i.2.1, color i.2.1 c e.1 ≠ color i.2.1 c e.2 := by
  simp only [check, Bool.and_eq_true, Bool.not_iff_not, decide_eq_true_eq, List.all_eq_true,
    List.dedup_eq_self, and_assoc]
  constructor
  · rintro ⟨hE, hE', hK, hA, hc⟩
    exact ⟨⟨⟨hE, hE'⟩, hK, (onePair_iff ⟨hE, hE'⟩).mp hA⟩, hc⟩
  · rintro ⟨⟨hw, hK, hG⟩, hc⟩
    exact ⟨hw.1, hw.2, hK, (onePair_iff hw).mpr hG, hc⟩

private theorem sound (i : GraphColoringInstance) (c : List ℕ) (h : check (i, c) = true) :
    WellFormed i ∧ GraphColoringFeasible i := by
  obtain ⟨hw, hK, hc⟩ := (check_iff i c).mp h
  have hlt (v : ℕ) : color i.2.1 c v < i.2.2 := by
    unfold color
    by_cases hv : ((arcs i.2.1).map Prod.fst).idxOf v < c.length
    · rw [List.getD_eq_getElem _ _ hv]
      exact hK _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (not_lt.mp hv)]
      exact hw.2.1
  exact ⟨hw, ⟨.mk (fun v => ⟨color i.2.1 c v, hlt v⟩) fun {u v} huv he =>
    huv.2.elim (fun h => hc _ h (Fin.mk.inj he)) fun h => hc _ h (Fin.mk.inj he).symm⟩⟩

-- A yes-instance `i` has an accepted certificate, with an encoding of length at most
-- `2 s (2 s + 1)`, where `s` is the length of the encoding of `i`.
private theorem complete (i : GraphColoringInstance) (h : WellFormed i ∧ GraphColoringFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (2 * Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, ⟨C⟩⟩ := h
  let f (v : ℕ) : ℕ := if h : v < i.1 then C ⟨v, h⟩ else 0
  have hf (v : ℕ) : f v < i.2.2 := by
    unfold f
    split
    exacts [(C _).isLt, hw.2.1]
  have hc {v : ℕ} (hv : v ∈ (arcs i.2.1).map Prod.fst) :
      color i.2.1 (((arcs i.2.1).map Prod.fst).map f) v = f v := by
    have hl := List.idxOf_lt_length_of_mem hv
    rw [color, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
      List.getElem_idxOf]
  refine ⟨((arcs i.2.1).map Prod.fst).map f,
    (check_iff _ _).mpr ⟨hw, fun x hx => ?_, fun e he => ?_⟩, ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    exact hf v
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.1.2 e he
    rw [hc (List.mem_map.mpr ⟨_, mem_arcs.mpr (.inl he), rfl⟩),
      hc (List.mem_map.mpr ⟨_, mem_arcs.mpr (.inr he), rfl⟩)]
    simp only [f, h₁, h₂, ↓reduceDIte]
    exact fun hC => C.valid (v := ⟨e.1, h₁⟩) (w := ⟨e.2, h₂⟩)
      ⟨fun h => h₃ (Fin.mk.inj h), .inl he⟩ (Fin.ext hC)
  · have hb := PolyRaw.length_encode_list_le (((arcs i.2.1).map Prod.fst).map f)
      (bitEncode i).length fun x hx => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact (PolyRaw.length_encode_nat_mono (hf v).le).trans
          ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have he := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    refine hb.trans ?_
    simp only [arcs, List.length_map, List.length_append, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by omega)

/-- **GRAPH K-COLORABILITY on `(K_4, claw, diamond)`-free graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem coloringK4ClawDiamondFree_mem_NP :
    coloringK4ClawDiamondFreeDec ∈ Cslib.Complexity.NP := by
  open FrameLoop in
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn)) (polyCanonical_list cn)
    (polyDecodable_list dn) (P := fun i => WellFormed i ∧ GraphColoringFeasible i)
    (fun x => ?_) polyCheck sound _ complete
  cases h : bitDecode (α := GraphColoringInstance) x <;> simp [coloringK4ClawDiamondFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ColoringK4ClawDiamondFree
