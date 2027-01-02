/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import MathlibExt.Combinatorics.SimpleGraph.PlanarFanSweep
import CSLibExt.Algorithms.Lean.Selection.HireAssistantExpected
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# A polynomial-time planarity certificate for edge lists

For any vertex count `n` and edge list `es`, acceptance implies planarity of `edgeGraph n es`.
Conversely, if this graph is planar, there is an accepted certificate of at most
`n * (6 * n + 3)` bits. The checker scans the list of rank pairs, one per vertex, and runs
in polynomial time in the raw encodings of the vertex count, edge list, and certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarFanCheck

open SimpleGraph PlanarFan BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open HamiltonianCircuitRegular (linked linked_iff)
open Cslib.Algorithms.Lean.TimeM (zipIdx_ofFn)

/-- The two ranks of a vertex together with its index in the certificate. -/
abbrev Row := (ℕ × ℕ) × ℕ

/-- If the indices of `c, b` and of `v, a` are adjacent in `es`, the times satisfy
`t c < t v`, `t v < t a`, and `t v < t b`, and `a` and `b` have distinct indices, check that
`q a < q b` if and only if `q v < q b` for the positions `q`. Otherwise return `true`. -/
def block (es : List (ℕ × ℕ)) (c b v a : Row) : Bool :=
  linked es c.2 b.2 ⇨ linked es v.2 a.2 ⇨
  decide (c.1.1 < v.1.1) ⇨ decide (v.1.1 < a.1.1) ⇨
  decide (v.1.1 < b.1.1) ⇨ (!decide (a.2 = b.2)) ⇨
    (decide (a.1.2 < b.1.2) == decide (v.1.2 < b.1.2))

/-- Check that any two rows with equal times or equal positions have equal indices, and
that `block` holds for every ordered quadruple of rows. This does not require a unique row
per index. -/
def verify (es : List (ℕ × ℕ)) (rows : List Row) : Bool :=
  (rows.all fun a => rows.all fun b => decide (a.1.1 = b.1.1) ⇨ decide (a.2 = b.2)) &&
  (rows.all fun a => rows.all fun b => decide (a.1.2 = b.1.2) ⇨ decide (a.2 = b.2)) &&
  (rows.all fun c => rows.all fun b => rows.all fun v => rows.all fun a => block es c b v a)

/-- Check two vertex orders on the graph with `n` vertices and edge list `es`. The entries
of `cert` give time and position, in order of vertex number. -/
def check (n : ℕ) (es cert : List (ℕ × ℕ)) : Bool :=
  decide (cert.length = n) && verify es cert.zipIdx

private lemma all_rows {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).all p = true ↔ ∀ i, p (f i) = true := by
  simp [List.all_eq_true, List.mem_ofFn]

private lemma ofFn_iff {n : ℕ} (es : List (ℕ × ℕ)) (f : Fin n → ℕ × ℕ) :
    check n es (List.ofFn f) = true ↔ Orders (edgeGraph n es) (fun a => (f a).1)
      (fun a => (f a).2) := by
  have he' (a b : Fin n) : a.val = b.val ↔ a = b := Fin.ext_iff.symm
  have eq (a b c : ℕ) : (decide (a < b) == decide (c < b)) = true ↔ (a < b ↔ c < b) := by
    rw [beq_iff_eq, Bool.eq_iff_iff]; simp
  have le (x y : Bool) : (x ⇨ y) = true ↔ x ≤ y := himp_eq_top_iff
  have adj := linked_iff (i := (n, es))
  dsimp only [HamiltonianCycleUndirected.Graph] at adj
  simp only [check, zipIdx_ofFn, List.length_ofFn, decide_true, Bool.true_and, verify,
    Bool.and_eq_true, all_rows, block, le, Bool.le_iff_imp, adj, eq,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, he']
  exact ⟨fun ⟨⟨ht, hq⟩, hb⟩ => ⟨fun a b => ht a b, fun a b => hq a b,
    fun c b v a => hb c b v a⟩, fun h => ⟨⟨fun _ _ e => h.time e, fun _ _ e => h.pos e⟩,
      fun _ _ _ _ e e' => h.block e e'⟩⟩

/-- Every accepted certificate gives a straight-line drawing of the graph of the edge list. -/
theorem sound {n : ℕ} {es cert : List (ℕ × ℕ)} (h : check n es cert = true) :
    (edgeGraph n es).IsPlanar := by
  have he := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  subst n
  exact ((ofFn_iff es cert.get).mp (by rwa [List.ofFn_get])).visibleOrder.planar

/-- Every planar graph on `Fin n` given by an edge list admits a certificate of at most
`n * (6 * n + 3)` bits. -/
theorem complete {n : ℕ} {es : List (ℕ × ℕ)} (h : (edgeGraph n es).IsPlanar) :
    ∃ cert, check n es cert = true ∧ (bitEncode cert).length ≤ n * (6 * n + 3) := by
  obtain ⟨t, q, ho, hb⟩ := (isPlanar_iff_fanOrders _).mp h
  simp only [Fintype.card_fin] at hb
  let f := fun a => (t a, q a)
  refine ⟨List.ofFn f, (ofFn_iff es f).mpr ho, ?_⟩
  have size := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.encodeList_bound
    n (List.ofFn f) (by
      intro a ha
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      exact ⟨(hb v).1.le, (hb v).2.le⟩)
  simpa only [List.length_ofFn] using size

section Polynomial

variable {α : Type} [BitstringEncoding α]

/-- On a bitstring-encoded domain, if the edge list and both vertex numbers are raw
polynomial-time maps, then so is their undirected adjacency test `linked`. -/
theorem polyAdjacent {es : α → List (ℕ × ℕ)} {a b : α → ℕ} (he : PolyRaw es)
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw fun x => linked (es x) (a x) (b x) := by
  have h := (ha.decide_eq hb).not_comp.and_comp
    (((ha.pair hb).decide_mem he).or_comp ((hb.pair ha).decide_mem he))
  exact h.congr fun x => by simp [linked]

private theorem polyBlock {es : α → List (ℕ × ℕ)} {c b v a : α → Row} (he : PolyRaw es)
    (hc : PolyRaw c) (hb : PolyRaw b) (hv : PolyRaw v) (ha : PolyRaw a) :
    PolyRaw fun x => block (es x) (c x) (b x) (v x) (a x) := by
  open PolyRaw in
    have tc := (hc.comp fst).comp fst
    have tb := (hb.comp fst).comp fst
    have tv := (hv.comp fst).comp fst
    have ta := (ha.comp fst).comp fst
    have pb := (hb.comp fst).comp snd
    have pv := (hv.comp fst).comp snd
    have pa := (ha.comp fst).comp snd
    have ne := (((ha.comp snd).pair (hb.comp snd)).comp natEq).ite (const false) (const true)
    unfold block
    refine boolOp (· ⇨ ·) (polyAdjacent he (hc.comp snd) (hb.comp snd)) ?_
    refine boolOp (· ⇨ ·) (polyAdjacent he (hv.comp snd) (ha.comp snd)) ?_
    refine boolOp (· ⇨ ·) ((tc.pair tv).comp natLt) ?_
    refine boolOp (· ⇨ ·) ((tv.pair ta).comp natLt) ?_
    refine boolOp (· ⇨ ·) ((tv.pair tb).comp natLt) ?_
    refine boolOp (· ⇨ ·) (ne.congr fun x => by simp) ?_
    exact boolOp (· == ·) ((pa.pair pb).comp natLt) ((pv.pair pb).comp natLt)

/-- On a bitstring-encoded domain, if the vertex count, edge list, and certificate are
raw polynomial-time maps, then applying the fan checker to them is raw polynomial-time. -/
theorem polyCheck {n : α → ℕ} {es cert : α → List (ℕ × ℕ)}
    (hn : PolyRaw n) (he : PolyRaw es) (hc : PolyRaw cert) :
    PolyRaw fun x => check (n x) (es x) (cert x) := by
  open PolyRaw in
    have rows := hc.comp zipIdx
    unfold check verify
    refine boolOp Bool.and (((hc.comp length).pair hn).comp natEq) ?_
    refine boolOp Bool.and (boolOp Bool.and ?_ ?_) ?_
    · apply all_comp rows
      apply all_comp (fst.comp rows)
      have a := (fst.comp snd : PolyRaw (fun z : (α × Row) × Row => z.1.2))
      have b := (snd : PolyRaw (fun z : (α × Row) × Row => z.2))
      exact boolOp (· ⇨ ·) ((((a.comp fst).comp fst).pair ((b.comp fst).comp fst)).comp natEq)
        (((a.comp snd).pair (b.comp snd)).comp natEq)
    · apply all_comp rows
      apply all_comp (fst.comp rows)
      have a := (fst.comp snd : PolyRaw (fun z : (α × Row) × Row => z.1.2))
      have b := (snd : PolyRaw (fun z : (α × Row) × Row => z.2))
      exact boolOp (· ⇨ ·) ((((a.comp fst).comp snd).pair ((b.comp fst).comp snd)).comp natEq)
        (((a.comp snd).pair (b.comp snd)).comp natEq)
    · apply all_comp rows
      apply all_comp (fst.comp rows)
      apply all_comp (fst.comp (fst.comp rows))
      apply all_comp (fst.comp (fst.comp (fst.comp rows)))
      exact polyBlock (fst.comp (fst.comp (fst.comp (fst.comp he))))
        (fst.comp (fst.comp (fst.comp snd))) (fst.comp (fst.comp snd)) (fst.comp snd) snd

end Polynomial

end MetaMathlibExt.Complexity.NPComplete.PlanarFanCheck
