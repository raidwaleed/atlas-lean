/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NNIDistanceDefs
import Domains.Biology.Phylogenetics.NNILower
import Domains.Biology.Phylogenetics.NNIUpper
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# SAT reduces to NNI distance

B. DasGupta, X. He, T. Jiang, M. Li, J. Tromp and L. Zhang, *On computing the nearest neighbor
interchange distance*, DIMACS Series 55 (2000), 125–143, Theorem 1, doi:10.1090/dimacs/055/09.
This formalisation makes no claim of independence or priority.

## Proof outline

`graphInstance_correct` uses a loopless graph with both orientations of every edge and no
isolated vertices. Each arc occurrence gives one leaf. At every vertex a long string of private
leaves sits above the outgoing arc leaves in one tree, and in reverse order above the incoming
ones in the other (`NNIConstruction`). `TreeDistanceReduction` verifies the numbered trees from
block layouts. `NNIEncoding` identifies their clusters, looking from one extra root leaf.

* `NNIDistanceSplits` describes NNI by single exchanges of clusters. Along any path the
  exchanges that both discard an original cluster and install its final replacement in one
  change of position form a triangular matching (`triangular_of_nniDistanceAtMost`).
* `NNIStrings` bounds the size of such a matching on families of strings. `NNILower` applies
  the bound: an exchange between different arms can save at most one step per ordered pair
  of arms, and the arms with savings inside the arm form an independent set (`Input.lower`).
* In the other direction, `NNIRotations` turns reassociations into NNI paths. `NNISweep`
  handles reversal and compression along a spine. For an independent set, the chosen arms'
  incoming and outgoing arc leaves are all disjoint. Compressing the other strings frees the
  leaves needed to reverse each chosen arm in a single sweep (`NNIUpper`, `Input.upper`).

Finally `ofGraph_correct` uses the graph of vertex-colour choices of a padded 3-colouring
instance. `polyRaw_ofGraph` bounds the enumerations and verifies the map on canonical encodings.
The last step composes it with the SAT-to-colouring reduction and its encoding transducer.
-/

open MetaMathlibExt.Complexity.NPComplete.TreeDistance.Internal

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance

namespace Internal

private def scale (N M : ℕ) := (N + M + 1) ^ 2

private def width (N M : ℕ) := 20 * scale N M

private def budget (N M k : ℕ) := (2 * N - k) * width N M + 10 * scale N M

private def graphInstance (N : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : NNIDistanceInstance :=
  let B := width N E.length
  let m := rootIndex N E.length B
  (m + 1, data m (blocks N B E false), data m (blocks N B E true), budget N E.length k)

private theorem recover_size {N M k r : ℕ} (hk : k ≤ N)
    (h : 2 * (N * width N M) ≤ budget N M k + (r * width N M + N * N)) : k ≤ r := by
  by_contra! hlt
  have h1 : N * N ≤ scale N M := by
    rw [scale, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : 0 < scale N M := pow_pos (by omega) _
  have h3 := Nat.mul_le_mul_right (width N M) (show 2 * N - k + r + 1 ≤ 2 * N by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h3
  unfold budget at h
  have hw : width N M = 20 * scale N M := rfl
  omega

private theorem graphInstance_correct {N k : ℕ} {E : List (ℕ × ℕ)}
    (g : Input N E) (hk : k ≤ N) :
    (WellFormed (graphInstance N E k) ∧ NNIDistanceFeasible (graphInstance N E k)) ↔
      ∃ I : Finset ℕ, (∀ u ∈ I, u < N) ∧ k ≤ I.card ∧ ∀ e ∈ E, ¬ (e.1 ∈ I ∧ e.2 ∈ I) := by
  let B := width N E.length
  have hb : 0 < B := Nat.mul_pos (by decide) (pow_pos (by omega) _)
  have hp := g.layout B false
  have hq := g.layout B true
  constructor
  · rintro ⟨-, _, _, h⟩
    obtain ⟨I, hi, hind, hsize⟩ := g.lower rfl hb (hp.clusters hp.isPhyloTree)
      (hq.clusters hq.isPhyloTree) h
    exact ⟨I, hi, recover_size hk hsize, hind⟩
  · rintro ⟨I, hi, hsize, hind⟩
    refine ⟨⟨hp.isPhyloTree, hq.isPhyloTree⟩, hp.isPhyloTree, hq.isPhyloTree, ?_⟩
    have hl : (2 * N - I.card) * B + 10 * (N + E.length + 1) ^ 2 ≤ budget N E.length k :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hsize _)) _
    exact ((g.upper hb hi hind).mono hl).distance hp.onTaxa
      (hp.clusters hp.isPhyloTree) (hq.clusters hq.isPhyloTree)

-- Use both orientations of each edge of the common colour graph.
private theorem color_input {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Input (3 * n) (colorEdges n es ++ (colorEdges n es).map Prod.swap) := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact colorEdges_valid h e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    have hv := colorEdges_valid h f hf
    exact ⟨hv.2.1, hv.1, hv.2.2.symm⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_right _ (List.mem_map_of_mem he)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact List.mem_append_left _ hf
  · intro i hi
    have hu : i / 3 < n := by omega
    by_cases he : i = 3 * (i / 3) + 2
    · refine ⟨3 * (i / 3), List.mem_append_right _ (List.mem_map.mpr
        ⟨(3 * (i / 3), i), mem_colorEdges.mpr (Or.inl ⟨i / 3, hu, ?_⟩), rfl⟩)⟩
      exact Or.inr (Or.inl (Prod.ext rfl he))
    · refine ⟨3 * (i / 3) + 2, List.mem_append_left _
        (mem_colorEdges.mpr (Or.inl ⟨i / 3, hu, ?_⟩))⟩
      rcases (show i = 3 * (i / 3) ∨ i = 3 * (i / 3) + 1 by omega) with h' | h'
      · exact Or.inr (Or.inl (Prod.ext h' rfl))
      · exact Or.inr (Or.inr (Prod.ext h' rfl))

private theorem indep_sym {E : List (ℕ × ℕ)} (I : Finset ℕ) :
    (∀ e ∈ E ++ E.map Prod.swap, ¬ (e.1 ∈ I ∧ e.2 ∈ I)) ↔
      ∀ e ∈ E, ¬ (e.1 ∈ I ∧ e.2 ∈ I) := by
  constructor
  · exact fun h e he => h _ (List.mem_append_left _ he)
  · intro h e he
    rcases List.mem_append.mp he with he | he
    · exact h _ he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact fun hh => h f hf hh.symm

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natSub const singleton cons append listMap
  listFlatMap listFlatMapIdx ite nil natLt natEq)

variable {α : Type} [BitstringEncoding α]

variable {B S N M R K : α → ℕ} {E : α → List (ℕ × ℕ)}

private theorem polyRaw_blocks (hNr : PolyRaw fun a => List.range (N a)) (hE : PolyRaw E)
    (hB : PolyRaw B) (hBr : PolyRaw fun a => List.range (B a)) (d : Bool) :
    PolyRaw fun a => blocks (N a) (B a) (E a) d := by
  have hp : PolyRaw fun p : α × ℕ => ports (E p.1) d p.2 := by
    have he : PolyRaw fun p : (α × ℕ) × ((ℕ × ℕ) × ℕ) => endpoint d p.2.1 := by
      cases d
      · exact (snd.comp fst).comp fst
      · exact (snd.comp fst).comp snd
    have hc := (pair he (fst.comp snd)).comp natEq
    exact listFlatMapIdx (h := fun p : α × ℕ => E p.1)
      (f := fun (p : α × ℕ) (q : (ℕ × ℕ) × ℕ) =>
        if decide (endpoint d q.1 = p.2) then [1 + q.2] else []) (fst.comp hE)
      (ite hc (singleton (natAdd (const 1) (snd.comp snd))) nil)
  have hbase : PolyRaw fun p : α × ℕ => 1 + (E p.1).length + p.2 * B p.1 :=
    natAdd (natAdd (const 1) (fst.comp (hE.comp PolyRaw.length))) (natMul snd (fst.comp hB))
  have ht : PolyRaw fun p : α × ℕ => beads (E p.1).length (B p.1) p.2 :=
    listMap (f := fun (p : α × ℕ) j => 1 + (E p.1).length + p.2 * B p.1 + j) (fst.comp hBr)
      (natAdd (fst.comp hbase) snd)
  have hs : PolyRaw fun p : α × ℕ => strand (E p.1).length (B p.1) d p.2 := by
    cases d
    · exact ht
    · exact ht.comp PolyRaw.reverse
  exact listMap (f := fun a i => ports (E a) d i ++ strand (E a).length (B a) d i)
    hNr (append hp hs)

private theorem polyRaw_graphInstance (hN : PolyRaw N) (hE : PolyRaw E) (hk : PolyRaw K)
    (q : Polynomial ℕ) (hq : ∀ a, N a + (E a).length + 1 ≤ q.eval (bitEncode a).length) :
    PolyRaw fun a => graphInstance (N a) (E a) (K a) := by
  have hM := hE.comp PolyRaw.length
  have hD := natAdd (natAdd hN hM) (const 1)
  have hS : PolyRaw fun a => scale (N a) (E a).length :=
    (natMul hD hD).congr fun a => (pow_two _).symm
  have hB : PolyRaw fun a => width (N a) (E a).length := natMul (const 20) hS
  have hw (a : α) : width (N a) (E a).length ≤ 20 * q.eval (bitEncode a).length ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hq a) _)
  have hBr := PolyRaw.range hB (Polynomial.C 20 * q ^ 2) fun a => by
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] using hw a
  have hNr := PolyRaw.range hN q (fun a => by have := hq a; omega)
  have hm : PolyRaw fun a => rootIndex (N a) (E a).length (width (N a) (E a).length) :=
    natAdd (natAdd (const 1) hM) (natMul hN hB)
  have hmr := PolyRaw.range (natAdd hm (const 1)) (q + q * (Polynomial.C 20 * q ^ 2) + 1)
    (fun a => by
      have := hq a
      have := Nat.mul_le_mul (show N a ≤ q.eval (bitEncode a).length by omega) (hw a)
      simp only [rootIndex, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_one]
      omega)
  have ht (d : Bool) := pair (natMul (const 2) hm)
    (pair ((pair hm (polyRaw_blocks hNr hE hB hBr d)).comp polyRaw_treeEdges) hmr)
  have hK : PolyRaw fun a => budget (N a) (E a).length (K a) :=
    natAdd (natMul (natSub (natMul (const 2) hN) hk) hB) (natMul (const 10) hS)
  exact pair (natAdd hm (const 1)) (pair (ht false) (pair (ht true) hK))

end Poly

/-! ### The reduction -/

section Reduction

open MetaMathlibExt BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer

-- The instance made from a bit string `p.1`, whose length bounds the number of vertices, and a
-- graph `p.2`.
private def ofGraph (p : List Bool × GraphColoringInstance) : NNIDistanceInstance :=
  let n := 3 * p.1.length
  let E := colorEdges n p.2.2.1
  graphInstance (3 * n) (E ++ E.map Prod.swap) n

private theorem polyRaw_ofGraph : PolyRaw ofGraph := by
  obtain ⟨hn, hE, h1, h2⟩ := paddedColorData
  refine polyRaw_graphInstance (PolyRaw.natMul (PolyRaw.const 3) hn)
    (PolyRaw.append hE (PolyRaw.listMap (f := fun _ e => e.swap) hE
      (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.snd.comp PolyRaw.fst)))) hn
    (Polynomial.C 33 * Polynomial.X + 1) ?_
  intro p
  have := h1 p
  have := h2 p
  simp only [List.length_append, List.length_map, length_colorEdges, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  omega

private theorem ofGraph_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = nniDistanceDec (bitEncode (ofGraph (encodeE n es, target n es))) := by
  obtain ⟨hb'', hc⟩ := paddedColor_correct hb
  rw [Bool.eq_iff_iff, hc]
  simp only [nniDistanceDec, bitDecode_bitEncode, decide_eq_true_eq]
  set L := (encodeE n es).length
  have hi := (graphInstance_correct (k := 3 * L) (color_input hb'') (by omega)).symm
  simp only [indep_sym] at hi
  exact hi

end Reduction

end Internal

open Internal

/-- **SAT reduces to NNI DISTANCE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: DasGupta, He, Jiang, Li, Tromp and Zhang (2000), Theorem 1.
-/
public theorem satDec_polyManyOneRed_nniDistance :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec nniDistanceDec := by
  exact viaColor polyRaw_ofGraph ofGraph_correct

end MetaMathlibExt.Complexity.NPComplete.NNIDistance
