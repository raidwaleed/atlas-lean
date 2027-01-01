/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.EdgeGadgetHamiltonian
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.Reduction
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegularHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-!
# Tests for the reduction from SAT to HAMILTONIAN CIRCUIT on planar regular graphs

The first test runs a single reduction on formulas. The others check its parts on small inputs: the
instance for a list of sets, the graph of a matrix, the pieces, gadgets on an edge, and the
criterion for planarity.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitPlanarRegularHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open HamiltonianCircuitPlanarRegular HamiltonianCircuitPlanarRegular.Internal
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance)
open ExactHittingSet (ExactHittingSetFeasible)

/-! ### The reduction -/

-- The empty formula and `x₀ ∨ ¬x₀` are satisfiable. The empty clause and `x₀ ∧ ¬x₀` are not, and
-- the empty bit string encodes no formula.
example (k : ℕ) (hk : k = 4 ∨ k = 5) : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianCircuitPlanarRegularDec k (f (encodeCNF [])) = true ∧
    hamiltonianCircuitPlanarRegularDec k (f (encodeCNF [[(0, true), (0, false)]])) = true ∧
    hamiltonianCircuitPlanarRegularDec k (f (encodeCNF [[]])) = false ∧
    hamiltonianCircuitPlanarRegularDec k (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    hamiltonianCircuitPlanarRegularDec k (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hamiltonianCircuitPlanarRegular k hk
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · exact Bool.eq_false_iff.mpr fun hs => by simpa [CNFSat] using (satDec_encodeCNF _).mp hs
  · exact Bool.eq_false_iff.mpr fun hs => by simpa [CNFSat] using (satDec_encodeCNF _).mp hs
  · exact satDec_of_decodeCNF_eq_none rfl

private theorem dec_thickOf {k : ℕ} (hk : k = 4 ∨ k = 5) {r : ℕ} {L : List (List ℕ)}
    (hw : ExactHittingSet.WellFormed (r, L)) :
    hamiltonianCircuitPlanarRegularDec k (bitEncode (thickOf k L)) = true ↔
      ExactHittingSetFeasible (r, L) := by
  simp [hamiltonianCircuitPlanarRegularDec, wellFormed_thickOf hk, feasible_thickOf_iff hk _ hw]

-- The sets {0, 1} and {1, 2} have the exact hitting set {1}.
example {k : ℕ} (hk : k = 4 ∨ k = 5) :
    hamiltonianCircuitPlanarRegularDec k (bitEncode (thickOf k [[0, 1], [1, 2]])) = true :=
  (dec_thickOf hk (r := 3) (by unfold ExactHittingSet.WellFormed; decide)).mpr
    ⟨{1}, by decide, by decide⟩

-- The empty set contains no element.
example {k : ℕ} (hk : k = 4 ∨ k = 5) :
    hamiltonianCircuitPlanarRegularDec k (bitEncode (thickOf k [[]])) = false := by
  rw [Bool.eq_false_iff, ne_eq,
    dec_thickOf hk (r := 0) (by unfold ExactHittingSet.WellFormed; decide)]
  rintro ⟨W, -, h⟩
  simpa using h [] (by simp)

-- Any two of these sets have an exact hitting set, but not all three.
example {k : ℕ} (hk : k = 4 ∨ k = 5) :
    hamiltonianCircuitPlanarRegularDec k (bitEncode (thickOf k [[0, 1], [1, 2], [0, 2]])) =
      false := by
  rw [Bool.eq_false_iff, ne_eq,
    dec_thickOf hk (r := 3) (by unfold ExactHittingSet.WellFormed; decide)]
  rintro ⟨W, -, h⟩
  have h₁ := h [0, 1] (by simp)
  have h₂ := h [1, 2] (by simp)
  have h₃ := h [0, 2] (by simp)
  by_cases w₀ : 0 ∈ W <;> by_cases w₁ : 1 ∈ W <;> by_cases w₂ : 2 ∈ W <;>
    simp [w₀, w₁, w₂] at h₁ h₂ h₃

-- An instance without vertices is rejected.
example (k : ℕ) : hamiltonianCircuitPlanarRegularDec k
    (bitEncode ((0, []) : HamiltonianCycleUndirectedInstance)) = false := by
  have h : ¬WellFormed k (0, []) := fun h => absurd h.1.1 (lt_irrefl 0)
  simp [hamiltonianCircuitPlanarRegularDec, h]

-- Without sets there is one track. It has 26 vertices and 29 edges, and 23 of them get a piece.
example : (thickOf 4 []).1 = 26 + 23 * 5 := by decide +kernel

-- A set with an element twice is refused, and so is one with an element that is too large.
example : (valid (3, [[0, 1], [2]]), valid (3, [[0, 0]]), valid (3, [[3]])) =
    (true, false, false) := by decide

/-! ### The graph of a matrix -/

open MatrixGraph in
-- The first cell has all 30 kinds; the last row lacks `y0, …, y3` and the other cells the ends.
example : (verts 1 1).length = 30 + 26 ∧ (verts 1 2).length = 30 + 26 + 26 + 22 := by decide

open MatrixGraph MatrixGraph.Kind in
-- The neighbours in the first row, and below a true and a false entry of the matrix.
example : nbrs (fun _ _ => true) 1 1 (0, 0, a0) = [(0, 0, l0), (0, 0, x0), (0, 0, a1)] ∧
    nbrs (fun _ _ => true) 1 1 (1, 0, a4) = [(1, 0, a3), (1, 0, a5), (0, 0, b3)] ∧
    nbrs (fun _ _ => false) 1 1 (1, 0, a4) = [(1, 0, a3), (1, 0, a5)] := by decide

-- The columns of `[[5, 7], [7]]` are the entries `5, 7, 7`, and the last column is empty.
example : (List.range 2).map (fun i => (List.range 4).map (hit [[5, 7], [7]] i)) =
    [[true, true, true, false], [false, true, true, false]] := by decide

/-! ### The pieces -/

-- The cycle through 0, 1, 2 and 3. The even vertices are in the class `false`.
private def square (v : ℕ) : List ℕ := [(v + 1) % 4, (v + 3) % 4]
private def odd (v : ℕ) : Bool := decide (v % 2 = 1)

private theorem square_isTable : IsTable (· < 4) square odd where
  symm {u v} hu hv := by simp [square] at hv ⊢; omega
  color {u v} hv := by simp [square] at hv; simp [odd]; grind
  nodup u := by simp [square]; omega
  two_or_three _ := .inl ⟨_, _, rfl⟩

-- The piece for the edge from 0 to 1, for degree four and for degree five.
example : link 4 square odd 0 1 = [(0, 1, 1), (0, 1, 2)] ∧
    link 5 square odd 0 1 = [(0, 1, 1), (0, 1, 6), (0, 1, 7)] ∧
    link 5 square odd 1 0 = [(0, 1, 8), (0, 1, 11)] := by decide

-- The table of the new graph is symmetric, and all lists have the same length.
private def some₄ : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 0), (0, 1, 1), (0, 1, 3), (0, 1, 5), (2, 3, 2), (0, 3, 4)]
example : ∀ k ∈ [4, 5], ∀ x ∈ some₄, (thickNbrs k square odd x).length = k ∧
    ∀ y ∈ thickNbrs k square odd x, x ∈ thickNbrs k square odd y := by decide

example (x) : ((square_isTable.thick 5).neighborSet x).ncard = 5 :=
  square_isTable.thick_ncard (.inr rfl) x

-- A single edge is not a table, because its ends have degree one.
example : ¬IsTable (· < 2) (fun v => [1 - v]) odd := fun h => by
  rcases h.two_or_three (show 0 < 2 by decide) with ⟨a, b, h⟩ | ⟨a, b, c, h, -⟩ <;> simp at h

/-! ### Gadgets on an edge -/

open SimpleGraph

-- A path with two vertices, from the first end to the second one, put between the vertices 0 and 1
-- of a graph on three vertices.
private def path : Gadget := ⟨2, fun i j => i + 1 = j, fun i => i = 0, fun i => i = 1⟩
private abbrev withPath (K : SimpleGraph (Fin 3)) :
    SimpleGraph (Fin 3 ⊕ Σ _ : Unit, Fin path.size) :=
  addGadgets K (fun _ => 0) (fun _ => 1) fun _ => path

private theorem withPath_iff (K : SimpleGraph (Fin 3)) : (withPath K).IsHamiltonian ↔
    ∃ H : SimpleGraph (Fin 3), H.Connected ∧ (∀ v, (H.neighborSet v).ncard = 2) ∧
      (∀ _ : Unit, H.Adj 0 1) ∧
        ∀ u v, H.Adj u v → K.Adj u v ∨ ∃ _ : Unit, u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 :=
  isHamiltonian_addGadgets_iff (by simp) (fun _ _ _ => rfl) (by simp) (by simp [path])
    (fun _ i _ => rfl) (fun _ => rfl) fun _ => rfl

-- With the other two edges of the triangle there is a cycle of length five.
example : (withPath (fromEdgeSet {s(1, 2), s(2, 0)})).IsHamiltonian := by
  refine (withPath_iff _).mpr ⟨⊤, connected_top, fun v => ?_, by simp, ?_⟩
  · rw [show (⊤ : SimpleGraph (Fin 3)).neighborSet v = {v}ᶜ by ext w; simp [eq_comm],
      Set.ncard_compl, Set.ncard_singleton]
    simp
  · simp only [fromEdgeSet_adj]
    decide

-- Without one of them there is none, although the path can still be traversed.
example : ¬(withPath (fromEdgeSet {s(1, 2)})).IsHamiltonian := by
  rw [withPath_iff]
  rintro ⟨H, -, h2, -, hK⟩
  have : H.neighborSet 2 ⊆ {1} := fun w hw => by
    have := hK 2 w hw
    simp only [fromEdgeSet_adj] at this
    revert this
    clear hw
    revert w
    decide
  have := Set.ncard_le_ncard this
  rw [h2, Set.ncard_singleton] at this
  omega

/-! ### Planarity -/

-- `K₄`: the vertices `2` and `3` are in the middle column, above the edge between `0` and `1`.
example : (⊤ : SimpleGraph (Fin 4)).IsPlanar :=
  let ⟨_, h⟩ := exists_isThreeOrder_of_columns ![0, 2, 1, 1] ![2, 2, 0, 1] (by decide) (by decide)
  h.isPlanar

-- `K₅` is not planar, so no three orders suit it.
example (r : Fin 3 → Fin 5 → ℕ) : ¬IsThreeOrder (⊤ : SimpleGraph (Fin 5)) r := fun h => by
  have := (IsPlanar.degree_sum_bounds _ h.isPlanar (by simp)).1
  simp at this

-- Both conditions matter: equal values do not order two vertices, and in this triangle `2` is above
-- `0` and `1` in different orders.
example : ¬IsThreeOrder (⊥ : SimpleGraph (Fin 2)) (fun _ _ => 0) := fun h => by
  simpa using h.incomparable (zero_ne_one : (0 : Fin 2) ≠ 1)
example : ¬IsThreeOrder (⊤ : SimpleGraph (Fin 3)) ![![2, 0, 1], ![0, 2, 1], ![0, 0, 0]] :=
  fun h => absurd (h.separated (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide))
    (by decide)

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitPlanarRegularHardness
