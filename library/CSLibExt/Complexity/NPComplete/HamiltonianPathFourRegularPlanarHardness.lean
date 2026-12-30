/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanarHamiltonianPathFourRegularPlanarMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness
import CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal.Path
import CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar.Internal.Tour
import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# SAT reduces to HAMILTONIAN PATH on 4-regular planar graphs

HAMILTONIAN PATH on 4-regular planar graphs asks whether a finite simple planar graph in which every
vertex has degree 4 has a Hamiltonian path, whose ends are not specified.

The reduction of SAT to HAMILTONIAN CIRCUIT on cubic planar bipartite graphs, in
`HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness`, sends every bit string to a cubic
planar graph or, for some no-instances, to a graph without edges. We expand the cubic graph
(`Internal.root`): every vertex becomes a triangle, and one edge of one triangle is replaced by a
path with a pendant block at each of its two inner vertices. The reduction returns the line graph of
the expanded graph, which `ChromaticNumberLineGraphs.linePairs` writes down.

This line graph is 4-regular and planar (`Internal.IsRoot.regular`, `Internal.IsRoot.planar`), and
it has a Hamiltonian path exactly when the cubic graph has a Hamiltonian circuit
(`Internal.IsRoot.hamiltonian_of_path`, `Internal.IsRoot.path_of_hamiltonian`).

Source:
C. Picouleau, "Complexity of the hamiltonian cycle in regular graph problem", Theoretical
Computer Science 131 (1994), 463-473, doi:10.1016/0304-3975(94)90185-6 ("When the k-regular
graph is planar, deciding whether the graph has a hamiltonian cycle (or path) was proved
NP-complete for k = 3 and polynomial for k ≥ 6. We prove that for k = 4 and k = 5 the problem
is NP-complete");
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH (the parent problem).
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar

open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding
open ChromaticNumberLineGraphs (linePairs linePairs_adj linePairs_wellFormed polyRaw_linePairs)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible)
open LineGraphHamiltonianPath (ShareEndpoint)
open Internal

variable {n : ℕ} {es : List (ℕ × ℕ)}

-- The line graph of the expanded graph. A graph without edges is sent to a malformed instance.
private def toInstance (i : ℕ × List (ℕ × ℕ)) : HamiltonianPathUndirectedInstance :=
  if decide (i.2.length = 0) then (0, []) else ((root i.2).length, linePairs (root i.2))

private theorem polyRaw_toInstance : PolyRaw toInstance := by
  have h₁ : PolyRaw fun es : List (ℕ × ℕ) =>
      es.map (fun e => (e.1, e.1)) ++ es.map (fun e => (e.2, e.2)) := by fun_prop
  replace h₁ : PolyRaw triangles := h₁.comp polyRaw_linePairs
  have h₂ : PolyRaw root := by
    unfold root gadget
    fun_prop
  have h₃ : PolyRaw fun i : ℕ × List (ℕ × ℕ) => root i.2 := PolyRaw.snd.comp h₂
  exact .ite (by fun_prop) (.const _) ((h₃.comp .length).pair (h₃.comp polyRaw_linePairs))

private theorem feasible_iff (r : List (ℕ × ℕ)) :
    HamiltonianPathUndirectedFeasible (r.length, linePairs r) ↔
      ∃ l : List (ℕ × ℕ), l.Perm r ∧ l.IsChain ShareEndpoint := by
  have h : HamiltonianPathUndirected.Graph (r.length, linePairs r) =
      HamiltonianPathUndirected.Graph (LineGraphHamiltonianPath.toLineGraphInstance (0, r)) := by
    ext a b
    exact (linePairs_adj _ a b).trans (LineGraphHamiltonianPath.line_adj_iff (0, r) a b).symm
  rw [← LineGraphHamiltonianPath.feasible_iff (0, r), HamiltonianPathUndirectedFeasible, h]
  rfl

-- A cubic planar graph is sent to a yes-instance exactly when it is Hamiltonian.
open Classical in
private theorem dec_iff (hw : Simple n es) (hn : 0 < n)
    (h3 : (edgeGraph n es).IsRegularOfDegree 3) (hp : (edgeGraph n es).IsPlanar) :
    hamiltonianPathFourRegularPlanarDec (bitEncode (toInstance (n, es))) = true ↔
      (edgeGraph n es).IsHamiltonian := by
  obtain ⟨u, hu⟩ := exists_darts hw h3
  have hl : 0 < es.length := by
    have := hu.lt ⟨0, hn⟩ 0
    omega
  obtain ⟨a, b, hr⟩ := isRoot_root hw hu hl
  have h : toInstance (n, es) = ((root es).length, linePairs (root es)) := by
    simp [toInstance, hl.ne']
  have hw' : WellFormed ((root es).length, linePairs (root es)) :=
    ⟨⟨by simp [root, gadget], linePairs_wellFormed _ 0⟩, hr.planar hw h3 hp, hr.regular hw h3⟩
  simp only [h, hamiltonianPathFourRegularPlanarDec, bitDecode_bitEncode, decide_eq_true_eq, hw',
    true_and, feasible_iff]
  exact ⟨fun ⟨_, h₁, h₂⟩ => hr.hamiltonian_of_path hw h3 h₁ h₂, hr.path_of_hamiltonian hw h3⟩

/-- **SAT reduces to HAMILTONIAN PATH on 4-regular planar graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Picouleau (1994). -/
public theorem satDec_polyManyOneRed_hamiltonianPathFourRegularPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianPathFourRegularPlanarDec := by
  obtain ⟨F, hF, h⟩ :=
    HamiltonianCircuitCubicPlanarBipartiteBiconnected.exists_polyRaw_satDec_iff_isHamiltonian
  refine ⟨_, ((hF.comp polyRaw_toInstance).comp ⟨bitEncode,
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩).isPolyTime,
    fun x => ?_⟩
  rcases h x with ⟨hx, hF⟩ | ⟨hw, -, h3, hp, -, hx⟩
  · simp [hx, hF, toInstance, hamiltonianPathFourRegularPlanarDec, WellFormed,
      HamiltonianPathUndirected.WellFormed]
  · rw [Bool.eq_iff_iff, hx]
    exact (dec_iff hw.2 hw.1 h3 hp).symm

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar
