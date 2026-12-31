/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CLIQUE in ray intersection graphs is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE;
S. Cabello, J. Cardinal and S. Langerman, "The clique problem in ray intersection graphs",
Discrete & Computational Geometry 50(3) (2013), 771-783, doi:10.1007/s00454-013-9538-5
(arXiv:1111.5986), Lemma 2.8 and Theorem 2.10.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import CSLibExt.Complexity.NPComplete.RayIntersectionCliqueDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique

/-!
# Clique in a family of open rays

INSTANCE: a finite set of rays (half-lines) in the plane, each given by integer
coordinates, and a positive integer `K` at most the number of rays. QUESTION: does the
intersection graph of the rays (one vertex per ray, two rays adjacent when they share a point)
contain a clique of size `K` or more, i.e. are there `K` rays that pairwise intersect?

The input gives integer origins and directions as differences of naturals. Distinctness is
about the point sets, not the chosen representations. The origin is excluded for every
nonzero direction. Invalid encodings and malformed instances are rejected.

This is Garey and Johnson's [GT19] CLIQUE restricted to ray intersection graphs, where the input
consists of the rays and not just of the graph. [GT19] itself takes any graph `G = (V, E)` with a
positive integer `K ≤ |V|` and asks for at least `K` vertices of `G` that are pairwise adjacent.
Cabello, Cardinal and Langerman (2013), Theorem 2.10, prove that it is NP-hard to compute a largest
clique of a ray intersection graph, also if one is given the rays themselves. Their Lemma 2.8
constructs the rays in polynomial time, with integers as coordinates. Membership in NP is not
stated there; it is the standard certificate argument: `K` pairwise intersecting rays are a
certificate, and whether two rays with integer data meet is decided by exact rational arithmetic on
a `2 × 2` linear system.

A ray is given by its origin `(x, y)` and a nonzero direction `(d, e)`, all integers, each encoded
as a pair `(p, q)` of naturals standing for `p - q`. Rays are open, as in the source (Section 1):
the origin is not a point of the ray. So a ray is the point set
`{(x + t d, y + t e) : t ∈ ℝ, t > 0}` of `ℝ × ℝ`. The family is a set of rays, given as a list
whose entries are pairwise distinct as point sets (two encodings of one ray, such as directions
`(1, 0)` and `(2, 0)` from the same origin, may not both occur); one vertex per entry.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`.

`rayIntersectionClique_npComplete` in
`CSLibExt.Complexity.NPComplete.RayIntersectionCliqueComplete` proves that the problem is
NP-complete, in the same form as the results under `CSLibExt.Computability.Complexity.Karp`:
membership in `MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one reduction from
every language in `NP` (`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- A ray: origin `(x, y)` and direction `(d, e)`, each integer encoded as a pair of naturals
standing for their difference. -/
abbrev Ray := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))

/-- An instance: the rays and the bound `K`. -/
abbrev RayIntersectionCliqueInstance := List Ray × ℕ

/-- The point set of the open ray with origin `(x, y)` and direction `(d, e)`:
`{(x + t d, y + t e) : t > 0}`. For a nonzero direction the origin is excluded; for the direction
`(0, 0)` it is the single point `(x, y)` (`WellFormed` requires nonzero directions). -/
def rayPoints (ρ : Ray) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, 0 < t ∧
    p = ((toInt ρ.1.1 : ℝ) + t * (toInt ρ.2.1 : ℝ), (toInt ρ.1.2 : ℝ) + t * (toInt ρ.2.2 : ℝ))}

/-- The intersection graph of the rays: one vertex per list entry, two distinct entries adjacent
when their rays share a point. -/
def Graph (i : RayIntersectionCliqueInstance) : SimpleGraph (Fin i.1.length) :=
  SimpleGraph.fromRel fun a b => (rayPoints (i.1.get a) ∩ rayPoints (i.1.get b)).Nonempty

/-- Well-formedness of an instance: every direction is nonzero, the rays are pairwise distinct
as point sets (a set of rays), and `0 < K ≤` the number of rays. -/
def WellFormed (i : RayIntersectionCliqueInstance) : Prop :=
  (∀ ρ ∈ i.1, toInt ρ.2.1 ≠ 0 ∨ toInt ρ.2.2 ≠ 0) ∧ (i.1.map rayPoints).Nodup ∧ 0 < i.2 ∧
    i.2 ≤ i.1.length

/-- The intersection graph has a clique of size `K` or more. -/
def RayIntersectionCliqueFeasible (i : RayIntersectionCliqueInstance) : Prop :=
  ∃ S : Finset (Fin i.1.length), i.2 ≤ S.card ∧ (Graph i).IsClique (S : Set (Fin i.1.length))

open Classical in
/-- CLIQUE in ray intersection graphs as a decision problem over bitstrings. -/
noncomputable def rayIntersectionCliqueDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := RayIntersectionCliqueInstance) x with
  | some i => decide (WellFormed i ∧ RayIntersectionCliqueFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique
