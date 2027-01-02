/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Graph
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy
import MathlibExt.Topology.CWComplex.CellularCompactHomotopies
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Components of the one-skeleton of a CW complex

Paths between vertices in a classical Hausdorff CW complex detect precisely the finite walks
of its one-skeleton graph. Higher cells neither merge components nor create new ones.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  pp. 5–7 and Appendix, Exercise 3, p. 529. Page numbers here are those of that edition.
-/

public noncomputable section

open Set Metric Topology

namespace Topology.CWComplex.OneSkeletonGraph

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
local notation:max "Sk " n:max => (skeleton C ((n : ℕ) : ℕ∞) : Set X)

private abbrev point (v : cell C 0) : X := map 0 v ![]

omit [T2Space X] in
private theorem disk_connected (n : ℕ) (j : cell C n) : IsPathConnected (closedCell n j) :=
  ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
    ⟨0, mem_closedBall_self zero_le_one⟩).image' (RelCWComplex.continuousOn n j)

-- Every point in a skeleton can reach a vertex without leaving that same skeleton.
private theorem anchor (n : ℕ) {x : X} (hx : x ∈ Sk n) :
    ∃ v : cell C 0, JoinedIn (Sk n) x (point C v) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨m, hm, i, hi⟩ := CWComplex.mem_skeleton_iff.mp hx
    obtain rfl : m = 0 := by exact_mod_cast (show (m : ℕ∞) = 0 from le_antisymm hm bot_le)
    rw [openCell_zero_eq_singleton] at hi
    obtain rfl := mem_singleton_iff.mp hi
    exact ⟨i, JoinedIn.refl hx⟩
  | succ n ih =>
    have sub : Sk n ⊆ Sk (n + 1) := skeleton_mono (by exact_mod_cast n.le_succ)
    simp only [Nat.cast_add, Nat.cast_one] at hx
    rw [← RelCWComplex.skeleton_union_iUnion_closedCell_eq_skeleton_succ] at hx
    rcases hx with ho | he
    · obtain ⟨v, hv⟩ := ih ho; exact ⟨v, hv.mono sub⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp he
      obtain ⟨z, hz⟩ := RelCWComplex.nonempty_cellFrontier (by omega) i
      obtain ⟨v, hv⟩ := ih (cellFrontier_subset_skeleton n i hz)
      have path := (disk_connected C _ i).joinedIn x hi z (cellFrontier_subset_closedCell _ i hz)
      exact ⟨v, (path.mono (closedCell_subset_skeleton _ i)).trans (hv.mono sub)⟩

private theorem vertex_mem (v : cell C 0) (n : ℕ := 1) : point C v ∈ Sk n := by
  apply skeleton_mono (C := C) (show (0 : ℕ∞) ≤ n from bot_le)
  apply closedCell_subset_skeleton 0 v; rw [closedCell_zero_eq_singleton]; rfl

-- Regard a zero-cell as a point of the carrier.
def vertexPoint (v : cell C 0) : C := ⟨point C v, (skeleton C 1).subset_complex (vertex_mem C v)⟩

@[simp] theorem vertexPoint_val (v : cell C 0) : (vertexPoint C v).val = map 0 v ![] := by
  unfold vertexPoint; rfl

private abbrev G := (OneSkeletonGraph C).toSimpleGraph
private abbrev vertex (v : cell C 0) : (OneSkeletonGraph C).vertexSet := ⟨v, trivial⟩

private theorem edge_path {u v : cell C 0} (h : (OneSkeletonGraph C).Adj u v) :
    JoinedIn (Sk 1) (point C u) (point C v) := by
  obtain ⟨e, he⟩ := h
  have ends := (isLink_iff_pair e u v).mp he
  have hit (p : X) (hp : p ∈ ({point C u, point C v} : Set X)) : p ∈ closedCell 1 e :=
    cellFrontier_subset_closedCell _ e (ends ▸ hp)
  exact ((disk_connected C 1 e).joinedIn _ (hit _ (by simp)) _ (hit _ (by simp))).mono
    (closedCell_subset_skeleton 1 e)

private theorem walk_path {a b : (OneSkeletonGraph C).vertexSet} (p : (G C).Reachable a b) :
    JoinedIn (Sk 1) (point C a.val) (point C b.val) := by
  obtain ⟨w⟩ := p
  induction w with
  | nil => exact JoinedIn.refl (vertex_mem C _)
  | cons h _ ih => exact (edge_path C h.2).trans ih

-- A continuous two-colouring cannot tell apart two points joined by a path.
private theorem joined_colour {Z : Type*} [TopologicalSpace Z] {f : Z → Bool} (hf : Continuous f)
    {x y : Z} (h : Joined x y) : f x = f y := by
  obtain ⟨p⟩ := h.map hf
  exact p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace 0 1).trans p.target)

-- Each skeleton has a continuous two-colouring that is true at exactly the vertices reachable
-- from `a`. Boundary values on each new cell are constant, so constant disk maps extend it.
private theorem exists_colour (a : (OneSkeletonGraph C).vertexSet) (n : ℕ) :
    ∃ f : C(Sk n, Bool), ∀ v, f ⟨point C v, vertex_mem C v n⟩ = true ↔
      (G C).Reachable a (vertex C v) := by
  classical
  induction n with
  | zero =>
    let f (x : Sk 0) := decide (∃ v, (G C).Reachable a (vertex C v) ∧ point C v = x.val)
    have hf : Continuous f := by
      apply CWContraction.continuous_of_comp_characteristicDiskMap (C := Sk 0) f
        continuous_of_discreteTopology
      rintro n ⟨i, hi⟩
      obtain rfl : n = 0 := by simpa [skeleton, RelCWComplex.skeletonLT_I] using hi
      exact continuous_of_discreteTopology
    refine ⟨⟨f, hf⟩, fun v ↦ decide_eq_true_iff.trans ⟨?_, fun h ↦ ⟨v, h, rfl⟩⟩⟩
    rintro ⟨w, hw, he⟩; exact RelCWComplex.injective_map_zero C he ▸ hw
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    let rim (i : cell C (n + 1)) : C(sphere (0 : Fin (n + 1) → ℝ) 1, Sk n) :=
      ⟨CWContraction.skeletonPointOfSphere n i, ((RelCWComplex.continuousOn (n + 1) i).mono
        sphere_subset_closedBall).domRestrict.subtype_mk _⟩
    have flat (i s t) : f (rim i s) = f (rim i t) := by
      cases n with
      | zero =>
        obtain ⟨u, v, h⟩ := exists_cellFrontier_one_eq i
        have huv : (G C).Reachable (vertex C u) (vertex C v) := by
          by_cases e : u = v
          · rw [e]
          · exact SimpleGraph.Adj.reachable ⟨fun he ↦ e (congrArg Subtype.val he), i, h⟩
        have key (s) : f (rim i s) = true ↔ (G C).Reachable a (vertex C u) := by
          rcases h.le ⟨s.val, s.2, rfl⟩ with e | e <;> rw [closedCell_zero_eq_singleton] at e
          · rw [show rim i s = ⟨_, vertex_mem C u 0⟩ from Subtype.ext e, hf]
          · rw [show rim i s = ⟨_, vertex_mem C v 0⟩ from Subtype.ext e, hf]
            exact ⟨fun r ↦ r.trans huv.symm, fun r ↦ r.trans huv⟩
        exact Bool.eq_iff_iff.mpr ((key s).trans (key t).symm)
      | succ n =>
        have := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere
          (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : Fin (n + 2) → ℝ) 1)
        exact (f.comp (rim i)).continuous.isConst_of_preconnectedSpace s t
    obtain ⟨F, old, -⟩ := CWContraction.exists_extension_skeleton_succ n f
      (fun i ↦ .const _ (decide (∃ s, f (rim i s) = true))) fun i s ↦ Bool.eq_iff_iff.mpr
        (decide_eq_true_iff.trans ⟨fun ⟨t, h⟩ ↦ (flat i s t).trans h, fun h ↦ ⟨s, h⟩⟩)
    exact ⟨F, fun v ↦ (old ⟨_, vertex_mem C v n⟩).symm ▸ hf v⟩

/-- **Vertex paths are detected by finite edge walks.** In a classical CW complex $C$ in a
Hausdorff space, two vertices can be joined by a path in $C$ if and only if they are connected
by a finite walk in the one-skeleton graph. Forgetting loops and parallel edges does not
change reachability.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, Example 0.1, p. 6 (the one-skeleton as a graph), and Appendix,
Exercise 3, p. 529 (path-connectedness of the one-skeleton). The vertexwise criterion is
derived here. -/
theorem joined_iff_reachable (a b : (OneSkeletonGraph C).vertexSet) :
    Joined (vertexPoint C a.val) (vertexPoint C b.val) ↔
      (OneSkeletonGraph C).toSimpleGraph.Reachable a b := by
  classical
  constructor
  · intro hj
    -- Mark the points that a finite skeleton joins to a vertex reachable from `a`. The marking
    -- is constant on closed cells, hence continuous, and so takes the same value at both ends.
    let c (x : C) := decide (∃ n v, (G C).Reachable a (vertex C v) ∧ JoinedIn (Sk n) x (point C v))
    have hc : Continuous c := CWContraction.continuous_of_comp_characteristicDiskMap c
      continuous_of_discreteTopology fun n i ↦ continuous_of_const fun s t ↦ by
        have key (s t : closedBall (0 : Fin n → ℝ) 1) :
            c (CWContraction.characteristicDiskMap i s) = true →
              c (CWContraction.characteristicDiskMap i t) = true := by
          simp only [c, decide_eq_true_iff]; rintro ⟨m, v, hr, h⟩
          have e := (disk_connected C n i).joinedIn _ ⟨t, t.2, rfl⟩ _ ⟨s, s.2, rfl⟩
          exact ⟨max n m, v, hr, (e.mono ((closedCell_subset_skeleton n i).trans
            (skeleton_mono (by simp)))).trans (h.mono (skeleton_mono (by simp)))⟩
        exact Bool.eq_iff_iff.mpr ⟨key s t, key t s⟩
    have ha : c (vertexPoint C a.val) = true :=
      decide_eq_true ⟨1, a.val, .refl a, .refl (vertex_mem C a.val)⟩
    obtain ⟨n, v, hr, h⟩ := of_decide_eq_true ((joined_colour hc hj).symm.trans ha)
    obtain ⟨f, hf⟩ := exists_colour C a n
    exact (hf b.val).mp ((joined_colour f.continuous h.joined_subtype).trans ((hf v).mpr hr))
  · intro h; exact ((walk_path C h).mono (skeleton C 1).subset_complex).joined_subtype

/-- **Graph components classify the path components of a CW complex.** For a classical CW
complex $C$ in a Hausdorff space, sending each vertex to its path component gives a bijection
from connected components of its one-skeleton graph to path components of $C$. This includes
the empty complex and permits arbitrary numbers of cells in every dimension.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Exercise 3, p. 529, for the path-connectedness criterion. This is
the componentwise form, using the graph description of Chapter 0, Example 0.1, p. 6. -/
def componentEquiv : (OneSkeletonGraph C).toSimpleGraph.ConnectedComponent ≃ ZerothHomotopy C := by
  let f : (G C).ConnectedComponent → ZerothHomotopy C :=
    Quot.lift (fun v ↦ ZerothHomotopy.mk (vertexPoint C v.val)) (fun a b p ↦
      Quotient.sound ((joined_iff_reachable C a b).mpr p))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b; induction a using SimpleGraph.ConnectedComponent.ind with | _ u => ?_
    induction b using SimpleGraph.ConnectedComponent.ind with | _ v => ?_
    intro h
    exact SimpleGraph.ConnectedComponent.sound ((joined_iff_reachable C u v).mp (Quotient.exact h))
  · intro c; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    have h := RelCWComplex.iUnion_skeleton_eq_complex (C := C)
    have mem : x.val ∈ ⋃ n : ℕ, Sk n := h.ge x.2
    obtain ⟨n, hn⟩ := mem_iUnion.mp mem
    obtain ⟨v, hv⟩ := anchor C n hn
    exact ⟨(G C).connectedComponentMk (vertex C v), Quotient.sound
      ((hv.mono (skeleton C n).subset_complex).symm.joined_subtype)⟩

@[simp] theorem componentEquiv_mk (v : (OneSkeletonGraph C).vertexSet) :
    componentEquiv C ((OneSkeletonGraph C).toSimpleGraph.connectedComponentMk v) =
      ZerothHomotopy.mk (vertexPoint C v.val) := by rfl

private theorem vertex_in_component {x : X} (hx : x ∈ C) :
    ∃ v : cell C 0, JoinedIn C x (point C v) := by
  have h : x ∈ ⋃ n : ℕ, Sk n := (RelCWComplex.iUnion_skeleton_eq_complex (C := C)).ge hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp h
  obtain ⟨v, hv⟩ := anchor C n hn; exact ⟨v, hv.mono (skeleton C n).subset_complex⟩

private theorem within {x y : X} (hx : x ∈ Sk 1) (hy : y ∈ Sk 1) (p : JoinedIn C x y) :
    JoinedIn (Sk 1) x y := by
  obtain ⟨u, hu⟩ := anchor C 1 hx; obtain ⟨v, hv⟩ := anchor C 1 hy
  have h := ((hu.mono (skeleton C 1).subset_complex).symm.trans p).trans
    (hv.mono (skeleton C 1).subset_complex)
  have walk := (joined_iff_reachable C (vertex C u) (vertex C v)).mp h.joined_subtype
  exact (hu.trans (walk_path C walk)).trans hv.symm

/-- **The one-skeleton inclusion is bijective on path components.** For a classical CW complex
$C$ in a Hausdorff space, the inclusion $C^1\hookrightarrow C$ induces a bijection on path
components. Its value on the class of a point of $C^1$ is the class of that same point in $C$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Exercise 3, p. 529, for the path-connectedness criterion; the
bijection here is its componentwise refinement. -/
theorem bijective_oneSkeleton_components : Function.Bijective (TopCat.zerothHomotopyMap
    (TopCat.ofHom (⟨Set.inclusion (skeleton C 1).subset_complex, continuous_inclusion _⟩ :
      C((skeleton C 1 : Set X), C)))) := by
  constructor
  · intro a b; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    intro h; apply Quotient.sound
    apply (within C x.2 y.2 _).joined_subtype
    exact (joinedIn_iff_joined ((skeleton C 1).subset_complex x.2)
      ((skeleton C 1).subset_complex y.2)).mpr (Quotient.exact h)
  · intro b; obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨v, hv⟩ := vertex_in_component C x.2
    exact ⟨ZerothHomotopy.mk (⟨point C v, vertex_mem C v⟩ : Sk 1),
      Quotient.sound hv.symm.joined_subtype⟩

/-- **A CW complex is path-connected exactly when its one-skeleton is.** For a classical CW
complex in a Hausdorff space, path-connectedness of its carrier is equivalent to
path-connectedness of the one-skeleton with its subspace topology. Both sides require a
nonempty space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Appendix, Exercise 3, p. 529. -/
theorem isPathConnected_iff_oneSkeleton :
    IsPathConnected C ↔ IsPathConnected (skeleton C 1 : Set X) := by
  constructor
  · intro h; obtain ⟨x, hx⟩ := h.nonempty
    obtain ⟨v, _⟩ := vertex_in_component C hx
    exact isPathConnected_iff.mpr ⟨⟨_, vertex_mem C v⟩, fun a ha b hb ↦ within C ha hb
      (h.joinedIn _ ((skeleton C 1).subset_complex ha) _ ((skeleton C 1).subset_complex hb))⟩
  · intro h; refine isPathConnected_iff.mpr ⟨h.nonempty.mono (skeleton C 1).subset_complex, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu⟩ := vertex_in_component C hx; obtain ⟨v, hv⟩ := vertex_in_component C hy
    exact (hu.trans ((h.joinedIn _ (vertex_mem C u) _ (vertex_mem C v)).mono
      (skeleton C 1).subset_complex)).trans hv.symm

end Topology.CWComplex.OneSkeletonGraph
