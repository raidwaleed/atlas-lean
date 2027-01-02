/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Separation.Regular

import Mathlib.Topology.TietzeExtension
import MathlibExt.Topology.CWComplex.CellularCompactHomotopies

/-!
# CW complexes in Hausdorff spaces are normal

A CW complex in a Hausdorff space, with the subspace topology, is a normal space. Two disjoint
closed sets are separated by a real function built skeleton by skeleton: on each new cell the
values already fixed on the boundary sphere and on the two closed sets are extended over the
closed disk by the Tietze extension theorem.

## Main results

* `Topology.CWComplex.normalSpace`: a CW complex `C` in a Hausdorff space is a normal space.
* `Topology.CWComplex.normalSpace_of_univ`: a Hausdorff space with a CW structure on the whole
  space is normal.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022),
  Appendix, “Topology of Cell Complexes”, Proposition A.3, p. 522. Page numbers here are those of
  that edition.
-/

@[expose] public section

open Set Metric

namespace Topology

variable {X : Type*} [TopologicalSpace X] {C : Set X}

namespace CWComplex

open RelCWComplex CWContraction

variable {K : Set C} {h : C → ℝ}

/-- For a set `K` in a CW complex `C` in a Hausdorff space and a real function `h` on `C`, the
continuous real functions on the `n`-skeleton of `C` that agree with `h` on `K`. -/
private def SkeletonExt [T2Space X] [CWComplex C] (K : Set C) (h : C → ℝ) (n : ℕ) :=
  {g : C(skeleton C n, ℝ) // ∀ x, inclusion (skeleton C n).subset_complex x ∈ K →
    g x = h (inclusion (skeleton C n).subset_complex x)}

/-- Let `K` be closed in a CW complex in a Hausdorff space and let `h` be a real function on the
complex that is continuous on `K`. A continuous function on the `n`-skeleton that agrees with `h`
on `K` extends to such a function on the `(n + 1)`-skeleton. -/
private lemma exists_skeletonExt_succ [T2Space X] [CWComplex C] (hK : IsClosed K)
    (hh : ContinuousOn h K) (n : ℕ) (g : SkeletonExt K h n) :
    ∃ g' : SkeletonExt K h (n + 1), ∀ x, g'.1 (skeletonInclusion n.le_succ x) = g.1 x := by
  classical
  -- On each `(n + 1)`-cell, extend the data on the boundary sphere and on `K` over the disk.
  have key (i : cell C (n + 1)) : ∃ F : C(closedBall (0 : Fin (n + 1) → ℝ) 1, ℝ),
      (∀ y : sphere (0 : Fin (n + 1) → ℝ) 1,
        F ⟨y.1, sphere_subset_closedBall y.2⟩ = g.1 (skeletonPointOfSphere n i y)) ∧
      ∀ y, characteristicDiskMap i y ∈ K → F y = h (characteristicDiskMap i y) := by
    set φ := characteristicDiskMap i
    let S : Set (closedBall (0 : Fin (n + 1) → ℝ) 1) := Subtype.val ⁻¹' sphere 0 1
    have hS : IsClosed S := isClosed_sphere.preimage continuous_subtype_val
    let k (y : closedBall (0 : Fin (n + 1) → ℝ) 1) : ℝ :=
      if hy : y ∈ S then g.1 (skeletonPointOfSphere n i ⟨y.1, hy⟩) else h (φ y)
    have hkS (y) (hy : y ∈ S) : k y = g.1 (skeletonPointOfSphere n i ⟨y.1, hy⟩) := dite_eq_left hy
    have hkK : EqOn k (h ∘ φ) (φ ⁻¹' K) := fun y hy ↦ by
      by_cases hs : y ∈ S
      · exact (hkS y hs).trans (g.2 (skeletonPointOfSphere n i ⟨y.1, hs⟩) hy)
      · exact dite_eq_right hs
    have hk : ContinuousOn k (S ∪ φ ⁻¹' K) := by
      refine .union_of_isClosed (continuousOn_iff_continuous_domRestrict.2 ?_)
        ((hh.comp φ.continuous.continuousOn fun _ hy ↦ hy).congr hkK) hS (hK.preimage φ.continuous)
      exact (g.1.continuous.comp ((continuous_subtype_val.comp
        (φ.continuous.comp continuous_subtype_val)).subtype_mk _)).congr fun y ↦ (hkS y y.2).symm
    obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (hS.union (hK.preimage φ.continuous))
      ⟨_, hk.domRestrict⟩
    have hFk (y) (hy) : F y = k y := DFunLike.congr_fun hF ⟨y, hy⟩
    refine ⟨F, fun y ↦ ?_, fun y hy ↦ (hFk y (.inr hy)).trans (hkK hy)⟩
    have hy : ⟨y.1, sphere_subset_closedBall y.2⟩ ∈ S := y.2
    exact (hFk _ (.inl hy)).trans (hkS _ hy)
  choose F hFs hFK using key
  obtain ⟨g', hg', hg'F⟩ := exists_extension_skeleton_succ n g.1 F hFs
  refine ⟨⟨g', fun x hx ↦ ?_⟩, hg'⟩
  rcases (skeleton_union_iUnion_closedCell_eq_skeleton_succ (C := C) n).ge x.2 with hx' | hx'
  · exact (hg' ⟨x, hx'⟩).trans (g.2 ⟨x, hx'⟩ hx)
  · obtain ⟨i, y, hy, he⟩ := mem_iUnion.1 hx'
    obtain rfl : skeletonPointOfDisk i ⟨y, hy⟩ = x := Subtype.ext he
    exact (hg'F i ⟨y, hy⟩).trans (hFK i ⟨y, hy⟩ hx)

/-- A real function on a CW complex in a Hausdorff space that is continuous on a closed subset `K`
agrees on `K` with a continuous function on the whole complex. -/
private lemma exists_continuousMap_eqOn [T2Space X] [CWComplex C] (hK : IsClosed K)
    (hh : ContinuousOn h K) : ∃ f : C(C, ℝ), EqOn f h K := by
  have h0 : Continuous fun x ↦ h (inclusion (skeleton C (0 : ℕ)).subset_complex x) := by
    refine continuous_of_comp_characteristicDiskMap (C := (skeleton C (0 : ℕ) : Set X)) _
      continuous_of_discreteTopology fun n i ↦ ?_
    obtain rfl : n = 0 := by simpa [skeletonLT_I] using i.2
    exact continuous_of_discreteTopology
  choose next hnext using exists_skeletonExt_succ hK hh
  let s (n : ℕ) : SkeletonExt K h n := Nat.rec ⟨⟨_, h0⟩, fun _ _ ↦ rfl⟩ next n
  have agree {m n : ℕ} (hmn : m ≤ n) (x : skeleton C m) :
      (s n).1 (skeletonInclusion hmn x) = (s m).1 x := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => exact (hnext n (s n) (skeletonInclusion hmn x)).trans ih
  have covers (x : C) : ∃ n : ℕ, x.1 ∈ skeleton C n :=
    mem_iUnion.1 ((iUnion_skeleton_eq_complex (C := C)).ge x.2)
  let f (x : C) : ℝ := (s (covers x).choose).1 ⟨x.1, (covers x).choose_spec⟩
  have eqn (n : ℕ) (x : skeleton C n) :
      f (inclusion (skeleton C n).subset_complex x) = (s n).1 x :=
    (agree (le_max_left _ n) _).symm.trans (agree (le_max_right _ n) x)
  refine ⟨⟨f, continuous_of_comp_characteristicDiskMap f continuous_of_discreteTopology
    fun n i ↦ ?_⟩, fun x hx ↦ (s _).2 _ hx⟩
  exact ((s n).1.continuous.comp ((continuous_subtype_val.comp
    (characteristicDiskMap i).continuous).subtype_mk _)).congr fun y ↦
      (eqn n (skeletonPointOfDisk i y)).symm

/-- **CW complexes in Hausdorff spaces are normal.**
A CW complex $C$ in a Hausdorff space $X$, with the topology
induced from $X$, is a normal space: any two disjoint closed subsets of $C$ have disjoint open
neighbourhoods in $C$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Proposition A.3, Appendix, "Topology of Cell Complexes", p. 522 (normality assertion); that
proposition also shows that a CW complex is Hausdorff, which is assumed here of the ambient space
$X$. -/
instance normalSpace [T2Space X] [CWComplex C] : NormalSpace C := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_continuousMap_eqOn (h := t.indicator 1) (hs.union ht)
    (ContinuousOn.union_of_isClosed
      (continuousOn_const.congr fun x hx ↦ indicator_of_notMem (hst.notMem_of_mem_left hx) 1)
      (continuousOn_const.congr fun x hx ↦ indicator_of_mem hx 1) hs ht)
  refine ((normal_separation isClosed_singleton isClosed_singleton
    (disjoint_singleton.2 (zero_ne_one' ℝ))).preimage f.continuous).mono (fun x hx ↦ ?_)
      fun x hx ↦ ?_
  · exact (hf (.inl hx)).trans (indicator_of_notMem (hst.notMem_of_mem_left hx) 1)
  · exact (hf (.inr hx)).trans (indicator_of_mem hx 1)

/-- **Hausdorff spaces with a CW structure are normal.**
A Hausdorff space $X$ that is a CW complex (the cells cover
all of $X$) is a normal space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
Proposition A.3, Appendix, "Topology of Cell Complexes", p. 522 (normality assertion); that
proposition also shows that a CW complex is Hausdorff, which is assumed here. -/
theorem normalSpace_of_univ [T2Space X] [CWComplex (univ : Set X)] : NormalSpace X :=
  (Homeomorph.Set.univ X).symm.isClosedEmbedding.normalSpace

end CWComplex

end Topology
