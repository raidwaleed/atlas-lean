/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.KingSeparationSECorner

/-!
# A four-thin closed walk whose interior is not king-connected

The figure-eight walk `wpc_fig8` goes around the boundary of the square `[0, 2]²` and then around
the boundary of `[2, 4]²`, passing twice through the pinch site `(2, 2)`. Every pair of adjacent
sites of the walk is joined by a walk edge, so the walk is four-thin. The sites `(1, 1)` and
`(3, 3)` are interior, and `{(1, 1)}` is king-saturated, so the interior has a king separation.
Hence four-thinness of a closed walk does not imply that its interior is king-connected.
The walk is not a cycle (`pcy_fig8_not_cycle`).

## Main definitions

* `StatMech.Lattice.wpc_fig8`: the figure-eight closed walk based at `(2, 2)`.

## Main results

* `StatMech.Lattice.wpc_fig8_fourThin`: the figure-eight walk is four-thin.
* `StatMech.Lattice.wpc_not_noKingSeparation`: its interior has a king separation from `(1, 1)`.
* `StatMech.Lattice.wpc_fig8_refutation_package`: the combined statement.
-/

@[expose] public section

open Set SimpleGraph Function

namespace StatMech

namespace Lattice

/-- The figure-eight closed walk based at `(2, 2)`: the boundary of `[0, 2]²` traversed from
`(2, 2)` through `(0, 2)`, `(0, 0)`, `(2, 0)`, followed by the boundary of `[2, 4]²` traversed
through `(4, 2)`, `(4, 4)`, `(2, 4)`. -/
noncomputable def wpc_fig8 : (hypercubicLattice 2).Walk ![(2:ℤ),(2:ℤ)] ![(2:ℤ),(2:ℤ)] :=
  let a1 : (hypercubicLattice 2).Walk ![(2:ℤ),2] ![0,2] :=
    ((jec_hsegRight 2 0 2).copy rfl (by ext i; fin_cases i <;> simp)).reverse
  let a2 : (hypercubicLattice 2).Walk ![(0:ℤ),2] ![0,0] :=
    ((jec_vsegUp 0 0 2).copy rfl (by ext i; fin_cases i <;> simp)).reverse
  let a3 : (hypercubicLattice 2).Walk ![(0:ℤ),0] ![2,0] :=
    (jec_hsegRight 0 0 2).copy rfl (by ext i; fin_cases i <;> simp)
  let a4 : (hypercubicLattice 2).Walk ![(2:ℤ),0] ![2,2] :=
    (jec_vsegUp 2 0 2).copy rfl (by ext i; fin_cases i <;> simp)
  let b1 : (hypercubicLattice 2).Walk ![(2:ℤ),2] ![4,2] :=
    (jec_hsegRight 2 2 2).copy rfl (by ext i; fin_cases i <;> simp)
  let b2 : (hypercubicLattice 2).Walk ![(4:ℤ),2] ![4,4] :=
    (jec_vsegUp 4 2 2).copy rfl (by ext i; fin_cases i <;> simp)
  let b3 : (hypercubicLattice 2).Walk ![(4:ℤ),4] ![2,4] :=
    ((jec_hsegRight 4 2 2).copy rfl (by ext i; fin_cases i <;> simp)).reverse
  let b4 : (hypercubicLattice 2).Walk ![(2:ℤ),4] ![2,2] :=
    ((jec_vsegUp 2 2 2).copy rfl (by ext i; fin_cases i <;> simp)).reverse
  (a1.append (a2.append (a3.append a4))).append (b1.append (b2.append (b3.append b4)))

/-- The ray count of a site with respect to `wpc_fig8` is the sum of the ray counts of its eight
segments. -/
theorem wpc_fig8_raycount (z : Site 2) :
    jec_rayCount z wpc_fig8 =
      (if 0 ≤ z 0 - 1 ∧ 0 ≤ z 1 - 1 ∧ z 1 - 1 ≤ 0 + (2:ℤ) - 1 then 1 else 0)
      + (if 2 ≤ z 0 - 1 ∧ 0 ≤ z 1 - 1 ∧ z 1 - 1 ≤ 0 + (2:ℤ) - 1 then 1 else 0)
      + (if 4 ≤ z 0 - 1 ∧ 2 ≤ z 1 - 1 ∧ z 1 - 1 ≤ 2 + (2:ℤ) - 1 then 1 else 0)
      + (if 2 ≤ z 0 - 1 ∧ 2 ≤ z 1 - 1 ∧ z 1 - 1 ≤ 2 + (2:ℤ) - 1 then 1 else 0) := by
  unfold wpc_fig8
  simp only [jec_rayCount_append, jec_rayCount_copy, jec_rayCount_reverse,
    jec_rayCount_vsegUp, jec_rayCount_hsegRight]
  push_cast; ring_nf

/-- Every site of the figure-eight walk lies on one of its eight segments. -/
theorem wpc_fig8_support_locus (p : Site 2) (hp : p ∈ wpc_fig8.support) :
      (p 1 = 2 ∧ 0 ≤ p 0 ∧ p 0 ≤ 2) ∨ (p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2) ∨
      (p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ 2) ∨ (p 0 = 2 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2) ∨
      (p 1 = 2 ∧ 2 ≤ p 0 ∧ p 0 ≤ 4) ∨ (p 0 = 4 ∧ 2 ≤ p 1 ∧ p 1 ≤ 4) ∨
      (p 1 = 4 ∧ 2 ≤ p 0 ∧ p 0 ≤ 4) ∨ (p 0 = 2 ∧ 2 ≤ p 1 ∧ p 1 ≤ 4) := by
  revert p
  decide +kernel

theorem wpc_fig8_off_11 : (![1, 1] : Site 2) ∉ wpc_fig8.support := by
  intro h; have := wpc_fig8_support_locus _ h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this; omega

theorem wpc_fig8_off_33 : (![3, 3] : Site 2) ∉ wpc_fig8.support := by
  intro h; have := wpc_fig8_support_locus _ h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this; omega

theorem wpc_fig8_interior_11 : (![1, 1] : Site 2) ∈ jec_leftRegion wpc_fig8 := by
  rw [jec_mem_leftRegion, wpc_fig8_raycount]; decide

theorem wpc_fig8_interior_33 : (![3, 3] : Site 2) ∈ jec_leftRegion wpc_fig8 := by
  rw [jec_mem_leftRegion, wpc_fig8_raycount]; decide

/-- `(1, 1)` is an interior site of the figure-eight walk. -/
theorem wpc_fig8_mem_interior_11 : (![1, 1] : Site 2) ∈ jil_offSupportInterior wpc_fig8 :=
  (jil_mem_offSupportInterior wpc_fig8 _).mpr ⟨wpc_fig8_off_11, wpc_fig8_interior_11⟩

/-- `(3, 3)` is an interior site of the figure-eight walk. -/
theorem wpc_fig8_mem_interior_33 : (![3, 3] : Site 2) ∈ jil_offSupportInterior wpc_fig8 :=
  (jil_mem_offSupportInterior wpc_fig8 _).mpr ⟨wpc_fig8_off_33, wpc_fig8_interior_33⟩

/-- Every site of the figure-eight walk is one of the fifteen listed sites. -/
theorem wpc_support_cells (p : Site 2) (hp : p ∈ wpc_fig8.support) :
    p = (![0,0]:Site 2) ∨ p = (![1,0]:Site 2) ∨ p = (![2,0]:Site 2) ∨ p = (![0,1]:Site 2) ∨
    p = (![2,1]:Site 2) ∨ p = (![0,2]:Site 2) ∨ p = (![1,2]:Site 2) ∨ p = (![2,2]:Site 2) ∨
    p = (![3,2]:Site 2) ∨ p = (![4,2]:Site 2) ∨ p = (![2,3]:Site 2) ∨ p = (![4,3]:Site 2) ∨
    p = (![2,4]:Site 2) ∨ p = (![3,4]:Site 2) ∨ p = (![4,4]:Site 2) := by
  revert p
  decide +kernel

/-- The sixteen unit edges of the two square boundaries are edges of the figure-eight walk. -/
theorem wpc_edges_mem : ∀ e : Sym2 (Site 2),
    (e = s((![0,2]:Site 2),(![1,2]:Site 2)) ∨ e = s((![1,2]:Site 2),(![2,2]:Site 2)) ∨
     e = s((![0,0]:Site 2),(![0,1]:Site 2)) ∨ e = s((![0,1]:Site 2),(![0,2]:Site 2)) ∨
     e = s((![0,0]:Site 2),(![1,0]:Site 2)) ∨ e = s((![1,0]:Site 2),(![2,0]:Site 2)) ∨
     e = s((![2,0]:Site 2),(![2,1]:Site 2)) ∨ e = s((![2,1]:Site 2),(![2,2]:Site 2)) ∨
     e = s((![2,2]:Site 2),(![3,2]:Site 2)) ∨ e = s((![3,2]:Site 2),(![4,2]:Site 2)) ∨
     e = s((![4,2]:Site 2),(![4,3]:Site 2)) ∨ e = s((![4,3]:Site 2),(![4,4]:Site 2)) ∨
     e = s((![2,4]:Site 2),(![3,4]:Site 2)) ∨ e = s((![3,4]:Site 2),(![4,4]:Site 2)) ∨
     e = s((![2,2]:Site 2),(![2,3]:Site 2)) ∨ e = s((![2,3]:Site 2),(![2,4]:Site 2))) →
    e ∈ wpc_fig8.edges := by
  rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel

/-- The figure-eight walk is four-thin: any two adjacent sites of the walk are joined by a walk
edge. -/
theorem wpc_fig8_fourThin : mci_FourThin wpc_fig8 := by
  intro u v hu hv hadj
  have hu15 := wpc_support_cells u hu
  have hv15 := wpc_support_cells v hv
  apply wpc_edges_mem
  rcases hu15 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hv15 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first
        | (exfalso; revert hadj; rw [hypercubicLattice_adj, Fin.sum_univ_two]; decide)
        | (revert hadj; decide)

theorem wpc_on_Arow0 (c : ℤ) (h1 : 0 ≤ c) (h2 : c ≤ 2) :
    (![c, 0] : Site 2) ∈ wpc_fig8.support := by
  interval_cases c <;> decide +kernel

theorem wpc_on_Arow2 (c : ℤ) (h1 : 0 ≤ c) (h2 : c ≤ 2) :
    (![c, 2] : Site 2) ∈ wpc_fig8.support := by
  interval_cases c <;> decide +kernel

theorem wpc_on_Acol0 (r : ℤ) (h1 : 0 ≤ r) (h2 : r ≤ 2) :
    (![0, r] : Site 2) ∈ wpc_fig8.support := by
  interval_cases r <;> decide +kernel

theorem wpc_on_Acol2 (r : ℤ) (h1 : 0 ≤ r) (h2 : r ≤ 2) :
    (![2, r] : Site 2) ∈ wpc_fig8.support := by
  interval_cases r <;> decide +kernel

/-- The singleton `{(1, 1)}` is king-saturated for the figure-eight walk: all eight king neighbors
of `(1, 1)` lie on the walk. -/
theorem wpc_fig8_singleton_saturated :
    ksc_KingSaturated wpc_fig8 {(![1, 1] : Site 2)} := by
  rintro u v hu hvI hadj
  rw [Set.mem_singleton_iff] at hu ⊢
  subst hu
  exfalso
  obtain ⟨h0, h1, hne⟩ := hadj
  have hvoff := (jil_mem_offSupportInterior wpc_fig8 v |>.mp hvI).1
  apply hvoff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hb0 : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2 := by omega
  have hb1 : v 1 = 0 ∨ v 1 = 1 ∨ v 1 = 2 := by omega
  have hveq : v = ![v 0, v 1] := by ext i; fin_cases i <;> simp
  rw [hveq]
  rcases hb0 with e0|e0|e0 <;> rcases hb1 with e1|e1|e1 <;> rw [e0, e1]
  · exact wpc_on_Arow0 0 (by norm_num) (by norm_num)
  · exact wpc_on_Acol0 1 (by norm_num) (by norm_num)
  · exact wpc_on_Acol0 2 (by norm_num) (by norm_num)
  · exact wpc_on_Arow0 1 (by norm_num) (by norm_num)
  · exact absurd rfl (by rw [hveq, e0, e1] at hne; exact hne)
  · exact wpc_on_Arow2 1 (by norm_num) (by norm_num)
  · exact wpc_on_Arow0 2 (by norm_num) (by norm_num)
  · exact wpc_on_Acol2 1 (by norm_num) (by norm_num)
  · exact wpc_on_Acol2 2 (by norm_num) (by norm_num)

/-- The figure-eight walk has a king separation from `(1, 1)`. -/
theorem wpc_not_noKingSeparation : ¬ ksc_NoKingSeparation wpc_fig8 (![1, 1] : Site 2) := by
  intro hns
  have hTsub : ({(![1,1]:Site 2)} : Set (Site 2)) ⊆ jil_offSupportInterior wpc_fig8 := by
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact wpc_fig8_mem_interior_11
  have hsub := hns {(![1,1]:Site 2)} (Set.mem_singleton _) hTsub wpc_fig8_singleton_saturated
  have h33 := hsub wpc_fig8_mem_interior_33
  rw [Set.mem_singleton_iff] at h33
  have : (3:ℤ) = 1 := by
    have := congrFun h33 0; simp only [Matrix.cons_val_zero] at this; exact this
  omega

/-- The figure-eight walk is four-thin, has the interior sites `(1, 1)` and `(3, 3)`, and has a king
separation. -/
theorem wpc_fig8_refutation_package :
    mci_FourThin wpc_fig8 ∧
    (![1, 1] : Site 2) ∈ jil_offSupportInterior wpc_fig8 ∧
    (![3, 3] : Site 2) ∈ jil_offSupportInterior wpc_fig8 ∧
    ¬ ksc_NoKingSeparation wpc_fig8 (![1, 1] : Site 2) :=
  ⟨wpc_fig8_fourThin, wpc_fig8_mem_interior_11, wpc_fig8_mem_interior_33,
   wpc_not_noKingSeparation⟩

end Lattice

end StatMech
