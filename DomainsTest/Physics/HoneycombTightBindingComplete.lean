/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.HoneycombTightBindingComplete

open WantedExt.Physics PhyslibExt.Chemistry.VariationalPerturbationHuckel
open scoped lp InnerProductSpace

namespace DomainsTest.Physics.HoneycombTightBindingComplete

private lemma origin_mem_bravais (a : ℝ) : ((0 : ℝ), (0 : ℝ)) ∈ honeycombBravais a :=
  ⟨0, 0, by simp⟩

private lemma bond2_mem_sites (a : ℝ) : honeycombBond a 2 ∈ honeycombSites a :=
  Or.inr ⟨((0 : ℝ), (0 : ℝ)), origin_mem_bravais a, by simp⟩

/-- Nonzero positive test: graphene tight-binding model with lattice bond length `a = 2` and
hopping energy `t = 3`. Verifies coordination number `3`, norm bound `‖H‖ ≤ 9`, self-adjointness,
and explicit Hückel matrix entries `0` (diagonal) and `-3` (nearest-neighbour) on the 2-site
dimer `{0, δ₃}`. -/
theorem honeycomb_tightBinding_graphene_dimer_test :
    let v0 : honeycombSites 2 := ⟨((0 : ℝ), (0 : ℝ)), Or.inl (origin_mem_bravais 2)⟩
    let v1 : honeycombSites 2 := ⟨honeycombBond 2 2, bond2_mem_sites 2⟩
    ((honeycombGraph 2).neighborSet v0).ncard = 3 ∧
    ∃ H : ℓ²(honeycombSites 2, ℂ) →L[ℂ] ℓ²(honeycombSites 2, ℂ),
      ‖H‖ ≤ 9 ∧ IsSelfAdjoint H ∧
      ⟪lp.single 2 v0 (1 : ℂ), H (lp.single 2 v0 1)⟫_ℂ = 0 ∧
      ⟪lp.single 2 v0 (1 : ℂ), H (lp.single 2 v1 1)⟫_ℂ = -3 := by
  intro v0 v1
  have hne : v0 ≠ v1 := by
    intro h
    have h1 := congrArg (fun x : honeycombSites 2 => x.1.1) h
    simp [v0, v1, honeycombBond] at h1
  have hadj : (honeycombGraph 2).Adj v0 v1 := by
    rw [honeycombGraph, SimpleGraph.fromRel_adj]
    refine ⟨hne, Or.inl ⟨origin_mem_bravais 2, 2, ?_⟩⟩
    simp [v0, v1]
  let e : Fin 2 ↪ honeycombSites 2 :=
    ⟨![v0, v1], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hne.symm]⟩
  have he0 : e 0 = v0 := rfl
  have he1 : e 1 = v1 := rfl
  obtain ⟨hdeg, H, _, hnorm, hsa, hcomp⟩ :=
    honeycomb_tightBinding (a := 2) (by norm_num) 3
  refine ⟨hdeg v0, H, by norm_num at hnorm; exact hnorm, hsa, ?_, ?_⟩
  · have h00 := hcomp 2 e 0 0
    classical
    simpa [he0, huckelMatrix] using h00
  · have h01 := hcomp 2 e 0 1
    classical
    simpa [he0, he1, huckelMatrix, hadj] using h01

/-- Genuine negative boundary test: dropping ONLY `ha : 0 < a` by taking `a = 0` collapses the
entire honeycomb lattice to the single point `(0, 0)`, where irreflexivity of `SimpleGraph` forces
every site to have `0 ≠ 3` neighbours, refuting the degree-3 conclusion of
`honeycomb_tightBinding`. -/
theorem honeycomb_tightBinding_fails_at_a_zero :
    ¬ (∀ v : honeycombSites 0, ((honeycombGraph 0).neighborSet v).ncard = 3) := by
  intro hall
  let v0 : honeycombSites 0 := ⟨((0 : ℝ), (0 : ℝ)), Or.inl (origin_mem_bravais 0)⟩
  have hsub : ∀ u : honeycombSites 0, u = v0 := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    rcases hx with ⟨m, n, rfl⟩ | ⟨r, ⟨m, n, rfl⟩, rfl⟩
    · ext <;> simp [v0]
    · ext <;> simp [v0, honeycombBond]
  have hempty : (honeycombGraph 0).neighborSet v0 = ∅ := by
    ext u
    simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    rw [hsub u]
    exact (honeycombGraph 0).loopless.irrefl v0
  have hcard := hall v0
  rw [hempty, Set.ncard_empty] at hcard
  exact absurd hcard (by decide)

end DomainsTest.Physics.HoneycombTightBindingComplete
