/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.StatisticalMechanics.RandomCluster.EdgePartitionFunction

/-!
# Conditions on the nearest-neighbour edges of a box at `q = 2`

Four conditions compare growing boxes with the infinite-volume densities of the edges of a fixed box
`Λ_N`: free growing-box collapse, wired uniform bulk deviation, and the free and wired off-centre
sandwiches. The fifth, homogeneous free-energy data, says that the wired and free densities of these
edges are the right and left derivatives of one convex function.

* In every dimension `d ≥ 1` and for every `N`, each of the five conditions holds, and so does free
  uniform bulk deviation.
* The version of each condition that ranges over all pairs of vertices of `Λ_N` fails: for `d ≥ 1`
  and every `N` in the first four cases, and for `d ≥ 1` and `N ≥ 1` in the case of the free-energy
  data. A loop has free and wired density `1/2` at every real `t`, while at `t = 2` every
  nearest-neighbour edge has free and wired density above `1/2`. Here `p = exp t / (1 + exp t)`.
* For `d ≥ 1` and every `N`, the free and wired `q = 2` measures agree on the increasing events of
  `Λ_N` for all but countably many `t`, by `fuc_fk_uniqueness`.
-/

namespace PhyslibExtTest.StatisticalMechanics.RandomCluster.UniformBulkDeviation

open Filter Topology Set StatMech StatMech.FK StatMech.Lattice StatMech.ConfigSpace

variable {d : ℕ}

/-! ## The conditions hold for the edges -/

example (hd : 1 ≤ d) (N : ℕ) : ubd_FreeGrowingBoxCollapse (d := d) N :=
  ecz_genuineFreeCollapse_n1 hd N fun _ hn => ecz_box_edge_pos d hd hn

theorem freeSandwich (hd : 1 ≤ d) (N : ℕ) : bdp_FreeOffCentreSandwich (d := d) N :=
  ocs_freeOffCentreSandwich_of_rotation hd N fun e he t => rot_freeRotationResidue hd N e he t

theorem wiredSandwich (hd : 1 ≤ d) (N : ℕ) : bdp_WiredOffCentreSandwich (d := d) N :=
  ocs_wiredOffCentreSandwich_of_rotation hd N fun e he t => rot_wiredRotationResidue hd N e he t

example (hd : 1 ≤ d) (N : ℕ) : ubd_FreeUniformBulkDeviation (d := d) N :=
  bdp_freeUniformBulkDeviation_of_sandwich N (freeSandwich hd N)

example (hd : 1 ≤ d) (N : ℕ) : ubd_WiredUniformBulkDeviation (d := d) N :=
  bdp_wiredUniformBulkDeviation_of_sandwich N (wiredSandwich hd N)

theorem freeEnergyData (hd : 1 ≤ d) (N : ℕ) : fuc_HomogeneousFreeEnergyData d N := by
  have hbox : ∀ n, 1 ≤ n → 0 < (boxGraph d n).edgeFinset.card :=
    fun _ hn => ecz_box_edge_pos d hd hn
  obtain ⟨G, hlim, hG, -⟩ := ecz_centeredConvergence hd hbox fun s =>
    ecz_blockOscillation_of_perEdgeDensity s (ecz_perEdgeDensityConverges hd s hbox)
  have hf := ecz_genuineFreeCollapse_n1 hd N hbox
  exact ⟨G, hG, ecz_genuineWiredIsRightDeriv_n1 hd N hbox hG hlim hf
    (ecz_genuineWiredCollapse_n1 hd N hbox), ecz_genuineFreeIsLeftDeriv_n1 N hbox hG hlim hf⟩

example (hd : 1 ≤ d) (N : ℕ) (eb : Sym2 (boxVerts d N)) :
    {t : ℝ | ∃ A : Set (ConfigSpace (Sym2 (boxVerts d N))), IsIncreasing A ∧
        eventMassProb (fuc_freeMass d N t) A ≠ eventMassProb (fuc_wiredMass d N t) A}.Countable :=
  fuc_fk_uniqueness d N eb (freeEnergyData hd N)

/-! ## They fail for all pairs of vertices -/

/-- The loop at the origin of `Λ_N`, a pair of vertices that is not an edge. -/
def loop (d N : ℕ) : Sym2 (boxVerts d N) :=
  s(⟨0, ocs_zero_mem_box d N⟩, ⟨0, ocs_zero_mem_box d N⟩)

theorem loop_notMem (d N : ℕ) : loop d N ∉ (boxGraph d N).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  exact fun h => (SimpleGraph.mem_edgeSet _ |>.1 h).ne rfl

theorem loop_free (N : ℕ) (t : ℝ) :
    freeEdgeDensity d 2 (edgeIncl d N (loop d N)) (fsc_logistic t) = 1 / 2 :=
  fpe2_free_density_nonEdge N _ (loop_notMem d N) (fsc_logistic_pos t) (fsc_logistic_lt_one t)

theorem loop_wired (N : ℕ) (t : ℝ) :
    wiredEdgeDensity d 2 (edgeIncl d N (loop d N)) (fsc_logistic t) = 1 / 2 :=
  fpe2_wired_density_nonEdge N _ (loop_notMem d N) (fsc_logistic_pos t) (fsc_logistic_lt_one t)

/-- At `t = 2`, the free and wired densities of all edges are at least one number above `1/2`. -/
theorem edge_density_lower : ∃ c : ℝ, 1 / 2 < c ∧ ∀ (d n : ℕ), ∀ e ∈ (boxGraph d n).edgeFinset,
    c ≤ freeEdgeDensity d 2 (edgeIncl d n e) (fsc_logistic 2) ∧
      c ≤ wiredEdgeDensity d 2 (edgeIncl d n e) (fsc_logistic 2) := by
  have hp := fsc_logistic_pos 2
  have hp1 := fsc_logistic_lt_one 2
  have hp23 : 2 / 3 < fsc_logistic 2 := by
    have h := Real.add_one_le_exp (2 : ℝ)
    rw [fsc_logistic, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  refine ⟨fsc_logistic 2 / (fsc_logistic 2 + 2 * (1 - fsc_logistic 2)), ?_, fun d n e he => ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · have h1 := (edge_density_bounds (boxGraph d n) hp hp1 (by norm_num : (1 : ℝ) ≤ 2) he).1
    rw [← edgeMargProb_fkProb] at h1
    have h2 := h1.trans (bdp_free_per_edge_upper n e hp hp1)
    exact ⟨h2, h2.trans (freeEdgeDensity_q2_le_wiredEdgeDensity d n e hp hp1)⟩

/-- For `d ≥ 1`, edge sets that miss a vanishing fraction of the edges of `Λ_n` are nonempty for
large `n`. -/
theorem eventually_nonempty (hd : 1 ≤ d) (In : (n : ℕ) → Finset (Sym2 (boxVerts d n)))
    (h : Tendsto (fun n => (((boxGraph d n).edgeFinset.card - (In n).card : ℝ)) /
      (boxGraph d n).edgeFinset.card) atTop (𝓝 0)) : ∀ᶠ n in atTop, (In n).Nonempty := by
  filter_upwards [h.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with n hn hn1
  by_contra hemp
  have hpos : (0 : ℝ) < (boxGraph d n).edgeFinset.card := by
    exact_mod_cast ecz_box_edge_pos d hd hn1
  rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.card_empty, Nat.cast_zero, sub_zero,
    div_self hpos.ne'] at hn
  exact lt_irrefl _ hn

example (hd : 1 ≤ d) (N : ℕ) :
    ¬ ∀ (e' : Sym2 (boxVerts d N)) (t : ℝ),
      Tendsto (fun n => fpd_avgDensity (boxGraph d n) t) atTop
        (𝓝 (freeEdgeDensity d 2 (edgeIncl d N e') (fsc_logistic t))) := by
  intro h
  obtain ⟨c, hc, hdens⟩ := edge_density_lower
  obtain ⟨e, he⟩ := Finset.card_pos.1 (ecz_box_edge_pos d hd le_rfl)
  have h1 := h (loop d N) 2
  rw [loop_free] at h1
  have h2 := tendsto_nhds_unique h1
    (ecz_genuineFreeCollapse_n1 hd 1 (fun _ hn => ecz_box_edge_pos d hd hn) e he 2)
  linarith [(hdens d 1 e he).1]

example (hd : 1 ≤ d) (N : ℕ) :
    ¬ ∀ (e' : Sym2 (boxVerts d N)) (t : ℝ),
      ∃ (In : (n : ℕ) → Finset (Sym2 (boxVerts d n))) (δ : ℕ → ℝ),
        (∀ n, In n ⊆ (boxGraph d n).edgeFinset) ∧
        (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ n, ∀ e ∈ In n,
          |edgeMargProb (wiredFkProb (boxGraph d n) (boxBoundary d n) (fsc_logistic t) 2) e
            - wiredEdgeDensity d 2 (edgeIncl d N e') (fsc_logistic t)| ≤ δ n) ∧
        Tendsto (fun n =>
          (((boxGraph d n).edgeFinset.card - (In n).card : ℝ)) / (boxGraph d n).edgeFinset.card)
          atTop (𝓝 0) := by
  intro h
  obtain ⟨c, hc, hdens⟩ := edge_density_lower
  obtain ⟨In, δ, hIE, -, hδ, hin, hfrac⟩ := h (loop d N) 2
  obtain ⟨n, ⟨e, he⟩, hn⟩ := ((eventually_nonempty hd In hfrac).and
    (hδ.eventually (gt_mem_nhds (sub_pos.2 hc)))).exists
  have h1 := (hdens d n e (hIE n he)).2.trans
    (bdp_wired_per_edge_lower n e (fsc_logistic_pos 2) (fsc_logistic_lt_one 2))
  have h2 := (le_abs_self _).trans (hin n e he)
  rw [loop_wired] at h2
  linarith

example (hd : 1 ≤ d) (N : ℕ) :
    ¬ ∀ (e' : Sym2 (boxVerts d N)) (t : ℝ),
      ∃ (In : (n : ℕ) → Finset (Sym2 (boxVerts d n))) (δ : ℕ → ℝ),
        (∀ n, In n ⊆ (boxGraph d n).edgeFinset) ∧
        (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ n, ∀ e ∈ In n,
          freeEdgeDensity d 2 (edgeIncl d n e) (fsc_logistic t)
            = freeEdgeDensity d 2 (edgeIncl d N e') (fsc_logistic t)) ∧
        (∀ n, ∀ e ∈ In n,
          freeEdgeDensity d 2 (edgeIncl d N e') (fsc_logistic t) - δ n
            ≤ edgeMargProb (fkProb (boxGraph d n) (fsc_logistic t) 2) e) ∧
        Tendsto (fun n =>
          (((boxGraph d n).edgeFinset.card - (In n).card : ℝ)) / (boxGraph d n).edgeFinset.card)
          atTop (𝓝 0) := by
  intro h
  obtain ⟨c, hc, hdens⟩ := edge_density_lower
  obtain ⟨In, δ, hIE, -, -, heq, -, hfrac⟩ := h (loop d N) 2
  obtain ⟨n, e, he⟩ := (eventually_nonempty hd In hfrac).exists
  have h1 := heq n e he
  rw [loop_free] at h1
  linarith [(hdens d n e (hIE n he)).1]

example (hd : 1 ≤ d) (N : ℕ) :
    ¬ ∀ (e' : Sym2 (boxVerts d N)) (t : ℝ),
      ∃ (In : (n : ℕ) → Finset (Sym2 (boxVerts d n))) (δ : ℕ → ℝ),
        (∀ n, In n ⊆ (boxGraph d n).edgeFinset) ∧
        (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ n, ∀ e ∈ In n,
          wiredEdgeDensity d 2 (edgeIncl d n e) (fsc_logistic t)
            = wiredEdgeDensity d 2 (edgeIncl d N e') (fsc_logistic t)) ∧
        (∀ n, ∀ e ∈ In n,
          edgeMargProb (wiredFkProb (boxGraph d n) (boxBoundary d n) (fsc_logistic t) 2) e
            ≤ wiredEdgeDensity d 2 (edgeIncl d N e') (fsc_logistic t) + δ n) ∧
        Tendsto (fun n =>
          (((boxGraph d n).edgeFinset.card - (In n).card : ℝ)) / (boxGraph d n).edgeFinset.card)
          atTop (𝓝 0) := by
  intro h
  obtain ⟨c, hc, hdens⟩ := edge_density_lower
  obtain ⟨In, δ, hIE, -, -, heq, -, hfrac⟩ := h (loop d N) 2
  obtain ⟨n, e, he⟩ := (eventually_nonempty hd In hfrac).exists
  have h1 := heq n e he
  rw [loop_wired] at h1
  linarith [(hdens d n e (hIE n he)).2]

example (hd : 1 ≤ d) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ g : ℝ → ℝ, ConvexOn ℝ univ g
      ∧ (∀ (e' : Sym2 (boxVerts d N)) (t : ℝ),
          wiredEdgeDensity d 2 (edgeIncl d N e') (fsc_logistic t) = pressureRightDeriv g t)
      ∧ (∀ (e' : Sym2 (boxVerts d N)) (t : ℝ),
          freeEdgeDensity d 2 (edgeIncl d N e') (fsc_logistic t) = pressureLeftDeriv g t) := by
  rintro ⟨g, -, hw, -⟩
  obtain ⟨c, hc, hdens⟩ := edge_density_lower
  obtain ⟨e, he⟩ := Finset.card_pos.1 (ecz_box_edge_pos d hd hN)
  have h1 := (hw e 2).trans (hw (loop d N) 2).symm
  rw [loop_wired] at h1
  linarith [(hdens d N e he).2]

end PhyslibExtTest.StatisticalMechanics.RandomCluster.UniformBulkDeviation
