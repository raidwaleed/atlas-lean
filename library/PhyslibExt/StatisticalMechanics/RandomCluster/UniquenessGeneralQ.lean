/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.BoxVanHoveLimit
public import PhyslibExt.StatisticalMechanics.RandomCluster.FKUniqPerEdge
public import PhyslibExt.StatisticalMechanics.RandomCluster.FreeWeakLimit
public import PhyslibExt.StatisticalMechanics.RandomCluster.MonotoneWeakLimit

/-!
# Per-box uniqueness for the random-cluster measures for `q ≥ 1`

For `d ≥ 1` and `q ≥ 1`, and for each fixed box `Λ_N`, the free and wired random-cluster
measures on `ℤ^d` agree on every increasing event of that box for all but countably many
parameters. This is a per-box statement: the countable exceptional set may depend on `N`, it
is stated in the logit parameter `t` (with `p = logistic t`), and it covers the restrictions
to one finite box only. It is not equality of the infinite-volume measures: the countable
union over all `N`, the transfer to a single exceptional set in `p ∈ (0, 1)`, and the
derivation of equality of the infinite-volume measures are not proved here.

## i. Overview

This file runs the convex free-energy argument for general `q ≥ 1` without extra hypotheses.

- The free and wired box measures are monotone in the box for increasing events, so masses of
  increasing box events converge along the full sequence to the chosen infinite-volume limits.
- The centered tilt free energies of the boxes converge to a convex `G` with `G(0) = 0`
  (`fkgq_centeredConvergence`). Their derivatives are the average edge densities.
- By box symmetries and translation invariance, all lattice edges have the same free (resp.
  wired) density. Edge marginals in the bulk of large boxes are within `o(1)` of these densities
  (`fkgq_freeDelta_tendsto_zero`, `fkgq_wiredDelta_tendsto_zero`), so the average densities
  collapse to them (`fkgq_genuineFreeCollapse`, `fkgq_genuineWiredCollapse`).
- Where `G` is differentiable, the free and wired densities both equal `G'`
  (`fkgq_centered_deriv_eq_densities`). `G` is differentiable off a countable set. A monotone
  coupling of the restrictions to `Λ_N` then gives agreement on increasing events.

`freeInfiniteVolume` and `wiredInfiniteVolume` are subsequential weak limits chosen by Prokhorov's
theorem; for `q ≥ 1` and increasing box events the first part shows the choice does not matter.

## ii. Key results

- `fkgq_free_infinite_measure`, `fkgq_wired_infinite_measure` : convergence of increasing box events
  along the full sequence.
- `fkgq_centeredConvergence` : convergence of the centered free energies to a convex limit.
- `fkgq_density_translation_inv_lattice`, `fkgq_free_edge_const`, `fkgq_wired_edge_const` : all
  lattice edges have the same density.
- `fkgq_centered_deriv_eq_densities` : at differentiability points the densities equal `G'`.
- `fkgq_countable_free_wired_disagreement` : per-box uniqueness off a countable set
  (the exceptional set may depend on the box).

## iii. Table of contents

- A. Monotone convergence of box measures
- B. Free energies
- C. Bulk collapse of average densities
- D. Box restrictions of the infinite-volume measures
- E. Edge densities in finite and infinite volume
- F. Symmetry and translation invariance of densities
- G. Average densities
- H. Unit-edge marginals and bulk deviation
- I. Densities as derivatives and uniqueness

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Theorems 4.19, 4.58 and 4.60.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Filter Topology SimpleGraph Set

set_option linter.unusedSectionVars false

namespace StatMech.FK

open StatMech.Lattice StatMech.IsingFK ConfigSpace

variable {d : ℕ}

/-! ## A. Monotone convergence of box measures -/

/-- For `N ≤ m` and an event `S` of `Λ_N`, the configurations whose restriction to `Λ_N` lies in `S`
are those whose restriction to `Λ_m`, restricted further to `Λ_N`, lies in `S`. -/
private lemma fkgq_boxRestrict_preimage {N m : ℕ} (hNm : N ≤ m)
    (S : Set (ConfigSpace (Sym2 (boxVerts d N)))) :
    boxRestrict d N ⁻¹' S = boxRestrict d m ⁻¹' (boxRestrictLE d hNm ⁻¹' S) := by
  ext ω
  simp only [Set.mem_preimage, boxRestrictLE_boxRestrict]

lemma fkgq_wiredFiniteMeasure_succ_real_innerRestrictEvent (n : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (S : Set (ConfigSpace (Sym2 (boxVerts d n))))
    (hmeas : MeasurableSet (boxRestrict d n ⁻¹' S)) :
    (wiredFiniteMeasure d (n + 1) hp hp1 hq : Measure (ConfigSpace (Sym2 (Site d)))).real
        (boxRestrict d n ⁻¹' S)
      = ∑ ρ : ConfigSpace (Sym2 (boxVerts d (n + 1))),
          (innerRestrict d n ⁻¹' S).indicator (fun _ => (1 : ℝ)) ρ
            * bcProb (boxGraph d (n + 1)) (boundaryCliqueGraph (boxBoundary d (n + 1))) p q ρ := by
  have hpre : extendEdge d (n + 1) ⁻¹' (boxRestrict d n ⁻¹' S) = innerRestrict d n ⁻¹' S := by
    ext ρ
    simp only [Set.mem_preimage, boxRestrict_extendEdge_succ]
  simp only [wiredFiniteMeasure_real_eq _ hp hp1 hq _ hmeas, hpre, bcProb_clique_eq_wiredFkProb]

lemma fkgq_wiredFiniteMeasure_real_boxRestrictEvent (m : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (S : Set (ConfigSpace (Sym2 (boxVerts d m))))
    (hmeas : MeasurableSet (boxRestrict d m ⁻¹' S)) :
    (wiredFiniteMeasure d m hp hp1 hq : Measure (ConfigSpace (Sym2 (Site d)))).real
        (boxRestrict d m ⁻¹' S)
      = ∑ ω : ConfigSpace (Sym2 (boxVerts d m)),
          S.indicator (fun _ => (1 : ℝ)) ω
            * wiredFkProb (boxGraph d m) (boxBoundary d m) p q ω := by
  have hpre : extendEdge d m ⁻¹' (boxRestrict d m ⁻¹' S) = S := by
    ext ω
    simp only [Set.mem_preimage, boxRestrict_extendEdge]
  rw [wiredFiniteMeasure_real_eq _ hp hp1 hq _ hmeas, hpre]

lemma fkgq_wiredFiniteMeasure_succ_le_smallerBox (n : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S : Set (ConfigSpace (Sym2 (boxVerts d n)))} (hS : IsIncreasing S)
    (hmeas : MeasurableSet (boxRestrict d n ⁻¹' S)) :
    (wiredFiniteMeasure d (n + 1) hp hp1 (zero_lt_one.trans_le hq)
        : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d n ⁻¹' S)
      ≤ ∑ ω, S.indicator (fun _ => (1 : ℝ)) ω
          * wiredFkProb (boxGraph d n) (boxBoundary d n) p q ω := by
  rw [fkgq_wiredFiniteMeasure_succ_real_innerRestrictEvent n hp hp1
    (zero_lt_one.trans_le hq) S hmeas]
  exact wiredSucc_bcProb_innerEvent_le n hp hp1 hq hS

lemma fkgq_freeFiniteMeasure_smallerBox_le_succ (n : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S : Set (ConfigSpace (Sym2 (boxVerts d n)))} (hS : IsIncreasing S)
    (hmeas : MeasurableSet (boxRestrict d n ⁻¹' S)) :
    (∑ ω, S.indicator (fun _ => (1 : ℝ)) ω * fkProb (boxGraph d n) p q ω)
      ≤ (freeFiniteMeasure d (n + 1) hp hp1 (zero_lt_one.trans_le hq)
          : Measure (ConfigSpace (Sym2 (Site d)))).real (boxRestrict d n ⁻¹' S) := by
  rw [freeFiniteMeasure_succ_real_innerRestrictEvent n hp hp1
    (zero_lt_one.trans_le hq) S hmeas]
  exact freeSucc_fkProb_innerEvent_le n hp hp1 hq hS

lemma fkgq_free_succ (N m : ℕ) (hNm : N ≤ m) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsIncreasing S) :
    (freeFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S)
      ≤ (freeFiniteMeasure d (m + 1) hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S) := by
  have hm := measurableSet_boxRestrict_preimage m (boxRestrictLE d hNm ⁻¹' S)
  rw [fkgq_boxRestrict_preimage hNm, freeFiniteMeasure_real_boxRestrictEvent m hp hp1 _ _ hm]
  exact fkgq_freeFiniteMeasure_smallerBox_le_succ m hp hp1 hq
    (hS.preimage (boxRestrictLE_monotone d hNm)) hm

lemma fkgq_wired_succ (N m : ℕ) (hNm : N ≤ m) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsIncreasing S) :
    (wiredFiniteMeasure d (m + 1) hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S)
      ≤ (wiredFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S) := by
  have hm := measurableSet_boxRestrict_preimage m (boxRestrictLE d hNm ⁻¹' S)
  rw [fkgq_boxRestrict_preimage hNm, fkgq_wiredFiniteMeasure_real_boxRestrictEvent m hp hp1 _ _ hm]
  exact fkgq_wiredFiniteMeasure_succ_le_smallerBox m hp hp1 hq
    (hS.preimage (boxRestrictLE_monotone d hNm)) hm

/-- If `ψ` is strictly increasing and `f ∘ ψ` tends to `a`, then the tail `k ↦ f (N + k)`,
reindexed along `k ↦ ψ k - N`, also tends to `a`. -/
private lemma fkgq_tendsto_tail_subseq {f : ℕ → ℝ} {N : ℕ} {a : ℝ} {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) (hsub : Tendsto (f ∘ ψ) atTop (nhds a)) :
    Tendsto ((fun k => f (N + k)) ∘ fun k => ψ k - N) atTop (nhds a) := by
  refine hsub.congr' ?_
  filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop N] with k hk
  simp [Nat.add_sub_of_le hk]

/-- For `0 < p < 1`, `q ≥ 1` and an increasing event of `Λ_N`, the masses of the event under the
free measures of the boxes `Λ_{N+k}` are nondecreasing in `k`. -/
private lemma fkgq_free_monotone (N : ℕ) {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsIncreasing S) :
    Monotone fun k => (freeFiniteMeasure d (N + k) hp hp1 (zero_lt_one.trans_le hq) :
      Measure _).real (boxRestrict d N ⁻¹' S) :=
  monotone_nat_of_le_succ fun k => fkgq_free_succ N (N + k) (Nat.le_add_right N k) hp hp1 hq hS

/-- For `0 < p < 1`, `q ≥ 1` and an increasing event of `Λ_N`, the masses of the event under the
wired measures of the boxes `Λ_{N+k}` are nonincreasing in `k`. -/
private lemma fkgq_wired_antitone (N : ℕ) {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsIncreasing S) :
    Antitone fun k => (wiredFiniteMeasure d (N + k) hp hp1 (zero_lt_one.trans_le hq) :
      Measure _).real (boxRestrict d N ⁻¹' S) :=
  antitone_nat_of_succ_le fun k => fkgq_wired_succ N (N + k) (Nat.le_add_right N k) hp hp1 hq hS

lemma fkgq_free_infinite_measure (N : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsIncreasing S) :
    Tendsto (fun m => (freeFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S)) atTop
      (nhds ((freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S))) := by
  let f := fun m => (freeFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
    (boxRestrict d N ⁻¹' S)
  obtain ⟨ψ, hψ, hconv⟩ := freeInfiniteVolume_isLimit d hp hp1 (zero_lt_one.trans_le hq)
  have htail := (tendsto_iff_tendsto_subseq_of_monotone (fkgq_free_monotone N hp hp1 hq hS)
    ((tendsto_sub_atTop_nat N).comp hψ.tendsto_atTop)).mpr (fkgq_tendsto_tail_subseq (f := f) hψ
      (hconv.tendsto_real_of_isClopen (isClopen_boxRestrict_preimage N S)))
  exact (Filter.tendsto_add_atTop_iff_nat N).mp (by simpa [Nat.add_comm] using htail)

lemma fkgq_wired_infinite_measure (N : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {S : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hS : IsIncreasing S) :
    Tendsto (fun m => (wiredFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S)) atTop
      (nhds ((wiredInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' S))) := by
  let f := fun m => (wiredFiniteMeasure d m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
    (boxRestrict d N ⁻¹' S)
  obtain ⟨ψ, hψ, hconv⟩ := wiredInfiniteVolume_isLimit d hp hp1 (zero_lt_one.trans_le hq)
  have htail := (tendsto_iff_tendsto_subseq_of_antitone (fkgq_wired_antitone N hp hp1 hq hS)
    ((tendsto_sub_atTop_nat N).comp hψ.tendsto_atTop)).mpr (fkgq_tendsto_tail_subseq (f := f) hψ
      (hconv.tendsto_real_of_isClopen (isClopen_boxRestrict_preimage N S)))
  exact (Filter.tendsto_add_atTop_iff_nat N).mp (by simpa [Nat.add_comm] using htail)

/-! ## B. Free energies -/

lemma fkgq_ivp_eq_edgeFE (d n : ℕ) (s q : ℝ) (hq : 0 < q)
    (hE : 0 < (boxGraph d n).edgeFinset.card) :
    ivp2_ambientTiltLogZ (boxGraph d n) q s
      = (ecz_NE (boxGraph d n) : ℝ) / ((boxGraph d n).edgeFinset.card : ℝ) * Real.log 2
        + StatMech.Walls.fkc_edgeFreeEnergy d s q n := by
  unfold ivp2_ambientTiltLogZ StatMech.Walls.fkc_edgeFreeEnergy
  set p := fsc_logistic s
  have hp0 : (0 : ℝ) < p := fsc_logistic_pos s
  have hp1 : p < 1 := fsc_logistic_lt_one s
  have hfact := ecz_factorization (boxGraph d n) p q
  have hZE : 0 < ecz_fkZEdge (boxGraph d n) p q := ecz_fkZEdge_pos _ hp0 hp1 hq
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ecz_NE (boxGraph d n) := by positivity
  rw [hfact, Real.log_mul h2.ne' hZE.ne', Real.log_pow]
  have hEne : ((boxGraph d n).edgeFinset.card : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
  field_simp
  ring

lemma fkgq_centered_eq_edgeFE (d n : ℕ) (s q : ℝ) (hq : 0 < q)
    (hE : 0 < (boxGraph d n).edgeFinset.card) :
    cfe_centered (boxGraph d n) q s
      = StatMech.Walls.fkc_edgeFreeEnergy d s q n
        - StatMech.Walls.fkc_edgeFreeEnergy d 0 q n := by
  unfold cfe_centered
  rw [fkgq_ivp_eq_edgeFE d n s q hq hE, fkgq_ivp_eq_edgeFE d n 0 q hq hE]
  ring

/-- For `d ≥ 1` and `q ≥ 1`, the centered tilt free energies of the boxes `Λ_n` converge pointwise
to
a convex function `G` with `G(0) = 0`.
-/
lemma fkgq_centeredConvergence (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (hq : 1 ≤ q) :
    ∃ G : ℝ → ℝ,
      (∀ s, Tendsto (fun n => cfe_centered (boxGraph d n) q s) atTop (nhds (G s)))
        ∧ ConvexOn ℝ Set.univ G ∧ G 0 = 0 := by
  have hq0 := zero_lt_one.trans_le hq
  have hedge : ∀ n, 1 ≤ n → 0 < (boxGraph d n).edgeFinset.card :=
    fun n hn => ecz_box_edge_pos d hd hn
  have hconvEdge : ∀ s, ∃ L : ℝ,
      Tendsto (fun n => StatMech.Walls.fkc_edgeFreeEnergy d s q n) atTop (nhds L) := by
    intro s
    obtain ⟨ρ, hρ⟩ := StatMech.Walls.fkc_perEdgeDensityConverges d hd s q hq
    refine ⟨_, (hρ.const_sub (Real.log (1 + Real.exp s))).congr fun n => ?_⟩
    rw [StatMech.Walls.fkc_edgeFreeEnergy_eq]
    ring
  choose F hF using hconvEdge
  have hGlim : ∀ s, Tendsto (fun n => cfe_centered (boxGraph d n) q s) atTop
      (nhds (F s - F 0)) := by
    intro s
    refine Tendsto.congr' ?_ ((hF s).sub (hF 0))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (fkgq_centered_eq_edgeFE d n s q hq0 (hedge n hn)).symm
  exact ⟨fun s => F s - F 0, hGlim, ivp2_convexOn_of_tendsto
    (fun n => cfe_centered (boxGraph d (n + 1)) q) _
    (fun n => cfe_centered_convexOn (boxGraph d (n + 1)) q hq0 (hedge (n + 1) (by omega)))
    fun s => (hGlim s).comp (tendsto_add_atTop_nat 1), sub_self _⟩

/-! ## C. Bulk collapse of average densities -/

/-- The average edge density `|E|^{-1} E_{φ_{G,p,q}}[#open edges]` at `p = logistic(s)`. -/
noncomputable def fkgq_avgDensity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q s : ℝ) : ℝ :=
  (1 / (G.edgeFinset.card : ℝ))
    * fkExpect G (fsc_logistic s) q (fun ω => (openCount G ω : ℝ))

lemma fkgq_avgDensity_eq_sum_edgeMarg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q s : ℝ) :
    fkgq_avgDensity G q s = (1 / (G.edgeFinset.card : ℝ)) *
      ∑ e ∈ G.edgeFinset, edgeMargProb (fkProb G (fsc_logistic s) q) e := by
  unfold fkgq_avgDensity
  rw [← dfi_openEdgeCount_expect]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun ω _ =>
    (congrArg _ (adc_openCount_eq_sum G ω)).trans (mul_comm _ _))

/-- Suppose that every `Λ_n` with `n ≥ 1` has an edge, that all pairs `e` of vertices of `Λ_n` carry
weights `marg n e` in `[0, 1]` whose average over the edges of `Λ_n` (`0` if there are none) is
`avg n`, and that `L` is in `[0, 1]`. If for every `n` the weights on a set `In n` of edges of `Λ_n`
are within `δ n` of `L`, where `δ n ≥ 0` tends to `0`, and the fraction of edges of `Λ_n` outside
`In n` tends to `0`, then `avg n` tends to `L`. -/
private lemma fkgq_bulkCollapse {avg : ℕ → ℝ} {marg : (n : ℕ) → Sym2 (boxVerts d n) → ℝ}
    (havg : ∀ n, avg n = (1 / ((boxGraph d n).edgeFinset.card : ℝ)) *
      ∑ e ∈ (boxGraph d n).edgeFinset, marg n e)
    (h0 : ∀ n e, 0 ≤ marg n e) (h1 : ∀ n e, marg n e ≤ 1)
    (hbox1 : ∀ n, 1 ≤ n → 0 < (boxGraph d n).edgeFinset.card)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) {In : (n : ℕ) → Finset (Sym2 (boxVerts d n))}
    (hIE : ∀ n, In n ⊆ (boxGraph d n).edgeFinset)
    {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (nhds 0))
    (hin : ∀ n, ∀ e ∈ In n, |marg n e - L| ≤ δ n)
    (hbdy : Tendsto (fun n => (((boxGraph d n).edgeFinset.card - (In n).card : ℝ)) /
      (boxGraph d n).edgeFinset.card) atTop (nhds 0)) :
    Tendsto avg atTop (nhds L) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [havg]
  exact adc_absavg_tendsto (ι := fun n => Sym2 (boxVerts d (n + 1))) _ (fun n => In (n + 1))
    (fun n => marg (n + 1)) L (fun n => δ (n + 1)) (fun n => hIE (n + 1))
    (fun n e _ => h0 (n + 1) e) (fun n e _ => h1 (n + 1) e) hL0 hL1 (fun n => hδ0 (n + 1))
    (hδlim.comp (tendsto_add_atTop_nat 1)) (fun n => hin (n + 1))
    (fun n => hbox1 (n + 1) (by omega)) (hbdy.comp (tendsto_add_atTop_nat 1))

lemma fkgq_freeBulkCollapse_n1 (q s : ℝ) (hq : 0 < q)
    (hbox1 : ∀ n, 1 ≤ n → 0 < (boxGraph d n).edgeFinset.card)
    (L : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (In : (n : ℕ) → Finset (Sym2 (boxVerts d n)))
    (hIE : ∀ n, In n ⊆ (boxGraph d n).edgeFinset)
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (nhds 0))
    (hin : ∀ n, ∀ e ∈ In n,
      |edgeMargProb (fkProb (boxGraph d n) (fsc_logistic s) q) e - L| ≤ δ n)
    (hbdy : Tendsto (fun n =>
        (((boxGraph d n).edgeFinset.card - (In n).card : ℝ)) /
          (boxGraph d n).edgeFinset.card) atTop (nhds 0)) :
    Tendsto (fun n => fkgq_avgDensity (boxGraph d n) q s) atTop (nhds L) :=
  fkgq_bulkCollapse (fun n => fkgq_avgDensity_eq_sum_edgeMarg (boxGraph d n) q s)
    (fun _ => adc_edgeMargProb_fkProb_nonneg _ (fsc_logistic_pos s) (fsc_logistic_lt_one s) hq)
    (fun _ => adc_edgeMargProb_fkProb_le_one _ (fsc_logistic_pos s) (fsc_logistic_lt_one s) hq)
    hbox1 hL0 hL1 hIE hδ0 hδlim hin hbdy

lemma fkgq_wiredBulkCollapse_n1 (q s : ℝ) (hq : 0 < q)
    (hbox1 : ∀ n, 1 ≤ n → 0 < (boxGraph d n).edgeFinset.card)
    (L : ℝ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (In : (n : ℕ) → Finset (Sym2 (boxVerts d n)))
    (hIE : ∀ n, In n ⊆ (boxGraph d n).edgeFinset)
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (nhds 0))
    (hin : ∀ n, ∀ e ∈ In n,
      |edgeMargProb (wiredFkProb (boxGraph d n) (boxBoundary d n)
          (fsc_logistic s) q) e - L| ≤ δ n)
    (hbdy : Tendsto (fun n =>
        (((boxGraph d n).edgeFinset.card - (In n).card : ℝ)) /
          (boxGraph d n).edgeFinset.card) atTop (nhds 0)) :
    Tendsto (fun n => wpd_avgWiredDensity (boxGraph d n) (boxBoundary d n) q s)
      atTop (nhds L) :=
  fkgq_bulkCollapse
    (fun n => wpd_avgWiredDensity_eq_sum_edgeMarg (boxGraph d n) (boxBoundary d n) q s)
    (fun _ => ubd_edgeMargProb_wiredFkProb_nonneg _ _
      (fsc_logistic_pos s) (fsc_logistic_lt_one s) hq)
    (fun _ => ubd_edgeMargProb_wiredFkProb_le_one _ _
      (fsc_logistic_pos s) (fsc_logistic_lt_one s) hq)
    hbox1 hL0 hL1 hIE hδ0 hδlim hin hbdy

lemma fkgq_centered_hasDerivAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (hq : 0 < q)
    (hE : 0 < G.edgeFinset.card) (s : ℝ) :
    HasDerivAt (cfe_centered G q) (fkgq_avgDensity G q s) s := by
  have hbase := ivp2_ambientTiltLogZ_hasDerivAt G q hq hE s
  have hmean := ivp2_cgfMean_eq_openCount_expect G q hq s
  have hderiv : HasDerivAt (ivp2_ambientTiltLogZ G q) (fkgq_avgDensity G q s) s := by
    rw [← hmean] at hbase
    simpa [fkgq_avgDensity] using hbase
  exact hderiv.sub_const (ivp2_ambientTiltLogZ G q 0)

lemma fkgq_wiredCentered_hasDerivAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (bdry : V → Prop)
    (q : ℝ) (hq : 0 < q) (hE : 0 < G.edgeFinset.card) (s : ℝ) :
    HasDerivAt (cfe_wiredCentered G bdry q) (wpd_avgWiredDensity G bdry q s) s := by
  classical
  exact (wpd_wiredAmbientTiltLogZ_hasDerivAt G bdry q hq hE s).sub_const
    (wpd_wiredAmbientTiltLogZ G bdry q 0)

lemma fkgq_wiredCentered_tendsto (d : ℕ) (hd : 1 ≤ d) (q : ℝ) (hq : 1 ≤ q)
    {G : ℝ → ℝ} (s : ℝ)
    (hfree : Tendsto (fun n => cfe_centered (boxGraph d n) q s) atTop (nhds (G s))) :
    Tendsto (fun n => cfe_wiredCentered (boxGraph d n) (boxBoundary d n) q s)
      atTop (nhds (G s)) := by
  have hdiff : ∀ u : ℝ, Tendsto (fun n => ivp2_ambientTiltLogZ (boxGraph d n) q u
        - wpd_wiredAmbientTiltLogZ (boxGraph d n) (boxBoundary d n) q u) atTop (nhds 0) := by
    intro u
    have hsv := (fup_surfaceVolume_tendsto_zero d hd).mul_const (Real.log q)
    rw [zero_mul] at hsv
    refine squeeze_zero_norm' ?_ hsv
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact wpd_ambientTiltLogZ_sub_le (boxGraph d n) (boxBoundary d n) hq
      (ecz_box_edge_pos d hd hn) u
  have h := hfree.sub ((hdiff s).sub (hdiff 0))
  rw [sub_zero, sub_zero] at h
  refine h.congr fun n => ?_
  unfold cfe_centered cfe_wiredCentered
  ring

/-! ## D. Box restrictions of the infinite-volume measures -/

/-- The mass function on configurations of `Λ_N` of the free infinite-volume measure at
`p = logistic(s)`.
-/
noncomputable def fkgq_freeMass (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ) :
    ConfigSpace (Sym2 (boxVerts d N)) → ℝ := fun ω =>
  (freeInfiniteVolume d (fsc_logistic_pos s) (fsc_logistic_lt_one s)
      (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d)))).real
    (boxRestrict d N ⁻¹' {ω})

/-- The mass function on configurations of `Λ_N` of the wired infinite-volume measure at
`p = logistic(s)`.
-/
noncomputable def fkgq_wiredMass (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ) :
    ConfigSpace (Sym2 (boxVerts d N)) → ℝ := fun ω =>
  (wiredInfiniteVolume d (fsc_logistic_pos s) (fsc_logistic_lt_one s)
      (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d)))).real
    (boxRestrict d N ⁻¹' {ω})

lemma fkgq_freeMass_nonneg (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ) :
    0 ≤ fkgq_freeMass d N q hq s := fun _ => measureReal_nonneg

lemma fkgq_wiredMass_nonneg (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ) :
    0 ≤ fkgq_wiredMass d N q hq s := fun _ => measureReal_nonneg

lemma fkgq_freeMass_sum_one (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ) :
    ∑ ω, fkgq_freeMass d N q hq s ω = 1 :=
  fuc_sum_real_preimage_eq_one _ (boxRestrict d N) (continuous_boxRestrict d N).measurable

lemma fkgq_wiredMass_sum_one (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ) :
    ∑ ω, fkgq_wiredMass d N q hq s ω = 1 :=
  fuc_sum_real_preimage_eq_one _ (boxRestrict d N) (continuous_boxRestrict d N).measurable

lemma fkgq_eventMass_free (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ)
    (A : Set (ConfigSpace (Sym2 (boxVerts d N)))) :
    eventMassProb (fkgq_freeMass d N q hq s) A
      = (freeInfiniteVolume d (fsc_logistic_pos s) (fsc_logistic_lt_one s)
          (zero_lt_one.trans_le hq) : Measure _).real (boxRestrict d N ⁻¹' A) := by
  unfold eventMassProb fkgq_freeMass
  rw [fuc_real_preimage_eq_indicator_sum _ (boxRestrict d N)
    (continuous_boxRestrict d N).measurable A]

lemma fkgq_eventMass_wired (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ)
    (A : Set (ConfigSpace (Sym2 (boxVerts d N)))) :
    eventMassProb (fkgq_wiredMass d N q hq s) A
      = (wiredInfiniteVolume d (fsc_logistic_pos s) (fsc_logistic_lt_one s)
          (zero_lt_one.trans_le hq) : Measure _).real (boxRestrict d N ⁻¹' A) := by
  unfold eventMassProb fkgq_wiredMass
  rw [fuc_real_preimage_eq_indicator_sum _ (boxRestrict d N)
    (continuous_boxRestrict d N).measurable A]

/-- For `0 < p < 1` and `q > 0`, the free density of a pair `e` of vertices of `Λ_N` is the mass
that the free infinite-volume measure gives to the event that `e` is open in the restriction to
`Λ_N`. -/
private lemma fkgq_freeEdgeDensity_eq (N : ℕ) (e : Sym2 (boxVerts d N)) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    freeEdgeDensity d q (edgeIncl d N e) p
      = (freeInfiniteVolume d hp hp1 hq : Measure _).real
          (boxRestrict d N ⁻¹' boxEdgeOpenEvent d N e) := by
  unfold freeEdgeDensity
  rw [dite_eq_left ⟨hp, hp1, hq⟩, fkEdgeOpenEvent_edgeIncl_eq_boxRestrict]

/-- For `0 < p < 1` and `q > 0`, the wired density of a pair `e` of vertices of `Λ_N` is the mass
that the wired infinite-volume measure gives to the event that `e` is open in the restriction to
`Λ_N`. -/
private lemma fkgq_wiredEdgeDensity_eq (N : ℕ) (e : Sym2 (boxVerts d N)) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    wiredEdgeDensity d q (edgeIncl d N e) p
      = (wiredInfiniteVolume d hp hp1 hq : Measure _).real
          (boxRestrict d N ⁻¹' boxEdgeOpenEvent d N e) := by
  unfold wiredEdgeDensity
  rw [dite_eq_left ⟨hp, hp1, hq⟩, fkEdgeOpenEvent_edgeIncl_eq_boxRestrict]

lemma fkgq_edgeMarg_free (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ)
    (e : Sym2 (boxVerts d N)) :
    edgeMargProb (fkgq_freeMass d N q hq s) e
      = freeEdgeDensity d q (edgeIncl d N e) (fsc_logistic s) := by
  rw [fuc_edgeMargProb_eq_eventMassProb, fkgq_eventMass_free, fkgq_freeEdgeDensity_eq]

lemma fkgq_edgeMarg_wired (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ)
    (e : Sym2 (boxVerts d N)) :
    edgeMargProb (fkgq_wiredMass d N q hq s) e
      = wiredEdgeDensity d q (edgeIncl d N e) (fsc_logistic s) := by
  rw [fuc_edgeMargProb_eq_eventMassProb, fkgq_eventMass_wired, fkgq_wiredEdgeDensity_eq]

lemma fkgq_freeIV_le_wiredIV (d N : ℕ) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {A : Set (ConfigSpace (Sym2 (boxVerts d N)))} (hA : IsIncreasing A) :
    (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' A)
      ≤ (wiredInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (boxRestrict d N ⁻¹' A) := by
  have hf := fkgq_free_infinite_measure N hp hp1 hq hA
  have hw := fkgq_wired_infinite_measure N hp hp1 hq hA
  refine le_of_tendsto_of_tendsto hf hw (Filter.Eventually.of_forall (fun m => ?_))
  exact (freeFiniteMeasure_dominated d m hp hp1 hq).real _
    ((continuous_boxRestrict d N).measurable MeasurableSet.of_discrete)
    (fun a b hab ha => hA (monotone_boxRestrict d N hab) ha)

lemma fkgq_dominated (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) (s : ℝ) :
    measOfMass (fkgq_freeMass d N q hq s) ≼ measOfMass (fkgq_wiredMass d N q hq s) := by
  intro A _ hA
  apply (ENNReal.toReal_le_toReal
    (measure_ne_top (measOfMass (fkgq_freeMass d N q hq s)) A)
    (measure_ne_top (measOfMass (fkgq_wiredMass d N q hq s)) A)).mp
  change (measOfMass (fkgq_freeMass d N q hq s)).real A ≤
    (measOfMass (fkgq_wiredMass d N q hq s)).real A
  rw [measOfMass_real_eq_indicator_sum _ (fkgq_freeMass_nonneg d N q hq s) A,
    measOfMass_real_eq_indicator_sum _ (fkgq_wiredMass_nonneg d N q hq s) A]
  change eventMassProb (fkgq_freeMass d N q hq s) A
    ≤ eventMassProb (fkgq_wiredMass d N q hq s) A
  rw [fkgq_eventMass_free, fkgq_eventMass_wired]
  exact fkgq_freeIV_le_wiredIV d N (fsc_logistic_pos s) (fsc_logistic_lt_one s) hq hA

lemma fkgq_hcoup (d N : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    ∀ s : ℝ, ∃ P : ConfigSpace (Sym2 (boxVerts d N)) × ConfigSpace (Sym2 (boxVerts d N)) → ℝ,
      IsMonotoneCouplingFun P (fkgq_freeMass d N q hq s) (fkgq_wiredMass d N q hq s) :=
  fun s => fuc_isMonotoneCouplingFun_of_dominated
    (fkgq_freeMass_nonneg d N q hq s) (fkgq_wiredMass_nonneg d N q hq s)
    (fkgq_freeMass_sum_one d N q hq s) (fkgq_wiredMass_sum_one d N q hq s)
    (fkgq_dominated d N q hq s)

/-! ## E. Edge densities in finite and infinite volume -/

/-- For `N ≤ m` and a pair `e` of vertices of `Λ_N`, a configuration has `e` open in its restriction
to `Λ_N` if and only if it has `e` open in its restriction to `Λ_m`. -/
private lemma fkgq_boxEdgeOpenEvent_preimage {N m : ℕ} (hNm : N ≤ m) (e : Sym2 (boxVerts d N)) :
    boxRestrict d N ⁻¹' boxEdgeOpenEvent d N e
      = boxRestrict d m ⁻¹' boxEdgeOpenEvent d m (innerEdgeLE d hNm e) :=
  fkgq_boxRestrict_preimage hNm _

lemma fkgq_free_finite_mass_eq_edgeMarg (N m : ℕ) (hNm : N ≤ m)
    (e : Sym2 (boxVerts d N)) {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    (freeFiniteMeasure d m hp hp1 hq : Measure _).real
        (boxRestrict d N ⁻¹' boxEdgeOpenEvent d N e)
      = edgeMargProb (fkProb (boxGraph d m) p q) (innerEdgeLE d hNm e) := by
  rw [fkgq_boxEdgeOpenEvent_preimage hNm, freeFiniteMeasure_real_boxRestrictEvent m hp hp1 hq _
    (measurableSet_boxRestrict_preimage m _)]
  exact Finset.sum_congr rfl (fun ω _ => by rw [dfi_indicator_boxEdgeOpenEvent])

lemma fkgq_wired_finite_mass_eq_edgeMarg (N m : ℕ) (hNm : N ≤ m)
    (e : Sym2 (boxVerts d N)) {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    (wiredFiniteMeasure d m hp hp1 hq : Measure _).real
        (boxRestrict d N ⁻¹' boxEdgeOpenEvent d N e)
      = edgeMargProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p q)
          (innerEdgeLE d hNm e) := by
  rw [fkgq_boxEdgeOpenEvent_preimage hNm, fkgq_wiredFiniteMeasure_real_boxRestrictEvent m hp hp1 hq
    _ (measurableSet_boxRestrict_preimage m _)]
  exact Finset.sum_congr rfl (fun ω _ => by rw [dfi_indicator_boxEdgeOpenEvent])

lemma fkgq_free_density_eq_limit (N : ℕ) (e : Sym2 (boxVerts d N))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    Tendsto (fun k => edgeMargProb (fkProb (boxGraph d (N + k)) p q)
        (innerEdgeLE d (Nat.le_add_right N k) e)) atTop
      (nhds (freeEdgeDensity d q (edgeIncl d N e) p)) := by
  rw [fkgq_freeEdgeDensity_eq N e hp hp1 (zero_lt_one.trans_le hq)]
  exact ((fkgq_free_infinite_measure N hp hp1 hq (boxEdgeOpenEvent_isIncreasing d N e)).comp
    (dfi_tendsto_add_left N)).congr fun k =>
      fkgq_free_finite_mass_eq_edgeMarg N (N + k) _ e hp hp1 _

lemma fkgq_wired_density_eq_limit (N : ℕ) (e : Sym2 (boxVerts d N))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    Tendsto (fun k => edgeMargProb
        (wiredFkProb (boxGraph d (N + k)) (boxBoundary d (N + k)) p q)
        (innerEdgeLE d (Nat.le_add_right N k) e)) atTop
      (nhds (wiredEdgeDensity d q (edgeIncl d N e) p)) := by
  rw [fkgq_wiredEdgeDensity_eq N e hp hp1 (zero_lt_one.trans_le hq)]
  exact ((fkgq_wired_infinite_measure N hp hp1 hq (boxEdgeOpenEvent_isIncreasing d N e)).comp
    (dfi_tendsto_add_left N)).congr fun k =>
      fkgq_wired_finite_mass_eq_edgeMarg N (N + k) _ e hp hp1 _

/-! ## F. Symmetry and translation invariance of densities -/

lemma fkgq_box_free_edgeMarg_inv (S : BoxSym d) (m : ℕ) (p q : ℝ)
    (e : Sym2 (boxVerts d m)) :
    edgeMargProb (fkProb (boxGraph d m) p q) (Sym2.map (S.lift m) e)
      = edgeMargProb (fkProb (boxGraph d m) p q) e :=
  fkTI_edgeMargProb_fkProb_reCfg (boxGraph d m) (S.lift m) (S.lift_adj m) p q e

lemma fkgq_box_wired_edgeMarg_inv (S : BoxSym d) (m : ℕ) (p q : ℝ)
    (e : Sym2 (boxVerts d m)) :
    edgeMargProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p q)
        (Sym2.map (S.lift m) e)
      = edgeMargProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p q) e :=
  fkTI_edgeMargProb_wiredFkProb_reCfg (boxGraph d m) (boxBoundary d m) (S.lift m)
    (S.lift_adj m) (S.lift_boundary m) p q e

lemma fkgq_free_density_boxSym (S : BoxSym d) (N : ℕ) (e : Sym2 (boxVerts d N))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (edgeIncl d N e) p
      = freeEdgeDensity d q (edgeIncl d N (Sym2.map (S.lift N) e)) p := by
  have h1 := fkgq_free_density_eq_limit N e hp hp1 hq
  have h2 := fkgq_free_density_eq_limit N (Sym2.map (S.lift N) e) hp hp1 hq
  refine tendsto_nhds_unique h1 (h2.congr (fun k => ?_))
  rw [← S.lift_innerEdgeLE (Nat.le_add_right N k) e,
    fkgq_box_free_edgeMarg_inv S (N + k) p q]

lemma fkgq_wired_density_boxSym (S : BoxSym d) (N : ℕ) (e : Sym2 (boxVerts d N))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    wiredEdgeDensity d q (edgeIncl d N e) p
      = wiredEdgeDensity d q (edgeIncl d N (Sym2.map (S.lift N) e)) p := by
  have h1 := fkgq_wired_density_eq_limit N e hp hp1 hq
  have h2 := fkgq_wired_density_eq_limit N (Sym2.map (S.lift N) e) hp hp1 hq
  refine tendsto_nhds_unique h1 (h2.congr (fun k => ?_))
  rw [← S.lift_innerEdgeLE (Nat.le_add_right N k) e,
    fkgq_box_wired_edgeMarg_inv S (N + k) p q]

lemma fkgq_free_per_edge_upper (n : ℕ) (e : Sym2 (boxVerts d n))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    edgeMargProb (fkProb (boxGraph d n) p q) e
      ≤ freeEdgeDensity d q (edgeIncl d n e) p := by
  have hS := boxEdgeOpenEvent_isIncreasing d n e
  have h := (fkgq_free_monotone n hp hp1 hq hS).ge_of_tendsto ((fkgq_free_infinite_measure n hp hp1
    hq hS).comp (dfi_tendsto_add_left n)) 0
  rwa [← fkgq_freeEdgeDensity_eq, fkgq_free_finite_mass_eq_edgeMarg n (n + 0) le_rfl,
    bdp_innerEdgeLE_refl n e] at h

lemma fkgq_wired_per_edge_lower (n : ℕ) (e : Sym2 (boxVerts d n))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    wiredEdgeDensity d q (edgeIncl d n e) p
      ≤ edgeMargProb (wiredFkProb (boxGraph d n) (boxBoundary d n) p q) e := by
  have hS := boxEdgeOpenEvent_isIncreasing d n e
  have h := (fkgq_wired_antitone n hp hp1 hq hS).le_of_tendsto ((fkgq_wired_infinite_measure n hp
    hp1 hq hS).comp (dfi_tendsto_add_left n)) 0
  rwa [← fkgq_wiredEdgeDensity_eq, fkgq_wired_finite_mass_eq_edgeMarg n (n + 0) le_rfl,
    bdp_innerEdgeLE_refl n e] at h

/-- The box of radius `R` translated by a site `a ∈ Λ_M` lies in `Λ_n` whenever `R + M ≤ n`. -/
private lemma fkgq_transBox_subset_box_of_le (R M n : ℕ) {a : Site d} (ha : a ∈ box d M)
    (h : R + M ≤ n) : fvs_transBox d R a ⊆ box d n := by
  have hrad : flc_vrad a ≤ M := Finset.sup_le_iff.mpr fun i _ => ha i
  exact (flc_transBox_subset_box a R).trans (box_mono d (by omega))

lemma fkgq_free_offCentre_lower (R n : ℕ) (hRn : R ≤ n) (hmn : n - R ≤ n)
    (u v : boxVerts d (n - R)) {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (c0 : (0 : Site d) ∈ box d R) (cw : ((v : Site d) - (u : Site d)) ∈ box d R) :
    edgeMargProb (fkProb (boxGraph d R) p q)
        (s((⟨(0 : Site d), c0⟩ : boxVerts d R),
          (⟨(v : Site d) - (u : Site d), cw⟩ : boxVerts d R)))
      ≤ edgeMargProb (fkProb (boxGraph d n) p q)
          (innerEdgeLE d hmn (s(u, v) : Sym2 (boxVerts d (n - R)))) := by
  have hsub := fkgq_transBox_subset_box_of_le R (n - R) n u.2 (by omega)
  have hdom := bdp_latticeFree_multiMass_dominated (flc_incl hsub) (flc_incl_val hsub)
    (flc_incl_injective hsub) hp hp1 hq
    {Sym2.map (fvs_transEquiv d R u) s(⟨0, c0⟩, ⟨(v : Site d) - (u : Site d), cw⟩)}
  rw [Finset.image_singleton, ← bdp_edgeMargProb_eq_med_singleton,
    ← bdp_edgeMargProb_eq_med_singleton, ocs_innerEdge_recentre d R n _ hmn u v hsub c0 cw] at hdom
  exact (fvs_box_translation_edgeMarg d R u _).2.symm.trans_le hdom

lemma fkgq_wired_offCentre_upper (R n : ℕ) (hR : 1 ≤ R) (hRn1 : R + 1 ≤ n)
    (hmn : n - R - 1 ≤ n) (u v : boxVerts d (n - R - 1))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (c0 : (0 : Site d) ∈ box d R) (cw : ((v : Site d) - (u : Site d)) ∈ box d R) :
    edgeMargProb (wiredFkProb (boxGraph d n) (boxBoundary d n) p q)
        (innerEdgeLE d hmn (s(u, v) : Sym2 (boxVerts d (n - R - 1))))
      ≤ edgeMargProb (wiredFkProb (boxGraph d R) (boxBoundary d R) p q)
          (s((⟨(0 : Site d), c0⟩ : boxVerts d R),
            (⟨(v : Site d) - (u : Site d), cw⟩ : boxVerts d R))) := by
  have hsub := fkgq_transBox_subset_box_of_le R (n - R - 1) n u.2 (by omega)
  have hdom := ocd_latticeWired_multiMass_dominated (flc_incl hsub) (flc_incl_val hsub)
    (flc_incl_injective hsub) (boxBoundary d n) (fvs_transBoxBoundary d R u)
    (ocs_wired_margin d R n u u.2 hRn1 hsub) (flc_hbdryIn_transBox hR (u : Site d))
    hp hp1 hq {Sym2.map (fvs_transEquiv d R u) s(⟨0, c0⟩, ⟨(v : Site d) - (u : Site d), cw⟩)}
  rw [Finset.image_singleton, ← bdp_edgeMargProb_eq_med_singleton,
    ← bdp_edgeMargProb_eq_med_singleton, ocs_innerEdge_recentre d R n _ hmn u v hsub c0 cw] at hdom
  exact hdom.trans_eq (fvs_box_translation_edgeMarg d R u _).1

lemma fkgq_transBox_subset_box_add (m : ℕ) (a : Site d) :
    fvs_transBox d m a ⊆ box d (m + Finset.univ.sup (fun i => (a i).natAbs)) :=
  flc_transBox_subset_box a m

private lemma fkgq_edgeIncl_translate {N M : ℕ} (eb : Sym2 (boxVerts d N)) (a : Site d)
    (hsub : fvs_transBox d N a ⊆ box d M) :
    edgeIncl d M (ocd_innerEdge (flc_incl hsub) (Sym2.map (fvs_transEquiv d N a) eb))
      = Sym2.map (fun x => x + a) (edgeIncl d N eb) := by
  unfold edgeIncl
  rw [flc_valMap_ocd_innerEdge, Sym2.map_map, Sym2.map_map]
  rfl

private lemma fkgq_translate_mem_range {N : ℕ} (eb : Sym2 (boxVerts d N)) (a : Site d) :
    Sym2.map (fun x => x + a) (edgeIncl d N eb) ∈ Set.range (edgeIncl d (N + flc_vrad a + 1)) :=
  ⟨_, fkgq_edgeIncl_translate eb a ((flc_transBox_subset_box a N).trans
    (box_mono d (Nat.le_succ _)))⟩

lemma fkgq_density_translate_order (N : ℕ) (eb : Sym2 (boxVerts d N)) (a : Site d)
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (edgeIncl d N eb) p
        ≤ freeEdgeDensity d q (Sym2.map (fun x => x + a) (edgeIncl d N eb)) p
      ∧ wiredEdgeDensity d q (Sym2.map (fun x => x + a) (edgeIncl d N eb)) p
        ≤ wiredEdgeDensity d q (edgeIncl d N eb) p := by
  let M := N + flc_vrad a + 1
  obtain ⟨ebA, hA⟩ := fkgq_translate_mem_range eb a
  rw [← hA]
  refine And.imp (le_of_tendsto_of_tendsto (fkgq_free_density_eq_limit N eb hp hp1 hq)
      (fkgq_free_density_eq_limit M ebA hp hp1 hq))
    (le_of_tendsto_of_tendsto (fkgq_wired_density_eq_limit M ebA hp hp1 hq)
      (fkgq_wired_density_eq_limit N eb hp hp1 hq)) ?_
  apply Filter.eventually_and.mp
  filter_upwards [eventually_ge_atTop 1] with k hk
  -- Both comparisons use the same translated edge, one layer inside the larger box.
  let m := N + k
  let n := M + k
  have hinner : fvs_transBox d m a ⊆ box d (n - 1) :=
    (flc_transBox_subset_box a m).trans (box_mono d (by dsimp [n, m, M]; omega))
  have hsub := hinner.trans (box_mono d (Nat.sub_le n 1))
  let em := innerEdgeLE d (Nat.le_add_right N k) eb
  let eS := Sym2.map (fvs_transEquiv d m a) em
  have hedge : ocd_innerEdge (flc_incl hsub) eS = innerEdgeLE d (Nat.le_add_right M k) ebA := by
    apply edgeIncl_injective
    rw [fkgq_edgeIncl_translate, edgeIncl_innerEdgeLE, edgeIncl_innerEdgeLE, hA]
  have htrans := fvs_box_translation_edgeMarg d m a em (p := p) (q := q)
  have hf := bdp_latticeFree_multiMass_dominated (Sin := fvs_transBox d m a)
    (Sout := box d n) (flc_incl hsub) (flc_incl_val hsub) (flc_incl_injective hsub)
    hp hp1 hq {eS}
  have hw := ocd_latticeWired_multiMass_dominated (Sin := fvs_transBox d m a)
    (Sout := box d n) (flc_incl hsub) (flc_incl_val hsub) (flc_incl_injective hsub)
    (boxBoundary d n) (fvs_transBoxBoundary d m a) (fun x hbd => hbd.2 (hinner x.2))
    (flc_hbdryIn_transBox (by dsimp [m]; omega) a) hp hp1 hq {eS}
  rw [Finset.image_singleton, ← bdp_edgeMargProb_eq_med_singleton,
    ← bdp_edgeMargProb_eq_med_singleton, hedge] at hf hw
  exact ⟨htrans.2.symm.trans_le hf, hw.trans_eq htrans.1⟩

lemma fkgq_density_translation_inv (N : ℕ) (eb : Sym2 (boxVerts d N)) (a : Site d)
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (edgeIncl d N eb) p
        = freeEdgeDensity d q (Sym2.map (fun x => x + a) (edgeIncl d N eb)) p
      ∧ wiredEdgeDensity d q (edgeIncl d N eb) p
        = wiredEdgeDensity d q (Sym2.map (fun x => x + a) (edgeIncl d N eb)) p := by
  obtain ⟨hf, hw⟩ := fkgq_density_translate_order N eb a hp hp1 hq
  obtain ⟨ebA, hA⟩ := fkgq_translate_mem_range eb a
  obtain ⟨hfback, hwback⟩ := fkgq_density_translate_order _ ebA (-a) hp hp1 hq
  have hback : Sym2.map (fun x => x + -a) (edgeIncl d _ ebA) = edgeIncl d N eb := by
    rw [hA, Sym2.map_map]
    simp
  rw [hback, hA] at hfback hwback
  exact ⟨le_antisymm hf hfback, le_antisymm hwback hw⟩

private lemma fkgq_exists_edgeIncl (e : Sym2 (Site d)) : ∃ N, e ∈ Set.range (edgeIncl d N) := by
  obtain ⟨N, t, ht⟩ := cdc_finset_in_box {e}
  have he : e ∈ t.image (edgeIncl d N) := by rw [← ht]; exact Finset.mem_singleton_self e
  obtain ⟨eb, _, heb⟩ := Finset.mem_image.mp he
  exact ⟨N, eb, heb⟩

lemma fkgq_free_density_boxSym_lattice (S : BoxSym d) (e : Sym2 (Site d))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (Sym2.map S.τ e) p = freeEdgeDensity d q e p := by
  obtain ⟨N, eb, rfl⟩ := fkgq_exists_edgeIncl e
  rw [← rot_lift_edgeIncl S N eb]
  exact (fkgq_free_density_boxSym S N eb hp hp1 hq).symm

lemma fkgq_wired_density_boxSym_lattice (S : BoxSym d) (e : Sym2 (Site d))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    wiredEdgeDensity d q (Sym2.map S.τ e) p = wiredEdgeDensity d q e p := by
  obtain ⟨N, eb, rfl⟩ := fkgq_exists_edgeIncl e
  rw [← rot_lift_edgeIncl S N eb]
  exact (fkgq_wired_density_boxSym S N eb hp hp1 hq).symm

lemma fkgq_density_translation_inv_lattice (e : Sym2 (Site d)) (a : Site d)
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q e p = freeEdgeDensity d q (Sym2.map (fun x => x + a) e) p ∧
      wiredEdgeDensity d q e p = wiredEdgeDensity d q (Sym2.map (fun x => x + a) e) p := by
  obtain ⟨N, eb, rfl⟩ := fkgq_exists_edgeIncl e
  exact fkgq_density_translation_inv N eb a hp hp1 hq

lemma fkgq_free_density_recentre (x y : Site d) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (s(x, y) : Sym2 (Site d)) p
      = freeEdgeDensity d q (s((0 : Site d), y - x) : Sym2 (Site d)) p := by
  simpa [sub_eq_add_neg] using
    (fkgq_density_translation_inv_lattice (d := d) s(x, y) (-x) hp hp1 hq).1

lemma fkgq_wired_density_recentre (x y : Site d) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    wiredEdgeDensity d q (s(x, y) : Sym2 (Site d)) p
      = wiredEdgeDensity d q (s((0 : Site d), y - x) : Sym2 (Site d)) p := by
  simpa [sub_eq_add_neg] using
    (fkgq_density_translation_inv_lattice (d := d) s(x, y) (-x) hp hp1 hq).2

/-- For `d ≥ 1`, a real function `f` on unordered pairs of sites that is invariant under every box
symmetry takes the same value on each unit edge at the origin as on the reference unit edge. -/
private lemma fkgq_centred_unit_const (f : Sym2 (Site d) → ℝ)
    (hf : ∀ (S : BoxSym d) (e : Sym2 (Site d)), f (Sym2.map S.τ e) = f e) (hd : 0 < d)
    (j : Fin d) (b : Bool) :
    f s((0 : Site d), candMap d (0 : Site d) (j, b)) = f (rot_refUnitEdge d hd) := by
  have hpos : f s((0 : Site d), candMap d (0 : Site d) (j, b))
      = f s((0 : Site d), candMap d (0 : Site d) (j, true)) := by
    cases b with
    | true => rfl
    | false => rw [← hf (fkTI_signFlip d j), rot_map_centred_edge, rot_signFlip_neg_to_pos]
  rw [hpos, ← hf (rot_permBoxSym d (Equiv.swap (⟨0, hd⟩ : Fin d) j)), rot_map_centred_edge]
  change f s((0 : Site d), rot_permEquiv d (Equiv.swap (⟨0, hd⟩ : Fin d) j)
    (candMap d (0 : Site d) (j, true))) = _
  rw [rot_permEquiv_axis_to_zero j hd]
  rfl

lemma fkgq_free_centred_unit_const (hd : 0 < d) (j : Fin d) (b : Bool) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (s((0 : Site d), candMap d (0 : Site d) (j, b)) : Sym2 (Site d)) p
      = freeEdgeDensity d q (rot_refUnitEdge d hd) p :=
  fkgq_centred_unit_const (freeEdgeDensity d q · p)
    (fun S e => fkgq_free_density_boxSym_lattice S e hp hp1 hq) hd j b

lemma fkgq_wired_centred_unit_const (hd : 0 < d) (j : Fin d) (b : Bool) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    wiredEdgeDensity d q (s((0 : Site d), candMap d (0 : Site d) (j, b)) : Sym2 (Site d)) p
      = wiredEdgeDensity d q (rot_refUnitEdge d hd) p :=
  fkgq_centred_unit_const (wiredEdgeDensity d q · p)
    (fun S e => fkgq_wired_density_boxSym_lattice S e hp hp1 hq) hd j b

lemma fkgq_free_edge_const (hd : 0 < d) (x y : Site d)
    (hadj : (hypercubicLattice d).Adj x y) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (s(x, y) : Sym2 (Site d)) p
      = freeEdgeDensity d q (rot_refUnitEdge d hd) p := by
  obtain ⟨⟨j, b⟩, hdir⟩ := rot_edge_dir x y hadj
  rw [fkgq_free_density_recentre x y hp hp1 hq, hdir]
  exact fkgq_free_centred_unit_const hd j b hp hp1 hq

lemma fkgq_wired_edge_const (hd : 0 < d) (x y : Site d)
    (hadj : (hypercubicLattice d).Adj x y) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    wiredEdgeDensity d q (s(x, y) : Sym2 (Site d)) p
      = wiredEdgeDensity d q (rot_refUnitEdge d hd) p := by
  obtain ⟨⟨j, b⟩, hdir⟩ := rot_edge_dir x y hadj
  rw [fkgq_wired_density_recentre x y hp hp1 hq, hdir]
  exact fkgq_wired_centred_unit_const hd j b hp hp1 hq

lemma fkgq_free_box_edge_const (hd : 0 < d) (m : ℕ) (eb : Sym2 (boxVerts d m))
    (heb : eb ∈ (boxGraph d m).edgeFinset) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (edgeIncl d m eb) p
      = freeEdgeDensity d q (rot_refUnitEdge d hd) p := by
  induction eb with
  | mk u v => exact fkgq_free_edge_const hd u v (SimpleGraph.mem_edgeFinset.mp heb) hp hp1 hq

lemma fkgq_wired_box_edge_const (hd : 0 < d) (m : ℕ) (eb : Sym2 (boxVerts d m))
    (heb : eb ∈ (boxGraph d m).edgeFinset) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    wiredEdgeDensity d q (edgeIncl d m eb) p
      = wiredEdgeDensity d q (rot_refUnitEdge d hd) p := by
  induction eb with
  | mk u v => exact fkgq_wired_edge_const hd u v (SimpleGraph.mem_edgeFinset.mp heb) hp hp1 hq

/-! ## G. Average densities -/

lemma fkgq_fkExpect_openCount_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℝ) :
    fkExpect G p q (fun ω => (openCount G ω : ℝ))
      = ∑ e ∈ G.edgeFinset, edgeMargProb (fkProb G p q) e := by
  rw [← dfi_openEdgeCount_expect]
  exact Finset.sum_congr rfl fun ω _ =>
    (congrArg _ (adc_openCount_eq_sum G ω)).trans (mul_comm _ _)

lemma fkgq_avgDensity_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q t : ℝ) :
    fkgq_avgDensity G q t = (1 / (G.edgeFinset.card : ℝ))
      * ∑ e ∈ G.edgeFinset, edgeMargProb (fkProb G (fsc_logistic t) q) e :=
  fkgq_avgDensity_eq_sum_edgeMarg G q t

/-! ## H. Unit-edge marginals and bulk deviation -/

/-- The free marginal on `Λ_{⌊√n⌋}` of the unit edge at the origin in direction `dir`, at
`p = logistic(t)`.
-/
noncomputable def fkgq_unitMarg (d : ℕ) (q : ℝ) (n : ℕ)
    (dir : Fin d × Bool) (t : ℝ) : ℝ :=
  if hR : 1 ≤ Nat.sqrt n then
    edgeMargProb (fkProb (boxGraph d (Nat.sqrt n)) (fsc_logistic t) q)
      (ocs_unitEdge d (Nat.sqrt n) hR dir)
  else 0

/-- The wired marginal on `Λ_{⌊√n⌋}` of the unit edge at the origin in direction `dir`, at
`p = logistic(t)`.
-/
noncomputable def fkgq_unitWiredMarg (d : ℕ) (q : ℝ) (n : ℕ)
    (dir : Fin d × Bool) (t : ℝ) : ℝ :=
  if hR : 1 ≤ Nat.sqrt n then
    edgeMargProb (wiredFkProb (boxGraph d (Nat.sqrt n)) (boxBoundary d (Nat.sqrt n))
      (fsc_logistic t) q) (ocs_unitEdge d (Nat.sqrt n) hR dir)
  else 0

private lemma fkgq_unitEdge_tendsto_sqrt (dir : Fin d × Bool)
    (marg : (R : ℕ) → Sym2 (boxVerts d R) → ℝ) {L : ℝ}
    (hlim : Tendsto (fun k => marg (1 + k)
      (innerEdgeLE d (Nat.le_add_right 1 k) (ocs_unitEdge d 1 (le_refl 1) dir))) atTop (𝓝 L)) :
    Tendsto (fun n => if h : 1 ≤ Nat.sqrt n then
      marg (Nat.sqrt n) (ocs_unitEdge d (Nat.sqrt n) h dir) else 0) atTop (𝓝 L) := by
  -- Recover convergence over all radii before reindexing by the integer square root.
  let f (r : ℕ) := if h : 1 ≤ r then marg r (ocs_unitEdge d r h dir) else 0
  have hf : Tendsto f atTop (𝓝 L) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine hlim.congr fun k => ?_
    rw [Nat.add_comm k 1]
    simp only [f, dite_eq_left (Nat.le_add_right 1 k)]
    rw [ocs_unitEdge_eq_innerEdgeLE d (1 + k)]
  exact hf.comp ocs_sqrt_tendsto_atTop

lemma fkgq_unitMarg_tendsto (q : ℝ) (hq : 1 ≤ q) (dir : Fin d × Bool) (t : ℝ) :
    Tendsto (fun n => fkgq_unitMarg d q n dir t) atTop
      (nhds (freeEdgeDensity d q
        (edgeIncl d 1 (ocs_unitEdge d 1 (le_refl 1) dir)) (fsc_logistic t))) := by
  exact fkgq_unitEdge_tendsto_sqrt dir
    (fun r => edgeMargProb (fkProb (boxGraph d r) (fsc_logistic t) q))
    (fkgq_free_density_eq_limit 1 (ocs_unitEdge d 1 (le_refl 1) dir)
      (fsc_logistic_pos t) (fsc_logistic_lt_one t) hq)

lemma fkgq_unitWiredMarg_tendsto (q : ℝ) (hq : 1 ≤ q) (dir : Fin d × Bool) (t : ℝ) :
    Tendsto (fun n => fkgq_unitWiredMarg d q n dir t) atTop
      (nhds (wiredEdgeDensity d q
        (edgeIncl d 1 (ocs_unitEdge d 1 (le_refl 1) dir)) (fsc_logistic t))) := by
  exact fkgq_unitEdge_tendsto_sqrt dir
    (fun r => edgeMargProb (wiredFkProb (boxGraph d r) (boxBoundary d r) (fsc_logistic t) q))
    (fkgq_wired_density_eq_limit 1 (ocs_unitEdge d 1 (le_refl 1) dir)
      (fsc_logistic_pos t) (fsc_logistic_lt_one t) hq)

/-- The total deviation between the free density of `e` and the free unit-edge marginals on
`Λ_{⌊√n⌋}`, summed over directions.
-/
noncomputable def fkgq_freeDelta (N : ℕ) (e : Sym2 (boxVerts d N))
    (q t : ℝ) (n : ℕ) : ℝ :=
  ∑ dir : Fin d × Bool,
    |freeEdgeDensity d q (edgeIncl d N e) (fsc_logistic t) - fkgq_unitMarg d q n dir t|

/-- The total deviation between the wired unit-edge marginals on `Λ_{⌊√n⌋}` and the wired density
of
`e`, summed over directions.
-/
noncomputable def fkgq_wiredDelta (N : ℕ) (e : Sym2 (boxVerts d N))
    (q t : ℝ) (n : ℕ) : ℝ :=
  ∑ dir : Fin d × Bool,
    |fkgq_unitWiredMarg d q n dir t
      - wiredEdgeDensity d q (edgeIncl d N e) (fsc_logistic t)|

lemma fkgq_freeDelta_tendsto_zero (hd : 1 ≤ d) (N : ℕ) (e : Sym2 (boxVerts d N))
    (he : e ∈ (boxGraph d N).edgeFinset) (q : ℝ) (hq : 1 ≤ q) (t : ℝ) :
    Tendsto (fun n => fkgq_freeDelta N e q t n) atTop (nhds 0) := by
  have hp := fsc_logistic_pos t
  have hp1 := fsc_logistic_lt_one t
  have hdir (dir : Fin d × Bool) := (fkgq_free_box_edge_const hd 1 _
    (ocs_unitEdge1_mem_edgeFinset d dir) hp hp1 hq).trans
      (fkgq_free_box_edge_const hd N e he hp hp1 hq).symm
  unfold fkgq_freeDelta
  simpa [hdir] using tendsto_finsetSum Finset.univ fun dir _ =>
    ((fkgq_unitMarg_tendsto (d := d) q hq dir t).const_sub
      (freeEdgeDensity d q (edgeIncl d N e) (fsc_logistic t))).abs

lemma fkgq_wiredDelta_tendsto_zero (hd : 1 ≤ d) (N : ℕ) (e : Sym2 (boxVerts d N))
    (he : e ∈ (boxGraph d N).edgeFinset) (q : ℝ) (hq : 1 ≤ q) (t : ℝ) :
    Tendsto (fun n => fkgq_wiredDelta N e q t n) atTop (nhds 0) := by
  have hp := fsc_logistic_pos t
  have hp1 := fsc_logistic_lt_one t
  have hdir (dir : Fin d × Bool) := (fkgq_wired_box_edge_const hd 1 _
    (ocs_unitEdge1_mem_edgeFinset d dir) hp hp1 hq).trans
      (fkgq_wired_box_edge_const hd N e he hp hp1 hq).symm
  unfold fkgq_wiredDelta
  simpa [hdir] using tendsto_finsetSum Finset.univ fun dir _ =>
    ((fkgq_unitWiredMarg_tendsto (d := d) q hq dir t).sub_const
      (wiredEdgeDensity d q (edgeIncl d N e) (fsc_logistic t))).abs

lemma fkgq_freeDensity_mem_Icc (N : ℕ) (e : Sym2 (boxVerts d N))
    (q : ℝ) (hq : 1 ≤ q) (t : ℝ) :
    freeEdgeDensity d q (edgeIncl d N e) (fsc_logistic t) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlim := fkgq_free_density_eq_limit (d := d) N e
    (fsc_logistic_pos t) (fsc_logistic_lt_one t) hq
  exact ⟨ge_of_tendsto' hlim fun _ => adc_edgeMargProb_fkProb_nonneg _
      (fsc_logistic_pos t) (fsc_logistic_lt_one t) (zero_lt_one.trans_le hq) _,
    le_of_tendsto' hlim fun _ => adc_edgeMargProb_fkProb_le_one _
      (fsc_logistic_pos t) (fsc_logistic_lt_one t) (zero_lt_one.trans_le hq) _⟩

lemma fkgq_wiredDensity_mem_Icc (N : ℕ) (e : Sym2 (boxVerts d N))
    (q : ℝ) (hq : 1 ≤ q) (t : ℝ) :
    wiredEdgeDensity d q (edgeIncl d N e) (fsc_logistic t) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlim := fkgq_wired_density_eq_limit (d := d) N e
    (fsc_logistic_pos t) (fsc_logistic_lt_one t) hq
  exact ⟨ge_of_tendsto' hlim fun _ => ubd_edgeMargProb_wiredFkProb_nonneg _ _
      (fsc_logistic_pos t) (fsc_logistic_lt_one t) (zero_lt_one.trans_le hq) _,
    le_of_tendsto' hlim fun _ => ubd_edgeMargProb_wiredFkProb_le_one _ _
      (fsc_logistic_pos t) (fsc_logistic_lt_one t) (zero_lt_one.trans_le hq) _⟩

/-- Let `R ≥ 1` and let `u` and `v` be adjacent in the box graph of `Λ_m`. Then `v - u` lies in
`Λ_R` and the pair `{0, v - u}` in `Λ_R` is the unit edge at the origin in some direction. -/
private lemma fkgq_exists_unitEdge {m R : ℕ} (hR : 1 ≤ R) {u v : boxVerts d m}
    (hadj : (boxGraph d m).Adj u v) :
    ∃ (dir : Fin d × Bool) (cw : (v : Site d) - (u : Site d) ∈ box d R),
      s((⟨(0 : Site d), ocs_zero_mem_box d R⟩ : boxVerts d R), ⟨(v : Site d) - (u : Site d), cw⟩)
        = ocs_unitEdge d R hR dir := by
  obtain ⟨dir, hdir⟩ := ocs_edge_dir_candMap d m u v hadj
  refine ⟨dir, hdir ▸ ocs_candMap_mem_box d R hR dir, ?_⟩
  unfold ocs_unitEdge
  simp only [hdir]

lemma fkgq_free_bulk_lower (N : ℕ) (e : Sym2 (boxVerts d N))
    (q : ℝ) (hq : 1 ≤ q) (t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (u v : boxVerts d (n - Nat.sqrt n))
    (hadj : (boxGraph d (n - Nat.sqrt n)).Adj u v) :
    freeEdgeDensity d q (edgeIncl d N e) (fsc_logistic t) - fkgq_freeDelta N e q t n
      ≤ edgeMargProb (fkProb (boxGraph d n) (fsc_logistic t) q)
        (innerEdgeLE d (Nat.sub_le n (Nat.sqrt n))
          (s(u, v) : Sym2 (boxVerts d (n - Nat.sqrt n)))) := by
  have hR : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  obtain ⟨dir, cw, hue⟩ := fkgq_exists_unitEdge hR hadj
  have hlow := fkgq_free_offCentre_lower (d := d) (Nat.sqrt n) n
    (Nat.sqrt_le_self n) (Nat.sub_le n (Nat.sqrt n)) u v
    (fsc_logistic_pos t) (fsc_logistic_lt_one t) hq (ocs_zero_mem_box d _) cw
  have hterm := (le_abs_self _).trans (Finset.single_le_sum (f := fun x =>
    |freeEdgeDensity d q (edgeIncl d N e) (fsc_logistic t) - fkgq_unitMarg d q n x t|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ dir))
  rw [show fkgq_unitMarg d q n dir t = _ from dite_eq_left hR, ← hue] at hterm
  exact (sub_le_comm.mp hterm).trans hlow

lemma fkgq_wired_bulk_upper (N : ℕ) (e : Sym2 (boxVerts d N))
    (q : ℝ) (hq : 1 ≤ q) (t : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (u v : boxVerts d (n - Nat.sqrt n - 1))
    (hadj : (boxGraph d (n - Nat.sqrt n - 1)).Adj u v) :
    edgeMargProb (wiredFkProb (boxGraph d n) (boxBoundary d n) (fsc_logistic t) q)
        (innerEdgeLE d (Nat.sub_le (n - Nat.sqrt n) 1 |>.trans
          (Nat.sub_le n (Nat.sqrt n)))
          (s(u, v) : Sym2 (boxVerts d (n - Nat.sqrt n - 1))))
      ≤ wiredEdgeDensity d q (edgeIncl d N e) (fsc_logistic t) +
        fkgq_wiredDelta N e q t n := by
  have hR : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨dir, cw, hue⟩ := fkgq_exists_unitEdge hR hadj
  have hup := fkgq_wired_offCentre_upper (d := d) (Nat.sqrt n) n hR
    (Nat.sqrt_lt_self (by omega)) ((Nat.sub_le _ 1).trans (Nat.sub_le _ _)) u v
    (fsc_logistic_pos t) (fsc_logistic_lt_one t) hq (ocs_zero_mem_box d _) cw
  have hterm := (le_abs_self _).trans (Finset.single_le_sum (f := fun x =>
    |fkgq_unitWiredMarg d q n x t - wiredEdgeDensity d q (edgeIncl d N e) (fsc_logistic t)|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ dir))
  rw [show fkgq_unitWiredMarg d q n dir t = _ from dite_eq_left hR, ← hue] at hterm
  exact hup.trans (sub_le_iff_le_add'.mp hterm)

/-- If the box graph of radius `m` has an edge `eb`, then `m` is positive. -/
private lemma fkgq_radius_pos_of_edge {m : ℕ} {eb : Sym2 (boxVerts d m)}
    (heb : eb ∈ (boxGraph d m).edgeFinset) : 0 < m := by
  by_contra! hm
  induction eb with
  | mk u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heb
    refine heb.ne (Subtype.ext (funext fun i => ?_))
    have hu := u.2 i
    have hv := v.2 i
    omega

lemma fkgq_genuineFreeCollapse (hd : 1 ≤ d) (N : ℕ)
    (e : Sym2 (boxVerts d N)) (he : e ∈ (boxGraph d N).edgeFinset)
    (q : ℝ) (hq : 1 ≤ q) (t : ℝ) :
    Tendsto (fun n => fkgq_avgDensity (boxGraph d n) q t) atTop
      (nhds (freeEdgeDensity d q (edgeIncl d N e) (fsc_logistic t))) := by
  obtain ⟨hL0, hL1⟩ := fkgq_freeDensity_mem_Icc N e q hq t
  refine fkgq_freeBulkCollapse_n1 q t (zero_lt_one.trans_le hq) (fun n => ecz_box_edge_pos d hd) _
    hL0 hL1 (ocs_bulkSet d) ?_ (fkgq_freeDelta N e q t) ?_ ?_ ?_ ?_
  · intro n x hx
    obtain ⟨eb, heb, rfl⟩ := Finset.mem_image.mp hx
    exact ocs_innerEdgeLE_mem_edgeFinset d _ eb heb
  · exact fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact fkgq_freeDelta_tendsto_zero hd N e he q hq t
  · intro n x hx
    obtain ⟨eb, heb, rfl⟩ := Finset.mem_image.mp hx
    have hpos := fkgq_radius_pos_of_edge heb
    have hp := fsc_logistic_pos t
    have hp1 := fsc_logistic_lt_one t
    have hupper := (fkgq_free_per_edge_upper n (innerEdgeLE d (Nat.sub_le n (Nat.sqrt n)) eb)
      hp hp1 hq).trans_eq ((fkgq_free_box_edge_const hd n _
        (ocs_innerEdgeLE_mem_edgeFinset d _ eb heb) hp hp1 hq).trans
          (fkgq_free_box_edge_const hd N e he hp hp1 hq).symm)
    induction eb with
    | mk u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heb
      have hlower := fkgq_free_bulk_lower N e q hq t n (by omega) u v heb
      rw [abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub]
      exact sub_le_comm.mp hlower
  · refine (ocs_edgeFinset_shell_fraction_tendsto_zero d hd _ (fun n => Nat.sub_le n _)
      ocs_gap_sub_tendsto_zero).congr fun n => ?_
    rw [ocs_bulkSet, Finset.card_image_of_injective _ (dfi_innerEdgeLE_injective d _)]

lemma fkgq_genuineWiredCollapse (hd : 1 ≤ d) (N : ℕ)
    (e : Sym2 (boxVerts d N)) (he : e ∈ (boxGraph d N).edgeFinset)
    (q : ℝ) (hq : 1 ≤ q) (t : ℝ) :
    Tendsto (fun n => wpd_avgWiredDensity (boxGraph d n) (boxBoundary d n) q t) atTop
      (nhds (wiredEdgeDensity d q (edgeIncl d N e) (fsc_logistic t))) := by
  obtain ⟨hL0, hL1⟩ := fkgq_wiredDensity_mem_Icc N e q hq t
  refine fkgq_wiredBulkCollapse_n1 q t (zero_lt_one.trans_le hq) (fun n => ecz_box_edge_pos d hd) _
    hL0 hL1 (ocs_wiredBulkSet d) ?_ (fkgq_wiredDelta N e q t) ?_ ?_ ?_ ?_
  · intro n x hx
    obtain ⟨eb, heb, rfl⟩ := Finset.mem_image.mp hx
    exact ocs_innerEdgeLE_mem_edgeFinset d _ eb heb
  · exact fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact fkgq_wiredDelta_tendsto_zero hd N e he q hq t
  · intro n x hx
    obtain ⟨eb, heb, rfl⟩ := Finset.mem_image.mp hx
    have hpos := fkgq_radius_pos_of_edge heb
    have hp := fsc_logistic_pos t
    have hp1 := fsc_logistic_lt_one t
    have hmn := (Nat.sub_le (n - Nat.sqrt n) 1).trans (Nat.sub_le n (Nat.sqrt n))
    have hlower := ((fkgq_wired_box_edge_const hd N e he hp hp1 hq).trans
      (fkgq_wired_box_edge_const hd n _
        (ocs_innerEdgeLE_mem_edgeFinset d hmn eb heb) hp hp1 hq).symm).trans_le
          (fkgq_wired_per_edge_lower n _ hp hp1 hq)
    induction eb with
    | mk u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heb
      have hupper := fkgq_wired_bulk_upper N e q hq t n (by omega) u v heb
      rw [abs_of_nonneg (sub_nonneg.mpr hlower)]
      exact sub_le_iff_le_add'.mpr hupper
  · refine (ocs_edgeFinset_shell_fraction_tendsto_zero d hd _
      (fun n => (Nat.sub_le _ 1).trans (Nat.sub_le n _)) ocs_gap_sub_one_tendsto_zero).congr
        fun n => ?_
    rw [ocs_wiredBulkSet, Finset.card_image_of_injective _ (dfi_innerEdgeLE_injective d _)]

/-! ## I. Densities as derivatives and uniqueness -/

lemma fkgq_free_density_nonEdge (N : ℕ) (e : Sym2 (boxVerts d N))
    (he : e ∉ (boxGraph d N).edgeFinset) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (edgeIncl d N e) p = 1 / 2 := by
  refine tendsto_nhds_unique (fkgq_free_density_eq_limit (d := d) N e hp hp1 hq)
    (tendsto_const_nhds.congr fun k => (fpe2_edgeMargProb_half_of_toggle_invariant _ _ ?_ ?_).symm)
  · exact fkProb_sum_eq_one (boxGraph d (N + k)) hp hp1 (zero_lt_one.trans_le hq)
  · exact fpe2_fkProb_toggle_invariant _
      (fpe2_innerEdgeLE_notMem_edgeFinset N (N + k) (Nat.le_add_right N k) e he)

lemma fkgq_wired_density_nonEdge (N : ℕ) (e : Sym2 (boxVerts d N))
    (he : e ∉ (boxGraph d N).edgeFinset) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    wiredEdgeDensity d q (edgeIncl d N e) p = 1 / 2 := by
  refine tendsto_nhds_unique (fkgq_wired_density_eq_limit (d := d) N e hp hp1 hq)
    (tendsto_const_nhds.congr fun k => (fpe2_edgeMargProb_half_of_toggle_invariant _ _ ?_ ?_).symm)
  · exact wiredFkProb_sum_eq_one _ _ hp hp1 (zero_lt_one.trans_le hq)
  · exact fpe2_wiredFkProb_toggle_invariant _ _
      (fpe2_innerEdgeLE_notMem_edgeFinset N (N + k) (Nat.le_add_right N k) e he)

lemma fkgq_free_density_le_wired (N : ℕ) (e : Sym2 (boxVerts d N))
    {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    freeEdgeDensity d q (edgeIncl d N e) p ≤
      wiredEdgeDensity d q (edgeIncl d N e) p := by
  rw [fkgq_freeEdgeDensity_eq N e hp hp1 (zero_lt_one.trans_le hq),
    fkgq_wiredEdgeDensity_eq N e hp hp1 (zero_lt_one.trans_le hq)]
  exact fkgq_freeIV_le_wiredIV d N hp hp1 hq (boxEdgeOpenEvent_isIncreasing d N e)

lemma fkgq_centered_deriv_eq_densities (hd : 1 ≤ d) (q : ℝ) (hq : 1 ≤ q)
    {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G)
    (hlim : ∀ s, Tendsto (fun n => cfe_centered (boxGraph d n) q s) atTop (nhds (G s)))
    (N : ℕ) (e : Sym2 (boxVerts d N)) (he : e ∈ (boxGraph d N).edgeFinset)
    (t : ℝ) (hdiff : pressureLeftDeriv G t = pressureRightDeriv G t) :
    freeEdgeDensity d q (edgeIncl d N e) (fsc_logistic t) = pressureLeftDeriv G t ∧
      wiredEdgeDensity d q (edgeIncl d N e) (fsc_logistic t) = pressureRightDeriv G t := by
  have hq0 := zero_lt_one.trans_le hq
  have hbox1 : ∀ n, 0 < (boxGraph d (n + 1)).edgeFinset.card :=
    fun n => ecz_box_edge_pos d hd (by omega)
  have hshift := tendsto_add_atTop_nat 1
  have hconv := fun n => cfe_centered_convexOn (boxGraph d (n + 1)) q hq0 (hbox1 n)
  have hder := fun n => fkgq_centered_hasDerivAt (boxGraph d (n + 1)) q hq0 (hbox1 n)
  have hfreeCol := (fkgq_genuineFreeCollapse hd N e he q hq t).comp hshift
  have hfreeL := fdd_leftDeriv_le_avgLimit _ G _ hconv hder
    (fun s => (hlim s).comp hshift) t _ hG hfreeCol
  have hfreeR := fdd_avgLimit_le_rightDeriv _ G _ hconv hder
    (fun s => (hlim s).comp hshift) t _ hG hfreeCol
  have hwiredR := fdd_avgLimit_le_rightDeriv _ G _
    (fun n => cfe_wiredCentered_convexOn (boxGraph d (n + 1)) (boxBoundary d (n + 1)) q hq0
      (hbox1 n))
    (fun n => fkgq_wiredCentered_hasDerivAt (boxGraph d (n + 1)) (boxBoundary d (n + 1)) q hq0
      (hbox1 n))
    (fun s => (fkgq_wiredCentered_tendsto d hd q hq s (hlim s)).comp hshift) t _ hG
    ((fkgq_genuineWiredCollapse hd N e he q hq t).comp hshift)
  have hfw := fkgq_free_density_le_wired N e (fsc_logistic_pos t) (fsc_logistic_lt_one t) hq
  exact ⟨by linarith, by linarith⟩

/--
**Per-box uniqueness of the random-cluster measures off a countable set.** For `d ≥ 1`,
`q ≥ 1`, and every box `Λ_N`, the free and wired infinite-volume random-cluster measures on
`ℤ^d` at `p = logistic(t)` give the same mass to every increasing event of `Λ_N`, for all `t`
outside a countable set.

This is a per-box statement only: the countable exceptional set may depend on `N`, the
statement is in the logit parameter `t` rather than in `p ∈ (0, 1)` directly, and it concludes
agreement on increasing events of that one finite restriction, not equality of the
infinite-volume measures. No declaration here takes the countable union over `N`, transfers
it to `p`, or derives equality of the infinite-volume measures. (Grimmett, *The Random-Cluster
Model*, 2006, Theorem 4.60.)
-/
theorem fkgq_countable_free_wired_disagreement (hd : 1 ≤ d) (N : ℕ)
    (q : ℝ) (hq : 1 ≤ q) :
    {t : ℝ | ∃ A : Set (ConfigSpace (Sym2 (boxVerts d N))), IsIncreasing A ∧
      eventMassProb (fkgq_freeMass d N q hq t) A ≠
        eventMassProb (fkgq_wiredMass d N q hq t) A}.Countable := by
  obtain ⟨G, hlim, hG, _⟩ := fkgq_centeredConvergence d hd q hq
  refine (countable_leftDeriv_ne_rightDeriv hG).mono ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  by_contra hdiff
  obtain ⟨A, hA, hne⟩ := ht
  obtain ⟨P, hP⟩ := fkgq_hcoup d N q hq t
  apply hne
  refine fk_unique_of_edgeMarg_eq hP ?_ hA
  intro e
  rw [fkgq_edgeMarg_free, fkgq_edgeMarg_wired]
  by_cases he : e ∈ (boxGraph d N).edgeFinset
  · obtain ⟨hf, hw⟩ :=
      fkgq_centered_deriv_eq_densities hd q hq hG hlim N e he t hdiff
    rw [hf, hw, hdiff]
  · rw [fkgq_free_density_nonEdge N e he (fsc_logistic_pos t)
      (fsc_logistic_lt_one t) hq,
      fkgq_wired_density_nonEdge N e he (fsc_logistic_pos t)
      (fsc_logistic_lt_one t) hq]

end StatMech.FK
