/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MultilocusSignalBounds
import all Domains.Biology.Phylogenetics.MultilocusSignalBounds
public import Domains.Biology.Phylogenetics.ClockReconstruction
public import Domains.Biology.Phylogenetics.ClockSpeciesGeometry
import all Domains.Biology.Phylogenetics.ClockSpeciesGeometry
import all Domains.Biology.Phylogenetics.ConcatenatedDistances

/-!
**Finite-sample reconstruction from alignments.** The three unordered pairs of each triple,
or the six of each quartet, cover every comparison of distinct taxa. The same normalized
independent-locus law supplies the population means and the probabilities of decoding events.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
Theorems 2 and 4.
-/

public noncomputable section

open Finset Real MeasureTheory
open Domains.Biology.Phylogenetics.StochasticFarris (Alignment SpeciesPhylogeny)
open Domains.Biology.Phylogenetics.CoalescentPairPaths
open Domains.Biology.Phylogenetics.MultilocusSignalBounds
open Domains.Biology.Phylogenetics.AlignmentExpectation
open Domains.Biology.Phylogenetics.ConcatenatedDistanceSampling
open Domains.Biology.Phylogenetics.MetalAncestralSignal
open Domains.Biology.Phylogenetics.MetalEdgeLengths
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcDistance)
open _root_.Phylogenetics.Metal (distance agreement)

namespace Domains.Biology.Phylogenetics.AlignmentRecovery

private abbrev Family (n t : ℕ) := ↥((univ : Finset (Fin n)).powersetCard t) × Fin (t.choose 2)

private def indexPair {n t : ℕ} (T : ↥((univ : Finset (Fin n)).powersetCard t)) :
    ↥(T.val.powersetCard 2) ≃ Fin (t.choose 2) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, card_powersetCard, (mem_powersetCard.mp T.2).2])

private def sortedPair {n : ℕ} {T : Finset (Fin n)} (D : ↥(T.powersetCard 2)) : Fin n × Fin n :=
  (D.val.min' (card_pos.mp (by rw [(mem_powersetCard.mp D.2).2]; decide)),
    D.val.max' (card_pos.mp (by rw [(mem_powersetCard.mp D.2).2]; decide)))

private def pair {n t : ℕ} (i : Family n t) : Fin n × Fin n :=
  sortedPair ((indexPair i.1).symm i.2)

private theorem cover {n t : ℕ} (ht : 2 ≤ t) (hn : t ≤ n) {x y : Fin n} (hxy : x < y) :
    ∃ i : Family n t, pair i = (x, y) := by
  have hc : ({x, y} : Finset (Fin n)).card = 2 := card_pair hxy.ne
  obtain ⟨T, hT, ht'⟩ := exists_superset_card_eq (hc.trans_le ht) (by simpa using hn)
  have hT' : T ∈ (univ : Finset (Fin n)).powersetCard t := mem_powersetCard.mpr ⟨subset_univ _, ht'⟩
  have hp : {x, y} ∈ T.powersetCard 2 := mem_powersetCard.mpr ⟨hT, hc⟩
  refine ⟨(⟨T, hT'⟩, indexPair ⟨T, hT'⟩ ⟨{x, y}, hp⟩), ?_⟩
  delta pair
  simp only [Equiv.symm_apply_apply, sortedPair, min'_pair, max'_pair, min_eq_left hxy.le,
    max_eq_right hxy.le]

private theorem symmetric {m k n : ℕ} (χ : Alignment m k n) (x y : Fin n) :
    distance (x, y) χ = distance (y, x) χ := by
  delta distance agreement
  simp only [eq_comm]

private theorem all_errors {n t m k : ℕ} (ht : 2 ≤ t) (hn : t ≤ n) (P : Measure (Alignment m k n))
    {r : ℝ} (hr : 0 < r) (χ : Alignment m k n) (h : ¬ ∃ i : Family n t,
      r ≤ |distance (pair i) χ - ∫ z, distance (pair i) z ∂P|) (x y : Fin n) :
    |distance (x, y) χ - ∫ z, distance (x, y) z ∂P| < r := by
  have hlt (a b : Fin n) (hab : a < b) := (cover ht hn hab).elim
    (fun i hi ↦ lt_of_not_ge (fun hbad ↦ h ⟨i, hi ▸ hbad⟩))
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt x y hxy
  · delta distance agreement
    simpa using hr
  · simp_rw [symmetric _ x y]
    exact hlt y x hyx

private theorem success {m k n : ℕ} (P : Measure (Alignment m k n)) [IsProbabilityMeasure P]
    (B E : Set (Alignment m k n)) {ε : ℝ} (hB : P.real B ≤ ε) (h : Bᶜ ⊆ E) :
    1 - ε ≤ P.real E := by
  have hc := probReal_compl_eq_one_sub (μ := P) (s := B) MeasurableSet.of_discrete
  exact (by linarith : 1 - ε ≤ P.real Bᶜ).trans (measureReal_mono h)

/-- **Quartet decoding from observed distances.** For a four-taxon split $ab\mid cd$, the
corrected within-side sum $\hat d_{ab}+\hat d_{cd}$ is strictly smaller than either cross sum.
The predicate requires this for every species-tree clade separating two taxa from two others,
and requires that every empirical correction have a positive logarithm argument.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 4. -/
def RecoversQuartets {m k n : ℕ} (S : SpeciesPhylogeny n) (χ : Alignment m k n) : Prop :=
  (∀ x y : Fin n, 0 < 1 - 4 / 3 * distance (x, y) χ) ∧ ∀ a b c d : Fin n, a ≠ b → c ≠ d →
    ∀ K ∈ S.tree.clusters, a ∈ K → b ∈ K → c ∉ K → d ∉ K →
      jcDistance (distance (a, b) χ) + jcDistance (distance (c, d) χ) <
        min (jcDistance (distance (a, c) χ) + jcDistance (distance (b, d) χ))
          (jcDistance (distance (a, d) χ) + jcDistance (distance (b, c) χ))

private theorem corrected_mean {m k n : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hS : boundedBelow S 0 0)
    (hk : 0 < k) (hm : 0 < m) {x y : Fin n} (hxy : x ≠ y) :
    jcDistance (∫ χ, distance (x, y) χ ∂Measure.pi (fun _ : Fin m ↦
      (locusLaw S hlab hS k).toMeasure)) = marginalDistance S x y := by
  rw [integral_mismatch S hlab hS hxy hk hm]
  delta marginalDistance
  rw [ite_eq_right hxy]
  rw [show -4 / 3 * speciesPath S S.mutationRate x y = -4 * speciesPath S S.mutationRate x y / 3
    by ring]

/-- **Additivity and quartet gap of the corrected alignment means.** Correcting the
population mean of each observed mismatch gives the sum of positive corrected edge
lengths over the separating species edges. For a clade containing $a,b$ and excluding
$c,d$ the cross sums agree and exceed the within sum by more than
$\tfrac34\log(1+\tfrac83 b_0(1-e^{-f}))$. Here $f,b_0>0$ bound times and rates below.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 3. -/
theorem corrected_alignment_additive {n k m : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) {f b₀ : ℝ} (hf : 0 < f) (hb : 0 < b₀)
    (hS : boundedBelow S f b₀) (hk : 0 < k) (hm : 0 < m) :
    ∀ d : Fin n → Fin n → ℝ, (∀ x y, d x y = jcDistance (∫ χ, distance (x, y) χ ∂Measure.pi
      (fun _ : Fin m ↦ (locusLaw S hlab (boundedBelow_nonneg S hf.le hb.le hS) k).toMeasure))) →
    (∀ e ∈ correctedEdges S, 0 < e.2) ∧ (∀ x y, d x y = ((correctedEdges S).map
      (fun e ↦ if x ∈ e.1 ↔ y ∈ e.1 then 0 else e.2)).sum) ∧
    ∀ a b c z, a ≠ b → c ≠ z → ∀ K ∈ S.tree.clusters, a ∈ K → b ∈ K → c ∉ K → z ∉ K →
      d a c + d b z = d a z + d b c ∧
      d a b + d c z + 3 / 4 * log (1 + (8 * b₀ / 3) * (1 - exp (-f))) < d a c + d b z := by
  intro d hd
  obtain ⟨hsig, hlen⟩ := correctedEdges_valid S hf hb hS
  have heq (x y : Fin n) : d x y = marginalDistance S x y := by
    rw [hd]
    by_cases h : x = y
    · subst y
      delta distance agreement marginalDistance jcDistance
      simp
    exact corrected_mean S hlab _ hk hm h
  refine ⟨fun e he ↦ (hlen e he).1, fun x y ↦ ?_, ?_⟩
  · rw [heq]
    by_cases h : x = y
    · subst y
      delta marginalDistance
      simp
    exact marginalDistance_edge_sum S hlab h (hsig x y)
  · intro a b c z hab hcz K hK ha hB hc hz
    simp only [heq]
    exact marginal_quartet_gap S hf hb hS hlab hab hcz hK ha hB hc hz

/-- **METAL recovery probability.** For $n\ge4$, positive lower bounds $f,b$ on time and
rate, upper rate $u$, and total coalescent path diameter at most $\Delta$, put
$\alpha=\tfrac34\log(1+\tfrac83 b(1-e^{-f}))$. For any $k\ge1$, the probability that
all estimated quartet splits are correct is at least $1-\epsilon$ when
$m\ge e^{8u\Delta/3}(8u+3)^2(24+8\alpha)^2\log(16\binom n4/\epsilon)/(162\alpha^2)$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 4. -/
theorem metal_recovery_probability {n k m : ℕ} (S : SpeciesPhylogeny n) (hn : 4 ≤ n)
    (hlab : S.tree.shape.leaves = univ.val) {f b u Δ ε α : ℝ} (hf : 0 < f) (hb : 0 < b)
    (hu : 0 < u) (hS : boundedBelow S f b) (hμ : ∀ U ∈ S.tree.clusters, S.mutationRate U ≤ u)
    (hroot : S.mutationRate univ ≤ u) (hd : ∀ x y, speciesPath S (fun _ ↦ 1) x y ≤ Δ)
    (hα : α = 3 / 4 * log (1 + (8 * b / 3) * (1 - exp (-f)))) (hk : 0 < k)
    (hε : 0 < ε) (hε' : ε < 1) (hm : exp (8 * u * Δ / 3) * (8 * u + 3) ^ 2 *
      (24 + 8 * α) ^ 2 / (162 * α ^ 2) * log (16 * n.choose 4 / ε) ≤ m) :
    1 - ε ≤ (Measure.pi (fun _ : Fin m ↦ (locusLaw S hlab (boundedBelow_nonneg S hf.le hb.le hS) k
      ).toMeasure)).real {χ | RecoversQuartets S χ} := by
  have h₀ := boundedBelow_nonneg S hf.le hb.le hS
  have he := exp_lt_one_iff.mpr (neg_lt_zero.mpr hf)
  have hlog : 0 < log (1 + (8 * b / 3) * (1 - exp (-f))) := log_pos (by
    linarith [mul_pos (show 0 < 8 * b / 3 by positivity) (sub_pos.mpr he)])
  have hα' : 0 < α := hα ▸ mul_pos (by norm_num) hlog
  have hc : (1 : ℝ) ≤ n.choose 4 := by exact_mod_cast Nat.choose_pos hn
  have hL : 0 < log (16 * n.choose 4 / ε) := log_pos (by apply (lt_div_iff₀ hε).mpr; linarith)
  have hm' : 0 < m := Nat.cast_pos.mp (show (0 : ℝ) < m from lt_of_lt_of_le (by positivity) hm)
  apply success _ _ _ (metal_quartet_sampling hn hu hα' hε hε' (pair (t := 4))
    (locusLaw S hlab h₀ k).toMeasure hm)
  intro χ hχ
  have herr := all_errors (t := 4) (by decide) hn _ (by positivity) χ hχ
  have hpair (x y : Fin n) : 0 < 1 - 4 / 3 * distance (x, y) χ ∧
      |jcDistance (distance (x, y) χ) - marginalDistance S x y| < α / 4 := by
    by_cases hxy : x = y
    · subst y
      delta distance agreement marginalDistance jcDistance
      simp [hα']
    have hfl := alignment_signal_floor S hlab h₀ hu hμ hroot hxy
      ((path_bound S h₀ hμ x y).trans (mul_le_mul_of_nonneg_left (hd x y) hu.le)) hk hm'
    have hrad : 9 * α * exp (-4 * u * Δ / 3) / ((8 * u + 3) * (24 + 8 * α)) =
        3 * (3 * exp (-4 * u * Δ / 3) / (8 * u + 3)) * α / (8 * (3 + α)) := by
      field_simp
      ring
    have hs := corrected_pair_stability hα' (by positivity) hfl ((herr x y).trans_eq hrad)
    rwa [corrected_mean S hlab h₀ hk hm' hxy] at hs
  exact ⟨fun x y ↦ (hpair x y).1, fun a b' c d hab hcd K hK ha hB hc' hd' ↦
    noisy_species_quartet S hf hb hS hlab hab hcd hK ha hB hc' hd' _
      (fun x y ↦ hα ▸ (hpair x y).2)⟩

open ClockSpeciesGeometry ConcatenatedDistances
open Cslib.Bioinformatics.Phylogenetics.Splits (DisplaysTriplet IsUltrametric UpgmaReaches)

private abbrev dclock {n : ℕ} (S : SpeciesPhylogeny n) (μ : ℝ) :=
  clockMatrix μ (speciesPath S (fun _ ↦ 1))

private theorem true_triple {n : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hc : Contemporaneous S) {μ f : ℝ}
    (hμ : 0 < μ) (hf : 0 < f) (hbd : boundedBelow S f 0)
    {x y z : Fin n} (hxy : x ≠ y) (h : DisplaysTriplet S.tree.clusters ⟨x, y, z⟩) :
    dclock S μ x z = dclock S μ y z ∧ dclock S μ x y +
      3 * exp (-4 * μ * speciesPath S (fun _ ↦ 1) x z / 3) * μ / (8 * μ + 3) * f <
      dclock S μ x z := by
  obtain ⟨he, hg⟩ := (clock_species_triplet S hlab hc hf hbd x y z).1 h
  obtain ⟨K, _, hx, hy, hz⟩ := h
  have hxz : x ≠ z := fun he ↦ hz (he ▸ hx)
  have hyz : y ≠ z := fun he ↦ hz (he ▸ hy)
  delta dclock clockMatrix
  simp only [ite_eq_right hxy, ite_eq_right hxz, ite_eq_right hyz, ← he]
  exact ⟨trivial, clockPairMean_gap hμ hf (by linarith)⟩

/-- **Ultrametricity and strict separation of actual clock means.** Under equal sampling
times and a constant positive mutation rate, the population mismatch matrix is ultrametric.
For every displayed $xy\mid z$, the outgroup means are equal and exceed the cherry mean by
more than $3\mu f e^{-4\mu\tau_{xz}/3}/(8\mu+3)$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 1. -/
theorem clock_alignment_gap {n k m : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hc : Contemporaneous S) {μ f : ℝ}
    (hμ : 0 < μ) (hf : 0 < f) (hbd : boundedBelow S f 0)
    (hr : ∀ A ∈ S.tree.clusters, S.mutationRate A = μ) (hk : 0 < k) (hm : 0 < m) :
    ∀ p : Fin n → Fin n → ℝ, (∀ x y, p x y = ∫ χ, distance (x, y) χ ∂Measure.pi
      (fun _ : Fin m ↦ (locusLaw S hlab (boundedBelow_nonneg S hf.le le_rfl hbd) k).toMeasure)) →
    IsUltrametric p ∧ ∀ x y z, x ≠ y → DisplaysTriplet S.tree.clusters ⟨x, y, z⟩ →
      p x z = p y z ∧ p x y + 3 * exp (-4 * μ * speciesPath S (fun _ ↦ 1) x z / 3) * μ /
        (8 * μ + 3) * f < p x z := by
  intro p hp
  have heq : p = dclock S μ := funext fun x ↦ funext fun y ↦ (hp x y).trans
    (alignment_clock_matrix S hlab _ hμ hr hk hm x y)
  rw [heq]
  exact ⟨clockMatrix_ultrametric (clock_species_ultrametric S hlab hc hf hbd) hμ,
    fun _ _ _ hxy ht ↦ true_triple S hlab hc hμ hf hbd hxy ht⟩

/-- **UPGMA topology from observed distances.** In every completed average-linkage run on
$\hat p$, and for every three distinct leaves, the recorded heights select $xy\mid z$ by
$c_{xy}<\min(c_{xz},c_{yz})$ if and only if that is the species-tree triplet.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 2. -/
def RecoversRooted {m k n : ℕ} (S : SpeciesPhylogeny n) (χ : Alignment m k n) : Prop :=
  ∀ c, UpgmaReaches (fun x y ↦ distance (x, y) χ) {univ} c → ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    (DisplaysTriplet S.tree.clusters ⟨x, y, z⟩ ↔ c x y < min (c x z) (c y z))

private theorem run_recovers {m k n : ℕ} (S : SpeciesPhylogeny n)
    (hlab : S.tree.shape.leaves = univ.val) (hc : Contemporaneous S) {μ f Δ : ℝ}
    (hμ : 0 < μ) (hf : 0 < f) (hbd : boundedBelow S f 0)
    (hd : ∀ x y, speciesPath S (fun _ ↦ 1) x y ≤ Δ) (χ : Alignment m k n) (r : ℝ)
    (hr : r = 3 * exp (-4 * μ * Δ / 3) * μ * f / (4 * (8 * μ + 3)))
    (herr : ∀ x y, |distance (x, y) χ - dclock S μ x y| < r) : RecoversRooted S χ := by
  have hrpos : 0 < r := hr ▸ by positivity
  have hu := clockMatrix_ultrametric (clock_species_ultrametric S hlab hc hf hbd) hμ
  have htrip {x y z : Fin n} (hxy : x ≠ y) (ht : DisplaysTriplet S.tree.clusters ⟨x, y, z⟩) :
      dclock S μ x z = dclock S μ y z ∧ dclock S μ x y + 2 * r ≤ dclock S μ x z := by
    obtain ⟨heq, hg⟩ := true_triple S hlab hc hμ hf hbd hxy ht
    have hd' := exp_le_exp.mpr (show -4 * μ * Δ / 3 ≤ -4 * μ * speciesPath S (fun _ ↦ 1) x z / 3
      by nlinarith [mul_le_mul_of_nonneg_left (hd x z) hμ.le])
    have hw := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 3 * μ / (8 * μ + 3) * f by positivity)
    refine ⟨heq, ?_⟩
    apply le_trans _ hg.le
    apply add_le_add_right
    calc
      2 * r ≤ 4 * r := by linarith
      _ = exp (-4 * μ * Δ / 3) * (3 * μ / (8 * μ + 3) * f) := by
        rw [hr]
        field_simp
      _ ≤ _ := hw
      _ = _ := by ring
  have hgap (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (h : dclock S μ x y < dclock S μ x z) :
      dclock S μ x y + 2 * r ≤ dclock S μ x z := by
    delta dclock clockMatrix at h
    simp only [ite_eq_right hxy, ite_eq_right hxz] at h
    exact (htrip hxy ((clock_species_triplet S hlab hc hf hbd x y z).2
      ((clockPairMean_strictMono hμ).lt_iff_lt.mp h))).2
  intro c hrun x y z hxy hxz hyz
  obtain ⟨hclose, hforward⟩ := ClockReconstruction.upgma_preserves_triplets hu (symmetric χ)
    hrpos herr hgap hrun
  have htrue {a b d : Fin n} (hab : a ≠ b) (had : a ≠ d) (hbd' : b ≠ d)
      (ht : DisplaysTriplet S.tree.clusters ⟨a, b, d⟩) : c a b < min (c a d) (c b d) := by
    obtain ⟨he, hg⟩ := htrip hab ht
    apply hforward a b d hab had hbd'
    change dclock S μ a b < min (dclock S μ a d) (dclock S μ b d)
    rw [← he, min_self]
    linarith
  refine ⟨htrue hxy hxz hyz, fun hwin ↦ ?_⟩
  have hmem (v : Fin n) := (S.tree.mem_taxa_iff_mem_leaves v).mpr (hlab ▸ mem_univ v)
  rcases triple_resolved S.tree (hlab ▸ univ.nodup) hxy (hmem x) (hmem y) (hmem z) with ht | ht | ht
  · exact ht
  · exact ((not_lt_of_ge ((lt_min_iff.mp (htrue hxz hxy hyz.symm ht)).1).le)
      (lt_min_iff.mp hwin).1).elim
  · obtain ⟨_, hg⟩ := htrip hyz ht
    rw [show dclock S μ y x = dclock S μ x y from hu.symm y x] at hg
    obtain ⟨_, h₁⟩ := abs_lt.mp (hclose y z)
    obtain ⟨h₂, _⟩ := abs_lt.mp (hclose x y)
    change c y z - dclock S μ y z < r at h₁
    change -r < c x y - dclock S μ x y at h₂
    exact False.elim (by linarith [(lt_min_iff.mp hwin).2])

/-- **Clock reconstruction probability.** For $n\ge3$ contemporaneous taxa at rate $\mu>0$,
with minimum duration $f>0$ and total species-path diameter at most $\Delta$, every UPGMA
run recovers the rooted triplets with probability at least $1-\epsilon$ for $k\ge1$ and
$m\ge16e^{8\mu\Delta/3}(8\mu+3)^2\log(8\binom n3/\epsilon)/(9\mu^2 f^2)$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], Theorem 2. -/
theorem clock_recovery_probability {n k m : ℕ} (S : SpeciesPhylogeny n) (hn : 3 ≤ n)
    (hlab : S.tree.shape.leaves = univ.val) (hc : Contemporaneous S) {μ f Δ ε : ℝ}
    (hμ : 0 < μ) (hf : 0 < f) (hbd : boundedBelow S f 0)
    (hr : ∀ U ∈ S.tree.clusters, S.mutationRate U = μ)
    (hd : ∀ x y, speciesPath S (fun _ ↦ 1) x y ≤ Δ) (hk : 0 < k) (hε : 0 < ε) (hε' : ε < 1)
    (hm : 16 * exp (8 * μ * Δ / 3) * (8 * μ + 3) ^ 2 / (9 * μ ^ 2 * f ^ 2) *
      log (8 * n.choose 3 / ε) ≤ m) : 1 - ε ≤ (Measure.pi (fun _ : Fin m ↦
        (locusLaw S hlab (boundedBelow_nonneg S hf.le le_rfl hbd) k).toMeasure)).real
        {χ | RecoversRooted S χ} := by
  have h₀ := boundedBelow_nonneg S hf.le le_rfl hbd
  have hcount : (1 : ℝ) ≤ n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hL : 0 < log (8 * n.choose 3 / ε) := log_pos (by apply (lt_div_iff₀ hε).mpr; linarith)
  have hm' : 0 < m := Nat.cast_pos.mp (show (0 : ℝ) < m from lt_of_lt_of_le (by positivity) hm)
  apply success _ _ _ (clock_triple_sampling hn hμ hf hε hε' (pair (t := 3))
    (locusLaw S hlab h₀ k).toMeasure hm)
  intro χ hχ
  have he := all_errors (t := 3) (by decide) hn _ (by positivity) χ hχ
  simp_rw [alignment_clock_matrix S hlab h₀ hμ hr hk hm'] at he
  exact run_recovers S hlab hc hμ hf hbd hd χ _ rfl he

end Domains.Biology.Phylogenetics.AlignmentRecovery
