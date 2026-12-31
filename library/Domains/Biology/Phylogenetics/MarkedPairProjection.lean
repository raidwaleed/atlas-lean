/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MetalAncestralSignal
public import Domains.Biology.Phylogenetics.MultilocusCoalescentJC
public import Domains.Biology.Phylogenetics.FitchReconstructionAccuracy
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
**First-event projection for a marked pair.** Among $k$ roots there are $C=\binom{k}{2}$
possible mergers. While the two marked lineages remain separate their joint signal decays
by $e^{-as}$ in time $s$, including when the next merger is unmarked. The calculation
uses the same index set, uniform pair choice and exponential law as the forest sampler.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; calculation by conditioning on the first merger.
-/

public section

open Real Finset Set MeasureTheory ProbabilityTheory
open Domains.Biology.Phylogenetics.StochasticFarris (rootPairs GeneTree coalesce)
open Domains.Biology.Phylogenetics.FitchReconstructionAccuracy (leafLabels leafLabels_node)
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcRateMatrix)
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Domains.Biology.Phylogenetics.MetalAncestralSignal

namespace Domains.Biology.Phylogenetics.MarkedPairProjection

private theorem pair_count (k : ℕ) : (rootPairs k).card = k.choose 2 := by
  delta rootPairs
  simpa using card_product_filter_lt (s := (Finset.univ : Finset (Fin k)))

private theorem marked_sum {k : ℕ} {p : Fin k × Fin k} (hp : p ∈ rootPairs k) (v : ℝ) :
    (∑ e ∈ rootPairs k, if e = p then 1 else v) = 1 + ((k.choose 2 : ℝ) - 1) * v := by
  rw [← add_sum_erase _ _ hp, ite_eq_left rfl, sum_congr rfl
    (fun e he ↦ ite_eq_right (ne_of_mem_erase he)), sum_const, card_erase_of_mem hp,
    nsmul_eq_mul, Nat.cast_sub (card_pos.mpr ⟨p, hp⟩), pair_count, Nat.cast_one]

/-- **Root-population first-event identity.** For a specified marked pair among $k$ roots,
let $C=\binom{k}{2}$ and $s\sim\mathrm{Exp}(C)$. A marked merger has payoff one, any other
merger the continuing two-lineage signal $1/(1+a)$. Multiplying both by $e^{-as}$ and
averaging over the actual uniform pair choices gives exactly $1/(1+a)$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2, exponential clocks above the root. -/
theorem root_first_event {k : ℕ} {p : Fin k × Fin k} (hp : p ∈ rootPairs k) {a : ℝ} (ha : 0 ≤ a) :
    (∫ s, exp (-a * s) * (∑ e ∈ rootPairs k, if e = p then 1 else 1 / (1 + a)) /
      (rootPairs k).card ∂expMeasure (k.choose 2 : ℝ)) = 1 / (1 + a) := by
  have hC : (0 : ℝ) < k.choose 2 := Nat.cast_pos.mpr ((pair_count k) ▸ card_pos.mpr ⟨p, hp⟩)
  simp only [marked_sum hp, pair_count, integral_div, integral_mul_const]
  have hmgf := mgf_gammaMeasure_of_lt one_pos hC (show -a < k.choose 2 by linarith)
  change (∫ s, exp (-a * s) ∂expMeasure (k.choose 2 : ℝ)) = _ at hmgf
  rw [hmgf, rpow_one, sub_neg_eq_add]
  field_simp [show (k.choose 2 : ℝ) + a ≠ 0 by positivity]
  ring

private theorem exp_first_event {C : ℝ} (hC : 0 < C) {t : ℝ} (ht : 0 ≤ t)
    (g : ℝ → ℝ) (hg : Continuous g) (b : ℝ) :
    (∫ s, (if t ≤ s then b else g s) ∂expMeasure C) =
      (∫ s in 0..t, C * exp (-(C * s)) * g s) + exp (-(C * t)) * b := by
  rw [integral_expMeasure_eq_setIntegral hC]
  have htail (u : ℝ) : (∫ s in Ioi u, C * exp (-(C * s)) * b) = exp (-(C * u)) * b := by
    simp_rw [← neg_mul, integral_mul_const, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hC)]
    field_simp
  rcases ht.eq_or_lt with rfl | ht
  · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s ↦ C * exp (-(C * s)) * b)
      (fun s hs ↦ by rw [ite_eq_left (le_of_lt (mem_Ioi.mp hs))]), htail]
    simp
  have hwhen (s : ℝ) (hs : s ∈ Ioo 0 t) :
      C * exp (-(C * s)) * (if t ≤ s then b else g s) = C * exp (-(C * s)) * g s := by
    rw [ite_eq_right (not_le.mpr hs.2)]
  have hafter (s : ℝ) (hs : s ∈ Ici t) :
      C * exp (-(C * s)) * (if t ≤ s then b else g s) = C * exp (-(C * s)) * b := by
    rw [ite_eq_left (mem_Ici.mp hs)]
  have hgi : IntegrableOn (fun s ↦ C * exp (-(C * s)) * g s) (Ioo 0 t) :=
    (show Continuous (fun s ↦ C * exp (-(C * s)) * g s) by fun_prop).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hti : IntegrableOn (fun s ↦ C * exp (-(C * s)) * b) (Ici t) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    change Integrable _ (volume.restrict (Set.Ioi t))
    simpa only [neg_mul] using
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hC) t).const_mul C).mul_const b
  have hdis : Disjoint (Set.Ioo 0 t) (Set.Ici t) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (not_le.mpr h₁.2) h₂
  rw [← Ioo_union_Ici_eq_Ioi ht, setIntegral_union hdis measurableSet_Ici
    (hgi.congr_fun (fun s hs ↦ (hwhen s hs).symm) measurableSet_Ioo)
    (hti.congr_fun (fun s hs ↦ (hafter s hs).symm) measurableSet_Ici),
    setIntegral_congr_fun measurableSet_Ioo hwhen, setIntegral_congr_fun measurableSet_Ici hafter,
    integral_Ici_eq_integral_Ioi, htail, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo]

/-- **Finite-population first-event identity.** On a branch of duration $t\ge0$, average over
$s\sim\operatorname{Exp}(\binom{k}{2})$ and a uniform unordered root pair. At a boundary the
signal is $e^{-at}q$. Before the boundary it is $e^{-as}$ for the marked merger and
$e^{-as}Q(a,t-s,q)$ for every other merger. This average equals $Q(a,t,q)$ for every $k\ge2$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; finite-branch first-event conditioning. -/
theorem finite_first_event {k : ℕ} {p : Fin k × Fin k} (hp : p ∈ rootPairs k)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (q : ℝ) :
    (∫ s, (if t ≤ s then exp (-a * t) * q else exp (-a * s) *
      (∑ e ∈ rootPairs k, if e = p then 1 else branchSignal a (t - s) q) / (rootPairs k).card)
      ∂expMeasure (k.choose 2 : ℝ)) = branchSignal a t q := by
  have hC : (0 : ℝ) < k.choose 2 := Nat.cast_pos.mpr ((pair_count k) ▸ card_pos.mpr ⟨p, hp⟩)
  simp only [marked_sum hp, pair_count]
  rw [exp_first_event hC ht _ (by simp only [branchSignal_eq ha]; fun_prop),
    ← branchSignal_first_event ha (k.choose 2 : ℝ) t q]
  congr 1
  · apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [show -((k.choose 2 : ℝ) + a) * s = -((k.choose 2 : ℝ) * s) + -a * s by ring, exp_add]
    field_simp
  · rw [show -((k.choose 2 : ℝ) + a) * t = -((k.choose 2 : ℝ) * t) + -a * t by ring, exp_add]
    ring

/-- **Marked leaf carried by a lineage.** A root $g$ carries $x$ when $x$ occurs among the
leaves of its gene tree; its incoming edge length does not affect this predicate.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
def carries {n : ℕ} (x : Fin n) (g : GeneTree n) : Prop :=
  x ∈ leafLabels (g.2.toTree (jcRateMatrix 1))

private theorem carries_join {n : ℕ} {g h : GeneTree n} {x : Fin n} :
    carries x (0, BranchLengthTree.node g.1 g.2 h.1 h.2) ↔ carries x g ∨ carries x h := by
  delta carries
  change x ∈ leafLabels (Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning.Tree.node
    (ctmcTransition (jcRateMatrix 1) g.1) (g.2.toTree (jcRateMatrix 1))
    (ctmcTransition (jcRateMatrix 1) h.1) (h.2.toTree (jcRateMatrix 1))) ↔ _
  rw [leafLabels_node (ctmcTransition (jcRateMatrix 1) g.1) (g.2.toTree (jcRateMatrix 1))
    (ctmcTransition (jcRateMatrix 1) h.1) (h.2.toTree (jcRateMatrix 1)), Multiset.mem_add]

/-- **Exactly the marked merger joins the pair.** Suppose $x$ occurs only in root $i$ and
$y$ only in root $j$, with $i<j$. After applying the forest's merge operation to an allowed
pair $e$, a single root carries both labels if and only if $e=(i,j)$. This includes mergers
of one marked root with an unmarked root as well as mergers between two unmarked roots.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2, uniform binary merger of distinct roots; label-tracking argument derived here. -/
theorem coalesce_marked_iff {n : ℕ} {l : List (GeneTree n)} {x y : Fin n}
    {i j : Fin l.length} (hij : i < j) (hx : ∀ v, carries x (l.get v) ↔ v = i)
    (hy : ∀ v, carries y (l.get v) ↔ v = j) {e : Fin l.length × Fin l.length}
    (he : e ∈ rootPairs l.length) :
    (∃ g ∈ coalesce l e, carries x g ∧ carries y g) ↔ e = (i, j) := by
  have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
  constructor
  · rintro ⟨g, hg, h₁, h₂⟩
    delta coalesce at hg
    rcases List.mem_cons.mp hg with rfl | hkeep
    · rw [carries_join, hx, hx] at h₁
      rw [carries_join, hy, hy] at h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
        first | exact Prod.ext h₁ h₂ | omega
    · obtain ⟨⟨v, b⟩, hv, rfl⟩ := List.mem_map.mp hkeep
      obtain ⟨_, hidx, hval⟩ := List.mem_zipIdx (List.mem_filter.mp hv).1
      simp only [Nat.zero_add, Nat.sub_zero] at hidx hval
      change carries x v at h₁
      change carries y v at h₂
      have hget : v = l.get ⟨b, hidx⟩ := hval
      rw [hget] at h₁ h₂
      have hidxX := (hx ⟨b, hidx⟩).mp h₁
      have hidxY := (hy ⟨b, hidx⟩).mp h₂
      exact (hij.ne (hidxX.symm.trans hidxY)).elim
  · rintro rfl
    refine ⟨_, List.mem_cons_self, (carries_join (x := x)).mpr (Or.inl ((hx i).mpr rfl)),
      (carries_join (x := y)).mpr (Or.inr ((hy j).mpr rfl))⟩

end Domains.Biology.Phylogenetics.MarkedPairProjection
