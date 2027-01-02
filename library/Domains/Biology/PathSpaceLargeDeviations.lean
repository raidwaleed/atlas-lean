/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteSanov
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finsupp.Multiset

/-!
# Path-space large deviations for daily growth–mutation–selection chains

A population of `N` cells with `g` genotypes grows by genotype-dependent factors, mutates according
to Poisson counts conditioned on the available cells, and is resampled to size `N` each day. This
file defines the chain of genotype histograms and proves its large deviation estimates on tubes of
paths, with the one-step cost given by a finite-dimensional variational problem.

## Main results

* `daily_growth_mutation_selection_path_ldp`: the zero set, smoothness and first-order expansion of
  the one-step cost; the limit of the conditional means; and the large deviation limits for fixed
  tubes and for tubes of radius `1 / N`, with their consequences for zero-cost and most likely
  paths.

## Proof outline

* **Duality.** For every positive vector `u`, the Fenchel inequalities for `klFun` and `log` give an
  explicit lower bound `dualCost` for the one-step cost, with equality when `u` solves the
  stationarity equation. This bound gives the zero set and the first-order expansion.
* **Smoothness.** The implicit function theorem at `m = 0` solves the stationarity equation, and
  compactness of the histograms with coordinates at least `a` makes the range of `m` uniform.
* **Probabilities.** Each Poisson mass and each type class probability equals the exponential of its
  cost up to a polynomial factor, and there are polynomially many count matrices and types.
* **Paths.** The one-step cost is upper and lower semicontinuous on interior histograms, which
  passes the one-step bounds to tubes.

## References

* Yingxue Su, Brett Geiger, Ilya Timofeyev, Andreas Mang and Robert Azencott, "Rare events analysis
  and computation for stochastic evolution of bacterial populations", Stochastic Analysis and
  Applications 43 (2025), 1–29, https://doi.org/10.1080/07362994.2024.2422913
* Robert Azencott, Brett Geiger and Ilya Timofeyev, "Large-deviation analysis for stochastic models
  of bacterial evolution", https://arxiv.org/abs/1811.10176
* Imre Csiszár, "The method of types", IEEE Transactions on Information Theory 44 (1998)
-/

@[expose] public section

namespace WantedExt.Biology.PathSpaceLargeDeviationsWanted

open MeasureTheory ProbabilityTheory Filter Topology Convexity
open MathlibExt.InformationTheory.MethodOfTypes
open scoped BigOperators ContDiff

/-! ### The model -/

/-- The histograms on `g` genotypes: the probability vectors in `Fin g → ℝ`, given as the weights
of the points of the standard simplex. -/
def histograms (g : ℕ) : Set (Fin g → ℝ) :=
  Set.range (fun p : StdSimplex ℝ (Fin g) => (p.weights : Fin g → ℝ))

/-- A histogram all of whose coordinates are positive. -/
def interiorHistogram {g : ℕ} (H : Fin g → ℝ) : Prop :=
  H ∈ histograms g ∧ ∀ j, 0 < H j

/-- A path of `L + 1` functions, each of which is an interior histogram. -/
def interiorPath {g L : ℕ} (h : Fin (L + 1) → Fin g → ℝ) : Prop :=
  ∀ t, interiorHistogram (h t)

/-- The total mass `∑ j, F j * H j` after growth, relative to the population size. -/
noncomputable def growthTotal {g : ℕ} (F H : Fin g → ℝ) : ℝ := ∑ j, F j * H j

/-- The histogram after growth, `F j * H j / growthTotal F H`. -/
noncomputable def growth {g : ℕ} (F H : Fin g → ℝ) : Fin g → ℝ :=
  fun j => F j * H j / growthTotal F H

/-- Normalized mutation counts `r j k` from `j` to `k` that are nonnegative, vanish on the diagonal
and do not exceed the available cells: `∑ k, r j k ≤ F j * H j`. -/
def feasibleMutations {g : ℕ} (F H : Fin g → ℝ) (r : Fin g → Fin g → ℝ) : Prop :=
  (∀ j k, 0 ≤ r j k) ∧ (∀ j, r j j = 0) ∧ ∀ j, ∑ k, r j k ≤ F j * H j

/-- The histogram after growth and the normalized mutation counts `r`. -/
noncomputable def afterMutation {g : ℕ} (F H : Fin g → ℝ)
    (r : Fin g → Fin g → ℝ) : Fin g → ℝ :=
  fun j => (F j * H j - ∑ k, r j k + ∑ k, r k j) / growthTotal F H

/-- The unnormalized mass of the count matrix `R`: the product of the Poisson masses with means
`m * N * F j * H j * q j k` if `R / N` is feasible, and `0` otherwise. -/
noncomputable def mutationMass {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (N : ℕ) (H : Fin g → ℝ) (R : Fin g → Fin g → ℕ) : ℝ := by
  classical
  exact if feasibleMutations F H (fun j k => (R j k : ℝ) / N) then
    ∏ j, ∏ k, (poissonMeasure (Real.toNNReal (m * N * F j * H j * q j k))).real {R j k}
  else 0

/-- The probability that the next day's population is the sample `x`, starting from the histogram
`H`: mutation counts follow the normalized `mutationMass`, and `x` consists of `N` independent
draws from the histogram after mutation. -/
noncomputable def sampleStepProb {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (N : ℕ) (H : Fin g → ℝ) (x : Fin N → Fin g) : ℝ :=
  ∑' R : Fin g → Fin g → ℕ,
    (mutationMass F q m N H R / ∑' S, mutationMass F q m N H S) *
      iidProb (afterMutation F H (fun j k => (R j k : ℝ) / N)) {x}

/-- The conditional mean, given `H`, of the next day's empirical histogram at population size
`N`. -/
noncomputable def conditionalMean {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (N : ℕ) (H : Fin g → ℝ) : Fin g → ℝ :=
  fun j => ∑ x : Fin N → Fin g, sampleStepProb F q m N H x * empirical (seqType x) j

/-- The histogram after mutation when each normalized count equals `m * F j * H j * q j k`, its
unconditioned mean. -/
noncomputable def meanMap {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) : Fin g → ℝ :=
  afterMutation F H (fun j k => m * F j * H j * q j k)

/-- The trajectory of `L + 1` histograms obtained by iterating `meanMap` from `H`. -/
noncomputable def meanPath {g L : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) : Fin (L + 1) → Fin g → ℝ :=
  fun t => (meanMap F q m)^[t.val] H

/-- The path of histograms that starts at `H` and continues with the empirical histograms of the
samples `x t`. -/
noncomputable def samplePath {g L N : ℕ} (H : Fin g → ℝ)
    (x : Fin L → Fin N → Fin g) : Fin (L + 1) → Fin g → ℝ :=
  Fin.cons H (fun t => empirical (seqType (x t)))

/-- The probability that the histogram path started at `H`, over `L` steps with population size
`N`, lies in `A`. -/
noncomputable def pathProb {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) (L N : ℕ) (A : Set (Fin (L + 1) → Fin g → ℝ)) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => samplePath H x ∈ A),
    ∏ t : Fin L, sampleStepProb F q m N (samplePath H x t.castSucc) (x t)

/-- The measure `∑ j, H j • δ_j` on `Fin g`, with negative coordinates replaced by `0`. -/
noncomputable def histogramMeasure {g : ℕ} (H : Fin g → ℝ) : Measure (Fin g) :=
  ∑ j, ENNReal.ofReal (H j) • Measure.dirac j

/-- The Kullback–Leibler divergence of the measure of `G` from that of `J`, as a real number; an
infinite divergence is sent to `0`. -/
noncomputable def selectionCost {g : ℕ} (G J : Fin g → ℝ) : ℝ :=
  (InformationTheory.klDiv (histogramMeasure G) (histogramMeasure J)).toReal

/-- The Poisson cost of the normalized mutation counts `r`: the sum over `j` and `k` of
`l * klFun (r j k / l)` with `l = m * F j * H j * q j k`. -/
noncomputable def mutationCost {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) (r : Fin g → Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, (m * F j * H j * q j k) *
    InformationTheory.klFun (r j k / (m * F j * H j * q j k))

/-- The one-step cost from `H` to `G`. For `m ≠ 0` it is the infimum of the mutation cost plus the
selection cost over the feasible `r` that vanish where `q` does and leave every coordinate positive
after mutation; for `m = 0` it is the selection cost relative to `growth F H`. -/
noncomputable def oneStepCost {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H G : Fin g → ℝ) : ℝ := by
  classical
  exact if m = 0 then selectionCost G (growth F H) else
    sInf {c | ∃ r : Fin g → Fin g → ℝ, feasibleMutations F H r ∧
      (∀ j k, q j k = 0 → r j k = 0) ∧ (∀ j, 0 < afterMutation F H r j) ∧
      c = mutationCost F q m H r + selectionCost G (afterMutation F H r)}

/-- The first-order coefficient `∑ j, ∑ k, F j * H j * q j k * (1 - U k / U j)`, where
`U j = exp (G j / (F j * H j))`. -/
noncomputable def firstOrderCorrection {g : ℕ} (F H G : Fin g → ℝ)
    (q : Fin g → Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, F j * H j * q j k *
    (1 - Real.exp (G k / (F k * H k)) / Real.exp (G j / (F j * H j)))

/-- The sum of the costs `C (h t) (h (t + 1))` over the `L` steps of the path `h`. -/
noncomputable def pathAction {g L : ℕ} (C : (Fin g → ℝ) → (Fin g → ℝ) → ℝ)
    (h : Fin (L + 1) → Fin g → ℝ) : ℝ :=
  ∑ t : Fin L, C (h t.castSucc) (h t.succ)

/-- The infimum over `A` of the path action, as an infimum of real numbers (so `0` if `A` is
empty). -/
noncomputable def setAction {g L : ℕ} (C : (Fin g → ℝ) → (Fin g → ℝ) → ℝ)
    (A : Set (Fin (L + 1) → Fin g → ℝ)) : ℝ := sInf (pathAction C '' A)

/-- The closed tube of radius `ε` around `h`: histogram paths with the same initial histogram whose
coordinates are all within `ε` of those of `h`. -/
def tube {g L : ℕ} (h : Fin (L + 1) → Fin g → ℝ) (ε : ℝ) :
    Set (Fin (L + 1) → Fin g → ℝ) :=
  {p | p 0 = h 0 ∧ (∀ t, p t ∈ histograms g) ∧ ∀ t j, |p t j - h t j| ≤ ε}

/-- The interior paths of `L + 1` histograms from `H` to `G`. -/
def endpointPaths {g L : ℕ} (H G : Fin g → ℝ) :
    Set (Fin (L + 1) → Fin g → ℝ) :=
  {h | interiorPath h ∧ h 0 = H ∧ h (Fin.last L) = G}

/-- The extended real number `(log p) / N`, with `log p = ⊥` for `p ≤ 0`. -/
noncomputable def scaledLog (N : ℕ) (p : ℝ) : EReal :=
  ((N : ℝ) : EReal)⁻¹ * ENNReal.log (ENNReal.ofReal p)

/-- The path `h` is most likely at exponential scale along `sizes`: for every interior path `p` with
the same endpoints and every `η > 0`, eventually `exp (-N * η)` times the probability of the tube of
radius `1 / N` around `p` is at most that of the tube around `h`, where `N = sizes n`. -/
def mostLikely {g L : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (sizes : ℕ → ℕ) (h : Fin (L + 1) → Fin g → ℝ) : Prop :=
  ∀ p ∈ endpointPaths (h 0) (h (Fin.last L)), ∀ η : ℝ, 0 < η →
    ∀ᶠ n in atTop,
      Real.exp (-(sizes n : ℝ) * η) * pathProb F q m (h 0) L (sizes n)
        (tube p (1 / sizes n)) ≤ pathProb F q m (h 0) L (sizes n) (tube h (1 / sizes n))

/-! ### Histograms and the finite form of the costs -/

private lemma mem_histograms_iff {g : ℕ} {H : Fin g → ℝ} :
    H ∈ histograms g ↔ (∀ j, 0 ≤ H j) ∧ ∑ j, H j = 1 := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨fun j => p.nonneg j, ?_⟩
    have h := p.total
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  · rintro ⟨h0, h1⟩
    refine ⟨⟨Finsupp.equivFunOnFinite.symm H, fun j => h0 j, ?_⟩, rfl⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact h1

private lemma interior_iff {g : ℕ} {H : Fin g → ℝ} :
    interiorHistogram H ↔ (∀ j, 0 < H j) ∧ ∑ j, H j = 1 := by
  rw [interiorHistogram, mem_histograms_iff]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨fun j => (h.1 j).le, h.2⟩, h.1⟩⟩

private lemma isCompact_histograms (g : ℕ) : IsCompact (histograms g) := by
  have h : histograms g = {H | ∀ j, 0 ≤ H j} ∩ {H | ∑ j, H j = 1} := by
    ext H
    exact mem_histograms_iff
  have hc : IsClosed (histograms g) := by
    rw [h, Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin g → ℝ)) (b := 1)).of_isClosed_subset hc fun H hH => ?_
  obtain ⟨h0, h1⟩ := mem_histograms_iff.1 hH
  exact ⟨h0, fun j => (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j)).trans h1.le⟩

private lemma interior_le_one {g : ℕ} {H : Fin g → ℝ} (hH : interiorHistogram H) (j : Fin g) :
    H j ≤ 1 :=
  (Finset.single_le_sum (fun i _ => ((interior_iff.1 hH).1 i).le) (Finset.mem_univ j)).trans
    (interior_iff.1 hH).2.le

private lemma growthTotal_pos {g : ℕ} {F H : Fin g → ℝ} (hF : ∀ j, 1 < F j)
    (hH : interiorHistogram H) : 0 < growthTotal F H := by
  obtain ⟨h0, h1⟩ := interior_iff.1 hH
  have hne : (Finset.univ : Finset (Fin g)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at h1
  exact Finset.sum_pos (fun j _ => mul_pos (one_pos.trans (hF j)) (h0 j)) hne

/-- Unnormalized cell counts after mutation. -/
private noncomputable def flux {g : ℕ} (F H : Fin g → ℝ) (r : Fin g → Fin g → ℝ) (j : Fin g) : ℝ :=
  F j * H j - ∑ k, r j k + ∑ k, r k j

private lemma afterMutation_eq {g : ℕ} (F H : Fin g → ℝ) (r : Fin g → Fin g → ℝ) (j : Fin g) :
    afterMutation F H r j = flux F H r j / growthTotal F H := rfl

private lemma sum_mul_flux {g : ℕ} (F H u : Fin g → ℝ) (r : Fin g → Fin g → ℝ) :
    ∑ j, u j * flux F H r j =
      ∑ j, u j * (F j * H j) + ∑ j, ∑ k, r j k * (u k - u j) := by
  have h1 : ∑ j, ∑ k, r j k * (u k - u j) =
      ∑ j, u j * ∑ k, r k j - ∑ j, u j * ∑ k, r j k := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1]
  simp only [flux, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma sum_flux {g : ℕ} (F H : Fin g → ℝ) (r : Fin g → Fin g → ℝ) :
    ∑ j, flux F H r j = growthTotal F H := by
  have h := sum_mul_flux F H (fun _ => 1) r
  simpa [growthTotal] using h

private lemma afterMutation_interior {g : ℕ} {F H : Fin g → ℝ} {r : Fin g → Fin g → ℝ}
    (hT : 0 < growthTotal F H) (hr : ∀ j, 0 < afterMutation F H r j) :
    interiorHistogram (afterMutation F H r) := by
  refine interior_iff.2 ⟨hr, ?_⟩
  simp only [afterMutation_eq, ← Finset.sum_div, sum_flux]
  exact div_self hT.ne'

/-- Finite relative entropy, the closed form of `selectionCost` on interior histograms. -/
private noncomputable def relEnt {g : ℕ} (G J : Fin g → ℝ) : ℝ :=
  ∑ j, G j * Real.log (G j / J j)

private lemma histogramMeasure_singleton {g : ℕ} (H : Fin g → ℝ) (j : Fin g) :
    histogramMeasure H {j} = ENNReal.ofReal (H j) := by
  simp only [histogramMeasure, sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

private lemma histogramMeasure_univ {g : ℕ} {H : Fin g → ℝ} (hH : interiorHistogram H) :
    histogramMeasure H Set.univ = 1 := by
  obtain ⟨h0, h1⟩ := interior_iff.1 hH
  simp only [histogramMeasure, sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (h0 j).le, h1, ENNReal.ofReal_one]

private lemma selectionCost_eq {g : ℕ} {G J : Fin g → ℝ} (hG : interiorHistogram G)
    (hJ : interiorHistogram J) : selectionCost G J = relEnt G J := by
  have : IsFiniteMeasure (histogramMeasure G) :=
    ⟨by rw [histogramMeasure_univ hG]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (histogramMeasure J) :=
    ⟨by rw [histogramMeasure_univ hJ]; exact ENNReal.one_lt_top⟩
  have hac : histogramMeasure G ≪ histogramMeasure J := by
    intro s hs
    have hs0 : s = ∅ := by
      by_contra hne
      obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.2 hne
      have h := measure_mono_null (Set.singleton_subset_iff.2 hj) hs
      rw [histogramMeasure_singleton, ENNReal.ofReal_eq_zero] at h
      exact absurd ((interior_iff.1 hJ).1 j) (not_lt.2 h)
    simp [hs0]
  rw [selectionCost, InformationTheory.toReal_klDiv_eq_sum hac
    (by rw [histogramMeasure_univ hG, histogramMeasure_univ hJ])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [measureReal_def, measureReal_def, histogramMeasure_singleton, histogramMeasure_singleton,
    ENNReal.toReal_ofReal ((interior_iff.1 hG).1 j).le,
    ENNReal.toReal_ofReal ((interior_iff.1 hJ).1 j).le]

/-- Mutation matrices allowed in the variational problem of `oneStepCost`. -/
private def Adm {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (H : Fin g → ℝ)
    (r : Fin g → Fin g → ℝ) : Prop :=
  feasibleMutations F H r ∧ (∀ j k, q j k = 0 → r j k = 0) ∧ ∀ j, 0 < afterMutation F H r j

/-- Objective of the variational problem of `oneStepCost`. -/
private noncomputable def jointCost {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H G : Fin g → ℝ) (r : Fin g → Fin g → ℝ) : ℝ :=
  mutationCost F q m H r + relEnt G (afterMutation F H r)

private lemma oneStepCost_eq {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hm : m ≠ 0) {H G : Fin g → ℝ} (hH : interiorHistogram H)
    (hG : interiorHistogram G) :
    oneStepCost F q m H G = sInf (jointCost F q m H G '' {r | Adm F q H r}) := by
  rw [oneStepCost, ite_eq_right hm]
  congr 1
  ext c
  constructor
  · rintro ⟨r, h1, h2, h3, rfl⟩
    exact ⟨r, ⟨h1, h2, h3⟩, by
      rw [jointCost, selectionCost_eq hG (afterMutation_interior (growthTotal_pos hF hH) h3)]⟩
  · rintro ⟨r, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨r, h1, h2, h3, by
      rw [jointCost, selectionCost_eq hG (afterMutation_interior (growthTotal_pos hF hH) h3)]⟩

private lemma mutationCost_nonneg {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 ≤ m) {H : Fin g → ℝ}
    (hH : ∀ j, 0 ≤ H j) {r : Fin g → Fin g → ℝ} (hr : ∀ j k, 0 ≤ r j k) :
    0 ≤ mutationCost F q m H r := by
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  have hl : 0 ≤ m * F j * H j * q j k :=
    mul_nonneg (mul_nonneg (mul_nonneg hm (one_pos.trans (hF j)).le) (hH j)) (hq j k)
  exact mul_nonneg hl (InformationTheory.klFun_nonneg (div_nonneg (hr j k) hl))

/-- Fenchel dual lower bound for `jointCost`. -/
private noncomputable def dualCost {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H G u : Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, m * F j * H j * q j k * (1 - Real.exp (u k - u j)) + ∑ j, G j * Real.log (u j) +
    Real.log (growthTotal F H) + 1 - ∑ j, u j * (F j * H j)

private lemma fenchel_klFun {l r v : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (h0 : l = 0 → r = 0) :
    r * v + l * (1 - Real.exp v) ≤ l * InformationTheory.klFun (r / l) := by
  rcases hl.eq_or_lt with rfl | hl
  · simp [h0 rfl]
  have h1 : l * InformationTheory.klFun (r / l) = r * Real.log (r / l) + l - r := by
    rw [InformationTheory.klFun_apply]
    field_simp
  rw [h1]
  rcases hr.eq_or_lt with rfl | hr
  · have := mul_pos hl (Real.exp_pos v)
    simp only [zero_mul, zero_div, Real.log_zero]
    linarith
  have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hl (Real.exp_pos v)) hr)
  rw [mul_div_right_comm, Real.log_mul (div_pos hl hr).ne' (Real.exp_pos v).ne', Real.log_exp,
    Real.log_div hl.ne' hr.ne'] at h2
  rw [Real.log_div hr.ne' hl.ne']
  have h3 : r * (Real.log l - Real.log r + v) ≤ l * Real.exp v - r := by
    calc r * (Real.log l - Real.log r + v) ≤ r * (l / r * Real.exp v - 1) :=
          mul_le_mul_of_nonneg_left h2 hr.le
      _ = l * Real.exp v - r := by field_simp
  linarith

private lemma fenchel_log {G A T u : ℝ} (hG : 0 < G) (hA : 0 < A) (hT : 0 < T) (hu : 0 < u) :
    G * Real.log u + G * Real.log T + G - u * A ≤ G * Real.log (G / (A / T)) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hu hA) hG)
  rw [Real.log_div (mul_pos hu hA).ne' hG.ne', Real.log_mul hu.ne' hA.ne'] at h
  rw [Real.log_div hG.ne' (div_pos hA hT).ne', Real.log_div hA.ne' hT.ne']
  have h3 : G * (Real.log u + Real.log A - Real.log G) ≤ u * A - G := by
    calc G * (Real.log u + Real.log A - Real.log G) ≤ G * (u * A / G - 1) :=
          mul_le_mul_of_nonneg_left h hG.le
      _ = u * A - G := by field_simp
  linarith

private lemma dualCost_le_jointCost {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) {r : Fin g → Fin g → ℝ}
    (hr : Adm F q H r) {u : Fin g → ℝ} (hu : ∀ j, 0 < u j) :
    dualCost F q m H G u ≤ jointCost F q m H G r := by
  have hT := growthTotal_pos hF hH
  have hH0 := (interior_iff.1 hH).1
  have hG0 := (interior_iff.1 hG).1
  have h1 : ∑ j, ∑ k, (r j k * (u k - u j) +
      m * F j * H j * q j k * (1 - Real.exp (u k - u j))) ≤ mutationCost F q m H r := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have hp : 0 < m * F j * H j := mul_pos (mul_pos hm (one_pos.trans (hF j))) (hH0 j)
    refine fenchel_klFun (mul_nonneg hp.le (hq j k)) (hr.1.1 j k) fun h => hr.2.1 j k ?_
    exact (mul_eq_zero.1 h).resolve_left hp.ne'
  have h2 : ∑ j, (G j * Real.log (u j) + G j * Real.log (growthTotal F H) + G j -
      u j * flux F H r j) ≤ relEnt G (afterMutation F H r) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hA : 0 < flux F H r j := by
      have := hr.2.2 j
      rw [afterMutation_eq] at this
      exact (div_pos_iff_of_pos_right hT).1 this
    exact fenchel_log (hG0 j) hA hT (hu j)
  rw [jointCost, dualCost]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (interior_iff.1 hG).2, sum_mul_flux] at h1 h2 ⊢
  linarith

/-! ### Zero set and first-order expansion of the one-step cost -/

/-- The mutation matrix attached to a dual vector `u`. -/
private noncomputable def tiltMut {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H u : Fin g → ℝ) (j k : Fin g) : ℝ :=
  m * F j * H j * q j k * Real.exp (u k - u j)

private lemma mutationCost_tiltMut {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H u : Fin g → ℝ) :
    mutationCost F q m H (tiltMut F q m H u) =
      ∑ j, ∑ k, tiltMut F q m H u j k * (u k - u j) +
        ∑ j, ∑ k, m * F j * H j * q j k * (1 - Real.exp (u k - u j)) := by
  simp only [mutationCost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [tiltMut]
  generalize m * F j * H j * q j k = l
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  rw [mul_div_cancel_left₀ _ hl, InformationTheory.klFun_apply, Real.log_exp]
  ring

private lemma jointCost_tiltMut {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) {H G : Fin g → ℝ} (hH : interiorHistogram H)
    (hG : interiorHistogram G) {u : Fin g → ℝ} (hu : ∀ j, 0 < u j)
    (hGu : ∀ j, G j = u j * flux F H (tiltMut F q m H u) j) :
    jointCost F q m H G (tiltMut F q m H u) = dualCost F q m H G u := by
  have hT := growthTotal_pos hF hH
  have hG0 := (interior_iff.1 hG).1
  have h2 : relEnt G (afterMutation F H (tiltMut F q m H u)) =
      ∑ j, (G j * Real.log (u j) + G j * Real.log (growthTotal F H)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hA : 0 < flux F H (tiltMut F q m H u) j := by
      have h := hG0 j
      rw [hGu j] at h
      exact (mul_pos_iff_of_pos_left (hu j)).1 h
    have h3 : G j / afterMutation F H (tiltMut F q m H u) j = u j * growthTotal F H := by
      rw [afterMutation_eq, hGu j]
      field_simp
    rw [h3, Real.log_mul (hu j).ne' hT.ne', mul_add]
  have h4 := sum_mul_flux F H u (tiltMut F q m H u)
  simp only [← hGu, (interior_iff.1 hG).2] at h4
  rw [jointCost, h2, mutationCost_tiltMut, dualCost, Finset.sum_add_distrib, ← Finset.sum_mul,
    (interior_iff.1 hG).2]
  linarith

private lemma tiltMut_nonneg {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 ≤ m) {H : Fin g → ℝ}
    (hH : ∀ j, 0 ≤ H j) (u : Fin g → ℝ) (j k : Fin g) : 0 ≤ tiltMut F q m H u j k :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm (one_pos.trans (hF j)).le) (hH j)) (hq j k))
    (Real.exp_pos _).le

private lemma tiltMut_diag {g : ℕ} (F : Fin g → ℝ) {q : Fin g → Fin g → ℝ} (m : ℝ)
    (hDiag : ∀ j, q j j = 0) (H u : Fin g → ℝ) (j : Fin g) : tiltMut F q m H u j j = 0 := by
  simp [tiltMut, hDiag]

/-- A constant dual vector gives the mean mutation matrix. -/
private lemma tiltMut_zero {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H : Fin g → ℝ) (c : ℝ) :
    tiltMut F q m H (fun _ => c) = fun j k => m * F j * H j * q j k := by
  ext j k
  simp [tiltMut]

private lemma sum_meanMut {g : ℕ} (F : Fin g → ℝ) {q : Fin g → Fin g → ℝ} (m : ℝ)
    (hRow : ∀ j, ∑ k, q j k = 1) (H : Fin g → ℝ) (j : Fin g) :
    ∑ k, m * F j * H j * q j k = m * (F j * H j) := by
  rw [← Finset.mul_sum, hRow, mul_one, mul_assoc]

private lemma adm_mean {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 ≤ m) (hm1 : m < 1) {H : Fin g → ℝ}
    (hH : interiorHistogram H) : Adm F q H (fun j k => m * F j * H j * q j k) := by
  have hH0 := (interior_iff.1 hH).1
  have hpos : ∀ j, 0 < F j * H j := fun j => mul_pos (one_pos.trans (hF j)) (hH0 j)
  have hnn : ∀ j k, 0 ≤ m * F j * H j * q j k := fun j k =>
    mul_nonneg (mul_nonneg (mul_nonneg hm (one_pos.trans (hF j)).le) (hH0 j).le) (hq j k)
  refine ⟨⟨hnn, fun j => by simp [hDiag], fun j => ?_⟩, fun j k h => by simp [h], fun j => ?_⟩
  · rw [sum_meanMut F m hRow]
    nlinarith [hpos j]
  · rw [afterMutation_eq]
    refine div_pos ?_ (growthTotal_pos hF hH)
    have h1 : 0 ≤ ∑ k, m * F k * H k * q k j := Finset.sum_nonneg fun k _ => hnn k j
    rw [flux, sum_meanMut F m hRow]
    nlinarith [hpos j]

private lemma meanMap_interior {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 ≤ m) (hm1 : m < 1) {H : Fin g → ℝ}
    (hH : interiorHistogram H) : interiorHistogram (meanMap F q m H) :=
  afterMutation_interior (growthTotal_pos hF hH) (adm_mean hF hq hRow hDiag hm hm1 hH).2.2

private lemma relEnt_self {g : ℕ} (G : Fin g → ℝ) : relEnt G G = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne (G j) 0 with h | h
  · simp [h]
  · rw [div_self h, Real.log_one, mul_zero]

private lemma jointCost_mean {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H : Fin g → ℝ) :
    jointCost F q m H (meanMap F q m H) (fun j k => m * F j * H j * q j k) = 0 := by
  have h := mutationCost_tiltMut F q m H (fun _ => 0)
  rw [tiltMut_zero] at h
  rw [jointCost, h, meanMap, relEnt_self]
  simp

private lemma jointCost_nonneg {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) {r : Fin g → Fin g → ℝ}
    (hr : Adm F q H r) : 0 ≤ jointCost F q m H G r := by
  have hT := growthTotal_pos hF hH
  refine le_trans (le_of_eq ?_) (dualCost_le_jointCost hF hq hm hH hG hr
    (u := fun _ => (growthTotal F H)⁻¹) fun _ => inv_pos.2 hT)
  rw [dualCost, ← Finset.mul_sum, ← Finset.sum_mul, (interior_iff.1 hG).2,
    show ∑ j, F j * H j = growthTotal F H from rfl, inv_mul_cancel₀ hT.ne', Real.log_inv]
  simp

private lemma bddBelow_jointCost {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) :
    BddBelow (jointCost F q m H G '' {r | Adm F q H r}) :=
  ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact jointCost_nonneg hF hq hm hH hG hr⟩

private lemma oneStepCost_le {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) {r : Fin g → Fin g → ℝ}
    (hr : Adm F q H r) : oneStepCost F q m H G ≤ jointCost F q m H G r := by
  rw [oneStepCost_eq hF hm.ne' hH hG]
  exact csInf_le (bddBelow_jointCost hF hq hm hH hG) ⟨r, hr, rfl⟩

private lemma le_oneStepCost {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m c : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G)
    (h : ∀ r, Adm F q H r → c ≤ jointCost F q m H G r) : c ≤ oneStepCost F q m H G := by
  rw [oneStepCost_eq hF hm.ne' hH hG]
  refine le_csInf ⟨_, _, adm_mean hF hq hRow hDiag hm.le hm1 hH, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

private lemma exists_jointCost_lt {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m c : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) (h : oneStepCost F q m H G < c) :
    ∃ r, Adm F q H r ∧ jointCost F q m H G r < c := by
  by_contra! hcon
  exact absurd (le_oneStepCost hF hq hRow hDiag hm hm1 hH hG hcon) (not_le.2 h)

private lemma oneStepCost_nonneg {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) : 0 ≤ oneStepCost F q m H G :=
  le_oneStepCost hF hq hRow hDiag hm hm1 hH hG fun _ hr => jointCost_nonneg hF hq hm hH hG hr

private lemma oneStepCost_eq_zero_iff {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) :
    oneStepCost F q m H G = 0 ↔ G = meanMap F q m H := by
  constructor
  swap
  · intro h
    refine le_antisymm ?_ (oneStepCost_nonneg hF hq hRow hDiag hm hm1 hH hG)
    have h1 := oneStepCost_le hF hq hm hH hG (adm_mean hF hq hRow hDiag hm.le hm1 hH)
    have h2 := jointCost_mean F q m H
    rw [← h] at h2
    rwa [h2] at h1
  intro h0
  have hT := growthTotal_pos hF hH
  set T := growthTotal F H with hTdef
  set d : Fin g → ℝ := fun j => G j - meanMap F q m H j with hd
  -- the dual bound along the direction `d` is nonpositive and vanishes at the base point
  have hle : ∀ᶠ e : ℝ in 𝓝 0, dualCost F q m H G (fun j => T⁻¹ + e * d j) ≤ 0 := by
    have hpos : ∀ᶠ e : ℝ in 𝓝 0, ∀ j, 0 < T⁻¹ + e * d j := by
      rw [eventually_all]
      intro j
      have hc : ContinuousAt (fun e : ℝ => T⁻¹ + e * d j) 0 := by fun_prop
      exact hc.eventually_const_lt (by simpa using inv_pos.2 hT)
    filter_upwards [hpos] with e he
    rw [← h0]
    exact le_oneStepCost hF hq hRow hDiag hm hm1 hH hG fun r hr =>
      dualCost_le_jointCost hF hq hm hH hG hr he
  have hz : dualCost F q m H G (fun j => T⁻¹ + 0 * d j) = 0 := by
    simp only [zero_mul, add_zero]
    rw [dualCost, ← Finset.mul_sum, ← Finset.sum_mul, (interior_iff.1 hG).2,
      show ∑ j, F j * H j = growthTotal F H from rfl, ← hTdef, inv_mul_cancel₀ hT.ne',
      Real.log_inv]
    simp
  have hmax : IsLocalMax (fun e : ℝ => dualCost F q m H G (fun j => T⁻¹ + e * d j)) 0 := by
    filter_upwards [hle] with e he
    simpa only [hz] using he
  have hlin : ∀ j, HasDerivAt (fun e : ℝ => T⁻¹ + e * d j) (d j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d j)).const_add T⁻¹
  have hder : HasDerivAt (fun e : ℝ => dualCost F q m H G (fun j => T⁻¹ + e * d j))
      (∑ j, ∑ k, m * F j * H j * q j k * (-(d k - d j)) + ∑ j, G j * (d j / T⁻¹) -
        ∑ j, d j * (F j * H j)) 0 := by
    have e1 : HasDerivAt (fun e : ℝ => ∑ j, ∑ k, m * F j * H j * q j k *
        (1 - Real.exp ((T⁻¹ + e * d k) - (T⁻¹ + e * d j))))
        (∑ j, ∑ k, m * F j * H j * q j k * (-(d k - d j))) 0 := by
      refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_
      have h := (((hlin k).sub (hlin j)).exp.const_sub 1).const_mul (m * F j * H j * q j k)
      convert h using 1
      simp
    have e2 : HasDerivAt (fun e : ℝ => ∑ j, G j * Real.log (T⁻¹ + e * d j))
        (∑ j, G j * (d j / T⁻¹)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h := ((hlin j).log (by simpa using hT.ne')).const_mul (G j)
      convert h using 1
      simp
    have e3 : HasDerivAt (fun e : ℝ => ∑ j, (T⁻¹ + e * d j) * (F j * H j))
        (∑ j, d j * (F j * H j)) 0 :=
      HasDerivAt.fun_sum fun j _ => (hlin j).mul_const _
    exact (((e1.add e2).add_const _).add_const _).sub e3
  have hzero := hmax.hasDerivAt_eq_zero hder
  have h4 := sum_mul_flux F H d (fun j k => m * F j * H j * q j k)
  have h5 : ∀ j, flux F H (fun j k => m * F j * H j * q j k) j = T * meanMap F q m H j := by
    intro j
    rw [meanMap, afterMutation_eq, ← hTdef]
    field_simp
  have h6 : ∑ j, d j * d j = 0 := by
    have h7 : T * ∑ j, d j * d j = 0 := by
      have h8 : T * ∑ j, d j * d j =
          ∑ j, G j * (d j / T⁻¹) - ∑ j, d j * (T * meanMap F q m H j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_inv_eq_mul]
        simp only [hd]
        ring
      simp only [h5] at h4
      rw [h8, h4, ← hzero]
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    exact (mul_eq_zero.1 h7).resolve_left hT.ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _] at h6
  ext j
  exact sub_eq_zero.1 (mul_self_eq_zero.1 (h6 j (Finset.mem_univ j)))

private lemma dualCost_firstOrder {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} (m : ℝ)
    (hF : ∀ j, 1 < F j) {H G : Fin g → ℝ} (hH : interiorHistogram H)
    (hG : interiorHistogram G) :
    dualCost F q m H G (fun j => G j / (F j * H j)) =
      relEnt G (growth F H) + m * firstOrderCorrection F H G q := by
  have hT := growthTotal_pos hF hH
  have hG0 := (interior_iff.1 hG).1
  have hpos : ∀ j, 0 < F j * H j := fun j =>
    mul_pos (one_pos.trans (hF j)) ((interior_iff.1 hH).1 j)
  have h1 : relEnt G (growth F H) =
      ∑ j, G j * Real.log (G j / (F j * H j)) + Real.log (growthTotal F H) := by
    have h : ∀ j, G j * Real.log (G j / growth F H j) =
        G j * Real.log (G j / (F j * H j)) + G j * Real.log (growthTotal F H) := by
      intro j
      have h2 : G j / growth F H j = G j / (F j * H j) * growthTotal F H := by
        rw [growth]
        have := (hpos j).ne'
        field_simp
      rw [h2, Real.log_mul (div_pos (hG0 j) (hpos j)).ne' hT.ne', mul_add]
    rw [relEnt, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.sum_mul,
      (interior_iff.1 hG).2, one_mul]
  have h2 : ∑ j, G j / (F j * H j) * (F j * H j) = 1 := by
    rw [← (interior_iff.1 hG).2]
    exact Finset.sum_congr rfl fun j _ => div_mul_cancel₀ _ (hpos j).ne'
  have h3 : ∑ j, ∑ k, m * F j * H j * q j k *
      (1 - Real.exp (G k / (F k * H k) - G j / (F j * H j))) =
        m * firstOrderCorrection F H G q := by
    simp only [firstOrderCorrection, Finset.mul_sum, Real.exp_sub]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [dualCost, h1, h2, h3]
  ring

private lemma growth_interior {g : ℕ} {F H : Fin g → ℝ} (hF : ∀ j, 1 < F j)
    (hH : interiorHistogram H) : interiorHistogram (growth F H) := by
  have hT := growthTotal_pos hF hH
  refine interior_iff.2 ⟨fun j =>
    div_pos (mul_pos (one_pos.trans (hF j)) ((interior_iff.1 hH).1 j)) hT, ?_⟩
  simp only [growth, ← Finset.sum_div]
  exact div_self hT.ne'

private lemma flux_tiltMut {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H u : Fin g → ℝ) (j : Fin g) :
    flux F H (tiltMut F q m H u) j =
      F j * H j + m * (∑ k, tiltMut F q 1 H u k j - ∑ k, tiltMut F q 1 H u j k) := by
  have h : ∀ j k, tiltMut F q m H u j k = m * tiltMut F q 1 H u j k := fun j k => by
    simp only [tiltMut]
    ring
  simp only [flux, h, ← Finset.mul_sum]
  ring

private lemma neg_log_one_add_le {x : ℝ} (hx : -(1 / 2) ≤ x) :
    -Real.log (1 + x) ≤ -x + 2 * x ^ 2 := by
  have h0 : 0 < 1 + x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h0
  have h2 : (1 + x)⁻¹ ≤ 1 - x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ h0]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ x + 1 / 2)]
  linarith

private lemma oneStepCost_isBigO {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) :
    Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
      (fun m => oneStepCost F q m H G - selectionCost G (growth F H) -
        m * firstOrderCorrection F H G q) (fun m : ℝ => m ^ 2) := by
  have hT := growthTotal_pos hF hH
  have hG0 := (interior_iff.1 hG).1
  have hH0 := (interior_iff.1 hH).1
  have hpos : ∀ j, 0 < F j * H j := fun j => mul_pos (one_pos.trans (hF j)) (hH0 j)
  set u : Fin g → ℝ := fun j => G j / (F j * H j) with hu
  have hu0 : ∀ j, 0 < u j := fun j => div_pos (hG0 j) (hpos j)
  set b : Fin g → ℝ := fun j =>
    ∑ k, tiltMut F q 1 H u k j - ∑ k, tiltMut F q 1 H u j k with hb
  refine Asymptotics.IsBigO.of_bound (2 * ∑ j, G j * (b j / (F j * H j)) ^ 2) ?_
  rw [selectionCost_eq hG (growth_interior hF hH)]
  have hlt1 : ∀ᶠ m : ℝ in 𝓝 0, m < 1 := eventually_lt_nhds one_pos
  have hsmall : ∀ᶠ m : ℝ in 𝓝 0, ∀ j, -(1 / 2) < m * (b j / (F j * H j)) := by
    rw [eventually_all]
    intro j
    have hc : ContinuousAt (fun m : ℝ => m * (b j / (F j * H j))) 0 := by fun_prop
    exact hc.eventually_const_lt (by norm_num)
  have hrow : ∀ᶠ m : ℝ in 𝓝 0, ∀ j, ∑ k, tiltMut F q m H u j k < F j * H j := by
    rw [eventually_all]
    intro j
    have hc : ContinuousAt (fun m : ℝ => ∑ k, tiltMut F q m H u j k) 0 := by
      unfold tiltMut
      fun_prop
    exact hc.eventually_lt_const (by simpa [tiltMut] using hpos j)
  filter_upwards [nhdsWithin_le_nhds hlt1, nhdsWithin_le_nhds hsmall, nhdsWithin_le_nhds hrow,
    self_mem_nhdsWithin] with m hm1 hms hmr hm
  have hm0 : 0 < m := hm
  have hlow : relEnt G (growth F H) + m * firstOrderCorrection F H G q ≤
      oneStepCost F q m H G := by
    rw [← dualCost_firstOrder m hF hH hG]
    exact le_oneStepCost hF hq hRow hDiag hm0 hm1 hH hG fun r hr =>
      dualCost_le_jointCost hF hq hm0 hH hG hr hu0
  have hfl : ∀ j, flux F H (tiltMut F q m H u) j =
      F j * H j * (1 + m * (b j / (F j * H j))) := fun j => by
    rw [flux_tiltMut, mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ (hpos j).ne']
  have hadm : Adm F q H (tiltMut F q m H u) := by
    refine ⟨⟨tiltMut_nonneg hF hq hm0.le (fun j => (hH0 j).le) u, tiltMut_diag F m hDiag H u,
      fun j => (hmr j).le⟩, fun j k h => by simp [tiltMut, h], fun j => ?_⟩
    rw [afterMutation_eq, hfl]
    exact div_pos (mul_pos (hpos j) (by linarith [hms j])) hT
  have hup := oneStepCost_le hF hq hm0 hH hG hadm
  have hent : relEnt G (afterMutation F H (tiltMut F q m H u)) ≤
      relEnt G (growth F H) - ∑ j, u j * (m * b j) +
        2 * (∑ j, G j * (b j / (F j * H j)) ^ 2) * m ^ 2 := by
    rw [relEnt, relEnt, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hx : 0 < 1 + m * (b j / (F j * H j)) := by linarith [hms j]
    have h1 : G j / afterMutation F H (tiltMut F q m H u) j =
        G j / growth F H j / (1 + m * (b j / (F j * H j))) := by
      rw [afterMutation_eq, hfl, growth]
      have := (hpos j).ne'
      field_simp
    have h2 : 0 < G j / growth F H j := div_pos (hG0 j) ((interior_iff.1
      (growth_interior hF hH)).1 j)
    rw [h1, Real.log_div h2.ne' hx.ne']
    have h3 := mul_le_mul_of_nonneg_left (neg_log_one_add_le (hms j).le) (hG0 j).le
    have h4 : u j * (m * b j) = G j * (m * (b j / (F j * H j))) := by
      simp only [hu]
      ring
    rw [h4]
    linarith
  have hsum := sum_mul_flux F H u (tiltMut F q m H u)
  have hsum2 : ∑ j, u j * flux F H (tiltMut F q m H u) j =
      ∑ j, u j * (F j * H j) + ∑ j, u j * (m * b j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [flux_tiltMut, mul_add]
  have hC1 : ∑ j, ∑ k, m * F j * H j * q j k * (1 - Real.exp (u k - u j)) =
      m * firstOrderCorrection F H G q := by
    simp only [firstOrderCorrection, Finset.mul_sum, Real.exp_sub, hu]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [jointCost, mutationCost_tiltMut, hC1] at hup
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg m), abs_of_nonneg
    (by linarith)]
  linarith

/-! ### Smoothness of the one-step cost -/

private lemma exists_smooth_dual {g : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ)
    (hF : ∀ j, 1 < F j) {H₀ : Fin g → ℝ} (G₀ : Fin g → ℝ) (hH : ∀ j, 0 < H₀ j) :
    ∃ ψ : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) → Fin g → ℝ,
      ContDiffAt ℝ ω ψ (0, H₀, G₀) ∧ ψ (0, H₀, G₀) = (fun j => G₀ j / (F j * H₀ j)) ∧
      ∀ᶠ z in 𝓝 ((0, H₀, G₀) : ℝ × ((Fin g → ℝ) × (Fin g → ℝ))),
        ∀ j, z.2.2 j = ψ z j * flux F z.2.1 (tiltMut F q z.1 z.2.1 (ψ z)) j := by
  have hpos : ∀ j, F j * H₀ j ≠ 0 := fun j => (mul_pos (one_pos.trans (hF j)) (hH j)).ne'
  set z₀ : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) := (0, H₀, G₀) with hz₀
  set y₀ : Fin g → ℝ := fun j => G₀ j / (F j * H₀ j) with hy₀
  set f : (ℝ × ((Fin g → ℝ) × (Fin g → ℝ))) × (Fin g → ℝ) → Fin g → ℝ := fun p j =>
    p.2 j * flux F p.1.2.1 (tiltMut F q p.1.1 p.1.2.1 p.2) j - p.1.2.2 j with hf
  have hcd : ContDiff ℝ ω f := by
    refine contDiff_pi.2 fun j => ?_
    simp only [hf, flux, tiltMut]
    fun_prop
  have hval : ∀ y j, f (z₀, y) j = F j * H₀ j * y j - G₀ j := by
    intro y j
    simp [hf, hz₀, flux, tiltMut, mul_comm]
  have hf0 : f (z₀, y₀) = 0 := by
    ext j
    rw [hval, hy₀, mul_div_cancel₀ _ (hpos j), sub_self, Pi.zero_apply]
  set M : (Fin g → ℝ) ≃L[ℝ] (Fin g → ℝ) :=
    (LinearEquiv.piCongrRight fun j =>
      LinearEquiv.smulOfNeZero ℝ ℝ (F j * H₀ j) (hpos j)).toContinuousLinearEquiv with hM
  have hd2 : HasFDerivAt (fun y => f (z₀, y)) (M : (Fin g → ℝ) →L[ℝ] (Fin g → ℝ)) y₀ := by
    have h := (M : (Fin g → ℝ) →L[ℝ] (Fin g → ℝ)).hasFDerivAt (x := y₀) |>.sub_const G₀
    convert h using 1
    ext y j
    rw [hval]
    simp [hM]
  have hd1 := (hcd.differentiable (by simp) (z₀, y₀)).hasFDerivAt.comp y₀
    (hasFDerivAt_prodMk_right z₀ y₀)
  have hinv : (fderiv ℝ f (z₀, y₀) ∘L .inr ℝ _ _).IsInvertible := ⟨M, hd2.unique hd1⟩
  have hc : ContDiffAt ℝ ω f (z₀, y₀) := hcd.contDiffAt
  refine ⟨hc.implicitFunction (by simp) hinv, hc.contDiffAt_implicitFunction (by simp) hinv,
    hc.implicitFunction_apply_self (by simp) hinv, ?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction (by simp) hinv] with z hz j
  have h := congrFun hz j
  rw [hf0] at h
  exact (sub_eq_zero.1 h).symm

private lemma oneStepCost_eq_dualCost {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 ≤ m) (hm1 : m < 1) {H G u : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) (hu : ∀ j, 0 < u j)
    (hr : ∀ j, ∑ k, tiltMut F q m H u j k ≤ F j * H j)
    (hGu : ∀ j, G j = u j * flux F H (tiltMut F q m H u) j) :
    oneStepCost F q m H G = dualCost F q m H G u := by
  have hG0 := (interior_iff.1 hG).1
  have hH0 := (interior_iff.1 hH).1
  rcases hm.eq_or_lt with rfl | hm
  · have h : u = fun j => G j / (F j * H j) := by
      ext j
      have h1 := hGu j
      simp only [flux, tiltMut, zero_mul, Finset.sum_const_zero, sub_zero, add_zero] at h1
      rw [h1, mul_div_cancel_right₀ _ (mul_pos (one_pos.trans (hF j)) (hH0 j)).ne']
    rw [h, dualCost_firstOrder 0 hF hH hG, zero_mul, add_zero, oneStepCost, ite_eq_left rfl,
      selectionCost_eq hG (growth_interior hF hH)]
  · have hadm : Adm F q H (tiltMut F q m H u) := by
      refine ⟨⟨tiltMut_nonneg hF hq hm.le (fun j => (hH0 j).le) u, tiltMut_diag F m hDiag H u,
        hr⟩, fun j k h => by simp [tiltMut, h], fun j => ?_⟩
      rw [afterMutation_eq]
      refine div_pos ?_ (growthTotal_pos hF hH)
      have h := hG0 j
      rw [hGu j] at h
      exact (mul_pos_iff_of_pos_left (hu j)).1 h
    refine le_antisymm ?_ ?_
    · rw [← jointCost_tiltMut hF hH hG hu hGu]
      exact oneStepCost_le hF hq hm hH hG hadm
    · exact le_oneStepCost hF hq hRow hDiag hm hm1 hH hG fun r hr =>
        dualCost_le_jointCost hF hq hm hH hG hr hu

private lemma exists_smooth_oneStepCost {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) {H₀ G₀ : Fin g → ℝ} (hH : interiorHistogram H₀)
    (hG : interiorHistogram G₀) :
    ∃ f : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) → ℝ,
      ∀ᶠ z in 𝓝 ((0, H₀, G₀) : ℝ × ((Fin g → ℝ) × (Fin g → ℝ))),
        ContDiffAt ℝ ω f z ∧ (0 ≤ z.1 → interiorHistogram z.2.1 → interiorHistogram z.2.2 →
          oneStepCost F q z.1 z.2.1 z.2.2 = f z) := by
  have hG0 := (interior_iff.1 hG).1
  have hH0 := (interior_iff.1 hH).1
  have hpos : ∀ j, 0 < F j * H₀ j := fun j => mul_pos (one_pos.trans (hF j)) (hH0 j)
  have hT := growthTotal_pos hF hH
  obtain ⟨ψ, hψ, hψ0, hψe⟩ := exists_smooth_dual q hF G₀ hH0
  set z₀ : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) := (0, H₀, G₀) with hz₀
  have hψj : ∀ j, ContDiffAt ℝ ω (fun z => ψ z j) z₀ := fun j => contDiffAt_pi.1 hψ j
  have hψp : ∀ j, 0 < ψ z₀ j := fun j => by
    rw [hψ0]
    exact div_pos (hG0 j) (hpos j)
  have hcd : ContDiffAt ℝ ω (fun z => dualCost F q z.1 z.2.1 z.2.2 (ψ z)) z₀ := by
    unfold dualCost growthTotal
    have h1 : ContDiffAt ℝ ω (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        ∑ j, ∑ k, z.1 * F j * z.2.1 j * q j k * (1 - Real.exp (ψ z k - ψ z j))) z₀ := by
      fun_prop
    have h2 : ContDiffAt ℝ ω (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        ∑ j, z.2.2 j * Real.log (ψ z j)) z₀ := by
      refine ContDiffAt.sum fun j _ => ContDiffAt.mul (by fun_prop) ?_
      exact (hψj j).log (hψp j).ne'
    have h3 : ContDiffAt ℝ ω (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        Real.log (∑ j, F j * z.2.1 j)) z₀ :=
      ContDiffAt.log (by fun_prop) hT.ne'
    have h4 : ContDiffAt ℝ ω (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        ∑ j, ψ z j * (F j * z.2.1 j)) z₀ := by
      fun_prop
    exact (((h1.add h2).add h3).add contDiffAt_const).sub h4
  have hlt : ∀ᶠ z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) in 𝓝 z₀, z.1 < 1 :=
    continuousAt_fst.eventually_lt_const (by simp [hz₀])
  have hψpos : ∀ᶠ z in 𝓝 z₀, ∀ j, 0 < ψ z j := by
    rw [eventually_all]
    exact fun j => (hψj j).continuousAt.eventually_const_lt (hψp j)
  have hrow : ∀ᶠ z in 𝓝 z₀, ∀ j, ∑ k, tiltMut F q z.1 z.2.1 (ψ z) j k < F j * z.2.1 j := by
    rw [eventually_all]
    intro j
    have hc : ContinuousAt (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        F j * z.2.1 j - ∑ k, tiltMut F q z.1 z.2.1 (ψ z) j k) z₀ := by
      have hc1 : ∀ j, ContinuousAt (fun z => ψ z j) z₀ := fun j => (hψj j).continuousAt
      unfold tiltMut
      fun_prop
    filter_upwards [hc.eventually_const_lt (u := 0) (by simpa [tiltMut, hz₀] using hpos j)]
      with z hz
    linarith
  refine ⟨_, (hcd.eventually (by simp)).and ?_⟩
  filter_upwards [hψe, hlt, hψpos, hrow] with z h1 h2 h3 h4 h5 h6 h7
  exact oneStepCost_eq_dualCost hF hq hRow hDiag h5 h2 h6 h7 h3 (fun j => (h4 j).le) h1

private lemma oneStepCost_contDiffOn {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        oneStepCost F q z.1 z.2.1 z.2.2)
        {z | 0 ≤ z.1 ∧ z.1 < δ ∧ interiorHistogram z.2.1 ∧ interiorHistogram z.2.2 ∧
          (∀ j, a < z.2.1 j) ∧ ∀ j, a < z.2.2 j} := by
  set S : Set (ℝ × ((Fin g → ℝ) × (Fin g → ℝ))) :=
    {z | 0 ≤ z.1 ∧ interiorHistogram z.2.1 ∧ interiorHistogram z.2.2} with hS
  set C : Set (Fin g → ℝ) := histograms g ∩ Set.Ici (fun _ => a) with hC
  have hCc : IsCompact C := (isCompact_histograms g).inter_right isClosed_Ici
  have hCi : ∀ H ∈ C, interiorHistogram H := fun H hH =>
    ⟨hH.1, fun j => ha.trans_le (hH.2 j)⟩
  have key : ∀ᶠ m : ℝ in 𝓝 0, ∀ p ∈ C ×ˢ C, (m, p) ∈ S →
      ContDiffWithinAt ℝ ∞ (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        oneStepCost F q z.1 z.2.1 z.2.2) S (m, p) := by
    refine (hCc.prod hCc).eventually_forall_of_forall_eventually ?_
    rintro ⟨H, G⟩ ⟨hH, hG⟩
    obtain ⟨f, hf⟩ := exists_smooth_oneStepCost hF hq hRow hDiag (hCi H hH) (hCi G hG)
    filter_upwards [hf.eventually_nhds] with z hz hzS
    have h1 := hz.self_of_nhds
    refine (h1.1.of_le le_top).contDiffWithinAt.congr_of_eventuallyEq ?_
      (h1.2 hzS.1 hzS.2.1 hzS.2.2)
    filter_upwards [nhdsWithin_le_nhds hz, self_mem_nhdsWithin] with y hy hyS
    exact hy.2 hyS.1 hyS.2.1 hyS.2.2
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hz
  refine (h (y := z.1) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg h0]) z.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
    ⟨h0, h2, h3⟩).mono fun y hy => ⟨hy.1, hy.2.2.1, hy.2.2.2.1⟩
  · exact h2.1
  · exact fun j => (h4 j).le
  · exact h3.1
  · exact fun j => (h5 j).le

/-! ### Semicontinuity of the one-step cost -/

private lemma continuousAt_relEnt {X : Type*} [TopologicalSpace X] {g : ℕ} {G J : X → Fin g → ℝ}
    {x : X} (hG : ContinuousAt G x) (hJ : ContinuousAt J x) (hG0 : ∀ j, 0 < G x j)
    (hJ0 : ∀ j, 0 < J x j) : ContinuousAt (fun y => relEnt (G y) (J y)) x := by
  unfold relEnt
  refine tendsto_finsetSum _ fun j _ => ?_
  have h1 : ContinuousAt (fun y => G y j) x := continuousAt_pi.1 hG j
  have h2 : ContinuousAt (fun y => J y j) x := continuousAt_pi.1 hJ j
  exact h1.mul ((h1.div h2 (hJ0 j).ne').log (div_pos (hG0 j) (hJ0 j)).ne')

private lemma continuousAt_mutationCost {g : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ) {m : ℝ}
    (hF : ∀ j, 1 < F j) (hm : 0 < m) {H : Fin g → ℝ} (hH : ∀ j, 0 < H j)
    (r : Fin g → Fin g → ℝ) :
    ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → Fin g → ℝ) => mutationCost F q m p.1 p.2)
      (H, r) := by
  unfold mutationCost
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
  by_cases hjk : q j k = 0
  · simp [hjk]
  have hl : m * F j * H j * q j k ≠ 0 :=
    mul_ne_zero (mul_pos (mul_pos hm (one_pos.trans (hF j))) (hH j)).ne' hjk
  have h1 : ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → Fin g → ℝ) =>
      m * F j * p.1 j * q j k) (H, r) := by fun_prop
  have h2 : ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → Fin g → ℝ) => p.2 j k) (H, r) := by
    fun_prop
  exact h1.mul (InformationTheory.continuous_klFun.continuousAt.comp (h2.div h1 hl))

private lemma continuousAt_afterMutation {g : ℕ} {F : Fin g → ℝ} {H : Fin g → ℝ}
    (hT : 0 < growthTotal F H) (r : Fin g → Fin g → ℝ) :
    ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → Fin g → ℝ) => afterMutation F p.1 p.2)
      (H, r) := by
  refine continuousAt_pi.2 fun j => ?_
  have h1 : ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → Fin g → ℝ) => flux F p.1 p.2 j)
      (H, r) := by
    unfold flux
    fun_prop
  have h2 : ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → Fin g → ℝ) => growthTotal F p.1)
      (H, r) := by
    unfold growthTotal
    fun_prop
  exact h1.div h2 hT.ne'

private lemma continuousAt_jointCost {g : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ) {m : ℝ}
    (hF : ∀ j, 1 < F j) (hm : 0 < m) {H G : Fin g → ℝ} (hH : interiorHistogram H)
    (hG : interiorHistogram G) {r : Fin g → Fin g → ℝ} (hr : ∀ j, 0 < afterMutation F H r j) :
    ContinuousAt (fun p : ((Fin g → ℝ) × (Fin g → ℝ)) × (Fin g → Fin g → ℝ) =>
      jointCost F q m p.1.1 p.1.2 p.2) ((H, G), r) := by
  have hc : ContinuousAt (fun p : ((Fin g → ℝ) × (Fin g → ℝ)) × (Fin g → Fin g → ℝ) =>
      (p.1.1, p.2)) ((H, G), r) := by fun_prop
  have h1 := (continuousAt_mutationCost q hF hm (interior_iff.1 hH).1 r).comp_of_eq hc rfl
  have h2 := (continuousAt_afterMutation (growthTotal_pos hF hH) r).comp_of_eq hc rfl
  exact h1.add (continuousAt_relEnt (by fun_prop) h2 (interior_iff.1 hG).1 hr)

/-- Near-optimal mutation matrices may be taken strictly inside the row constraints. -/
private lemma exists_strict_adm {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m c : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) (h : oneStepCost F q m H G < c) :
    ∃ r, Adm F q H r ∧ (∀ j, ∑ k, r j k < F j * H j) ∧ jointCost F q m H G r < c := by
  obtain ⟨r, hr, hrc⟩ := exists_jointCost_lt hF hq hRow hDiag hm hm1 hH hG h
  have hpos : ∀ j, 0 < F j * H j := fun j =>
    mul_pos (one_pos.trans (hF j)) ((interior_iff.1 hH).1 j)
  have hT := growthTotal_pos hF hH
  set l : Fin g → Fin g → ℝ := fun j k => m * F j * H j * q j k with hl
  have hla : Adm F q H l := adm_mean hF hq hRow hDiag hm.le hm1 hH
  have hc : Tendsto (fun e : ℝ => (((H, G), fun j k => (1 - e) * r j k + e * l j k) :
      ((Fin g → ℝ) × (Fin g → ℝ)) × (Fin g → Fin g → ℝ))) (𝓝 0) (𝓝 ((H, G), r)) := by
    refine tendsto_const_nhds.prodMk_nhds
      (tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => ?_)
    exact Continuous.tendsto' (by fun_prop) 0 _ (by ring)
  have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, jointCost F q m H G (fun j k =>
      (1 - e) * r j k + e * l j k) < c :=
    nhdsWithin_le_nhds (hc.eventually
      ((continuousAt_jointCost q hF hm hH hG hr.2.2).eventually_lt_const hrc))
  have hev1 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ := ((hev.and hev1).and self_mem_nhdsWithin).exists
  have he : 0 < e := h3
  have hrow : ∀ j, ∑ k, ((1 - e) * r j k + e * l j k) < F j * H j := fun j => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_meanMut F m hRow]
    nlinarith [hr.1.2.2 j, hpos j, mul_pos he (hpos j),
      mul_pos (mul_pos he (hpos j)) (sub_pos.2 hm1)]
  have hfl : ∀ j, flux F H (fun j k => (1 - e) * r j k + e * l j k) j =
      (1 - e) * flux F H r j + e * flux F H l j := fun j => by
    simp only [flux, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ⟨_, ⟨⟨fun j k => ?_, fun j => ?_, fun j => (hrow j).le⟩, fun j k hjk => ?_, fun j => ?_⟩,
    hrow, h1⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hr.1.1 j k)) (mul_nonneg he.le (hla.1.1 j k))
  · simp [hr.1.2.1 j, hla.1.2.1 j]
  · simp [hr.2.1 j k hjk, hla.2.1 j k hjk]
  · rw [afterMutation_eq, hfl, add_div, mul_div_assoc, mul_div_assoc]
    exact add_pos (mul_pos (by linarith) (hr.2.2 j)) (mul_pos he (hla.2.2 j))

private lemma eventually_oneStepCost_lt {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m c : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) (h : oneStepCost F q m H G < c) :
    ∀ᶠ p : (Fin g → ℝ) × (Fin g → ℝ) in 𝓝 (H, G), interiorHistogram p.1 →
      interiorHistogram p.2 → oneStepCost F q m p.1 p.2 < c := by
  obtain ⟨r, hr, hrow, hrc⟩ := exists_strict_adm hF hq hRow hDiag hm hm1 hH hG h
  have hc : ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → ℝ) => jointCost F q m p.1 p.2 r)
      (H, G) :=
    (continuousAt_jointCost q hF hm hH hG hr.2.2).comp_of_eq
      (f := fun p : (Fin g → ℝ) × (Fin g → ℝ) => (p, r)) (by fun_prop) rfl
  have hcr : ∀ᶠ p : (Fin g → ℝ) × (Fin g → ℝ) in 𝓝 (H, G), ∀ j, ∑ k, r j k < F j * p.1 j := by
    rw [eventually_all]
    intro j
    have h1 : ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → ℝ) => F j * p.1 j) (H, G) := by
      fun_prop
    exact h1.eventually_const_lt (hrow j)
  have hca : ∀ᶠ p : (Fin g → ℝ) × (Fin g → ℝ) in 𝓝 (H, G),
      ∀ j, 0 < afterMutation F p.1 r j := by
    rw [eventually_all]
    intro j
    have h1 := (continuousAt_afterMutation (growthTotal_pos hF hH) r).comp_of_eq
      (f := fun p : (Fin g → ℝ) × (Fin g → ℝ) => (p.1, r)) (x := (H, G)) (by fun_prop) rfl
    exact (continuousAt_pi.1 h1 j).eventually_const_lt (hr.2.2 j)
  filter_upwards [hc.eventually_lt_const hrc, hcr, hca] with p h1 h2 h3 h4 h5
  exact (oneStepCost_le hF hq hm h4 h5
    ⟨⟨hr.1.1, hr.1.2.1, fun j => (h2 j).le⟩, hr.2.1, h3⟩).trans_lt h1

private lemma adm_mem_Icc {g : ℕ} {F : Fin g → ℝ}
    (hF : ∀ j, 1 < F j) {H : Fin g → ℝ} (hH : interiorHistogram H) {r : Fin g → Fin g → ℝ}
    (hr : feasibleMutations F H r) : r ∈ Set.Icc 0 (fun _ _ => ∑ i, F i) := by
  refine ⟨fun j k => hr.1 j k, fun j k => ?_⟩
  have hF0 : ∀ j, 0 ≤ F j := fun j => (one_pos.trans (hF j)).le
  calc r j k ≤ ∑ k, r j k := Finset.single_le_sum (fun i _ => hr.1 j i) (Finset.mem_univ k)
    _ ≤ F j * H j := hr.2.2 j
    _ ≤ F j := mul_le_of_le_one_right (hF0 j) (interior_le_one hH j)
    _ ≤ ∑ i, F i := Finset.single_le_sum (fun i _ => hF0 i) (Finset.mem_univ j)

private lemma afterMutation_nonneg {g : ℕ} {F : Fin g → ℝ} {H : Fin g → ℝ}
    (hT : 0 ≤ growthTotal F H) {r : Fin g → Fin g → ℝ} (hr : feasibleMutations F H r)
    (j : Fin g) : 0 ≤ afterMutation F H r j := by
  rw [afterMutation_eq]
  refine div_nonneg ?_ hT
  have h1 : 0 ≤ ∑ k, r k j := Finset.sum_nonneg fun k _ => hr.1 k j
  have h2 := hr.2.2 j
  rw [flux]
  linarith

private lemma afterMutation_le_one {g : ℕ} {F : Fin g → ℝ} {H : Fin g → ℝ}
    (hT : 0 < growthTotal F H) {r : Fin g → Fin g → ℝ} (hr : feasibleMutations F H r)
    (j : Fin g) : afterMutation F H r j ≤ 1 := by
  have h1 : ∑ j, afterMutation F H r j = 1 := by
    simp only [afterMutation_eq, ← Finset.sum_div, sum_flux]
    exact div_self hT.ne'
  exact (Finset.single_le_sum (fun i _ => afterMutation_nonneg hT.le hr i)
    (Finset.mem_univ j)).trans h1.le

/-- If some coordinate of the reference vanishes, the truncated relative entropy blows up. -/
private lemma exists_trunc_gt {g : ℕ} {G J : Fin g → ℝ} (hG : ∀ j, 0 < G j) (hJ : ∀ j, J j ≤ 1)
    {i : Fin g} (hi : J i ≤ 0) (c : ℝ) :
    ∃ e : ℝ, 0 < e ∧ c < relEnt G (fun j => max (J j) e) := by
  have hlim : Tendsto (fun e : ℝ => ∑ j, G j * Real.log (G j) + G i * -Real.log e) (𝓝[>] 0)
      atTop := by
    refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop (hG i) ?_)
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hlt : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨e, ⟨h1, h2⟩, h3⟩ :=
    (((hlim.eventually_gt_atTop c).and hlt).and self_mem_nhdsWithin).exists
  have he : 0 < e := h3
  refine ⟨e, he, h1.trans_le ?_⟩
  have h4 : ∀ j, 0 < max (J j) e := fun j => lt_max_of_lt_right he
  have h5 : relEnt G (fun j => max (J j) e) =
      ∑ j, G j * Real.log (G j) + ∑ j, G j * -Real.log (max (J j) e) := by
    rw [relEnt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_div (hG j).ne' (h4 j).ne']
    ring
  rw [h5]
  have h6 : ∀ j, 0 ≤ G j * -Real.log (max (J j) e) := fun j =>
    mul_nonneg (hG j).le (neg_nonneg.2 (Real.log_nonpos (h4 j).le (max_le (hJ j) h2.le)))
  have h7 := Finset.single_le_sum (fun j _ => h6 j) (Finset.mem_univ i)
  rw [max_eq_right (hi.trans he.le)] at h7
  linarith

private lemma relEnt_trunc_le {g : ℕ} {G J : Fin g → ℝ} (hG : ∀ j, 0 < G j) (hJ : ∀ j, 0 < J j)
    (e : ℝ) : relEnt G (fun j => max (J j) e) ≤ relEnt G J := by
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hG j).le
  have h4 : 0 < max (J j) e := lt_max_of_lt_left (hJ j)
  exact Real.log_le_log (div_pos (hG j) h4)
    (div_le_div_of_nonneg_left (hG j).le (hJ j) (le_max_left _ _))

private lemma isClosed_feasible {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) :
    IsClosed {p : (Fin g → ℝ) × (Fin g → Fin g → ℝ) |
      feasibleMutations F p.1 p.2 ∧ ∀ j k, q j k = 0 → p.2 j k = 0} := by
  simp only [feasibleMutations, Set.ofPred_and, Set.ofPred_forall]
  refine ((isClosed_iInter fun j => isClosed_iInter fun k => ?_).inter
    ((isClosed_iInter fun j => ?_).inter (isClosed_iInter fun j => ?_))).inter
    (isClosed_iInter fun j => isClosed_iInter fun k => isClosed_iInter fun _ => ?_)
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const

private lemma eventually_lt_oneStepCost {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m c : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) (h : c < oneStepCost F q m H G) :
    ∀ᶠ p : (Fin g → ℝ) × (Fin g → ℝ) in 𝓝 (H, G), interiorHistogram p.1 →
      interiorHistogram p.2 → c < oneStepCost F q m p.1 p.2 := by
  obtain ⟨c', hc1, hc2⟩ := exists_between h
  have hT := growthTotal_pos hF hH
  have hG0 := (interior_iff.1 hG).1
  have hH0 := (interior_iff.1 hH).1
  have key : ∀ᶠ p : (Fin g → ℝ) × (Fin g → ℝ) in 𝓝 (H, G),
      ∀ r ∈ Set.Icc (0 : Fin g → Fin g → ℝ) (fun _ _ => ∑ i, F i),
        interiorHistogram p.1 → interiorHistogram p.2 → Adm F q p.1 r →
          c' < jointCost F q m p.1 p.2 r := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
    have hproj : ContinuousAt (fun p : ((Fin g → ℝ) × (Fin g → ℝ)) × (Fin g → Fin g → ℝ) =>
        (p.1.1, p.2)) ((H, G), r) := by fun_prop
    by_cases hf : feasibleMutations F H r ∧ ∀ j k, q j k = 0 → r j k = 0
    swap
    · have h1 : ∀ᶠ p in 𝓝 (H, r), ¬ (feasibleMutations F p.1 p.2 ∧
          ∀ j k, q j k = 0 → p.2 j k = 0) :=
        (isClosed_feasible F q).isOpen_compl.mem_nhds hf
      filter_upwards [hproj.eventually h1] with p hp _ _ hadm
      exact absurd ⟨hadm.1, hadm.2.1⟩ hp
    obtain ⟨e, he, hce⟩ : ∃ e : ℝ, 0 < e ∧ c' < mutationCost F q m H r +
        relEnt G (fun j => max (afterMutation F H r j) e) := by
      by_cases hJ : ∀ j, 0 < afterMutation F H r j
      · have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ j, e < afterMutation F H r j := by
          rw [eventually_all]
          exact fun j => nhdsWithin_le_nhds (eventually_lt_nhds (hJ j))
        obtain ⟨e, he1, he2⟩ := (hev.and self_mem_nhdsWithin).exists
        refine ⟨e, he2, ?_⟩
        simp only [max_eq_left (he1 _).le]
        exact hc2.trans_le (oneStepCost_le hF hq hm hH hG ⟨hf.1, hf.2, hJ⟩)
      · push Not at hJ
        obtain ⟨i, hi⟩ := hJ
        obtain ⟨e, he, h1⟩ := exists_trunc_gt hG0 (afterMutation_le_one hT hf.1) hi c'
        have h2 := mutationCost_nonneg hF hq hm.le (fun j => (hH0 j).le) hf.1.1
        exact ⟨e, he, by linarith⟩
    have hcont : ContinuousAt (fun p : ((Fin g → ℝ) × (Fin g → ℝ)) × (Fin g → Fin g → ℝ) =>
        mutationCost F q m p.1.1 p.2 +
          relEnt p.1.2 (fun j => max (afterMutation F p.1.1 p.2 j) e)) ((H, G), r) := by
      refine ((continuousAt_mutationCost q hF hm hH0 r).comp_of_eq hproj rfl).add
        (continuousAt_relEnt (by fun_prop) (continuousAt_pi.2 fun j => ?_) hG0
          fun j => lt_max_of_lt_right he)
      exact (continuousAt_pi.1 ((continuousAt_afterMutation hT r).comp_of_eq hproj rfl) j).max
        continuousAt_const
    filter_upwards [hcont.eventually_const_lt hce] with p hp h1 h2 h3
    refine hp.trans_le (add_le_add_right (relEnt_trunc_le (interior_iff.1 h2).1 h3.2.2 e) _)
  filter_upwards [key] with p hp h1 h2
  exact hc1.trans_le (le_oneStepCost hF hq hRow hDiag hm hm1 h1 h2 fun r hr =>
    (hp r (adm_mem_Icc hF h1 hr.1) h1 h2 hr).le)

/-! ### Poisson masses -/

private lemma factorial_le_mul {k : ℕ} :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k + 1) * (k / Real.exp 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq] at h
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [div_le_iff₀ (by positivity), Real.sqrt_mul (by norm_num)] at h
  have h3 : √((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  calc (((n + 1).factorial : ℕ) : ℝ)
      ≤ Real.exp 1 / √2 *
          (√2 * √((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1)) := h
    _ = Real.exp 1 * √((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by
        field_simp
    _ ≤ _ := by gcongr

private lemma exp_neg_klFun {l : ℝ} (hl : 0 < l) (k : ℕ) :
    Real.exp (-(l * InformationTheory.klFun (k / l))) * (k / Real.exp 1) ^ k =
      Real.exp (-l) * l ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [InformationTheory.klFun_apply]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k / Real.exp 1 : ℝ) ^ k = Real.exp (k * (Real.log k - 1)) := by
    rw [mul_comm, Real.exp_mul, Real.exp_sub, Real.exp_log hk0, Real.rpow_natCast]
  have h2 : l ^ k = Real.exp (k * Real.log l) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hl, Real.rpow_natCast]
  rw [h1, h2, ← Real.exp_add, ← Real.exp_add, InformationTheory.klFun_apply,
    Real.log_div hk0.ne' hl.ne']
  congr 1
  field_simp
  ring

private lemma poisson_le {l : ℝ} (hl : 0 ≤ l) (k : ℕ) :
    (poissonMeasure (Real.toNNReal l)).real {k} ≤
      Real.exp (-(l * InformationTheory.klFun (k / l))) := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hl.le, ← exp_neg_klFun hl k,
    mul_div_assoc]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_div, mul_comm, ← div_div]
  exact (div_le_one (Real.exp_pos _)).2 h

private lemma le_poisson {l : ℝ} (hl : 0 ≤ l) {k : ℕ} (h0 : l = 0 → k = 0) :
    Real.exp (-(l * InformationTheory.klFun (k / l))) ≤
      Real.exp 1 * (k + 1) * (poissonMeasure (Real.toNNReal l)).real {k} := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [h0 rfl, poissonMeasure_real_singleton]
    simp
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ hl.le, ← exp_neg_klFun hl k,
    mul_div_assoc, mul_left_comm]
  refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
  rw [← mul_div_assoc, one_le_div (by positivity)]
  exact factorial_le_mul

private lemma mul_klFun_floor_le {l : ℝ} (hl : 0 ≤ l) :
    l * InformationTheory.klFun (⌊l⌋₊ / l) ≤ 1 := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  have h1 : (⌊l⌋₊ : ℝ) ≤ l := Nat.floor_le hl.le
  have h2 := Nat.lt_floor_add_one l
  have h3 : Real.log (⌊l⌋₊ / l) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hl).2 h1)
  have h4 : l * InformationTheory.klFun (⌊l⌋₊ / l) =
      ⌊l⌋₊ * Real.log (⌊l⌋₊ / l) + l - ⌊l⌋₊ := by
    rw [InformationTheory.klFun_apply]
    field_simp
  rw [h4]
  have h5 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ⌊l⌋₊ : (0 : ℝ) ≤ _) h3
  linarith

/-! ### Exponential bounds for one step -/

private lemma rate_eq {g N : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ) (H : Fin g → ℝ)
    (R : Fin g → Fin g → ℕ) (j k : Fin g) :
    (m * N * F j * H j * q j k) *
        InformationTheory.klFun ((R j k : ℝ) / (m * N * F j * H j * q j k)) =
      N * ((m * F j * H j * q j k) *
        InformationTheory.klFun ((R j k : ℝ) / N / (m * F j * H j * q j k))) := by
  have h1 : m * N * F j * H j * q j k = N * (m * F j * H j * q j k) := by ring
  rw [h1, div_div, mul_assoc]

private lemma sum_rate_eq {g N : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H : Fin g → ℝ) (R : Fin g → Fin g → ℕ) :
    ∑ j, ∑ k, (m * N * F j * H j * q j k) *
        InformationTheory.klFun ((R j k : ℝ) / (m * N * F j * H j * q j k)) =
      N * mutationCost F q m H (fun j k => (R j k : ℝ) / N) := by
  simp only [rate_eq F q m H R, mutationCost, Finset.mul_sum]

private lemma rate_nonneg {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H : Fin g → ℝ}
    (hH : ∀ j, 0 < H j) (N : ℕ) (j k : Fin g) : 0 ≤ m * N * F j * H j * q j k :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm.le (Nat.cast_nonneg N))
    (one_pos.trans (hF j)).le) (hH j).le) (hq j k)

private lemma mutationMass_nonneg {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (N : ℕ) (H : Fin g → ℝ) (R : Fin g → Fin g → ℕ) : 0 ≤ mutationMass F q m N H R := by
  unfold mutationMass
  split_ifs
  · exact Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun k _ => measureReal_nonneg
  · exact le_rfl

private lemma mutationMass_eq_zero {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    {N : ℕ} {H : Fin g → ℝ} {R : Fin g → Fin g → ℕ}
    (h : ¬ feasibleMutations F H (fun j k => (R j k : ℝ) / N)) : mutationMass F q m N H R = 0 := by
  unfold mutationMass
  exact ite_eq_right h

private lemma mutationMass_le {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H : Fin g → ℝ}
    (hH : ∀ j, 0 < H j) {N : ℕ} (R : Fin g → Fin g → ℕ) :
    mutationMass F q m N H R ≤
      Real.exp (-(N * mutationCost F q m H (fun j k => (R j k : ℝ) / N))) := by
  unfold mutationMass
  split_ifs
  · rw [← sum_rate_eq F q m H R, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => Finset.prod_nonneg fun k _ => measureReal_nonneg)
      fun j _ => ?_
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun k _ => measureReal_nonneg)
      fun k _ => poisson_le (rate_nonneg hF hq hm hH N j k) _
  · exact (Real.exp_pos _).le

private lemma mutationMass_le_one {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (N : ℕ) (H : Fin g → ℝ) (R : Fin g → Fin g → ℕ) : mutationMass F q m N H R ≤ 1 := by
  unfold mutationMass
  split_ifs
  · exact Finset.prod_le_one₀ (fun j _ => Finset.prod_nonneg fun k _ => measureReal_nonneg)
      fun j _ => Finset.prod_le_one₀ (fun k _ => measureReal_nonneg) fun k _ => measureReal_le_one
  · exact zero_le_one

/-- An integer bound for all growth factors. -/
private noncomputable def capF {g : ℕ} (F : Fin g → ℝ) : ℕ := ⌈∑ i, F i⌉₊

private lemma count_le_capF {g : ℕ} {F : Fin g → ℝ} (hF : ∀ j, 1 < F j) {H : Fin g → ℝ}
    (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0) {R : Fin g → Fin g → ℕ}
    (hR : feasibleMutations F H (fun j k => (R j k : ℝ) / N)) (j k : Fin g) :
    R j k ≤ N * capF F := by
  have h1 := (adm_mem_Icc hF hH hR).2 j k
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h2 : (R j k : ℝ) ≤ N * capF F := by
    rw [div_le_iff₀ hN0, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hN0.le)
  exact_mod_cast h2

/-- The polynomial loss in the lower bound for the probability of a mutation matrix. -/
private noncomputable def massLoss {g : ℕ} (F : Fin g → ℝ) (N : ℕ) : ℝ :=
  (Real.exp 1 * (N * capF F + 1)) ^ (g * g)

private lemma le_mutationMass {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H : Fin g → ℝ}
    (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0) {R : Fin g → Fin g → ℕ}
    (hR : feasibleMutations F H (fun j k => (R j k : ℝ) / N))
    (hR0 : ∀ j k, q j k = 0 → R j k = 0) :
    Real.exp (-(N * mutationCost F q m H (fun j k => (R j k : ℝ) / N))) ≤
      massLoss F N * mutationMass F q m N H R := by
  have hH0 := (interior_iff.1 hH).1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 : massLoss F N = ∏ _j : Fin g, ∏ _k : Fin g, (Real.exp 1 * (N * capF F + 1)) := by
    simp [massLoss, pow_mul]
  unfold mutationMass
  rw [ite_eq_left hR, h1, ← Finset.prod_mul_distrib, ← sum_rate_eq F q m H R,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun k _ => ?_
  refine (le_poisson (rate_nonneg hF hq hm hH0 N j k) fun h => hR0 j k ?_).trans ?_
  · exact (mul_eq_zero.1 h).resolve_left
      (mul_pos (mul_pos (mul_pos hm hN0) (one_pos.trans (hF j))) (hH0 j)).ne'
  · refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := count_le_capF hF hH hN hR j k
    exact_mod_cast Nat.succ_le_succ this

/-- A finite set of mutation matrices carrying all the mass. -/
private noncomputable def countBox {g : ℕ} (F : Fin g → ℝ) (N : ℕ) :
    Finset (Fin g → Fin g → ℕ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.range (N * capF F + 1)

private lemma card_countBox {g : ℕ} (F : Fin g → ℝ) (N : ℕ) :
    (countBox F N).card = (N * capF F + 1) ^ (g * g) := by
  simp [countBox, pow_mul]

private lemma mutationMass_eq_zero_of_notMem {g : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ)
    (m : ℝ) (hF : ∀ j, 1 < F j) {H : Fin g → ℝ} (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0)
    {R : Fin g → Fin g → ℕ} (hR : R ∉ countBox F N) : mutationMass F q m N H R = 0 := by
  refine mutationMass_eq_zero fun h => hR ?_
  simp only [countBox, Fintype.mem_piFinset, Finset.mem_range]
  exact fun j k => Nat.lt_succ_of_le (count_le_capF hF hH hN h j k)

private lemma tsum_mutationMass {g : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ)
    (m : ℝ) (hF : ∀ j, 1 < F j) {H : Fin g → ℝ} (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0) :
    ∑' R, mutationMass F q m N H R = ∑ R ∈ countBox F N, mutationMass F q m N H R :=
  tsum_eq_sum fun _ hR => mutationMass_eq_zero_of_notMem q m hF hH hN hR

private lemma sum_mutationMass_le {g : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (m : ℝ) (H : Fin g → ℝ) (N : ℕ) :
    ∑ R ∈ countBox F N, mutationMass F q m N H R ≤ (countBox F N).card := by
  simpa using Finset.sum_le_card_nsmul (countBox F N) (fun R => mutationMass F q m N H R) 1
    fun R _ => mutationMass_le_one F q m N H R

/-- The normalizing constant is at least inverse-polynomial. -/
private lemma one_le_mul_sum_mutationMass {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H : Fin g → ℝ}
    (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0) :
    1 ≤ Real.exp (g * g) * massLoss F N * ∑ R ∈ countBox F N, mutationMass F q m N H R := by
  have hH0 := (interior_iff.1 hH).1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set R : Fin g → Fin g → ℕ := fun j k => ⌊m * N * F j * H j * q j k⌋₊ with hR
  have hle : ∀ j k, (R j k : ℝ) / N ≤ m * F j * H j * q j k := fun j k => by
    rw [div_le_iff₀ hN0]
    refine (Nat.floor_le (rate_nonneg hF hq hm hH0 N j k)).trans (le_of_eq (by ring))
  have hmean := adm_mean hF hq hRow hDiag hm.le hm1 hH
  have hfeas : feasibleMutations F H (fun j k => (R j k : ℝ) / N) := by
    refine ⟨fun j k => by positivity, fun j => by simp [hR, hDiag], fun j => ?_⟩
    exact (Finset.sum_le_sum fun k _ => hle j k).trans (hmean.1.2.2 j)
  have h1 := le_mutationMass hF hq hm hH hN hfeas fun j k h => by simp [hR, h]
  have h2 : N * mutationCost F q m H (fun j k => (R j k : ℝ) / N) ≤ g * g := by
    rw [← sum_rate_eq F q m H R]
    calc _ ≤ ∑ _j : Fin g, ∑ _k : Fin g, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => mul_klFun_floor_le (rate_nonneg hF hq hm hH0 N j k)
      _ = g * g := by simp
  have h3 : mutationMass F q m N H R ≤ ∑ R ∈ countBox F N, mutationMass F q m N H R := by
    rw [← tsum_mutationMass q m hF hH hN]
    have hsum : Summable fun R => mutationMass F q m N H R :=
      summable_of_ne_finset_zero fun _ h => mutationMass_eq_zero_of_notMem q m hF hH hN h
    exact hsum.le_tsum R fun _ _ => mutationMass_nonneg F q m N H _
  have hL : 0 ≤ massLoss F N := by unfold massLoss; positivity
  have h4 : Real.exp (-(g * g : ℝ)) ≤ massLoss F N * ∑ R ∈ countBox F N, mutationMass F q m N H R :=
    ((Real.exp_le_exp.2 (neg_le_neg h2)).trans h1).trans (mul_le_mul_of_nonneg_left h3 hL)
  calc (1 : ℝ) = Real.exp (g * g) * Real.exp (-(g * g : ℝ)) := by rw [← Real.exp_add]; simp
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

private lemma sampleStepProb_eq {g : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ)
    (m : ℝ) (hF : ∀ j, 1 < F j) {H : Fin g → ℝ} (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0)
    (x : Fin N → Fin g) :
    sampleStepProb F q m N H x = ∑ R ∈ countBox F N,
      (mutationMass F q m N H R / ∑ S ∈ countBox F N, mutationMass F q m N H S) *
        iidProb (afterMutation F H (fun j k => (R j k : ℝ) / N)) {x} := by
  rw [sampleStepProb, tsum_mutationMass q m hF hH hN]
  exact tsum_eq_sum fun R hR => by
    rw [mutationMass_eq_zero_of_notMem q m hF hH hN hR, zero_div, zero_mul]

private lemma iidProb_singleton_mul_card {g N : ℕ} (Q : Fin g → ℝ) (x : Fin N → Fin g) :
    iidProb Q {x} * (typeClass (seqType x)).card = iidProb Q (typeClass (seqType x)) := by
  rw [iidProb_typeClass, iidProb, Finset.sum_singleton, prod_apply_eq_prod_pow, mul_comm]

private lemma mutationMass_eq_zero_of_support {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    (m : ℝ) {N : ℕ} {H : Fin g → ℝ} {R : Fin g → Fin g → ℕ}
    (hs : ¬ ∀ j k, q j k = 0 → (R j k : ℝ) / N = 0) : mutationMass F q m N H R = 0 := by
  push Not at hs
  obtain ⟨j, k, hjk, hrjk⟩ := hs
  have hR0 : R j k ≠ 0 := fun h => hrjk (by simp [h])
  unfold mutationMass
  split_ifs
  · refine Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
    rw [poissonMeasure_real_singleton]
    simp [hjk, hR0]
  · rfl

private lemma sum_mutationMass_pos {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H : Fin g → ℝ}
    (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0) :
    0 < ∑ R ∈ countBox F N, mutationMass F q m N H R ∧
      (∑ R ∈ countBox F N, mutationMass F q m N H R)⁻¹ ≤ Real.exp (g * g) * massLoss F N := by
  have h1 := one_le_mul_sum_mutationMass hF hq hRow hDiag hm hm1 hH hN
  have h0 : 0 ≤ ∑ R ∈ countBox F N, mutationMass F q m N H R :=
    Finset.sum_nonneg fun _ _ => mutationMass_nonneg _ _ _ _ _ _
  have hp : 0 < ∑ R ∈ countBox F N, mutationMass F q m N H R := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, mul_zero] at h1
      exact absurd h1 (by norm_num)
    · exact h
  refine ⟨hp, ?_⟩
  rwa [inv_le_iff_one_le_mul₀ hp]

/-- The subexponential loss in the upper bound for one step. -/
private noncomputable def stepLoss {g : ℕ} (F : Fin g → ℝ) (N : ℕ) : ℝ :=
  (countBox F N).card * (Real.exp (g * g) * massLoss F N)

private lemma sampleStepProb_nonneg {g : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ)
    (m : ℝ) (hF : ∀ j, 1 < F j) {H : Fin g → ℝ} (hH : ∀ j, 0 ≤ H j) {N : ℕ}
    (x : Fin N → Fin g) : 0 ≤ sampleStepProb F q m N H x := by
  refine tsum_nonneg fun R => ?_
  by_cases hR : feasibleMutations F H (fun j k => (R j k : ℝ) / N)
  · refine mul_nonneg (div_nonneg (mutationMass_nonneg _ _ _ _ _ _)
      (tsum_nonneg fun _ => mutationMass_nonneg _ _ _ _ _ _)) (iidProb_nonneg (fun j => ?_) _)
    exact afterMutation_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (one_pos.trans (hF i)).le (hH i)) hR j
  · rw [mutationMass_eq_zero hR, zero_div, zero_mul]

private lemma sampleStepProb_le {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H : Fin g → ℝ}
    (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0) (x : Fin N → Fin g)
    (hG : interiorHistogram (empirical (seqType x))) :
    sampleStepProb F q m N H x * (typeClass (seqType x)).card ≤
      stepLoss F N * Real.exp (-(N * oneStepCost F q m H (empirical (seqType x)))) := by
  have hH0 := (interior_iff.1 hH).1
  have hG0 := (interior_iff.1 hG).1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hT := growthTotal_pos hF hH
  set Z := ∑ S ∈ countBox F N, mutationMass F q m N H S with hZ
  obtain ⟨hZp, hZi⟩ := sum_mutationMass_pos hF hq hRow hDiag hm hm1 hH hN
  rw [← hZ] at hZp hZi
  have hZ0 := hZp.le
  have hL : 0 < Real.exp (g * g) * massLoss F N := by unfold massLoss; positivity
  rw [sampleStepProb_eq q m hF hH hN, Finset.sum_mul, ← hZ]
  have hterm : ∀ R ∈ countBox F N, mutationMass F q m N H R / Z *
      iidProb (afterMutation F H (fun j k => (R j k : ℝ) / N)) {x} *
        (typeClass (seqType x)).card ≤ Real.exp (g * g) * massLoss F N *
          Real.exp (-(N * oneStepCost F q m H (empirical (seqType x)))) := by
    intro R _
    have hrhs : 0 ≤ Real.exp (g * g) * massLoss F N *
        Real.exp (-(N * oneStepCost F q m H (empirical (seqType x)))) :=
      mul_nonneg hL.le (Real.exp_pos _).le
    rw [mul_assoc, iidProb_singleton_mul_card]
    set r : Fin g → Fin g → ℝ := fun j k => (R j k : ℝ) / N with hr
    by_cases hf : feasibleMutations F H r
    swap
    · rwa [mutationMass_eq_zero hf, zero_div, zero_mul]
    by_cases hJ : ∀ j, 0 < afterMutation F H r j
    swap
    · push Not at hJ
      obtain ⟨j, hj⟩ := hJ
      rwa [iidProb_typeClass_eq_zero _ ((empirical_pos_iff hN _ j).1 (hG0 j))
        (le_antisymm hj (afterMutation_nonneg hT.le hf j)), mul_zero]
    have hiid := iidProb_typeClass_le_exp hN (seqType x) (afterMutation_nonneg hT.le hf)
    have hiid0 := iidProb_nonneg (afterMutation_nonneg hT.le hf) (typeClass (seqType x))
    by_cases hs : ∀ j k, q j k = 0 → r j k = 0
    swap
    · rwa [mutationMass_eq_zero_of_support m hs, zero_div, zero_mul]
    have hcost := oneStepCost_le hF hq hm hH hG ⟨hf, hs, hJ⟩
    have hmass := mutationMass_le hF hq hm hH0 R (N := N)
    calc mutationMass F q m N H R / Z * iidProb (afterMutation F H r) (typeClass (seqType x))
        ≤ (Real.exp (-(N * mutationCost F q m H r)) * (Real.exp (g * g) * massLoss F N)) *
          Real.exp (-(N : ℝ) * relEnt (empirical (seqType x)) (afterMutation F H r)) := by
          refine mul_le_mul ?_ hiid hiid0 (by positivity)
          rw [div_eq_mul_inv]
          exact mul_le_mul hmass hZi (inv_nonneg.2 hZ0) (Real.exp_pos _).le
      _ = Real.exp (g * g) * massLoss F N * Real.exp (-(N *
          jointCost F q m H (empirical (seqType x)) r)) := by
          rw [mul_comm (Real.exp _) (Real.exp _ * _), mul_assoc, ← Real.exp_add, jointCost]
          congr 2
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hL.le
          exact mul_le_mul_of_nonneg_left hcost hN0.le
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, stepLoss]
  ring

private lemma stepLoss_pos {g : ℕ} (F : Fin g → ℝ) (N : ℕ) : 0 < stepLoss F N := by
  rw [stepLoss, card_countBox, massLoss]
  positivity

/-- A single polynomial dominating every subexponential loss. -/
private lemma exists_poly_bound {g : ℕ} (F : Fin g → ℝ) :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ N : ℕ, stepLoss F N * (N + 1) ^ g ≤ C * (N + 1) ^ d ∧
      massLoss F N * (countBox F N).card * (N + 1) ^ g ≤ C * (N + 1) ^ d := by
  set K : ℝ := capF F + 1 with hK
  have hK1 : 1 ≤ K := by simp [hK]
  have hb : ∀ N : ℕ, (N * capF F + 1 : ℝ) ≤ K * (N + 1) := fun N => by
    rw [hK]
    have h1 : (0 : ℝ) ≤ capF F := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  have hcard : ∀ N : ℕ, ((countBox F N).card : ℝ) ≤ (K * (N + 1)) ^ (g * g) := fun N => by
    rw [card_countBox]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (hb N) _
  have hmass : ∀ N : ℕ, massLoss F N ≤ (Real.exp 1 * (K * (N + 1))) ^ (g * g) := fun N =>
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hb N) (Real.exp_pos _).le) _
  have hmass0 : ∀ N : ℕ, 0 ≤ massLoss F N := fun N => by unfold massLoss; positivity
  have hprod : ∀ N : ℕ, massLoss F N * (countBox F N).card * (N + 1) ^ g ≤
      (Real.exp 1 * K * K) ^ (g * g) * (N + 1) ^ (g * g + g * g + g) := fun N => by
    calc massLoss F N * (countBox F N).card * (N + 1) ^ g
        ≤ (Real.exp 1 * (K * (N + 1))) ^ (g * g) * (K * (N + 1)) ^ (g * g) * (N + 1) ^ g := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (hmass N) (hcard N) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
          simp only [mul_pow, pow_add]
          ring
  refine ⟨Real.exp (g * g) * (Real.exp 1 * K * K) ^ (g * g), g * g + g * g + g,
    by positivity, fun N => ⟨?_, ?_⟩⟩
  · calc stepLoss F N * (N + 1) ^ g
        = Real.exp (g * g) * (massLoss F N * (countBox F N).card * (N + 1) ^ g) := by
          rw [stepLoss]
          ring
      _ ≤ _ := by
          rw [mul_assoc (Real.exp (g * g))]
          exact mul_le_mul_of_nonneg_left (hprod N) (Real.exp_pos _).le
  · refine (hprod N).trans ?_
    rw [mul_assoc (Real.exp (g * g))]
    have h1 : (1 : ℝ) ≤ Real.exp (g * g) := Real.one_le_exp (by positivity)
    have h2 : 0 ≤ (Real.exp 1 * K * K) ^ (g * g) * ((N : ℝ) + 1) ^ (g * g + g * g + g) := by
      positivity
    exact le_mul_of_one_le_left h2 h1

private lemma eventually_poly_le {C : ℝ} (hC : 0 < C) (d : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, C * ((N : ℝ) + 1) ^ d ≤ Real.exp (N * e) := by
  have h1 : ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) ^ d ≤ Real.exp (N * (e / 2)) := by
    simpa using eventually_pow_card_le_exp (α := Fin d) (half_pos he)
  have h2 : ∀ᶠ N : ℕ in atTop, Real.log C ≤ N * (e / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos he)).eventually_ge_atTop _
  filter_upwards [h1, h2] with N h3 h4
  calc C * ((N : ℝ) + 1) ^ d ≤ Real.exp (N * (e / 2)) * Real.exp (N * (e / 2)) := by
        refine mul_le_mul ?_ h3 (by positivity) (Real.exp_pos _).le
        rw [← Real.log_le_iff_le_exp hC]
        exact h4
    _ = Real.exp (N * e) := by
        rw [← Real.exp_add]
        ring_nf

private lemma le_sampleStepProb {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H : Fin g → ℝ}
    (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0) (x : Fin N → Fin g)
    {R : Fin g → Fin g → ℕ} (hR : Adm F q H (fun j k => (R j k : ℝ) / N)) :
    Real.exp (-(N * jointCost F q m H (empirical (seqType x)) (fun j k => (R j k : ℝ) / N))) ≤
      massLoss F N * (countBox F N).card * (N + 1) ^ g *
        (sampleStepProb F q m N H x * (typeClass (seqType x)).card) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hT := growthTotal_pos hF hH
  set r : Fin g → Fin g → ℝ := fun j k => (R j k : ℝ) / N with hr
  set Z := ∑ S ∈ countBox F N, mutationMass F q m N H S with hZ
  set B : ℝ := ((countBox F N).card : ℝ) with hB
  have hZB : Z ≤ B := sum_mutationMass_le F q m H N
  have hmem : R ∈ countBox F N := by
    simp only [countBox, Fintype.mem_piFinset, Finset.mem_range]
    exact fun j k => Nat.lt_succ_of_le (count_le_capF hF hH hN hR.1 j k)
  have hmass0 := mutationMass_nonneg F q m N H R
  have hRZ : mutationMass F q m N H R ≤ Z :=
    Finset.single_le_sum (fun S _ => mutationMass_nonneg F q m N H S) hmem
  have hmass := le_mutationMass hF hq hm hH hN hR.1 fun j k h => by
    have h1 := hR.2.1 j k h
    rcases div_eq_zero_iff.1 h1 with h2 | h2
    · exact_mod_cast h2
    · exact absurd h2 hN0.ne'
  have hL : 0 ≤ massLoss F N := by unfold massLoss; positivity
  have hRp : 0 < mutationMass F q m N H R := by
    rcases hmass0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hmass
      exact absurd hmass (not_le.2 (Real.exp_pos _))
    · exact h
  have hZp : 0 < Z := hRp.trans_le hRZ
  have hB0 : 0 < B := hZp.trans_le hZB
  have hiid := exp_le_pow_mul_iidProb_typeClass hN (seqType x) (fun j => (hR.2.2 j).le)
    fun j _ => hR.2.2 j
  rw [Fintype.card_fin] at hiid
  have hiid0 := iidProb_nonneg (fun j => (hR.2.2 j).le) (typeClass (seqType x))
  have hstep : mutationMass F q m N H R / Z * iidProb (afterMutation F H r) (typeClass (seqType x))
      ≤ sampleStepProb F q m N H x * (typeClass (seqType x)).card := by
    rw [sampleStepProb_eq q m hF hH hN, ← hZ, ← iidProb_singleton_mul_card, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Finset.single_le_sum (f := fun R => mutationMass F q m N H R / Z *
      iidProb (afterMutation F H (fun j k => (R j k : ℝ) / N)) {x}) (fun S _ => ?_) hmem
    by_cases hS : feasibleMutations F H (fun j k => (S j k : ℝ) / N)
    · exact mul_nonneg (div_nonneg (mutationMass_nonneg _ _ _ _ _ _) hZp.le)
        (iidProb_nonneg (afterMutation_nonneg hT.le hS) _)
    · simp only [mutationMass_eq_zero hS, zero_div, zero_mul, le_refl]
  have hBZ : mutationMass F q m N H R ≤ B * (mutationMass F q m N H R / Z) := by
    rw [← mul_div_assoc, le_div_iff₀ hZp, mul_comm B]
    exact mul_le_mul_of_nonneg_left hZB hmass0
  calc Real.exp (-(N * jointCost F q m H (empirical (seqType x)) r))
      = Real.exp (-(N * mutationCost F q m H r)) *
          Real.exp (-(N : ℝ) * relEnt (empirical (seqType x)) (afterMutation F H r)) := by
        rw [← Real.exp_add, jointCost]
        congr 1
        ring
    _ ≤ massLoss F N * (B * (mutationMass F q m N H R / Z)) *
          ((N + 1) ^ g * iidProb (afterMutation F H r) (typeClass (seqType x))) := by
        refine mul_le_mul (hmass.trans (mul_le_mul_of_nonneg_left hBZ hL)) hiid
          (Real.exp_pos _).le (by positivity)
    _ = massLoss F N * B * (N + 1) ^ g * (mutationMass F q m N H R / Z *
          iidProb (afterMutation F H r) (typeClass (seqType x))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)

private lemma eventually_le_sampleStepProb {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    {m c : ℝ} (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H G : Fin g → ℝ}
    (hH : interiorHistogram H) (hG : interiorHistogram G) (h : oneStepCost F q m H G < c) :
    ∀ᶠ z : ((Fin g → ℝ) × (Fin g → ℝ)) × ℕ in 𝓝 (H, G) ×ˢ atTop, interiorHistogram z.1.1 →
      ∀ x : Fin z.2 → Fin g, empirical (seqType x) = z.1.2 →
        Real.exp (-(z.2 * c)) ≤
          sampleStepProb F q m z.2 z.1.1 x * (typeClass (seqType x)).card := by
  obtain ⟨c', hc1, hc2⟩ := exists_between h
  obtain ⟨r, hr, hrow, hrc⟩ := exists_strict_adm hF hq hRow hDiag hm hm1 hH hG hc1
  obtain ⟨C, d, hC, hpoly⟩ := exists_poly_bound F
  have hT := growthTotal_pos hF hH
  -- integer matrices approximating the near-optimal flow
  have hlim : Tendsto (fun z : ((Fin g → ℝ) × (Fin g → ℝ)) × ℕ =>
      ((z.1, fun j k => (⌊r j k * z.2⌋₊ : ℝ) / z.2) :
        ((Fin g → ℝ) × (Fin g → ℝ)) × (Fin g → Fin g → ℝ)))
      (𝓝 (H, G) ×ˢ atTop) (𝓝 ((H, G), r)) := by
    refine Tendsto.prodMk_nhds tendsto_fst
      (tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => ?_)
    exact ((tendsto_nat_floor_mul_div_atTop (hr.1.1 j k)).comp
      tendsto_natCast_atTop_atTop).comp tendsto_snd
  have h1 := hlim.eventually
    ((continuousAt_jointCost q hF hm hH hG hr.2.2).eventually_lt_const hrc)
  have h2 : ∀ᶠ z : ((Fin g → ℝ) × (Fin g → ℝ)) × ℕ in 𝓝 (H, G) ×ˢ atTop,
      ∀ j, 0 < afterMutation F z.1.1 (fun j k => (⌊r j k * z.2⌋₊ : ℝ) / z.2) j := by
    rw [eventually_all]
    intro j
    have hc := (continuousAt_afterMutation hT r).comp_of_eq
      (f := fun p : ((Fin g → ℝ) × (Fin g → ℝ)) × (Fin g → Fin g → ℝ) => (p.1.1, p.2))
      (x := ((H, G), r)) (by fun_prop) rfl
    exact hlim.eventually ((continuousAt_pi.1 hc j).eventually_const_lt (hr.2.2 j))
  have h3 : ∀ᶠ z : ((Fin g → ℝ) × (Fin g → ℝ)) × ℕ in 𝓝 (H, G) ×ˢ atTop,
      ∀ j, ∑ k, r j k < F j * z.1.1 j := by
    rw [eventually_all]
    intro j
    have hc : ContinuousAt (fun p : (Fin g → ℝ) × (Fin g → ℝ) => F j * p.1 j) (H, G) := by
      fun_prop
    exact tendsto_fst.eventually (hc.eventually_const_lt (hrow j))
  have h4 : ∀ᶠ z : ((Fin g → ℝ) × (Fin g → ℝ)) × ℕ in 𝓝 (H, G) ×ˢ atTop,
      z.2 ≠ 0 ∧ C * ((z.2 : ℝ) + 1) ^ d ≤ Real.exp (z.2 * (c - c')) :=
    tendsto_snd.eventually ((eventually_ne_atTop 0).and (eventually_poly_le hC d (sub_pos.2 hc2)))
  filter_upwards [h1, h2, h3, h4] with ⟨⟨H', G'⟩, N⟩ h1 h2 h3 h4 hH' x hx
  obtain ⟨hN, h5⟩ := h4
  simp only at h1 h2 h3 h5 hH' hx ⊢
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hadm : Adm F q H' (fun j k => (⌊r j k * N⌋₊ : ℝ) / N) := by
    refine ⟨⟨fun j k => by positivity, fun j => by simp [hr.1.2.1 j], fun j => ?_⟩,
      fun j k hjk => by simp [hr.2.1 j k hjk], h2⟩
    refine (Finset.sum_le_sum fun k _ => ?_).trans (h3 j).le
    rw [div_le_iff₀ hN0]
    exact Nat.floor_le (mul_nonneg (hr.1.1 j k) hN0.le)
  have h6 := le_sampleStepProb hF hq hm hH' hN x (R := fun j k => ⌊r j k * N⌋₊) hadm
  rw [hx] at h6
  have hs0 : 0 ≤ sampleStepProb F q m N H' x * (typeClass (seqType x)).card :=
    mul_nonneg (sampleStepProb_nonneg q m hF (fun j => ((interior_iff.1 hH').1 j).le) x)
      (Nat.cast_nonneg _)
  have h7 : Real.exp (-(N * c')) ≤ Real.exp (N * (c - c')) *
      (sampleStepProb F q m N H' x * (typeClass (seqType x)).card) :=
    calc Real.exp (-(N * c')) ≤ _ := Real.exp_le_exp.2 (neg_le_neg
          (mul_le_mul_of_nonneg_left h1.le hN0.le))
      _ ≤ _ := h6
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hpoly N).2.trans h5) hs0
  calc Real.exp (-(N * c)) = Real.exp (-(N * (c - c'))) * Real.exp (-(N * c')) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-(N * (c - c'))) * (Real.exp (N * (c - c')) *
          (sampleStepProb F q m N H' x * (typeClass (seqType x)).card)) :=
        mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### Exponential bounds for paths -/

private lemma sum_inv_card_typeClass_le (g N : ℕ) :
    ∑ y : Fin N → Fin g, ((typeClass (seqType y)).card : ℝ)⁻¹ ≤ ((N : ℝ) + 1) ^ g := by
  have h1 : ∑ y : Fin N → Fin g, ((typeClass (seqType y)).card : ℝ)⁻¹ =
      ∑ s : Sym (Fin g) N, ∑ y ∈ typeClass s, ((typeClass (seqType y)).card : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise Finset.univ seqType]
    rfl
  have h2 : ∀ s : Sym (Fin g) N,
      ∑ y ∈ typeClass s, ((typeClass (seqType y)).card : ℝ)⁻¹ ≤ 1 := fun s => by
    rw [Finset.sum_congr rfl fun y hy => by rw [mem_typeClass.1 hy], Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_le_one
  rw [h1]
  refine (Finset.sum_le_sum fun s _ => h2 s).trans ?_
  have h3 : ((Fintype.card (Sym (Fin g) N) : ℕ) : ℝ) ≤ ((N : ℝ) + 1) ^ g := by
    have h := card_sym_le_pow (α := Fin g) (n := N)
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  simpa using h3

private lemma samplePath_zero {g L N : ℕ} (H : Fin g → ℝ) (x : Fin L → Fin N → Fin g) :
    samplePath H x 0 = H := rfl

private lemma samplePath_succ {g L N : ℕ} (H : Fin g → ℝ) (x : Fin L → Fin N → Fin g)
    (t : Fin L) : samplePath H x t.succ = empirical (seqType (x t)) := by
  simp [samplePath]

private lemma pathProb_le {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m c : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) (H : Fin g → ℝ) {N : ℕ}
    (hN : N ≠ 0) {A : Set (Fin (L + 1) → Fin g → ℝ)}
    (hA : ∀ p ∈ A, interiorPath p ∧ c ≤ pathAction (oneStepCost F q m) p) :
    pathProb F q m H L N A ≤
      (stepLoss F N * ((N : ℝ) + 1) ^ g) ^ L * Real.exp (-(N * c)) := by
  classical
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hS := (stepLoss_pos F N).le
  have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin L → Fin N → Fin g => samplePath H x ∈ A),
      ∏ t : Fin L, sampleStepProb F q m N (samplePath H x t.castSucc) (x t) ≤
        stepLoss F N ^ L * Real.exp (-(N * c)) *
          ∏ t : Fin L, ((typeClass (seqType (x t))).card : ℝ)⁻¹ := by
    intro x hx
    obtain ⟨hi, hc⟩ := hA _ (Finset.mem_filter.1 hx).2
    have h1 : ∀ t : Fin L, sampleStepProb F q m N (samplePath H x t.castSucc) (x t) ≤
        stepLoss F N * Real.exp (-(N * oneStepCost F q m (samplePath H x t.castSucc)
          (samplePath H x t.succ))) * ((typeClass (seqType (x t))).card : ℝ)⁻¹ := fun t => by
      have hcard : (0 : ℝ) < (typeClass (seqType (x t))).card := by
        exact_mod_cast Finset.card_pos.2 ⟨x t, mem_typeClass.2 rfl⟩
      have hG := hi t.succ
      rw [samplePath_succ] at hG ⊢
      rw [← div_eq_mul_inv, le_div_iff₀ hcard]
      exact sampleStepProb_le hF hq hRow hDiag hm hm1 (hi _) hN (x t) hG
    refine (Finset.prod_le_prod₀ (fun t _ => sampleStepProb_nonneg q m hF
      (fun j => ((interior_iff.1 (hi _)).1 j).le) _) fun t _ => h1 t).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_left hc hN0
  have h2 : ∑ x : Fin L → Fin N → Fin g, ∏ t : Fin L, ((typeClass (seqType (x t))).card : ℝ)⁻¹ =
      (∑ y : Fin N → Fin g, ((typeClass (seqType y)).card : ℝ)⁻¹) ^ L := by
    have h := Finset.sum_prod_piFinset (ι := Fin L) (Finset.univ : Finset (Fin N → Fin g))
      (fun _ y => ((typeClass (seqType y)).card : ℝ)⁻¹)
    simpa using h
  have h3 : pathProb F q m H L N A ≤ ∑ x : Fin L → Fin N → Fin g,
      stepLoss F N ^ L * Real.exp (-(N * c)) *
          ∏ t : Fin L, ((typeClass (seqType (x t))).card : ℝ)⁻¹ := by
    unfold pathProb
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_))
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp
    · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  refine h3.trans ?_
  rw [← Finset.mul_sum, h2, mul_pow]
  have h4 := pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => by positivity)
    (sum_inv_card_typeClass_le g N) L
  calc _ ≤ stepLoss F N ^ L * Real.exp (-(N * c)) * (((N : ℝ) + 1) ^ g) ^ L :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

private lemma exp_le_pathProb {g L : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ) (m : ℝ)
    (hF : ∀ j, 1 < F j) {N : ℕ} {p : Fin (L + 1) → Fin g → ℝ}
    (hp : ∀ j, 0 ≤ p 0 j) {s : Fin L → Sym (Fin g) N} (hs : ∀ t, p t.succ = empirical (s t))
    {A : Set (Fin (L + 1) → Fin g → ℝ)} (hA : p ∈ A) {c : Fin L → ℝ}
    (hc : ∀ t, ∀ y : Fin N → Fin g, empirical (seqType y) = p t.succ → Real.exp (-(N * c t)) ≤
      sampleStepProb F q m N (p t.castSucc) y * (typeClass (seqType y)).card) :
    Real.exp (-(N * ∑ t, c t)) ≤ pathProb F q m (p 0) L N A := by
  classical
  have hpath : ∀ x ∈ Fintype.piFinset fun t => typeClass (s t), samplePath (p 0) x = p := by
    intro x hx
    ext t : 1
    refine Fin.cases (samplePath_zero _ _) (fun t => ?_) t
    rw [samplePath_succ, mem_typeClass.1 (Fintype.mem_piFinset.1 hx t), hs]
  have hnn : ∀ x : Fin L → Fin N → Fin g, ∀ t, ∀ j, 0 ≤ samplePath (p 0) x t j := by
    intro x t
    refine Fin.cases hp (fun t => ?_) t
    rw [samplePath_succ]
    exact empirical_nonneg _
  have hcard : ∀ t, (0 : ℝ) < (typeClass (s t)).card := fun t => by
    obtain ⟨y, hy⟩ := exists_seqType_eq (s t)
    exact_mod_cast Finset.card_pos.2 ⟨y, mem_typeClass.2 hy⟩
  have h1 : ∑ x ∈ Fintype.piFinset (fun t => typeClass (s t)),
      ∏ t : Fin L, sampleStepProb F q m N (samplePath (p 0) x t.castSucc) (x t) ≤
        pathProb F q m (p 0) L N A := by
    unfold pathProb
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.filter
      fun x : Fin L → Fin N → Fin g => samplePath (p 0) x ∈ A) (fun x hx => ?_)
        fun x _ _ => Finset.prod_nonneg fun t _ => sampleStepProb_nonneg q m hF (hnn x _) _)
      (le_of_eq ?_)
    · rw [Finset.mem_filter, hpath x hx]
      exact ⟨Finset.mem_univ _, hA⟩
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp
  refine le_trans ?_ h1
  have h2 : ∀ x ∈ Fintype.piFinset (fun t => typeClass (s t)),
      ∏ t : Fin L, Real.exp (-(N * c t)) / (typeClass (s t)).card ≤
        ∏ t : Fin L, sampleStepProb F q m N (samplePath (p 0) x t.castSucc) (x t) := by
    intro x hx
    refine Finset.prod_le_prod₀ (fun t _ => by positivity) fun t _ => ?_
    have hy := mem_typeClass.1 (Fintype.mem_piFinset.1 hx t)
    rw [hpath x hx, div_le_iff₀ (hcard t)]
    have h3 := hc t (x t) (by rw [hy, hs])
    rwa [hy] at h3
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h2)
  rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Finset.prod_div_distrib,
    Nat.cast_prod, mul_div_cancel₀ _ (Finset.prod_pos fun t _ => hcard t).ne', ← Real.exp_sum,
    Finset.sum_neg_distrib, Finset.mul_sum]

private lemma tendsto_path_step {g L : ℕ} (p : Fin (L + 1) → Fin g → ℝ) (t : Fin L) :
    Tendsto (fun p' : Fin (L + 1) → Fin g → ℝ => (p' t.castSucc, p' t.succ)) (𝓝 p)
      (𝓝 (p t.castSucc, p t.succ)) :=
  Continuous.tendsto (by fun_prop) p

/-- Distributing the slack between a path action and a larger number over the steps. -/
private lemma exists_slack {L : ℕ} (a : Fin L → ℝ) {c : ℝ} (h : ∑ t, a t < c) :
    ∃ b : Fin L → ℝ, (∀ t, a t < b t) ∧ ∑ t, b t ≤ c := by
  have hL : (0 : ℝ) < L + 1 := by positivity
  refine ⟨fun t => a t + (c - ∑ t, a t) / (L + 1), fun t => ?_, ?_⟩
  · have := div_pos (sub_pos.2 h) hL
    linarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h1 : (L : ℝ) * ((c - ∑ t, a t) / (L + 1)) ≤ c - ∑ t, a t := by
      rw [← mul_div_assoc, div_le_iff₀ hL]
      nlinarith [sub_pos.2 h]
    linarith

private lemma eventually_pathAction_lt {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    {m c : ℝ} (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {p : Fin (L + 1) → Fin g → ℝ}
    (hp : interiorPath p) (h : pathAction (oneStepCost F q m) p < c) :
    ∀ᶠ p' in 𝓝 p, interiorPath p' → pathAction (oneStepCost F q m) p' ≤ c := by
  obtain ⟨b, hb, hbc⟩ := exists_slack _ h
  have h1 : ∀ᶠ p' in 𝓝 p, ∀ t : Fin L, interiorHistogram (p' t.castSucc) →
      interiorHistogram (p' t.succ) → oneStepCost F q m (p' t.castSucc) (p' t.succ) < b t := by
    rw [eventually_all]
    exact fun t => (tendsto_path_step p t).eventually
      (eventually_oneStepCost_lt hF hq hRow hDiag hm hm1 (hp _) (hp _) (hb t))
  filter_upwards [h1] with p' h2 h3
  exact (Finset.sum_le_sum fun t _ => (h2 t (h3 _) (h3 _)).le).trans hbc

private lemma eventually_lt_pathAction {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    {m c : ℝ} (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {p : Fin (L + 1) → Fin g → ℝ}
    (hp : interiorPath p) (h : c < pathAction (oneStepCost F q m) p) :
    ∀ᶠ p' in 𝓝 p, interiorPath p' → c ≤ pathAction (oneStepCost F q m) p' := by
  have h0 : ∑ t : Fin L, -oneStepCost F q m (p t.castSucc) (p t.succ) < -c := by
    rw [Finset.sum_neg_distrib]
    exact neg_lt_neg h
  obtain ⟨b, hb, hbc⟩ := exists_slack _ h0
  have h1 : ∀ᶠ p' in 𝓝 p, ∀ t : Fin L, interiorHistogram (p' t.castSucc) →
      interiorHistogram (p' t.succ) → -b t < oneStepCost F q m (p' t.castSucc) (p' t.succ) := by
    rw [eventually_all]
    exact fun t => (tendsto_path_step p t).eventually
      (eventually_lt_oneStepCost hF hq hRow hDiag hm hm1 (hp _) (hp _) (neg_lt.1 (hb t)))
  filter_upwards [h1] with p' h2 h3
  have h4 : ∑ t : Fin L, -b t ≤ pathAction (oneStepCost F q m) p' :=
    Finset.sum_le_sum fun t _ => (h2 t (h3 _) (h3 _)).le
  rw [Finset.sum_neg_distrib] at h4
  linarith

private lemma eventually_le_pathProb {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    {m c : ℝ} (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {p : Fin (L + 1) → Fin g → ℝ}
    (hp : interiorPath p) (h : pathAction (oneStepCost F q m) p < c) :
    ∀ᶠ z : (Fin (L + 1) → Fin g → ℝ) × ℕ in 𝓝 p ×ˢ atTop, interiorPath z.1 →
      ∀ s : Fin L → Sym (Fin g) z.2, (∀ t, z.1 t.succ = empirical (s t)) →
        ∀ A : Set (Fin (L + 1) → Fin g → ℝ), z.1 ∈ A →
          Real.exp (-(z.2 * c)) ≤ pathProb F q m (z.1 0) L z.2 A := by
  obtain ⟨b, hb, hbc⟩ := exists_slack _ h
  have h1 : ∀ᶠ z : (Fin (L + 1) → Fin g → ℝ) × ℕ in 𝓝 p ×ˢ atTop, ∀ t : Fin L,
      interiorHistogram (z.1 t.castSucc) → ∀ y : Fin z.2 → Fin g,
        empirical (seqType y) = z.1 t.succ → Real.exp (-(z.2 * b t)) ≤
          sampleStepProb F q m z.2 (z.1 t.castSucc) y * (typeClass (seqType y)).card := by
    rw [eventually_all]
    exact fun t => ((tendsto_path_step p t).prodMap tendsto_id).eventually
      (eventually_le_sampleStepProb hF hq hRow hDiag hm hm1 (hp _) (hp _) (hb t))
  filter_upwards [h1] with z h2 h3 s hs A hA
  refine le_trans ?_ (exp_le_pathProb q m hF (fun j => ((interior_iff.1 (h3 0)).1 j).le) hs hA
    fun t => h2 t (h3 _))
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hbc (Nat.cast_nonneg _)))

/-- Every histogram is within `1 / N` of the empirical histogram of a sample of size `N`. -/
private lemma exists_type_near {g N : ℕ} (hN : N ≠ 0) {G : Fin g → ℝ} (hG : G ∈ histograms g) :
    ∃ s : Sym (Fin g) N, ∀ j, |empirical s j - G j| ≤ 1 / N := by
  obtain ⟨h0, h1⟩ := mem_histograms_iff.1 hG
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  set G' : ℕ → ℝ := fun k => if h : k < g then G ⟨k, h⟩ else 0 with hG'
  have hG0 : ∀ k, 0 ≤ G' k := fun k => by
    simp only [hG']
    split_ifs
    · exact h0 _
    · exact le_rfl
  have hGj : ∀ j : Fin g, G' j = G j := fun j => by simp [hG']
  set C : ℕ → ℝ := fun i => N * ∑ k ∈ Finset.range i, G' k with hC
  have hCs : ∀ i, C (i + 1) = C i + N * G' i := fun i => by
    simp only [hC, Finset.sum_range_succ, mul_add]
  have hCm : Monotone C := monotone_nat_of_le_succ fun i => by
    rw [hCs]
    exact le_add_of_nonneg_right (mul_nonneg hN0.le (hG0 i))
  have hC0 : ∀ i, 0 ≤ C i := fun i =>
    mul_nonneg hN0.le (Finset.sum_nonneg fun k _ => hG0 k)
  have hCg : C g = N := by
    simp only [hC, Finset.sum_range, hGj, h1, mul_one]
  have ham : Monotone fun i => ⌊C i⌋₊ := fun i k h => Nat.floor_mono (hCm h)
  set n : Fin g → ℕ := fun j => ⌊C (j + 1)⌋₊ - ⌊C j⌋₊ with hn
  have hsum : ∑ j, n j = N := by
    have h := Finset.sum_range_tsub ham g
    rw [Finset.sum_range] at h
    simp only [hn, h, hCg, Nat.floor_natCast]
    simp [hC]
  have hcard : (Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm n)).card = N := by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa using hsum
  set s : Sym (Fin g) N := ⟨Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm n), hcard⟩ with hs
  refine ⟨s, fun j => ?_⟩
  have hc : (s : Multiset (Fin g)).count j = n j := Finsupp.count_toMultiset _ _
  have hcount : empirical s j = (n j : ℝ) / N := by rw [empirical, hc]
  rw [hcount]
  have h2 : (n j : ℝ) = (⌊C (j + 1)⌋₊ : ℝ) - ⌊C j⌋₊ := by
    simp only [hn]
    exact Nat.cast_sub (ham (Nat.le_succ _))
  have h3 := Nat.floor_le (hC0 (j + 1))
  have h4 := Nat.lt_floor_add_one (C (j + 1))
  have h5 := Nat.floor_le (hC0 j)
  have h6 := Nat.lt_floor_add_one (C j)
  have h7 := hCs j
  rw [hGj] at h7
  have h8 : (n j : ℝ) / N - G j = (n j - N * G j) / N := by field_simp
  rw [h8, abs_div, abs_of_pos hN0]
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hN0.le <;> linarith

private lemma eventually_interiorPath {g L : ℕ} {p : Fin (L + 1) → Fin g → ℝ}
    (hp : interiorPath p) :
    ∀ᶠ p' in 𝓝 p, (∀ t, p' t ∈ histograms g) → interiorPath p' := by
  have h : ∀ᶠ p' in 𝓝 p, ∀ t j, 0 < p' t j := by
    simp only [eventually_all]
    intro t j
    exact (continuous_apply_apply t j).continuousAt.eventually_const_lt ((hp t).2 j)
  filter_upwards [h] with p' h1 h2 t
  exact ⟨h2 t, h1 t⟩

private lemma eventually_exp_le_pathProb {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    {m c : ℝ} (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {p : Fin (L + 1) → Fin g → ℝ}
    (hp : interiorPath p) (h : pathAction (oneStepCost F q m) p < c)
    {A : ℕ → Set (Fin (L + 1) → Fin g → ℝ)}
    (hA : ∀ᶠ N : ℕ in atTop, ∀ p' : Fin (L + 1) → Fin g → ℝ, p' 0 = p 0 →
      (∀ t, p' t ∈ histograms g) → (∀ t j, |p' t j - p t j| ≤ 1 / N) → p' ∈ A N) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-(N * c)) ≤ pathProb F q m (p 0) L N (A N) := by
  have hex : ∀ N : ℕ, ∃ s : Fin L → Sym (Fin g) N, N ≠ 0 →
      ∀ t j, |empirical (s t) j - p t.succ j| ≤ 1 / N := by
    intro N
    by_cases hN : N = 0
    · subst hN
      exact ⟨fun _ => Sym.nil, fun h => absurd rfl h⟩
    · choose s hs using fun t : Fin L => exists_type_near hN (hp t.succ).1
      exact ⟨s, fun _ => hs⟩
  choose s hs using hex
  set P : ℕ → Fin (L + 1) → Fin g → ℝ := fun N =>
    Fin.cons (p 0) (fun t => empirical (s N t)) with hP
  have hP0 : ∀ N, P N 0 = p 0 := fun N => rfl
  have hPs : ∀ N t, P N t.succ = empirical (s N t) := fun N t => by simp [hP]
  have hclose : ∀ N, N ≠ 0 → ∀ t j, |P N t j - p t j| ≤ 1 / N := by
    intro N hN t j
    refine Fin.cases ?_ (fun t => ?_) t
    · rw [hP0, sub_self, abs_zero]
      positivity
    · rw [hPs]
      exact hs N hN t j
  have hhist : ∀ N, N ≠ 0 → ∀ t, P N t ∈ histograms g := by
    intro N hN t
    refine Fin.cases ?_ (fun t => ?_) t
    · rw [hP0]
      exact (hp 0).1
    · rw [hPs]
      exact mem_histograms_iff.2 ⟨empirical_nonneg _, sum_empirical hN _⟩
  have hlim : Tendsto P atTop (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact hclose N hN t j
  have h1 := (hlim.prodMk tendsto_id).eventually
    (eventually_le_pathProb hF hq hRow hDiag hm hm1 hp h)
  filter_upwards [h1, hA, eventually_ne_atTop 0, hlim.eventually (eventually_interiorPath hp)]
    with N h2 h3 h4 h5
  exact h2 (h5 (hhist N h4)) (s N) (hPs N) (A N) (h3 _ (hP0 N) (hhist N h4) (hclose N h4))

private lemma eventually_pathProb_le {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ}
    {m c c' : ℝ} (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) (H : Fin g → ℝ) (h : c' < c)
    {A : ℕ → Set (Fin (L + 1) → Fin g → ℝ)}
    (hA : ∀ᶠ N : ℕ in atTop, ∀ p ∈ A N, interiorPath p ∧ c ≤ pathAction (oneStepCost F q m) p) :
    ∀ᶠ N : ℕ in atTop, pathProb F q m H L N (A N) ≤ Real.exp (-(N * c')) := by
  obtain ⟨C, d, hC, hpoly⟩ := exists_poly_bound F
  filter_upwards [hA, eventually_ne_atTop 0,
    eventually_poly_le (pow_pos hC L) (d * L) (sub_pos.2 h)] with N h1 h2 h3
  refine (pathProb_le hF hq hRow hDiag hm hm1 H h2 h1).trans ?_
  have h4 : (stepLoss F N * ((N : ℝ) + 1) ^ g) ^ L ≤ Real.exp (N * (c - c')) := by
    refine (pow_le_pow_left₀ (by have := stepLoss_pos F N; positivity) (hpoly N).1 L).trans ?_
    rwa [mul_pow, ← pow_mul]
  calc _ ≤ Real.exp (N * (c - c')) * Real.exp (-(N * c)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add]
        ring_nf

private lemma tendsto_scaledLog {sizes : ℕ → ℕ} (hs : ∀ n, 0 < sizes n) {P : ℕ → ℝ} {a : ℝ}
    (hup : ∀ c < a, ∀ᶠ n in atTop, P n ≤ Real.exp (-(sizes n * c)))
    (hlo : ∀ c, a < c → ∀ᶠ n in atTop, Real.exp (-(sizes n * c)) ≤ P n) :
    Tendsto (fun n => scaledLog (sizes n) (P n)) atTop (𝓝 ((-a : ℝ) : EReal)) := by
  have hN : ∀ n, (0 : ℝ) < sizes n := fun n => by exact_mod_cast hs n
  have hpos : ∀ᶠ n in atTop, 0 < P n := by
    filter_upwards [hlo (a + 1) (by linarith)] with n h
    exact (Real.exp_pos _).trans_le h
  have h1 : Tendsto (fun n => (sizes n : ℝ)⁻¹ * Real.log (P n)) atTop (𝓝 (-a)) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨c, hc1, hc2⟩ := exists_between (lt_neg.1 hb)
      filter_upwards [hlo c hc1] with n h
      have h2 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).2 h
      rw [inv_mul_eq_div, lt_div_iff₀ (hN n)]
      nlinarith [hN n]
    · obtain ⟨c, hc1, hc2⟩ := exists_between (neg_lt.1 hb)
      filter_upwards [hup c hc2, hpos] with n h h0
      have h2 := (Real.log_le_iff_le_exp h0).2 h
      rw [inv_mul_eq_div, div_lt_iff₀ (hN n)]
      nlinarith [hN n]
  refine ((continuous_coe_real_ereal.tendsto _).comp h1).congr' ?_
  filter_upwards [hpos] with n h
  rw [Function.comp_apply, scaledLog, ENNReal.log_ofReal_of_pos h, EReal.coe_mul, EReal.coe_inv]

private lemma pathAction_nonneg {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {p : Fin (L + 1) → Fin g → ℝ}
    (hp : interiorPath p) : 0 ≤ pathAction (oneStepCost F q m) p :=
  Finset.sum_nonneg fun _ _ => oneStepCost_nonneg hF hq hRow hDiag hm hm1 (hp _) (hp _)

/-- Upper and lower exponential bounds for tubes of radius `1 / N`. -/
private lemma shrinking_tube_bounds {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {p : Fin (L + 1) → Fin g → ℝ}
    (hp : interiorPath p) :
    (∀ c < pathAction (oneStepCost F q m) p, ∀ᶠ N : ℕ in atTop,
      pathProb F q m (p 0) L N (tube p (1 / N)) ≤ Real.exp (-(N * c))) ∧
    ∀ c, pathAction (oneStepCost F q m) p < c → ∀ᶠ N : ℕ in atTop,
      Real.exp (-(N * c)) ≤ pathProb F q m (p 0) L N (tube p (1 / N)) := by
  constructor
  · intro c hc
    obtain ⟨c₁, hc1, hc2⟩ := exists_between hc
    refine eventually_pathProb_le hF hq hRow hDiag hm hm1 (p 0) hc1 ?_
    have h1 := (eventually_interiorPath hp).and
      (eventually_lt_pathAction hF hq hRow hDiag hm hm1 hp hc2)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have h3 : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < δ :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ
    filter_upwards [h3] with N h4 p' hp'
    obtain ⟨_, h6, h7⟩ := hp'
    have h8 : dist p' p < δ := by
      refine lt_of_le_of_lt ?_ h4
      have h9 : (0 : ℝ) ≤ 1 / N := by positivity
      exact (dist_pi_le_iff h9).2 fun t => (dist_pi_le_iff h9).2 fun j => h7 t j
    have h9 := h2 h8
    exact ⟨h9.1 h6, h9.2 (h9.1 h6)⟩
  · intro c hc
    refine eventually_exp_le_pathProb hF hq hRow hDiag hm hm1 hp hc ?_
    exact Eventually.of_forall fun N p' h1 h2 h3 => ⟨h1, h2, h3⟩

/-- Upper and lower exponential bounds for a fixed interior tube. -/
private lemma fixed_tube_bounds {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {h : Fin (L + 1) → Fin g → ℝ}
    (hh : interiorPath h) {e : ℝ} (he : 0 < e) (hint : ∀ p ∈ tube h e, interiorPath p) :
    (∀ c < setAction (oneStepCost F q m) (tube h e), ∀ᶠ N : ℕ in atTop,
      pathProb F q m (h 0) L N (tube h e) ≤ Real.exp (-(N * c))) ∧
    ∀ c, setAction (oneStepCost F q m) (tube h e) < c → ∀ᶠ N : ℕ in atTop,
      Real.exp (-(N * c)) ≤ pathProb F q m (h 0) L N (tube h e) := by
  constructor
  · intro c hc
    refine eventually_pathProb_le hF hq hRow hDiag hm hm1 (h 0) hc (Eventually.of_forall
      fun _ p hp => ⟨hint p hp, csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩⟩)
    rintro _ ⟨p, hp, rfl⟩
    exact pathAction_nonneg hF hq hRow hDiag hm hm1 (hint p hp)
  · intro c hc
    have hhm : h ∈ tube h e := ⟨rfl, fun t => (hh t).1, fun t j => by simpa using he.le⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hpc⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨h, hhm⟩) hc
    obtain ⟨c₁, hc1, hc2⟩ := exists_between hpc
    obtain ⟨hp0, hp1, hp2⟩ := hp
    have hpi := hint p ⟨hp0, hp1, hp2⟩
    -- move slightly towards the centre of the tube
    have hlim : Tendsto (fun a : ℝ => fun t j => (1 - a) * p t j + a * h t j) (𝓝[>] 0) (𝓝 p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_)
      exact Continuous.tendsto' (by fun_prop) 0 _ (by ring)
    have h1 := hlim.eventually (eventually_pathAction_lt hF hq hRow hDiag hm hm1 hpi hc1)
    have h2 : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
    obtain ⟨a, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have ha : 0 < a := h5
    set p' : Fin (L + 1) → Fin g → ℝ := fun t j => (1 - a) * p t j + a * h t j with hp'
    have hdist : ∀ t j, |p' t j - h t j| ≤ (1 - a) * e := fun t j => by
      have h6 : p' t j - h t j = (1 - a) * (p t j - h t j) := by
        simp only [hp']
        ring
      rw [h6, abs_mul, abs_of_pos (sub_pos.2 h4)]
      exact mul_le_mul_of_nonneg_left (hp2 t j) (sub_pos.2 h4).le
    have hp'0 : p' 0 = h 0 := by
      ext j
      simp only [hp', hp0]
      ring
    have hp'h : ∀ t, p' t ∈ histograms g := fun t => by
      obtain ⟨h6, h7⟩ := mem_histograms_iff.1 (hp1 t)
      obtain ⟨h8, h9⟩ := mem_histograms_iff.1 (hh t).1
      refine mem_histograms_iff.2 ⟨fun j => add_nonneg (mul_nonneg (sub_pos.2 h4).le (h6 j))
        (mul_nonneg ha.le (h8 j)), ?_⟩
      simp only [hp', Finset.sum_add_distrib, ← Finset.mul_sum, h7, h9]
      ring
    have hp't : p' ∈ tube h e := ⟨hp'0, hp'h, fun t j => (hdist t j).trans
      (mul_le_of_le_one_left he.le (by linarith))⟩
    have hp'i := hint p' hp't
    have h6 := eventually_exp_le_pathProb (A := fun _ => tube h e) hF hq hRow hDiag hm hm1 hp'i
      ((h3 hp'i).trans_lt hc2) (by
        have h7 : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < a * e :=
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (mul_pos ha he)
        filter_upwards [h7] with N h8 p'' h9 h10 h11
        refine ⟨h9.trans hp'0, h10, fun t j => ?_⟩
        have h12 := abs_sub_le (p'' t j) (p' t j) (h t j)
        have h13 := h11 t j
        have h14 := hdist t j
        nlinarith)
    rwa [hp'0] at h6

private lemma meanPath_succ {g L : ℕ} (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ) (m : ℝ)
    (H : Fin g → ℝ) (t : Fin L) :
    (meanPath F q m H : Fin (L + 1) → Fin g → ℝ) t.succ =
      meanMap F q m ((meanPath F q m H : Fin (L + 1) → Fin g → ℝ) t.castSucc) := by
  simp only [meanPath, Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']

private lemma meanPath_interior {g : ℕ} (L : ℕ) {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H : Fin g → ℝ}
    (hH : interiorHistogram H) :
    interiorPath (meanPath F q m H : Fin (L + 1) → Fin g → ℝ) := by
  intro t
  refine Fin.induction hH (fun t ih => ?_) t
  rw [meanPath_succ]
  exact meanMap_interior hF hq hRow hDiag hm.le hm1 ih

private lemma pathAction_eq_zero_iff {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {h : Fin (L + 1) → Fin g → ℝ}
    (hh : interiorPath h) :
    pathAction (oneStepCost F q m) h = 0 ↔ h = meanPath F q m (h 0) := by
  rw [pathAction, Finset.sum_eq_zero_iff_of_nonneg
    fun t _ => oneStepCost_nonneg hF hq hRow hDiag hm hm1 (hh _) (hh _)]
  simp only [Finset.mem_univ, true_implies,
    oneStepCost_eq_zero_iff hF hq hRow hDiag hm hm1 (hh _) (hh _)]
  constructor
  · intro h1
    ext t : 1
    refine Fin.induction rfl (fun t ih => ?_) t
    rw [meanPath_succ, ← ih, h1]
  · intro h1 t
    have h2 := meanPath_succ F q m (h 0) t
    rwa [← h1] at h2

private lemma mostLikely_iff {g L : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {h : Fin (L + 1) → Fin g → ℝ}
    (hh : interiorPath h) {sizes : ℕ → ℕ} (hs : ∀ n, 0 < sizes n)
    (hlim : Tendsto sizes atTop atTop) :
    mostLikely F q m sizes h ↔
      IsMinOn (pathAction (oneStepCost F q m)) (endpointPaths (h 0) (h (Fin.last L))) h := by
  have hN : ∀ n, (0 : ℝ) < sizes n := fun n => by exact_mod_cast hs n
  obtain ⟨hup, hlo⟩ := shrinking_tube_bounds hF hq hRow hDiag hm hm1 hh
  constructor
  · intro hml p hp
    by_contra! hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    obtain ⟨hpi, hp0, _⟩ := id hp
    set δ := (pathAction (oneStepCost F q m) h - pathAction (oneStepCost F q m) p) / 4 with hδ
    have hδ0 : 0 < δ := by
      rw [hδ]
      linarith
    have h1 := hlim.eventually ((shrinking_tube_bounds hF hq hRow hDiag hm hm1 hpi).2
      (pathAction (oneStepCost F q m) p + δ) (by linarith))
    have h2 := hlim.eventually (hup (pathAction (oneStepCost F q m) h - δ) (by linarith))
    obtain ⟨n, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and (hml p hp δ hδ0)).exists
    rw [hp0] at h3
    have h6 := (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (h5.trans h4)
    rw [← Real.exp_add, Real.exp_le_exp] at h6
    have h7 : (sizes n : ℝ) * (pathAction (oneStepCost F q m) h - δ) ≤
        sizes n * (pathAction (oneStepCost F q m) p + 2 * δ) := by linarith
    have h8 := le_of_mul_le_mul_left h7 (hN n)
    linarith
  · intro hmin p hp η hη
    have hle : pathAction (oneStepCost F q m) h ≤ pathAction (oneStepCost F q m) p := hmin hp
    obtain ⟨hpi, hp0, _⟩ := id hp
    have h1 := hlim.eventually ((shrinking_tube_bounds hF hq hRow hDiag hm hm1 hpi).1
      (pathAction (oneStepCost F q m) p - η / 2) (by linarith))
    have h2 := hlim.eventually (hlo (pathAction (oneStepCost F q m) h + η / 2) (by linarith))
    filter_upwards [h1, h2] with n h3 h4
    rw [hp0] at h3
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (le_trans ?_ h4)
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [hN n, mul_le_mul_of_nonneg_left hle (hN n).le]

/-! ### Conditional means -/

private lemma sum_iidProb_mul_empirical {g N : ℕ} (hN : N ≠ 0) {J : Fin g → ℝ}
    (hJ : ∑ a, J a = 1) (j : Fin g) :
    ∑ x : Fin N → Fin g, iidProb J {x} * empirical (seqType x) j = J j := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h1 : ∀ x : Fin N → Fin g, iidProb J {x} * empirical (seqType x) j =
      ∑ i : Fin N, (∏ i', (if i' = i then (if x i' = j then J j else 0) else J (x i'))) / N := by
    intro x
    rw [iidProb, Finset.sum_singleton, empirical, count_seqType, Fintype.card_subtype,
      Finset.card_filter, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase
      (a := i) (f := fun i' => if i' = i then (if x i' = j then J j else 0) else J (x i')) _
      (Finset.mem_univ i)]
    rw [Finset.prod_congr rfl fun i' hi' => ite_eq_right (Finset.ne_of_mem_erase hi')]
    by_cases hx : x i = j
    · simp only [hx, ite_true, Nat.cast_one]
      ring
    · simp [hx]
  have h2 : ∀ i : Fin N, ∑ x : Fin N → Fin g,
      ∏ i', (if i' = i then (if x i' = j then J j else 0) else J (x i')) = J j := by
    intro i
    have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin g)))
      (fun i' a => if i' = i then (if a = j then J j else 0) else J a)
    rw [Fintype.piFinset_univ] at h
    rw [← h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_eq_one fun i' hi' => ?_]
    · simp
    · simp [Finset.ne_of_mem_erase hi', hJ]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  simp only [← Finset.sum_div, h2]
  simp [hN0]

private lemma conditionalMean_eq {g : ℕ} {F : Fin g → ℝ} (q : Fin g → Fin g → ℝ)
    (m : ℝ) (hF : ∀ j, 1 < F j) {H : Fin g → ℝ} (hH : interiorHistogram H) {N : ℕ} (hN : N ≠ 0)
    (j : Fin g) :
    conditionalMean F q m N H j = ∑ R ∈ countBox F N,
      (mutationMass F q m N H R / ∑ S ∈ countBox F N, mutationMass F q m N H S) *
        afterMutation F H (fun j k => (R j k : ℝ) / N) j := by
  have hT := growthTotal_pos hF hH
  simp only [conditionalMean, sampleStepProb_eq q m hF hH hN, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h1 : ∑ a, afterMutation F H (fun j k => (R j k : ℝ) / N) a = 1 := by
    simp only [afterMutation_eq, ← Finset.sum_div, sum_flux]
    exact div_self hT.ne'
  simp only [mul_assoc]
  rw [← Finset.mul_sum, sum_iidProb_mul_empirical hN h1]

/-- Away from the mean flow the mutation cost is bounded below. -/
private lemma exists_mutationCost_ge {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hm : 0 < m) {H : Fin g → ℝ}
    (hH : interiorHistogram H) (j : Fin g) {e : ℝ} (he : 0 < e) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, feasibleMutations F H r → (∀ j k, q j k = 0 → r j k = 0) →
      e ≤ |afterMutation F H r j - meanMap F q m H j| → c ≤ mutationCost F q m H r := by
  have hT := growthTotal_pos hF hH
  have hH0 := (interior_iff.1 hH).1
  have hcJ : Continuous fun r : Fin g → Fin g → ℝ => afterMutation F H r j := by
    simp only [afterMutation_eq, flux]
    fun_prop
  set K : Set (Fin g → Fin g → ℝ) := Set.Icc 0 (fun _ _ => ∑ i, F i) ∩
    ({r | feasibleMutations F H r ∧ ∀ j k, q j k = 0 → r j k = 0} ∩
      {r | e ≤ |afterMutation F H r j - meanMap F q m H j|}) with hK
  have hKc : IsCompact K := by
    refine isCompact_Icc.inter_right (IsClosed.inter ?_ ?_)
    · exact (isClosed_feasible F q).preimage
        (f := fun r : Fin g → Fin g → ℝ => (H, r)) (by fun_prop)
    · exact isClosed_le continuous_const (hcJ.sub continuous_const).abs
  have hcont : ContinuousOn (fun r => mutationCost F q m H r) K := fun r _ =>
    ((continuousAt_mutationCost q hF hm hH0 r).comp_of_eq
      (f := fun r : Fin g → Fin g → ℝ => (H, r)) (by fun_prop) rfl).continuousWithinAt
  rcases K.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun r h1 h2 h3 => ?_⟩
    have h4 : r ∈ K := ⟨adm_mem_Icc hF hH h1, ⟨h1, h2⟩, h3⟩
    rw [hemp] at h4
    exact absurd h4 (Set.notMem_empty r)
  obtain ⟨r₀, hr₀, hmin⟩ := hKc.exists_isMinOn hne hcont
  refine ⟨mutationCost F q m H r₀, ?_, fun r h1 h2 h3 =>
    hmin ⟨adm_mem_Icc hF hH h1, ⟨h1, h2⟩, h3⟩⟩
  obtain ⟨_, ⟨hf, hs⟩, hfar⟩ := hr₀
  have hnn : ∀ j k, 0 ≤ (m * F j * H j * q j k) *
      InformationTheory.klFun (r₀ j k / (m * F j * H j * q j k)) := fun j k => by
    have hl : 0 ≤ m * F j * H j * q j k :=
      mul_nonneg (mul_nonneg (mul_nonneg hm.le (one_pos.trans (hF j)).le) (hH0 j).le) (hq j k)
    exact mul_nonneg hl (InformationTheory.klFun_nonneg (div_nonneg (hf.1 j k) hl))
  refine (mutationCost_nonneg hF hq hm.le (fun j => (hH0 j).le) hf.1).lt_of_ne' fun h0 => ?_
  have h1 : r₀ = fun j k => m * F j * H j * q j k := by
    ext j k
    rw [mutationCost, Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => Finset.sum_nonneg fun k _ => hnn j k] at h0
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn j k).1
      (h0 j (Finset.mem_univ j)) k (Finset.mem_univ k)
    by_cases hjk : q j k = 0
    · rw [hs j k hjk, hjk, mul_zero]
    have hl : 0 < m * F j * H j * q j k :=
      mul_pos (mul_pos (mul_pos hm (one_pos.trans (hF j))) (hH0 j))
        ((hq j k).lt_of_ne' hjk)
    have h3 := (InformationTheory.klFun_eq_zero_iff (div_nonneg (hf.1 j k) hl.le)).1
      ((mul_eq_zero.1 h2).resolve_left hl.ne')
    exact (div_eq_one_iff_eq hl.ne').1 h3
  rw [Set.mem_ofPred_eq, h1, meanMap, sub_self, abs_zero] at hfar
  exact absurd hfar (not_le.2 he)

private lemma tendsto_conditionalMean {g : ℕ} {F : Fin g → ℝ} {q : Fin g → Fin g → ℝ} {m : ℝ}
    (hF : ∀ j, 1 < F j) (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1)
    (hDiag : ∀ j, q j j = 0) (hm : 0 < m) (hm1 : m < 1) {H : Fin g → ℝ}
    (hH : interiorHistogram H) :
    Tendsto (fun N : ℕ => conditionalMean F q m N H) atTop (𝓝 (meanMap F q m H)) := by
  have hT := growthTotal_pos hF hH
  have hH0 := (interior_iff.1 hH).1
  have hmean := interior_iff.1 (meanMap_interior hF hq hRow hDiag hm.le hm1 hH)
  refine tendsto_pi_nhds.2 fun j => Metric.tendsto_atTop'.2 fun e he => ?_
  obtain ⟨c, hc, hfar⟩ := exists_mutationCost_ge hF hq hm hH j (half_pos he)
  obtain ⟨C, d, hC, hpoly⟩ := exists_poly_bound F
  have h1 := eventually_poly_le hC d (half_pos hc)
  have h2 : ∀ᶠ N : ℕ in atTop, Real.exp (-(N * (c / 2))) < e / 2 := by
    have h3 : Tendsto (fun N : ℕ => Real.exp (-(N * (c / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hc))
    exact h3.eventually_lt_const (half_pos he)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h3, h4⟩ := hN₀ N (le_of_lt hN)
  have hNne : N ≠ 0 := (Nat.zero_le N₀).trans_lt hN |>.ne'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hNne
  obtain ⟨hZp, hZi⟩ := sum_mutationMass_pos hF hq hRow hDiag hm hm1 hH hNne
  set Z := ∑ S ∈ countBox F N, mutationMass F q m N H S with hZ
  have hw : ∑ R ∈ countBox F N, mutationMass F q m N H R / Z = 1 := by
    rw [← Finset.sum_div, ← hZ, div_self hZp.ne']
  have hL : 0 < Real.exp (g * g) * massLoss F N := by unfold massLoss; positivity
  have h5 : conditionalMean F q m N H j - meanMap F q m H j = ∑ R ∈ countBox F N,
      mutationMass F q m N H R / Z *
        (afterMutation F H (fun j k => (R j k : ℝ) / N) j - meanMap F q m H j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    rw [conditionalMean_eq q m hF hH hNne]
  have hterm : ∀ R ∈ countBox F N, |mutationMass F q m N H R / Z *
      (afterMutation F H (fun j k => (R j k : ℝ) / N) j - meanMap F q m H j)| ≤
        mutationMass F q m N H R / Z * (e / 2) +
          Real.exp (g * g) * massLoss F N * Real.exp (-(N * c)) := by
    intro R _
    have hmass0 := mutationMass_nonneg F q m N H R
    have hrest : 0 ≤ Real.exp (g * g) * massLoss F N * Real.exp (-(N * c)) :=
      mul_nonneg hL.le (Real.exp_pos _).le
    rw [abs_mul, abs_of_nonneg (div_nonneg hmass0 hZp.le)]
    by_cases hf : feasibleMutations F H (fun j k => (R j k : ℝ) / N)
    swap
    · simpa [mutationMass_eq_zero hf] using hrest
    by_cases hs : ∀ j k, q j k = 0 → (R j k : ℝ) / N = 0
    swap
    · simpa [mutationMass_eq_zero_of_support m hs] using hrest
    rcases le_total (e / 2) |afterMutation F H (fun j k => (R j k : ℝ) / N) j -
      meanMap F q m H j| with h | h
    · have h6 := hfar _ hf hs h
      have h7 : |afterMutation F H (fun j k => (R j k : ℝ) / N) j - meanMap F q m H j| ≤ 1 := by
        have h8 := afterMutation_nonneg hT.le hf j
        have h9 := afterMutation_le_one hT hf j
        have h10 := (hmean.1 j).le
        have h11 := interior_le_one (interior_iff.2 hmean) j
        rw [abs_le]
        constructor <;> linarith
      have h8 : mutationMass F q m N H R / Z ≤
          Real.exp (g * g) * massLoss F N * Real.exp (-(N * c)) := by
        rw [div_eq_mul_inv, mul_comm]
        refine mul_le_mul hZi ((mutationMass_le hF hq hm hH0 R).trans ?_) hmass0 hL.le
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h6 hN0.le))
      calc _ ≤ mutationMass F q m N H R / Z * 1 :=
            mul_le_mul_of_nonneg_left h7 (div_nonneg hmass0 hZp.le)
        _ ≤ _ := by
            have h9 := mul_nonneg (div_nonneg hmass0 hZp.le) (half_pos he).le
            linarith
    · have h6 := mul_le_mul_of_nonneg_left h (div_nonneg hmass0 hZp.le)
      linarith
  rw [Real.dist_eq, h5]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc]
  have h6 : stepLoss F N ≤ Real.exp (N * (c / 2)) := by
    refine le_trans ?_ ((hpoly N).1.trans h3)
    exact le_mul_of_one_le_right (stepLoss_pos F N).le (one_le_pow₀ (by linarith))
  have h7 : stepLoss F N * Real.exp (-(N * c)) ≤ Real.exp (-(N * (c / 2))) := by
    calc _ ≤ Real.exp (N * (c / 2)) * Real.exp (-(N * c)) :=
          mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      _ = _ := by
          rw [← Real.exp_add]
          ring_nf
  rw [stepLoss] at h7
  linarith

/-! ### The main theorem -/

/-- Path-space large deviations for daily growth–mutation–selection chains.
Assume g ≥ 2 genotypes with growth factors F j > 1, strictly increasing in j, and a mutation matrix
q with nonnegative entries, zero diagonal and rows summing to 1. Mutation counts are independent
Poisson counts conditioned on available cells, and selection is an independent sample of size `N`.
The one-step cost is the infimum of Poisson mutation cost plus Kullback–Leibler selection cost. For
every mutation rate 0 < m ≤ 10⁻⁶ and interior histograms H and G, it is nonnegative and vanishes
precisely when G is `meanMap` at H, which for interior H is the limit of the finite-population
conditional means. On histograms with every coordinate greater than a fixed `a > 0`, the cost is
smooth for sufficiently small mutation rates; its first-order expansion has an `O(m²)` remainder as
`m → 0+` for each fixed pair of interior histograms.

For 0 < m ≤ 10⁻⁶, `L + 1` observations and an interior centre path, paths start at the same
histogram and tubes are closed in the coordinate sup-distance. Population sizes tend to infinity
through positive integers N for which the initial histogram is the empirical histogram of a sample
of size N (N times it is an integer vector). Fixed interior tubes have normalized log probability
tending to minus their infimum action; radius `1/N` tubes have limit minus the center's action. The
mean trajectory is the unique zero-cost path. Most likely means maximal probability at exponential
scale, equivalently minimum action among interior paths with the same endpoints; this does not
assert a finite-`N` maximizer.

Sources: Yingxue Su, Brett Geiger, Ilya Timofeyev, Andreas Mang and Robert Azencott,
"Rare events analysis and computation for stochastic evolution of bacterial populations",
Stochastic Analysis and Applications 43 (2025), 1–29,
https://doi.org/10.1080/07362994.2024.2422913;
https://arxiv.org/abs/2308.14135v1, Sections 2–3, Theorem 3.1 and Sections 4–5.
The conditioning and uniform interior smoothness conventions are also explicit in
Azencott, Geiger and Timofeyev, "Large-deviation analysis for stochastic models of
bacterial evolution", https://arxiv.org/abs/1811.10176, Section 2.4.3 and Theorem 3.24. -/
public theorem daily_growth_mutation_selection_path_ldp
    (g : ℕ) (hg : 2 ≤ g) (F : Fin g → ℝ) (q : Fin g → Fin g → ℝ)
    (hF : ∀ j, 1 < F j) (hOrder : StrictMono F)
    (hq : ∀ j k, 0 ≤ q j k) (hRow : ∀ j, ∑ k, q j k = 1) (hDiag : ∀ j, q j j = 0) :
    (∀ m : ℝ, 0 < m → m ≤ (10 : ℝ) ^ (-6 : ℤ) →
      ∀ H G : Fin g → ℝ, interiorHistogram H → interiorHistogram G →
        0 ≤ oneStepCost F q m H G ∧
        (oneStepCost F q m H G = 0 ↔ G = meanMap F q m H)) ∧
    (∀ a : ℝ, 0 < a → ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ((Fin g → ℝ) × (Fin g → ℝ)) =>
        oneStepCost F q z.1 z.2.1 z.2.2)
        {z | 0 ≤ z.1 ∧ z.1 < δ ∧ interiorHistogram z.2.1 ∧ interiorHistogram z.2.2 ∧
          (∀ j, a < z.2.1 j) ∧ ∀ j, a < z.2.2 j}) ∧
    (∀ H G : Fin g → ℝ, interiorHistogram H → interiorHistogram G →
      Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
        (fun m => oneStepCost F q m H G - selectionCost G (growth F H) -
          m * firstOrderCorrection F H G q) (fun m : ℝ => m ^ 2)) ∧
    (∀ m : ℝ, 0 < m → m ≤ (10 : ℝ) ^ (-6 : ℤ) →
      ∀ H : Fin g → ℝ, interiorHistogram H →
        Tendsto (fun N : ℕ => conditionalMean F q m N H) atTop (𝓝 (meanMap F q m H))) ∧
    (∀ (m : ℝ) (L : ℕ) (h : Fin (L + 1) → Fin g → ℝ) (sizes : ℕ → ℕ),
      0 < m → m ≤ (10 : ℝ) ^ (-6 : ℤ) → interiorPath h →
      (∀ n, 0 < sizes n) → Tendsto sizes atTop atTop →
      (∀ n, ∃ x : Fin (sizes n) → Fin g, empirical (seqType x) = h 0) →
        (∀ ε : ℝ, 0 < ε → (∀ p ∈ tube h ε, interiorPath p) →
          Tendsto (fun n => scaledLog (sizes n) (pathProb F q m (h 0) L (sizes n) (tube h ε)))
            atTop (𝓝 ((-setAction (oneStepCost F q m) (tube h ε) : ℝ) : EReal))) ∧
        Tendsto (fun n => scaledLog (sizes n)
          (pathProb F q m (h 0) L (sizes n) (tube h (1 / sizes n))))
          atTop (𝓝 ((-pathAction (oneStepCost F q m) h : ℝ) : EReal)) ∧
        interiorPath (meanPath F q m (h 0) : Fin (L + 1) → Fin g → ℝ) ∧
        pathAction (oneStepCost F q m) (meanPath F q m (h 0) : Fin (L + 1) → Fin g → ℝ) = 0 ∧
        (pathAction (oneStepCost F q m) h = 0 ↔ h = meanPath F q m (h 0)) ∧
        (mostLikely F q m sizes h ↔
          IsMinOn (pathAction (oneStepCost F q m)) (endpointPaths (h 0) (h (Fin.last L))) h)) := by
  -- the ordering of the growth factors and `2 ≤ g` are part of the model but not needed
  have _ := hg
  have _ := hOrder
  have hlt : ∀ m : ℝ, m ≤ (10 : ℝ) ^ (-6 : ℤ) → m < 1 := fun m hm => hm.trans_lt (by norm_num)
  refine ⟨fun m h0 h1 H G hH hG => ⟨oneStepCost_nonneg hF hq hRow hDiag h0 (hlt m h1) hH hG,
      oneStepCost_eq_zero_iff hF hq hRow hDiag h0 (hlt m h1) hH hG⟩,
    fun a ha => oneStepCost_contDiffOn hF hq hRow hDiag ha,
    fun H G hH hG => oneStepCost_isBigO hF hq hRow hDiag hH hG,
    fun m h0 h1 H hH => tendsto_conditionalMean hF hq hRow hDiag h0 (hlt m h1) hH, ?_⟩
  intro m L h sizes h0 h1 hh hs hlim _
  have hm1 := hlt m h1
  have hmean := meanPath_interior L hF hq hRow hDiag h0 hm1 (hh 0)
  refine ⟨fun e he hint => ?_, ?_, hmean,
    (pathAction_eq_zero_iff hF hq hRow hDiag h0 hm1 hmean).2 rfl,
    pathAction_eq_zero_iff hF hq hRow hDiag h0 hm1 hh,
    mostLikely_iff hF hq hRow hDiag h0 hm1 hh hs hlim⟩
  · have hb := fixed_tube_bounds hF hq hRow hDiag h0 hm1 hh he hint
    exact tendsto_scaledLog hs (fun c hc => hlim.eventually (hb.1 c hc))
      fun c hc => hlim.eventually (hb.2 c hc)
  · have hb := shrinking_tube_bounds hF hq hRow hDiag h0 hm1 hh
    exact tendsto_scaledLog hs (fun c hc => hlim.eventually (hb.1 c hc))
      fun c hc => hlim.eventually (hb.2 c hc)

end WantedExt.Biology.PathSpaceLargeDeviationsWanted
