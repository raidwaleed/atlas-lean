/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MetalCovarianceDecomposition
import Mathlib.Probability.Moments.SubGaussian

/-!
**Concentration of concatenated mismatches.** The independent observations are loci, not
individual sites. For $m$ independent loci the fraction of mismatches concentrates around
its expectation at rate $2e^{-2mr^2}$ regardless of dependence among the $k$ sites of a locus.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorems 2 and 4; applying Hoeffding directly to locus averages.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Real Finset
open _root_.Phylogenetics.Metal (agreement distance)
open scoped NNReal

namespace Domains.Biology.Phylogenetics.ConcatenatedDistanceSampling

private def locusMean {k n : ℕ} (p : Fin n × Fin n) (χ : Fin k → Fin n → Fin 4) : ℝ :=
  (∑ j, (1 - agreement p (χ j))) / k

private theorem locusMean_mem {k n : ℕ} (p : Fin n × Fin n) (χ : Fin k → Fin n → Fin 4) :
    locusMean p χ ∈ Set.Icc 0 1 := by
  have hband (j : Fin k) : 1 - agreement p (χ j) ∈ Set.Icc 0 1 := by
    unfold agreement
    split <;> norm_num
  unfold locusMean
  constructor
  · exact div_nonneg (sum_nonneg fun j _ ↦ (hband j).1) (Nat.cast_nonneg k)
  · by_cases hk : k = 0
    · simp [hk]
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))).mpr
    simpa using sum_le_sum (s := (univ : Finset (Fin k))) fun j _ ↦ (hband j).2

private theorem distance_mean {m k n : ℕ} (hm : 0 < m) (p : Fin n × Fin n)
    (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P] :
    (∫ χ, distance p χ ∂Measure.pi (fun _ : Fin m ↦ P)) = ∫ z, locusMean p z ∂P := by
  have hi : Integrable (locusMean p) P := Integrable.of_mem_Icc 0 1
    Measurable.of_discrete.aemeasurable (ae_of_all _ (locusMean_mem p))
  have hev (i : Fin m) := measurePreserving_eval (fun _ : Fin m ↦ P) i
  change (∫ χ, (∑ i, locusMean p (χ i)) / m ∂Measure.pi (fun _ : Fin m ↦ P)) = _
  have hcoordInt (i : Fin m) : Integrable (fun χ ↦ locusMean p (χ i))
      (Measure.pi (fun _ : Fin m ↦ P)) := ((hev i).integrable_comp hi.1).2 hi
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ hcoordInt i)]
  have hcoord (i : Fin m) : (∫ χ, locusMean p (χ i) ∂Measure.pi (fun _ : Fin m ↦ P)) =
      ∫ z, locusMean p z ∂P := (hev i).hasLaw.integral_comp hi.1
  simp only [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Mean of the concatenated fraction.** For $m>0$, averaging the observations from
independent, identically distributed loci has the same mean as the mismatch fraction at one
locus, even when the sites share a genealogy.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 2. -/
theorem concatenated_mean_eq_one_locus {m k n : ℕ} (hm : 0 < m) (p : Fin n × Fin n)
    (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P] :
    (∫ χ, distance p χ ∂Measure.pi (fun _ : Fin m ↦ P)) =
      ∫ z, distance p (fun _ : Fin 1 ↦ z) ∂P := by
  rw [distance_mean hm]
  delta distance locusMean
  simp

private theorem locus_sum_subgaussian {m k n : ℕ} (p : Fin n × Fin n)
    (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P] :
    HasSubgaussianMGF (fun χ ↦ ∑ i : Fin m, (locusMean p (χ i) - ∫ z, locusMean p z ∂P))
      (m / 4 : ℝ≥0) (Measure.pi (fun _ : Fin m ↦ P)) := by
  have hbase : HasSubgaussianMGF (fun z ↦ locusMean p z - ∫ w, locusMean p w ∂P) (1 / 4) P := by
    convert hasSubgaussianMGF_of_mem_Icc (μ := P) Measurable.of_discrete.aemeasurable
      (ae_of_all _ (locusMean_mem p)) using 1
    norm_num
  have hi := iIndepFun_pi (μ := fun _ : Fin m ↦ P)
    (X := fun _ z ↦ locusMean p z - ∫ w, locusMean p w ∂P)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hcoord (i : Fin m) : HasSubgaussianMGF (fun χ ↦ locusMean p (χ i) - ∫ w, locusMean p w ∂P)
      (1 / 4) (Measure.pi (fun _ : Fin m ↦ P)) := by
    have hev := measurePreserving_eval (fun _ : Fin m ↦ P) i
    exact HasSubgaussianMGF.of_map hev.aemeasurable (by rwa [hev.map_eq])
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hi (s := univ) (fun i _ ↦ hcoord i)
  simpa [div_eq_mul_inv] using hsum

private theorem centered_distance_subgaussian {m k n : ℕ} (hm : 0 < m) (p : Fin n × Fin n)
    (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P] :
    HasSubgaussianMGF (fun χ ↦ distance p χ - ∫ z, locusMean p z ∂P) (1 / (4 * m) : ℝ≥0)
      (Measure.pi (fun _ : Fin m ↦ P)) := by
  have hsum := (locus_sum_subgaussian (m := m) p P).const_mul ((m : ℝ)⁻¹)
  have heq (χ : Fin m → Fin k → Fin n → Fin 4) :
      (m : ℝ)⁻¹ * (∑ i, (locusMean p (χ i) - ∫ w, locusMean p w ∂P)) =
        distance p χ - ∫ z, locusMean p z ∂P := by
    change _ = (∑ i, locusMean p (χ i)) / m - _
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [heq] at hsum
  convert hsum using 1
  apply NNReal.eq
  change (1 : ℝ) / (4 * (m : ℝ)) = ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) / 4)
  field_simp

/-- **Two-sided concentration for a pair.** For $m>0$ independent loci sampled from any
common law on alignments, the probability of $|\hat p_{xy}-\mathbb E\hat p_{xy}|\ge r$ is
at most $2e^{-2mr^2}$ for $r\ge0$. No independence of sites within a locus is required.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorems 2 and 4; direct concentration of the independent locus averages derived here. -/
theorem concatenated_pair_concentration {m k n : ℕ} (hm : 0 < m) (p : Fin n × Fin n)
    (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi (fun _ : Fin m ↦ P)).real
      {χ | r ≤ |distance p χ - ∫ z, distance p z ∂Measure.pi (fun _ : Fin m ↦ P)|} ≤
      2 * exp (-2 * m * r ^ 2) := by
  rw [distance_mean hm]
  have hsg := centered_distance_subgaussian hm p P
  have hupper := hsg.measure_ge_le hr
  have hlower := hsg.neg.measure_ge_le hr
  have hpower : -r ^ 2 / (2 * ((1 / (4 * m) : ℝ≥0) : ℝ)) = -2 * m * r ^ 2 := by
    push_cast
    field_simp
    ring
  rw [hpower] at hupper hlower
  rw [two_mul]
  refine (measureReal_mono (s₂ := {χ | r ≤ distance p χ - ∫ z, locusMean p z ∂P} ∪
    {χ | r ≤ -(distance p χ - ∫ z, locusMean p z ∂P)}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hupper hlower))
  intro χ hχ
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hχ ⊢
  exact le_abs.mp hχ

/-- **Union bound for a family of comparisons.** For $N$ chosen leaf pairs, possibly
repeated and without any independence across pairs, the probability that any mismatch
estimate is at least $r$ away from its mean is at most $2N e^{-2mr^2}$. Selecting the three
edges of every triple or the six edges of every quartet gives the respective counts.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorems 2 and 4, simultaneous control of distances. -/
theorem concatenated_simultaneous {m k n : ℕ} (hm : 0 < m) {I : Type*} [Fintype I]
    (pairs : I → Fin n × Fin n) (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi (fun _ : Fin m ↦ P)).real {χ | ∃ i,
      r ≤ |distance (pairs i) χ - ∫ z, distance (pairs i) z ∂Measure.pi (fun _ : Fin m ↦ P)|} ≤
      2 * Fintype.card I * exp (-2 * m * r ^ 2) := by
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _i : I, (2 * exp (-2 * m * r ^ 2)) :=
      sum_le_sum fun i _ ↦ concatenated_pair_concentration hm (pairs i) P hr
    _ = _ := by simp [mul_assoc, mul_left_comm, mul_comm]

private theorem family_failure_le {I : Type*} [Fintype I] {m k n : ℕ} (hm : 0 < m)
    (pairs : I → Fin n × Fin n) (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P]
    {r ε w : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hw : 0 < w) (hcount : 2 * Fintype.card I ≤ w)
    (hbudget : log (w / ε) ≤ 2 * m * r ^ 2) :
    (Measure.pi (fun _ : Fin m ↦ P)).real {χ | ∃ i,
      r ≤ |distance (pairs i) χ - ∫ z, distance (pairs i) z ∂Measure.pi (fun _ : Fin m ↦ P)|} ≤
      ε := by
  have htail : exp (-2 * m * r ^ 2) ≤ ε / w := by
    rw [← exp_log (div_pos hε hw), ← inv_div, log_inv, exp_le_exp]
    linarith
  refine (concatenated_simultaneous hm pairs P hr).trans ?_
  calc
    _ ≤ w * (ε / w) := mul_le_mul hcount htail (exp_pos _).le hw.le
    _ = ε := by field_simp

private theorem family_budget {C m L r : ℝ} (hL : 0 ≤ L) (hC : 1 ≤ 2 * C * r ^ 2)
    (hm : C * L ≤ m) : L ≤ 2 * m * r ^ 2 := by
  nlinarith only [mul_le_mul_of_nonneg_left hC hL, mul_le_mul_of_nonneg_right hm (sq_nonneg r)]

private theorem exp_radius_cancel (x : ℝ) : exp (2 * x) * exp (-x) ^ 2 = 1 := by
  rw [← exp_nat_mul, ← exp_add]
  norm_num

/-- **Clock sampling threshold for all triple comparisons.** Let $r$ be one quarter of the
uniform clock gap $3e^{-4\mu\Delta/3}\mu f/(8\mu+3)$. For three selected pairs per triple,
the probability that any error is at least $r$ is at most $\epsilon$ at the stated locus
count, without treating individual sites of a locus as independent observations.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorems 1 and 2. -/
theorem clock_triple_sampling {m k n : ℕ} (hn : 3 ≤ n) {μ Δ f ε : ℝ} (hμ : 0 < μ)
    (hf : 0 < f) (hε : 0 < ε) (hε' : ε < 1)
    (pairs : ↥((univ : Finset (Fin n)).powersetCard 3) × Fin 3 → Fin n × Fin n)
    (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P]
    (hm : 16 * exp (8 * μ * Δ / 3) * (8 * μ + 3) ^ 2 / (9 * μ ^ 2 * f ^ 2) *
      log (8 * n.choose 3 / ε) ≤ m) :
    (Measure.pi (fun _ : Fin m ↦ P)).real {χ | ∃ i,
      3 * exp (-4 * μ * Δ / 3) * μ * f / (4 * (8 * μ + 3)) ≤
      |distance (pairs i) χ - ∫ z, distance (pairs i) z ∂Measure.pi (fun _ : Fin m ↦ P)|} ≤ ε := by
  have hc : (1 : ℝ) ≤ n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hL : 0 < log (8 * n.choose 3 / ε) := log_pos (by apply (lt_div_iff₀ hε).mpr; linarith)
  have hmpos : 0 < m := Nat.cast_pos.mp (show (0 : ℝ) < m from lt_of_lt_of_le (by positivity) hm)
  apply family_failure_le hmpos pairs P (by positivity) hε
    (by positivity : 0 < 8 * (n.choose 3 : ℝ))
  · simp only [Fintype.card_prod, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · apply family_budget hL.le _ hm
    have he := exp_radius_cancel (4 * μ * Δ / 3)
    rw [show 8 * μ * Δ / 3 = 2 * (4 * μ * Δ / 3) by ring,
      show -4 * μ * Δ / 3 = -(4 * μ * Δ / 3) by ring]
    field_simp [hμ.ne', hf.ne', show 0 < 8 * μ + 3 by positivity]
    rw [show 2 * (4 * μ * Δ / 3) = 2 * 4 * μ * Δ / 3 by ring] at he
    nlinarith only [he]

/-- **METAL sampling threshold for all quartet comparisons.** With six selected pairs per
quartet, use the mismatch tolerance $9\alpha e^{-4u\Delta/3}/((8u+3)(24+8\alpha))$ for
$u,\alpha>0$. At the stated locus count all these errors are below that tolerance except
on an event of probability at most $\epsilon$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorems 3 and 4. -/
theorem metal_quartet_sampling {m k n : ℕ} (hn : 4 ≤ n) {u Δ α ε : ℝ} (hu : 0 < u)
    (hα : 0 < α) (hε : 0 < ε) (hε' : ε < 1)
    (pairs : ↥((univ : Finset (Fin n)).powersetCard 4) × Fin 6 → Fin n × Fin n)
    (P : Measure (Fin k → Fin n → Fin 4)) [IsProbabilityMeasure P]
    (hm : exp (8 * u * Δ / 3) * (8 * u + 3) ^ 2 * (24 + 8 * α) ^ 2 / (162 * α ^ 2) *
      log (16 * n.choose 4 / ε) ≤ m) :
    (Measure.pi (fun _ : Fin m ↦ P)).real {χ | ∃ i,
      9 * α * exp (-4 * u * Δ / 3) / ((8 * u + 3) * (24 + 8 * α)) ≤
      |distance (pairs i) χ - ∫ z, distance (pairs i) z ∂Measure.pi (fun _ : Fin m ↦ P)|} ≤ ε := by
  have hc : (1 : ℝ) ≤ n.choose 4 := by exact_mod_cast Nat.choose_pos hn
  have hL : 0 < log (16 * n.choose 4 / ε) := log_pos (by apply (lt_div_iff₀ hε).mpr; linarith)
  have hmpos : 0 < m := Nat.cast_pos.mp (show (0 : ℝ) < m from lt_of_lt_of_le (by positivity) hm)
  apply family_failure_le hmpos pairs P (by positivity) hε
    (by positivity : 0 < 16 * (n.choose 4 : ℝ))
  · simp only [Fintype.card_prod, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · apply family_budget hL.le _ hm
    have he := exp_radius_cancel (4 * u * Δ / 3)
    rw [show 8 * u * Δ / 3 = 2 * (4 * u * Δ / 3) by ring,
      show -4 * u * Δ / 3 = -(4 * u * Δ / 3) by ring]
    field_simp [hα.ne', show 0 < 8 * u + 3 by positivity, show 0 < 24 + 8 * α by positivity]
    rw [show 2 * (4 * u * Δ / 3) = 2 * 4 * u * Δ / 3 by ring] at he
    nlinarith only [he]

end Domains.Biology.Phylogenetics.ConcatenatedDistanceSampling
