/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.BernoulliMLE
public import MathlibExt.Probability.Statistics.FisherInformation
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import MathlibExt.Probability.Statistics.FisherInformationIID
import MathlibExt.InformationTheory.ParityBlockFisherLoss

/-!
# An all-or-nothing score of $H$ independent parts

An answer has $H$ parts, each right with probability $p$, independently, and its score is $1$ only
if every part is right, so the score is $1$ with probability $p^H$. How does this score move when
$p$ grows, and how much does it tell about $p$ compared with the $H$ separate parts?

Here the information is the Fisher information about $p$, at that $p$, of the family of laws indexed
by $p$: for densities $f_q$ with respect to a measure $\nu$ it is $\int (\partial_q f_q(x))^2 /
f_q(x)\, d\nu(x)$ at $q = p$, and for a score that is $1$ with a differentiable Bernoulli success
probability $0 < g(p) < 1$ it is $g'(p)^2/(g(p)(1 - g(p)))$.

* `allOrNothingDensity`: the law of the score.
* `partsDensity`: the law of the $H$ separate parts.
* `informationShare`: the share $S_H(p) = H p^{H-1}/(1 + p + \dots + p^{H-1})$.
* `all_or_nothing_window`: for $H \ge 1$ and $0 < \varepsilon < 1/2$, the score goes from
  $\varepsilon$ to $1 - \varepsilon$ while $p$ crosses an interval of length at most $\log((1 -
  \varepsilon)/\varepsilon)/H$.
* `all_or_nothing_logit`: in the log-odds $\theta$ of a part, the score has the derivative
  $H(1 - p)p^H$, largest at $p = H/(H + 1)$.
* `all_or_nothing_information`: for $H \ge 1$ and $0 < p < 1$, the information of the score is the
  share $S_H(p)$ of the information $H/(p(1 - p))$ of the separate parts.
* `informationShare_properties`: for $0 < p < 1$ the share $S_H(p)$ is $1$ only for $H = 1$ and
  decreases in $H \ge 1$; for $H \ge 2$ it increases in $p$ on $[0, 1]$; and it tends to $0$ as $H$
  grows when $0 \le p < 1$.
* `all_or_nothing_examples`: numbers for $H = 100$.

**Reading.** A steady gain in the probability $p$ of a part looks like a sudden jump in an
all-or-nothing score: the score goes from $\varepsilon$ to $1 - \varepsilon$ while $p$ crosses an
interval of width at most $\log((1 - \varepsilon)/\varepsilon)/H$. For $H = 100$ parts the score
goes from $1/100$ to $99/100$ while $p$ goes from a point between $0.9549$ and $0.955$ to a point
between $0.9998$ and $0.9999$. This is a matter of scale: in the log-odds of a part the slope of the
score is at most $(H/(H + 1))^{H+1}$. For $H = 100$ and $p = 0.95$ the score keeps less than
$3.2\,\%$ of the information of the separate parts, and for $p = 0.99$ less than $59\,\%$. Nothing
is claimed for dependent parts, for parts of different difficulty, or about the cause of jumps in
published scores.

## References

* H. Cramér, *Mathematical Methods of Statistics* (1946), ch. 32 (not read; unverified).
* C. R. Rao, "Information and the accuracy attainable in the estimation of statistical parameters",
  Bull. Calcutta Math. Soc. 37 (1945) 81–91 (not read; unverified).
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed. (1998), ch. 2 (not read;
  unverified).
* R. Schaeffer, B. Miranda and S. Koyejo, *Are Emergent Abilities of Large Language Models a
  Mirage?*, NeurIPS 2023 (not read; unverified).
-/

@[expose] public section

open Filter Topology MeasureTheory
open MathlibExt.Probability.Statistics.FisherInformation (fisherInformation)

namespace MathlibExt.Probability.Statistics.AllOrNothingScore

/-- **Law of the all-or-nothing score.** For a natural number $H$ and a real number $p$, the density
on the two values right and wrong, with respect to the counting measure, that gives $p^H$ to right
and $1 - p^H$ to wrong. For $0 \le p \le 1$ it is the law of the score that is right exactly when
$H$ independent parts, each right with probability $p$, are all right.

Source: introduced here. -/
noncomputable def allOrNothingDensity (H : ℕ) (p : ℝ) (b : Bool) : ℝ :=
  if b then p ^ H else 1 - p ^ H

/-- **Law of the separate parts.** For a natural number $H$ and a real number $p$, the density on
the sequences $x = (x_1, \dots, x_H)$ of right or wrong parts, with respect to the counting measure
on each part, that gives $x$ the number $\prod_{k=1}^{H} r(x_k)$ with $r(\text{right}) = p$ and
$r(\text{wrong}) = 1 - p$. For $0 \le p \le 1$ it is the law of $H$ independent parts, each right
with probability $p$.

Source: notation for the Bernoulli likelihood `BernoulliMLE.bernoulliLikelihood`. -/
noncomputable abbrev partsDensity (H : ℕ) (p : ℝ) (x : Fin H → Bool) : ℝ :=
  BernoulliMLE.bernoulliLikelihood x p

/-- **Share of the information kept.** For a natural number $H$ and a real number $p$,
$$S_H(p) = \frac{H p^{H-1}}{1 + p + \dots + p^{H-1}},$$
with $S_0(p) = 0$ and the value $0$ when the denominator is $0$.

Source: introduced here. -/
noncomputable def informationShare (H : ℕ) (p : ℝ) : ℝ :=
  H * p ^ (H - 1) / ∑ j ∈ Finset.range H, p ^ j

/-! ### Where the score moves -/

/-- **For $H \ge 1$ parts and $0 < \varepsilon < 1/2$, the score $p^H$ of a probability $p \ge 0$ is
at least $\varepsilon$ exactly when $p \ge \varepsilon^{1/H}$ and at least $1 - \varepsilon$ exactly
when $p \ge (1 - \varepsilon)^{1/H}$; the values $p \ge 0$ with
$\varepsilon \le p^H \le 1 - \varepsilon$ form the interval
$[\varepsilon^{1/H}, (1 - \varepsilon)^{1/H}]$, of length at most
$\log((1 - \varepsilon)/\varepsilon)/H$; and where $p^H = 1/2$ the relative slope
$p \frac{d}{dp} p^H$ is $H/2$.** Let $H \ge 1$ be a natural number and $0 < \varepsilon < 1/2$.
Then:

1. for every $p \ge 0$, $\varepsilon \le p^H$ exactly when $\varepsilon^{1/H} \le p$;
2. for every $p \ge 0$, $1 - \varepsilon \le p^H$ exactly when $(1 - \varepsilon)^{1/H} \le p$;
3. the numbers $p \ge 0$ with $\varepsilon \le p^H \le 1 - \varepsilon$ form the interval
   $[\varepsilon^{1/H}, (1 - \varepsilon)^{1/H}]$;
4. $(1 - \varepsilon)^{1/H} - \varepsilon^{1/H} \le \log((1 - \varepsilon)/\varepsilon)/H$;
5. for every real $p$ with $p^H = 1/2$, $p \frac{d}{dp} p^H = H/2$.

Source: derived here. That a score $p^H$ of $H$ parts, each right with probability $p$, can jump
while $p$ grows steadily is the argument of R. Schaeffer, B. Miranda and S. Koyejo, *Are Emergent
Abilities of Large Language Models a Mirage?*, NeurIPS 2023 (not read; unverified). -/
theorem all_or_nothing_window {H : ℕ} (hH : 1 ≤ H) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    (∀ p, 0 ≤ p → (ε ≤ p ^ H ↔ ε ^ (H : ℝ)⁻¹ ≤ p)) ∧
    (∀ p, 0 ≤ p → (1 - ε ≤ p ^ H ↔ (1 - ε) ^ (H : ℝ)⁻¹ ≤ p)) ∧
    {p : ℝ | 0 ≤ p ∧ ε ≤ p ^ H ∧ p ^ H ≤ 1 - ε} =
      Set.Icc (ε ^ (H : ℝ)⁻¹) ((1 - ε) ^ (H : ℝ)⁻¹) ∧
    (1 - ε) ^ (H : ℝ)⁻¹ - ε ^ (H : ℝ)⁻¹ ≤ Real.log ((1 - ε) / ε) / H ∧
    ∀ p : ℝ, p ^ H = 1 / 2 → p * deriv (fun q ↦ q ^ H) p = H / 2 := by
  have hH0 : (0 : ℝ) < H := by positivity
  have h1ε : 0 ≤ 1 - ε := by linarith
  have lower {c : ℝ} (hc : 0 ≤ c) (p : ℝ) (hp : 0 ≤ p) : c ≤ p ^ H ↔ c ^ (H : ℝ)⁻¹ ≤ p := by
    rw [Real.rpow_inv_le_iff_of_pos hc hp hH0, Real.rpow_natCast]
  refine ⟨lower hε.le, lower h1ε, ?_, ?_, fun p hp ↦ ?_⟩
  · ext p
    have bounds (hp : 0 ≤ p) : ε ≤ p ^ H ∧ p ^ H ≤ 1 - ε ↔
        p ∈ Set.Icc (ε ^ (H : ℝ)⁻¹) ((1 - ε) ^ (H : ℝ)⁻¹) := by
      rw [Set.mem_Icc, lower hε.le p hp, Real.le_rpow_inv_iff_of_pos hp h1ε hH0, Real.rpow_natCast]
    refine ⟨fun ⟨hp, h⟩ ↦ (bounds hp).1 h, fun h ↦ ?_⟩
    have hp : 0 ≤ p := (Real.rpow_nonneg hε.le _).trans h.1
    exact ⟨hp, (bounds hp).2 h⟩
  · -- `b - a ≤ (b - a) / b ≤ log (b / a) = log ((1 - ε) / ε) / H`
    set a := ε ^ (H : ℝ)⁻¹ with ha
    set b := (1 - ε) ^ (H : ℝ)⁻¹ with hb
    have ha0 : 0 < a := Real.rpow_pos_of_pos hε _
    have hb1 : b ≤ 1 := Real.rpow_le_one h1ε (by linarith) (by positivity)
    have hab : a < b := Real.rpow_lt_rpow hε.le (by linarith) (by positivity)
    have hb0 := ha0.trans hab
    calc b - a ≤ (b - a) / b := le_div_self (sub_nonneg.2 hab.le) hb0 hb1
      _ = 1 - (b / a)⁻¹ := by field_simp
      _ ≤ Real.log (b / a) := Real.one_sub_inv_le_log_of_pos (by positivity)
      _ = _ := by
        rw [ha, hb, ← Real.div_rpow h1ε hε.le, Real.log_rpow (div_pos (by linarith) hε),
          inv_mul_eq_div]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hH
    rw [(hasDerivAt_pow _ p).deriv, mul_left_comm, Nat.add_sub_cancel, ← pow_succ', hp,
      mul_one_div]

/-! ### The log-odds of a part -/

-- For `H ≥ 1` and `q ≥ 0` away from `H / (H + 1)`, strict Bernoulli gives the strict bound.
private theorem mul_one_sub_mul_pow_lt {H : ℕ} (hH : 1 ≤ H) {q : ℝ} (hq0 : 0 ≤ q)
    (hne : q ≠ H / (H + 1)) : H * (1 - q) * q ^ H < (H / (H + 1) : ℝ) ^ (H + 1) := by
  set s : ℝ := H / (H + 1) with hs
  have hs0 : 0 < s := by positivity
  rcases hq0.eq_or_lt with rfl | hqpos
  · rw [zero_pow (by omega), mul_zero]
    positivity
  have hbern := one_add_mul_self_lt_rpow_one_add (s := s / q - 1) (p := H + 1)
    (by linarith [div_pos hs0 hqpos])
    (sub_ne_zero.mpr (mt (div_eq_one_iff_eq hqpos.ne').mp hne.symm))
    (lt_add_of_pos_left _ (by positivity))
  rw [add_sub_cancel, ← Nat.cast_succ, Real.rpow_natCast] at hbern
  calc H * (1 - q) * q ^ H = (1 + (H + 1 : ℕ) * (s / q - 1)) * q ^ (H + 1) := by
        rw [hs]
        push_cast
        field_simp
        ring
    _ < (s / q) ^ (H + 1) * q ^ (H + 1) := mul_lt_mul_of_pos_right hbern (pow_pos hqpos _)
    _ = s ^ (H + 1) := by rw [← mul_pow, div_mul_cancel₀ _ hqpos.ne']

/-- **With the probability of a part written as $p = \sigma(\theta) = 1/(1 + e^{-\theta})$ through
its log-odds $\theta$, the derivative of the score $p^H$ in $\theta$ is $H(1 - p)p^H$; for $H \ge 1$
the function $q \mapsto H(1 - q)q^H$ on $[0, 1]$ has its largest value $(H/(H + 1))^{H+1}$ exactly
at $q = H/(H + 1)$; and for a fixed $0 \le p < 1$, $H(1 - p)p^H$ tends to $0$ as $H \to \infty$.**
Let $H$ be a natural number and $\sigma(\theta) = 1/(1 + e^{-\theta})$. Then:

1. for every real $\theta$, the derivative of $t \mapsto \sigma(t)^H$ at $\theta$ is
   $H(1 - \sigma(\theta))\sigma(\theta)^H$;
2. if $H \ge 1$, then $H(1 - q_H)q_H^H = q_H^{H+1}$ for $q_H = H/(H + 1)$, and
   $H(1 - q)q^H < q_H^{H+1}$ for every $q \in [0, 1]$ with $q \ne q_H$;
3. for every $0 \le p < 1$, $n(1 - p)p^n \to 0$ as $n \to \infty$.

Source: derived here. -/
theorem all_or_nothing_logit (H : ℕ) :
    (∀ θ, HasDerivAt (fun t ↦ Real.sigmoid t ^ H)
      (H * (1 - Real.sigmoid θ) * Real.sigmoid θ ^ H) θ) ∧
    (1 ≤ H → H * (1 - (H / (H + 1) : ℝ)) * (H / (H + 1) : ℝ) ^ H = (H / (H + 1) : ℝ) ^ (H + 1) ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ H / (H + 1) →
        H * (1 - q) * q ^ H < (H / (H + 1) : ℝ) ^ (H + 1)) ∧
    ∀ p : ℝ, 0 ≤ p → p < 1 → Tendsto (fun n : ℕ ↦ n * (1 - p) * p ^ n) atTop (𝓝 0) := by
  refine ⟨fun θ ↦ ?_, fun hH ↦ ⟨?_, fun q hq hne ↦ mul_one_sub_mul_pow_lt hH hq.1 hne⟩,
    fun p hp0 hp1 ↦ ?_⟩
  · refine ((Real.hasDerivAt_sigmoid θ).pow H).congr_deriv ?_
    cases H <;> simp [pow_succ]
    ring
  · rw [pow_succ]
    field_simp
    ring
  · simpa [mul_right_comm] using (tendsto_self_mul_const_pow_of_lt_one hp0 hp1).mul_const (1 - p)

/-! ### What the score tells -/

open MathlibExt.Probability.Statistics.FisherInformation (lawOf)

-- The density of one part.
private noncomputable def partDensity (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

-- The information of a density on `Bool` with respect to the counting measure.
private theorem fisherInformation_bool (f : ℝ → Bool → ℝ) (p : ℝ) :
    fisherInformation Measure.count f p =
      deriv (fun q ↦ f q true) p ^ 2 / f p true + deriv (fun q ↦ f q false) p ^ 2 / f p false := by
  simp only [fisherInformation, integral_count, Fintype.sum_bool]

-- Compute the score's information for `H ≥ 1` and `0 < p < 1`; one part is the case `H = 1`.
private theorem fisherInformation_allOrNothing {H : ℕ} (hH : 1 ≤ H) {p : ℝ} (hp : 0 < p)
    (hp' : p < 1) : fisherInformation Measure.count (allOrNothingDensity H) p =
      (H * p ^ (H - 1)) ^ 2 / (p ^ H * (1 - p ^ H)) := by
  have h : 1 - p ^ H ≠ 0 := (sub_pos.2 (pow_lt_one₀ hp.le hp' (by omega))).ne'
  simp only [fisherInformation_bool, allOrNothingDensity, ↓reduceIte, Bool.false_eq_true,
    deriv_const_sub, (hasDerivAt_pow H p).deriv]
  field_simp
  ring

-- The information of one part is `1 / (p (1 - p))`.
private theorem fisherInformation_part {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    fisherInformation Measure.count partDensity p = 1 / (p * (1 - p)) := by
  have h : partDensity = allOrNothingDensity 1 := by
    funext q b; simp [partDensity, allOrNothingDensity]
  rw [h, fisherInformation_allOrNothing le_rfl hp hp']
  simp

-- The law of one part is a probability law.
private theorem isProbabilityMeasure_part {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    IsProbabilityMeasure (lawOf Measure.count partDensity p) := by
  constructor
  rw [lawOf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    tsum_fintype, Fintype.sum_bool]
  simp [partDensity, ← ENNReal.ofReal_add hp.le (sub_nonneg.2 hp'.le)]

-- The mass of a point under the law of one part.
private theorem lawOf_part_real {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) :
    (lawOf Measure.count partDensity p).real {b} = partDensity p b := by
  rw [measureReal_def, lawOf, withDensity_apply _ (measurableSet_singleton b),
    Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac]
  refine ENNReal.toReal_ofReal ?_
  cases b <;> simp only [partDensity, ↓reduceIte, Bool.false_eq_true] <;> linarith

-- The score of one part.
private theorem score_part {p : ℝ} (hp' : p < 1) (b : Bool) :
    MathlibExt.Probability.Statistics.MLEAsymptoticNormality.score partDensity p b =
      if b then p⁻¹ else -(1 - p)⁻¹ := by
  cases b
  · have h : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - p)) p :=
      ((hasDerivAt_id p).const_sub 1).log (sub_pos.2 hp').ne'
    simp [MathlibExt.Probability.Statistics.MLEAsymptoticNormality.score, partDensity, h.deriv,
      neg_div]
  · simp [MathlibExt.Probability.Statistics.MLEAsymptoticNormality.score, partDensity]

-- The share for `H = m + 1` parts.
private theorem informationShare_succ (m : ℕ) (p : ℝ) :
    informationShare (m + 1) p = (m + 1 : ℕ) * p ^ m / ∑ j ∈ Finset.range (m + 1), p ^ j := by
  simp only [informationShare, Nat.add_sub_cancel]

/-- **For $H \ge 1$ independent parts, each right with probability $0 < p < 1$, the Fisher
information on $p$ of the all-or-nothing score is $(H p^{H-1})^2/(p^H(1 - p^H))$, that of the $H$
separate parts is $H/(p(1 - p))$, and the first is the share $H p^{H-1}/(1 + p + \dots + p^{H-1})$
of the second.** The Fisher information about $p$, at $p$, of a family of densities $f_q$ with
respect to a measure $\nu$ is $\int (\partial_q f_q(x))^2 / f_q(x)\, d\nu(x)$ at $q = p$. Let
$H \ge 1$ and $0 < p < 1$; let the score have the density $p^H$ at right and $1 - p^H$ at wrong with
respect to the counting measure, and let the parts have the density $\prod_{k=1}^H r(x_k)$, with
$r(\text{right}) = p$ and $r(\text{wrong}) = 1 - p$, with respect to the product of the counting
measures. Then:

1. the information of the score is $(H p^{H-1})^2/(p^H(1 - p^H))$;
2. the information of the parts is $H/(p(1 - p))$;
3. the quotient of the first by the second is $H p^{H-1}/(1 + p + \dots + p^{H-1})$.

Source: derived here, except that the information of the $H$ parts is $H$ times that of one part: H.
Cramér, *Mathematical Methods of Statistics* (1946), ch. 32 (not read; unverified); C. R. Rao,
"Information and the accuracy attainable in the estimation of statistical parameters", Bull.
Calcutta Math. Soc. 37 (1945) 81–91 (not read; unverified); E. L. Lehmann and G. Casella, *Theory of
Point Estimation*, 2nd ed. (1998), ch. 2 (not read; unverified). -/
theorem all_or_nothing_information {H : ℕ} (hH : 1 ≤ H) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    fisherInformation Measure.count (allOrNothingDensity H) p =
      (H * p ^ (H - 1)) ^ 2 / (p ^ H * (1 - p ^ H)) ∧
    fisherInformation (Measure.pi fun _ : Fin H ↦ Measure.count) (partsDensity H) p =
      H / (p * (1 - p)) ∧
    fisherInformation Measure.count (allOrNothingDensity H) p /
      fisherInformation (Measure.pi fun _ : Fin H ↦ Measure.count) (partsDensity H) p =
      informationShare H p := by
  have hP : fisherInformation (Measure.pi fun _ : Fin H ↦ Measure.count) (partsDensity H) p =
      H / (p * (1 - p)) := by
    have hnorm := isProbabilityMeasure_part hp hp'
    have hmean : ∫ x, MathlibExt.Probability.Statistics.MLEAsymptoticNormality.score
        partDensity p x ∂lawOf Measure.count partDensity p = 0 := by
      rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool, lawOf_part_real hp.le hp'.le,
        lawOf_part_real hp.le hp'.le, score_part hp', score_part hp']
      simp [partDensity, hp.ne', (sub_pos.2 hp').ne']
    have hpos : ∀ b, 0 < partDensity p b := by
      intro b
      cases b <;> simp [partDensity, hp, hp']
    have hdiff : ∀ b, DifferentiableAt ℝ (fun t ↦ partDensity t b) p := by
      intro b
      cases b
      · exact differentiableAt_id.const_sub 1
      · exact differentiableAt_id
    refine (MathlibExt.Probability.Statistics.FisherInformation.fisherInformation_iid H
      (ν := Measure.count) hpos Measurable.of_discrete hdiff hnorm hmean
      Integrable.of_finite Integrable.of_finite).trans ?_
    rw [fisherInformation_part hp hp', mul_one_div]
  have hA := fisherInformation_allOrNothing hH hp hp'
  refine ⟨hA, hP, ?_⟩
  rw [hA, hP]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hH
  have hS := geom_sum_pos hp.le (Nat.succ_ne_zero m)
  have h1p : 0 < 1 - p := sub_pos.2 hp'
  rw [← geom_sum_mul_neg, informationShare_succ, Nat.add_sub_cancel, pow_succ p m]
  field_simp

/-! ### The share kept -/

-- The sum `1 + p + ⋯ + p ^ m` is at least `1` for `p ≥ 0`.
private theorem one_le_geom {p : ℝ} (hp : 0 ≤ p) (m : ℕ) :
    1 ≤ ∑ j ∈ Finset.range (m + 1), p ^ j := by
  rw [Finset.sum_range_succ', pow_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ pow_nonneg hp _)

/-- **The share $S_H(p) = H p^{H-1}/(1 + p + \dots + p^{H-1})$ is $1$ for $H = 1$; for $H \ge 1$ and
$0 < p < 1$ it is positive and strictly larger than $S_{H+1}(p)$; for $H \ge 2$ it is below $1$ when
$0 \le p < 1$ and strictly increasing in $p$ on $[0, 1]$; for $H \ge 1$ it tends to $1$ as
$p \to 1$; and for $0 \le p < 1$ it tends to $0$ as $H \to \infty$.** With $S_H(p)$ as above:

1. $S_1(p) = 1$ for every real $p$;
2. for $H \ge 1$ and $0 < p < 1$, $0 < S_H(p)$ and $S_{H+1}(p) < S_H(p)$;
3. for $H \ge 2$ and $0 \le p < 1$, $S_H(p) < 1$;
4. for $H \ge 2$, $p \mapsto S_H(p)$ is strictly increasing on $[0, 1]$;
5. for $H \ge 1$, $S_H(p) \to 1$ as $p \to 1$;
6. for $0 \le p < 1$, $S_H(p) \to 0$ as $H \to \infty$.

Source: derived here. -/
theorem informationShare_properties :
    (∀ p, informationShare 1 p = 1) ∧
    (∀ {H : ℕ} {p : ℝ}, 1 ≤ H → 0 < p → p < 1 →
      0 < informationShare H p ∧ informationShare (H + 1) p < informationShare H p) ∧
    (∀ {H : ℕ} {p : ℝ}, 2 ≤ H → 0 ≤ p → p < 1 → informationShare H p < 1) ∧
    (∀ {H : ℕ}, 2 ≤ H → StrictMonoOn (informationShare H) (Set.Icc 0 1)) ∧
    (∀ {H : ℕ}, 1 ≤ H → Tendsto (informationShare H) (𝓝 1) (𝓝 1)) ∧
    ∀ {p : ℝ}, 0 ≤ p → p < 1 → Tendsto (fun H : ℕ ↦ informationShare H p) atTop (𝓝 0) := by
  refine ⟨fun p ↦ by simp [informationShare], fun {H p} hH hp hp' ↦ ?_,
    fun {H p} hH hp hp' ↦ ?_, fun {H} hH ↦ ?_, fun {H} hH ↦ ?_, fun {p} hp hp' ↦ ?_⟩
  · -- positivity, and the decrease in the number of parts from the parity fraction
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hH
    refine ⟨?_, ?_⟩
    · rw [informationShare_succ]
      exact div_pos (by positivity) (one_pos.trans_le (one_le_geom hp.le m))
    · have hsp : 0 < √p := Real.sqrt_pos.2 hp
      have hsp1 : √p < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hp')
      have h := (InformationTheory.parity_block_fisher_loss ((1 - √p) / 2)
        ⟨by linarith, by linarith⟩).2.2.2 m
      rw [show 1 - 2 * ((1 - √p) / 2) = √p by ring, Real.sq_sqrt hp.le] at h
      rw [informationShare_succ, informationShare_succ]
      exact h.2.2 (Or.inl fun h' ↦ by linarith)
  · -- below one: every term of the sum is at least the last one, the first one more
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hH)
    rw [informationShare_succ, div_lt_one (one_pos.trans_le (one_le_geom hp m))]
    have hlt : ∑ j ∈ Finset.range (m + 1), p ^ m < ∑ j ∈ Finset.range (m + 1), p ^ j :=
      Finset.sum_lt_sum
        (fun j hj ↦ pow_le_pow_of_le_one hp hp'.le (Finset.mem_range_succ_iff.1 hj))
        ⟨0, by simp, by simpa using pow_lt_one₀ hp hp' (by omega)⟩
    simpa using hlt
  · -- increasing: compare the two cross products term by term
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hH)
    intro a ⟨ha0, _⟩ b _ hab
    have hb0 : 0 < b := ha0.trans_lt hab
    rw [informationShare_succ, informationShare_succ,
      div_lt_div_iff₀ (one_pos.trans_le (one_le_geom ha0 m))
        (one_pos.trans_le (one_le_geom hb0.le m)), mul_assoc, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨0, by simp, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hj)
      calc a ^ (j + k) * b ^ j = (a * b) ^ j * a ^ k := by ring
        _ ≤ (a * b) ^ j * b ^ k := by gcongr
        _ = b ^ (j + k) * a ^ j := by ring
    · simpa using pow_lt_pow_left₀ hab ha0 (by omega)
  · -- continuity at `1`, where the share is `1`
    have hH0 : (H : ℝ) ≠ 0 := by positivity
    have hcont : ContinuousAt (informationShare H) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hH0)
    simpa [ContinuousAt, informationShare, hH0] using hcont
  · -- `0 ≤ share ≤ (m + 1) p ^ m → 0`
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have hlim : Tendsto (fun m : ℕ ↦ (m + 1 : ℕ) * p ^ m) atTop (𝓝 0) := by
      simpa [add_mul] using (tendsto_self_mul_const_pow_of_lt_one hp hp').add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hp hp')
    refine squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_) hlim <;> rw [informationShare_succ]
    · exact div_nonneg (by positivity) (zero_le_one.trans (one_le_geom hp m))
    · exact div_le_self (by positivity) (one_le_geom hp m)

/-! ### Numbers -/

/-- **For $H = 100$ parts, the score $p^{100}$ goes from $1/100$ to $99/100$ while $p$ goes from a
point between $0.9549$ and $0.955$ to a point between $0.9998$ and $0.9999$, and the share
$S_{100}(p) = 100 p^{99}/(1 + p + \dots + p^{99})$ lies between $0.031$ and $0.032$ at $p = 0.95$
and between $0.58$ and $0.59$ at $p = 0.99$.** Then:

1. $0.9549 < (1/100)^{1/100} < 0.955$;
2. $0.9998 < (99/100)^{1/100} < 0.9999$;
3. $0.031 < S_{100}(0.95) < 0.032$;
4. $0.58 < S_{100}(0.99) < 0.59$.

Source: derived here. -/
theorem all_or_nothing_examples :
    (0.9549 : ℝ) < (1 / 100 : ℝ) ^ (100 : ℝ)⁻¹ ∧ (1 / 100 : ℝ) ^ (100 : ℝ)⁻¹ < 0.955 ∧
    (0.9998 : ℝ) < (99 / 100 : ℝ) ^ (100 : ℝ)⁻¹ ∧ (99 / 100 : ℝ) ^ (100 : ℝ)⁻¹ < 0.9999 ∧
    (0.031 : ℝ) < informationShare 100 0.95 ∧ informationShare 100 0.95 < 0.032 ∧
    (0.58 : ℝ) < informationShare 100 0.99 ∧ informationShare 100 0.99 < 0.59 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.lt_rpow_inv_iff_of_pos, Real.rpow_ofNat] <;> norm_num
  · rw [Real.rpow_inv_lt_iff_of_pos, Real.rpow_ofNat] <;> norm_num
  · rw [Real.lt_rpow_inv_iff_of_pos, Real.rpow_ofNat] <;> norm_num
  · rw [Real.rpow_inv_lt_iff_of_pos, Real.rpow_ofNat] <;> norm_num
  all_goals rw [informationShare, geom_sum_eq (by norm_num)]; norm_num

end MathlibExt.Probability.Statistics.AllOrNothingScore
