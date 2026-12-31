/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import MathlibExt.Analysis.Complex.SeveralVariables.Germ.ConvergentSeries

/-!
# A Taylor majorant on a cone

Let `A` be a homogeneous polynomial of degree `α` in `d` complex variables without zeros in a
closed set `K` except possibly `0`, where `K` is stable under scaling by nonnegative real numbers.
Let `R` be holomorphic near `0` with Taylor coefficients that vanish up to the total degree `α`.
For `d ≥ 1` and `A ≠ 0` the theorem gives an `ε > 0` such that the Taylor series converges
absolutely to `R(x)` for `‖x‖ < ε`, and such that for `x ∈ K` with `0 < ‖x‖ < ε` the sum of the
absolute values of its terms is at most half of `|A(x)|`.

The Taylor coefficients `b m` of `R` satisfy a Cauchy bound, so the numbers `|b m| * δ ^ |m|` are
summable for some `δ > 0`. All nonzero terms have total degree `|m| ≥ α + 1`. Hence for `‖x‖ < δ`
the sum of the absolute values of the terms is at most a constant times `‖x‖ ^ (α + 1)`. For
nonzero `x ∈ K`, compactness of the unit slice and homogeneity give `|A(x)| ≥ c * ‖x‖ ^ α` for a
fixed `c > 0`. Thus the ratio of the absolute majorant to `|A(x)|` is at most `1 / 2` for
sufficiently small nonzero `x ∈ K`.

The proof does not need positive dimension or the separate assumption that `A` is not the zero
polynomial. It uses nonvanishing on nonzero points of `K` only; if there are none the relative
estimates are vacuous.
-/

namespace MathlibExt.SeveralComplexVariables

open scoped Topology

/-- For `0 ≤ q < 1` the sum of `q ^ |m|` over all multi-indices `m` in `d` variables converges. -/
private theorem summable_pow_degree {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Summable fun m : Fin d →₀ ℕ => q ^ m.degree := by
  classical
  refine summable_of_sum_le (c := ((1 - q)⁻¹) ^ d) (fun m => pow_nonneg hq _) fun u => ?_
  obtain ⟨N, hN⟩ : ∃ N, ∀ m ∈ u, ∀ i, m i < N := by
    refine ⟨(u.sup fun m => m.degree) + 1, fun m hm i => Nat.lt_succ_of_le ?_⟩
    exact (Finsupp.le_degree i m).trans (Finset.le_sup (f := fun m => m.degree) hm)
  calc ∑ m ∈ u, q ^ m.degree
      = ∑ m ∈ u.image fun (m : Fin d →₀ ℕ) (i : Fin d) => m i, ∏ i, q ^ m i := by
        rw [Finset.sum_image fun _ _ _ _ h => Finsupp.ext (congrFun h)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ ∑ m ∈ Fintype.piFinset fun _ : Fin d => Finset.range N, ∏ i, q ^ m i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun m _ _ =>
          Finset.prod_nonneg fun i _ => pow_nonneg hq _
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
        exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (hN m hm i)
    _ = ∏ _i : Fin d, ∑ k ∈ Finset.range N, q ^ k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _i : Fin d, (1 - q)⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hq _)
          fun _ _ => ?_
        rw [← tsum_geometric_of_lt_one hq hq']
        exact (summable_geometric_of_lt_one hq hq').sum_le_tsum _ fun _ _ => pow_nonneg hq _
    _ = ((1 - q)⁻¹) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem norm_monomial_le {d : ℕ} (x : Fin d → ℂ) (m : Fin d →₀ ℕ) :
    ‖m.prod fun i k => x i ^ k‖ ≤ ‖x‖ ^ m.degree := by
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, norm_prod, Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

/-- If `R` is analytic at `0`, its Taylor coefficients at `0`, with the weights `δ ^ |m|`, are
absolutely summable for some `δ > 0`, and for `x` near `0` the sum of the Taylor series over all
multi-indices is `R x`. -/
private theorem exists_summable {d : ℕ} {R : (Fin d → ℂ) → ℂ} (hR : AnalyticAt ℂ R 0) :
    ∃ δ : ℝ, 0 < δ ∧ Summable (fun m => ‖taylorCoeff R m‖ * δ ^ m.degree) ∧
      ∀ x, ‖x‖ < δ → HasSum (fun m => taylorCoeff R m * m.prod fun i k => x i ^ k) (R x) := by
  obtain ⟨C, r, hr, hC⟩ := hasCauchyBound_taylorSeries hR
  obtain ⟨η, hη, hsum⟩ := Metric.eventually_nhds_iff.1 (eventually_hasSum_taylorCoeff hR)
  have hs {δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r / 2) :
      Summable fun m => ‖taylorCoeff R m‖ * δ ^ m.degree := by
    refine ((summable_pow_degree (d := d) (q := 1 / 2) (by norm_num) (by norm_num)).mul_left
      C).of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hδ _)) fun m => ?_
    calc ‖taylorCoeff R m‖ * δ ^ m.degree ≤ ‖taylorCoeff R m‖ * (r / 2) ^ m.degree := by gcongr
      _ = ‖taylorCoeff R m‖ * r ^ m.degree * (1 / 2) ^ m.degree := by
          rw [mul_assoc, ← mul_pow, mul_one_div]
      _ ≤ C * (1 / 2) ^ m.degree := by
          gcongr
          simpa only [coeff_taylorSeries] using hC m
  refine ⟨min η (r / 2), lt_min hη (half_pos hr),
    hs (lt_min hη (half_pos hr)).le (min_le_right _ _), fun x hx => ?_⟩
  have hx₁ : dist x 0 < η := by
    rw [dist_zero_right]
    exact hx.trans_le (min_le_left _ _)
  have hx₂ : ‖x‖ ≤ r / 2 := (hx.trans_le (min_le_right _ _)).le
  have h₁ : Summable fun m => taylorCoeff R m * m.prod fun i k => x i ^ k := by
    refine Summable.of_norm_bounded (hs (norm_nonneg x) hx₂) fun m => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_monomial_le x m) (norm_nonneg _)
  have h₂ := h₁.hasSum.tsum_fiberwise fun m : Fin d →₀ ℕ => m.degree
  have h₃ (k : ℕ) : ∑' m : (fun m : Fin d →₀ ℕ => m.degree) ⁻¹' {k},
      (taylorCoeff R m * m.1.prod fun i k => x i ^ k) =
        ∑ m ∈ Finset.univ.image (exponentOf (n := d) (k := k)),
          taylorCoeff R m * m.prod fun i v => x i ^ v := by
    have h : ((Finset.univ.image (exponentOf (n := d) (k := k)) : Finset (Fin d →₀ ℕ)) :
        Set (Fin d →₀ ℕ)) = (fun m : Fin d →₀ ℕ => m.degree) ⁻¹' {k} := by
      ext m
      rw [Finset.mem_coe, Finset.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, -, rfl⟩
        exact degree_exponentOf j
      · rintro rfl
        obtain ⟨j, hj⟩ := exists_exponentOf_eq m
        exact ⟨j, Finset.mem_univ j, hj⟩
    rw [← h]
    exact Finset.tsum_subtype' _ fun m => taylorCoeff R m * m.prod fun i v => x i ^ v
  simp_rw [h₃] at h₂
  exact h₂.unique (hsum hx₁) ▸ h₁.hasSum

/-- On a closed set `K` stable under scaling by nonnegative reals, if a homogeneous polynomial `A`
of degree `α` does not vanish on the nonzero points of `K`, then `‖A(x)‖ ≥ c * ‖x‖ ^ α` there for
some `c > 0`. -/
private theorem exists_lower_bound {d α : ℕ} {A : MvPolynomial (Fin d) ℂ}
    (hhom : A.IsHomogeneous α) {K : Set (Fin d → ℂ)} (hclosed : IsClosed K)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K)
    (hne : ∀ x ∈ K, x ≠ 0 → MvPolynomial.eval x A ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, x ≠ 0 → c * ‖x‖ ^ α ≤ ‖MvPolynomial.eval x A‖ := by
  have hscale (x : Fin d → ℂ) (t : ℝ) :
      ‖MvPolynomial.eval (t • x) A‖ = |t| ^ α * ‖MvPolynomial.eval x A‖ := by
    have h : t • x = (t : ℂ) • x := by
      funext i
      simp
    rw [h, hhom.eval_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hcomp : IsCompact (K ∩ Metric.sphere 0 1) := (isCompact_sphere 0 1).inter_left hclosed
  have hcont : ContinuousOn (fun x : Fin d → ℂ => ‖MvPolynomial.eval x A‖)
      (K ∩ Metric.sphere 0 1) := (MvPolynomial.continuous_eval A).norm.continuousOn
  have hunit {x : Fin d → ℂ} (hx : x ∈ K) (hx₀ : x ≠ 0) :
      ‖x‖⁻¹ • x ∈ K ∩ Metric.sphere 0 1 := by
    refine ⟨hcone _ (inv_nonneg.2 (norm_nonneg x)) x hx, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx₀)]
  rcases (K ∩ Metric.sphere 0 1).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx hx₀ => absurd (hunit hx hx₀) (h ▸ Set.notMem_empty _)⟩
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn h hcont
  have hy₀ : y ≠ 0 := by
    rintro rfl
    simpa using hy.2
  refine ⟨_, norm_pos_iff.2 (hne y hy.1 hy₀), fun x hx hx₀ => ?_⟩
  have h₁ := isMinOn_iff.1 hmin _ (hunit hx hx₀)
  have h₂ := norm_pos_iff.2 hx₀
  rw [hscale, abs_of_pos (inv_pos.2 h₂), inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos h₂ α)] at h₁
  exact h₁

/-- **Taylor majorant relative to a homogeneous polynomial.** Let $d \ge 1$ and $\alpha \ge 0$
be integers. Suppose $A$ is a nonzero homogeneous polynomial of degree $\alpha$ on $\mathbb C^d$.
Let $K$ be closed and stable under scaling by nonnegative real numbers, with $A(x) \ne 0$ at
all nonzero points of $K$. Let $R$ be holomorphic near zero and write $b_m$ for its Taylor
coefficients there. Assume $b_m = 0$ for $|m| \le \alpha$, where $|m|$ is the total degree.

There is an $\varepsilon > 0$ such that for $\|x\|_\infty < \varepsilon$ the series
$\sum_{|m| \ge \alpha+1} b_m x^m$ sums absolutely to $R(x)$. If also $x \in K$ and
$\|x\|_\infty > 0$, then
$$\sum_{|m| \ge \alpha+1} \frac{|b_m x^m|}{|A(x)|} \le \tfrac12, \qquad
  |R(x)/A(x)| \le \tfrac12, \qquad A(x)+R(x) \ne 0.$$

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(expanded second edition, proof of Lemma 11.36, authors' PDF p. 380)][pemantle2024acsv].
The proof uses local absolute convergence and gives the majorant estimate; it does not prove
local absolute convergence or state the separate triangle inequality bound on $|R(x)/A(x)|$. -/
public theorem exists_taylor_majorant_le_half_on_cone
    {d α : ℕ} (hd : 1 ≤ d) (A : MvPolynomial (Fin d) ℂ) (hA : A ≠ 0)
    (hhom : A.IsHomogeneous α) (K : Set (Fin d → ℂ)) (hclosed : IsClosed K)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K)
    (hne : ∀ x ∈ K, x ≠ 0 → MvPolynomial.eval x A ≠ 0)
    (R : (Fin d → ℂ) → ℂ) (hR : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ R x)
    (horder : ∀ m : Fin d →₀ ℕ, m.degree ≤ α → taylorCoeff R m = 0) :
    let term (x : Fin d → ℂ) (m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree}) :=
      taylorCoeff R m.val * m.val.prod fun i k => x i ^ k
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin d → ℂ, ‖x‖ < ε →
      HasSum (term x) (R x) ∧ Summable (fun m => ‖term x m‖) ∧
      (x ∈ K → 0 < ‖x‖ →
        (∑' m, ‖term x m‖ / ‖MvPolynomial.eval x A‖) ≤ 1 / 2 ∧
        ‖R x / MvPolynomial.eval x A‖ ≤ 1 / 2 ∧ MvPolynomial.eval x A + R x ≠ 0) := by
  intro term
  have _ := hd
  have _ := hA
  have hRa : AnalyticAt ℂ R 0 := analyticAt_of_differentiableOn_of_mem_nhds
    (s := {x | DifferentiableAt ℂ R x}) (fun x hx => DifferentiableAt.differentiableWithinAt hx) hR
  obtain ⟨δ, hδ, hS, hsum⟩ := exists_summable hRa
  obtain ⟨c, hc, hlow⟩ := exists_lower_bound hhom hclosed hcone hne
  let B : (Fin d →₀ ℕ) → ℝ := fun m => ‖taylorCoeff R m‖ * δ ^ m.degree
  have hB (m) : 0 ≤ B m := mul_nonneg (norm_nonneg _) (pow_nonneg hδ.le _)
  have hB₀ : 0 ≤ ∑' m, B m := tsum_nonneg hB
  have hBs : Summable fun m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree} => B m.1 := hS.subtype _
  refine ⟨min δ (c * δ ^ (α + 1) / (2 * ((∑' m, B m) + 1))), lt_min hδ (by positivity),
    fun x hx => ?_⟩
  have hx₁ : ‖x‖ < δ := hx.trans_le (min_le_left _ _)
  have hx₂ := hx.trans_le (min_le_right _ _)
  have hterm (m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree}) :
      ‖term x m‖ ≤ B m.1 * (‖x‖ / δ) ^ (α + 1) := by
    calc ‖term x m‖ ≤ ‖taylorCoeff R m.1‖ * ‖x‖ ^ m.1.degree := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_monomial_le x m.1) (norm_nonneg _)
      _ = B m.1 * (‖x‖ / δ) ^ m.1.degree := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hδ.ne']
      _ ≤ B m.1 * (‖x‖ / δ) ^ (α + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (hB _)
          exact pow_le_pow_of_le_one (by positivity) ((div_le_one hδ).2 hx₁.le) m.2
  have hsumm : Summable fun m => ‖term x m‖ :=
    (hBs.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hhas : HasSum (term x) (R x) := by
    refine (hasSum_subtype_iff_of_support_subset (s := {m : Fin d →₀ ℕ | α + 1 ≤ m.degree})
      (f := fun m => taylorCoeff R m * m.prod fun i k => x i ^ k) fun m hm => ?_).2 (hsum x hx₁)
    by_contra h
    refine hm ?_
    change taylorCoeff R m * _ = 0
    rw [horder m (by simpa using h), zero_mul]
  refine ⟨hhas, hsumm, fun hxK hx₀ => ?_⟩
  have hx₀' : x ≠ 0 := norm_pos_iff.1 hx₀
  have hA₀ : 0 < ‖MvPolynomial.eval x A‖ := norm_pos_iff.2 (hne x hxK hx₀')
  have hmaj : ∑' m, ‖term x m‖ ≤ 1 / 2 * ‖MvPolynomial.eval x A‖ := by
    calc ∑' m, ‖term x m‖
        ≤ ∑' m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree}, B m.1 * (‖x‖ / δ) ^ (α + 1) :=
          hsumm.tsum_le_tsum hterm (hBs.mul_right _)
      _ = (∑' m : {m : Fin d →₀ ℕ // α + 1 ≤ m.degree}, B m.1) * (‖x‖ / δ) ^ (α + 1) :=
          tsum_mul_right
      _ ≤ ((∑' m, B m) + 1) * (‖x‖ / δ) ^ (α + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (hS.tsum_subtype_le B {m | α + 1 ≤ m.degree} hB).trans
            (le_add_of_nonneg_right zero_le_one)
      _ = (‖x‖ * (2 * ((∑' m, B m) + 1))) * ‖x‖ ^ α / (2 * δ ^ (α + 1)) := by
          rw [div_pow, pow_succ ‖x‖]
          field_simp
      _ ≤ c * δ ^ (α + 1) * ‖x‖ ^ α / (2 * δ ^ (α + 1)) := by
          have := ((lt_div_iff₀ (by positivity)).1 hx₂).le
          gcongr
      _ = 1 / 2 * (c * ‖x‖ ^ α) := by
          field_simp
      _ ≤ 1 / 2 * ‖MvPolynomial.eval x A‖ :=
          mul_le_mul_of_nonneg_left (hlow x hxK hx₀') (by norm_num)
  have hRle : ‖R x‖ ≤ 1 / 2 * ‖MvPolynomial.eval x A‖ :=
    (hhas.tsum_eq ▸ norm_tsum_le_tsum_norm hsumm).trans hmaj
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [tsum_div_const]
    exact (div_le_iff₀ hA₀).2 hmaj
  · rw [norm_div]
    exact (div_le_iff₀ hA₀).2 hRle
  · have : ‖R x‖ = ‖MvPolynomial.eval x A‖ := by
      rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h]
    linarith

end MathlibExt.SeveralComplexVariables
