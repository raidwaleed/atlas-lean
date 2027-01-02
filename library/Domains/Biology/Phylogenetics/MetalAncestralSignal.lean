/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.JukesCantor
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
**Ancestral contributions to corrected multilocus distances.** For two lineages in one
population write $a=8\mu/3$. During time $s$ the chance of no merger is $e^{-s}$ and the
Jukes–Cantor signal along their two branches is $e^{-as}$. Keeping the attenuation above
the population separate allows different populations to have different mutation rates.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3.
-/

@[expose] public noncomputable section

open Real
open MathlibExt.Biology.Phylogenetics.JukesCantor
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting (tavareProb)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (tavareProb_two_two)

namespace Domains.Biology.Phylogenetics.MetalAncestralSignal

/-- **Signal across one ancestral population.** For $a=8\mu/3$, a branch of duration $t$
and continuation signal $q$, the signal is
$Q(a,t,q)=\int_0^t e^{-s}e^{-as}\,ds+e^{-t}e^{-at}q$.
The integral counts mergers on the branch; the last term counts survival to its parent.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; branchwise conditioning. -/
def branchSignal (a t q : ℝ) : ℝ :=
  (∫ s in 0..t, exp (-s) * exp (-(a * s))) + tavareProb 2 2 t * exp (-(a * t)) * q

/-- **Closed form for the ancestral signal.** Put $v=e^{-(1+a)t}$. Integrating the
within-branch merger density gives $Q(a,t,q)=(1-v)/(1+a)+vq$ for $a\ge0$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; evaluated here. -/
theorem branchSignal_eq {a : ℝ} (ha : 0 ≤ a) (t q : ℝ) :
    branchSignal a t q = (1 - exp (-(1 + a) * t)) / (1 + a) + exp (-(1 + a) * t) * q := by
  have hform (s : ℝ) : exp (-s) * exp (-(a * s)) = exp (-(1 + a) * s) := by
    rw [← exp_add]
    congr 1
    ring
  delta branchSignal
  simp only [tavareProb_two_two, hform]
  rw [intervalIntegral.integral_comp_mul_left exp (by linarith : -(1 + a) ≠ 0), integral_exp]
  simp only [mul_zero, exp_zero, smul_eq_mul]
  field_simp
  ring

/-- **Bounds propagate from parent to child.** If every scaled rate is at least $b\ge0$
and $0<q\le 1/(1+b)$, then $0<Q(a,t,q)\le1/(1+b)$ when $a\ge b$ and $t\ge0$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3; bound for the branchwise recursion derived here. -/
theorem branchSignal_bounds {a b t q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ht : 0 ≤ t)
    (hq : 0 < q) (hu : q ≤ 1 / (1 + b)) :
    0 < branchSignal a t q ∧ branchSignal a t q ≤ 1 / (1 + b) := by
  have ha := hb.trans hba
  have hv := exp_pos (-(1 + a) * t)
  have hv' : exp (-(1 + a) * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  rw [branchSignal_eq ha, div_eq_mul_one_div (1 - _)]
  constructor
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv') (by positivity))
      (mul_pos hv hq)
  · have hrecip := one_div_le_one_div_of_le (show 0 < 1 + b by positivity)
      (show 1 + b ≤ 1 + a by linarith)
    calc
      _ ≤ (1 - exp (-(1 + a) * t)) * (1 / (1 + b)) + exp (-(1 + a) * t) * (1 / (1 + b)) :=
        add_le_add (mul_le_mul_of_nonneg_left hrecip (sub_nonneg.mpr hv'))
          (mul_le_mul_of_nonneg_left hu hv.le)
      _ = _ := by ring

private theorem branchSignal_scaled {a : ℝ} (ha : 0 ≤ a) (t q : ℝ) :
    exp (a * t) * branchSignal a t q =
      (exp (a * t) - exp (-t)) / (1 + a) + exp (-t) * q := by
  have hexp : exp (a * t) * exp (-(1 + a) * t) = exp (-t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [branchSignal_eq ha, mul_add, ← mul_div_assoc, mul_sub, mul_one, ← mul_assoc, hexp]

private theorem branchSignal_ratio_gt {a b t q : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t)
    (hu : q ≤ 1 / (1 + b)) :
    (1 + b * (1 - exp (-t))) * q < exp (a * t) * branchSignal a t q := by
  have hsurv : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hmass := (le_div_iff₀ (by positivity : 0 < 1 + b)).mp hu
  have hstop : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
  have hstrict := add_one_lt_exp (mul_pos ha ht).ne'
  have hintegral : 1 - exp (-t) < (exp (a * t) - exp (-t)) / (1 + a) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hstop ha.le]
  rw [branchSignal_scaled ha.le]
  nlinarith [mul_le_mul_of_nonneg_right hmass hsurv]

/-- **Internal-edge contribution to the quartet gap.** For $a=8\mu/3$, $b=8\mu_L/3$,
$t\ge f>0$ and an ancestral signal $0<q\le1/(1+b)$, twice the corrected edge length is
$\frac34(at+\log Q(a,t,q)-\log q)$. It exceeds $\frac34\log(1+b(1-e^{-f}))$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3. -/
theorem branchSignal_log_gap {a b t f q : ℝ} (hb : 0 < b) (hba : b ≤ a) (hf : 0 < f)
    (hft : f ≤ t) (hq : 0 < q) (hu : q ≤ 1 / (1 + b)) :
    3 / 4 * log (1 + b * (1 - exp (-f))) < 3 / 4 * (a * t + log (branchSignal a t q) - log q) := by
  have ht := hf.trans_le hft
  have hbranch := (branchSignal_bounds hb.le hba ht.le hq hu).1
  have hfexp : 0 ≤ 1 - exp (-f) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have htmono : 1 - exp (-f) ≤ 1 - exp (-t) := by
    linarith [exp_le_exp.mpr (neg_le_neg hft)]
  have hfac : 0 < 1 + b * (1 - exp (-f)) := by positivity
  have hratio : (1 + b * (1 - exp (-f))) * q < exp (a * t) * branchSignal a t q := by
    refine lt_of_le_of_lt ?_ (branchSignal_ratio_gt (hb.trans_le hba) hb.le ht hu)
    gcongr
  have hlog := log_lt_log (mul_pos hfac hq) hratio
  rw [log_mul hfac.ne' hq.ne', log_mul (exp_ne_zero _) hbranch.ne', log_exp] at hlog
  linarith

/-- **Jukes–Cantor correction with ancestral signal.** If the deterministic part of the
pair path contributes $s$ expected substitutions and the ancestral attenuation is $q>0$,
correcting $\tfrac34(1-e^{-4s/3}q)$ yields $s-\tfrac34\log q$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 3. -/
theorem corrected_pair {q : ℝ} (hq : 0 < q) (s : ℝ) :
    jcDistance (3 / 4 * (1 - exp (-4 * s / 3) * q)) = s - 3 / 4 * log q := by
  change -(3 / 4 : ℝ) * log (1 - 4 / 3 * (3 / 4 * (1 - exp (-4 * s / 3) * q))) = _
  rw [show 1 - 4 / 3 * (3 / 4 * (1 - exp (-4 * s / 3) * q)) = exp (-4 * s / 3) * q by ring,
    log_mul (exp_ne_zero _) hq.ne', log_exp]
  ring

private theorem log_ratio_sandwich {x y z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h₁ : x / (1 + z) < y) (h₂ : y < x * (1 + z)) :
    0 < y ∧ |log y - log x| < z := by
  have hbase : 0 < 1 + z := by positivity
  have hy := (div_pos hx hbase).trans h₁
  have hlow := log_lt_log (div_pos hx hbase) h₁
  have hhigh := log_lt_log hy h₂
  have hlog := log_le_sub_one_of_pos hbase
  rw [log_div hx.ne' hbase.ne'] at hlow
  rw [log_mul hx.ne' hbase.ne'] at hhigh
  exact ⟨hy, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Positive logarithm arguments on the sampling event.** Suppose the population signal
$1-4p/3$ is at least $b>0$. If $|p'-p|<3b\alpha/(8(3+\alpha))$ with $\alpha>0$, then
$1-4p'/3>0$ and the Jukes–Cantor corrections differ by less than $\alpha/4$. No meaning is
assigned to a saturated empirical distance outside this event.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 4. -/
theorem corrected_pair_stability {p p' b α : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hfloor : b ≤ 1 - 4 / 3 * p) (herror : |p' - p| < 3 * b * α / (8 * (3 + α))) :
    0 < 1 - 4 / 3 * p' ∧ |jcDistance p' - jcDistance p| < α / 4 := by
  have hlow := (neg_lt_neg (abs_lt.mp herror).1)
  rw [neg_neg] at hlow
  have hden : 0 < 8 * (3 + α) := by positivity
  have hleft := (lt_div_iff₀ hden).mp (abs_lt.mp herror).2
  have hright := (lt_div_iff₀ hden).mp hlow
  have h₁ : (1 - 4 / 3 * p) / (1 + α / 3) < 1 - 4 / 3 * p' := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hfloor hα.le, mul_pos hb hα]
  have h₂ : 1 - 4 / 3 * p' < (1 - 4 / 3 * p) * (1 + α / 3) := by
    by_cases hp' : p ≤ p'
    · nlinarith [mul_pos (hb.trans_le hfloor) hα]
    · nlinarith [mul_le_mul_of_nonneg_right hfloor hα.le,
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hp')) hα.le, mul_pos hb hα]
  obtain ⟨hpos, hlog⟩ := log_ratio_sandwich (hb.trans_le hfloor) (by positivity) h₁ h₂
  refine ⟨hpos, ?_⟩
  change |-(3 / 4 : ℝ) * log (1 - 4 / 3 * p') - -(3 / 4 : ℝ) * log (1 - 4 / 3 * p)| < _
  rw [← mul_sub, abs_mul, abs_of_nonpos (by norm_num : -(3 / 4 : ℝ) ≤ 0)]
  linarith

private theorem branchSignal_derivative {a : ℝ} (ha : 0 ≤ a) (q t : ℝ) :
    HasDerivAt (fun s ↦ branchSignal a s q) (1 - (1 + a) * branchSignal a t q) t := by
  have he := ((hasDerivAt_id t).const_mul (-(1 + a))).exp
  have hD := ((he.const_sub 1).div_const (1 + a)).add (he.mul_const q)
  simp only [branchSignal_eq ha]
  convert hD using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp [show 1 + a ≠ 0 by positivity]
    ring

/-- **First event with two marked lineages.** Write $C=\binom{k}{2}$ for the rate of the
first merger among $k\ge2$ surviving lineages. One merger joins the marked pair and the
other $C-1$ retain two distinct marked ancestors. The elapsed-time factor $e^{-as}$ occurs
in both terms. For $Q(t)=Q(a,t,q)$, the first-event integral is exactly
$Q(t)=e^{-(C+a)t}q+\int_0^t e^{-(C+a)s}[1+(C-1)Q(t-s)]\,ds$.
The identity extends algebraically to any real $C$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; first-event derivation of the two-lineage signal. -/
theorem branchSignal_first_event {a : ℝ} (ha : 0 ≤ a) (C t q : ℝ) :
    (∫ s in 0..t, exp (-(C + a) * s) * (1 + (C - 1) * branchSignal a (t - s) q)) +
      exp (-(C + a) * t) * q = branchSignal a t q := by
  have hd (s : ℝ) : HasDerivAt (fun v ↦ -(exp (-(C + a) * v) * branchSignal a (t - v) q))
      (exp (-(C + a) * s) * (1 + (C - 1) * branchSignal a (t - s) q)) s := by
    have he := ((hasDerivAt_id s).const_mul (-(C + a))).exp
    have hQ := (branchSignal_derivative ha q (t - s)).comp s ((hasDerivAt_id s).const_sub t)
    convert (he.mul hQ).neg using 1
    · rfl
    · simp only [Function.comp_apply, id_eq, mul_one]
      ring
  have hcont : Continuous (fun s ↦ exp (-(C + a) * s) *
      (1 + (C - 1) * branchSignal a (t - s) q)) := by
    simp only [branchSignal_eq ha]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hcont.intervalIntegrable 0 t)]
  have hzero : branchSignal a 0 q = q := by simp [branchSignal_eq ha]
  simp only [sub_self, hzero, mul_zero, exp_zero, sub_zero, one_mul]
  ring

end Domains.Biology.Phylogenetics.MetalAncestralSignal
