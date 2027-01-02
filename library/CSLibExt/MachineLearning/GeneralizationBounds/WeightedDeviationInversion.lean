/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Casewise inversion of a one-sided weighted deviation

For a measure $P$ and fixed sample points $x_1,\ldots,x_n$, write $Pf$ for the integral of $f$ and
$P_nf$ for its sample mean. The integral is zero for a nonintegrable function and the sample mean
is zero for $n=0$. How does a uniform bound on the weighted difference $(r/w(f))(Pf-P_nf)$ control
each unweighted difference?

* `CSLibExt.MachineLearning.GeneralizationBounds.geometricWeight`: the value $r\lambda^k$ for the
  least natural number $k$ with $t\le r\lambda^k$, taking $k=0$ if no such number exists.
* `CSLibExt.MachineLearning.GeneralizationBounds.le_of_weighted_deviation_le`: fix $B,r>0$, $K>1$
  and assume $T(f)\le B Pf$ for every $f$ in the class. Choose $w(f)=\max\{r,T(f)\}$ with $\eta=1$
  or the geometric weight at $T(f)$ with a common $\eta=\lambda>1$. If
  $(r/w(f))(Pf-P_nf)\le r/(\eta BK)$ throughout the class, then $Pf\le P_nf+r/(\eta BK)$ when
  $T(f)\le r$ and $Pf\le K P_nf/(K-1)$ when $T(f)>r$.

**Reading.** Under these hypotheses the bound is additive for $T(f)\le r$ and multiplicative for
$T(f)>r$. Equality $T(f)=r$ belongs to the additive case.

## References

* P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher complexities*, Ann. Statist.
  33(4) (2005), 1497–1537, <https://doi.org/10.1214/009053605000000282>.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.FiniteProbability

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **For real $r,\lambda,t$, the geometric weight is $r\lambda^k$, where $k$ is the least
nonnegative integer with $t\le r\lambda^k$. If no such integer exists, take $k=0$ and the weight
is $r$.**

Source: introduced here, as notation, after P. L. Bartlett, O. Bousquet and S. Mendelson, *Local
Rademacher complexities*, Ann. Statist. 33(4) (2005), 1497–1537,
<https://doi.org/10.1214/009053605000000282>, Section 3.2. -/
noncomputable def geometricWeight (r lam t : ℝ) : ℝ :=
  r * lam ^ sInf {k : ℕ | t ≤ r * lam ^ k}

-- The geometric weight is positive.
private theorem geometricWeight_pos {r lam t : ℝ} (hr : 0 < r) (hlam : 1 < lam) :
    0 < geometricWeight r lam t :=
  mul_pos hr (pow_pos (by linarith) _)

-- The geometric weight is `r` when `t ≤ r`.
private theorem geometricWeight_of_le {r lam t : ℝ} (ht : t ≤ r) : geometricWeight r lam t = r := by
  have h0 : (0 : ℕ) ∈ {k : ℕ | t ≤ r * lam ^ k} := by simpa using ht
  rw [geometricWeight, Nat.sInf_eq_zero.2 (Or.inl h0), pow_zero, mul_one]

-- The geometric weight is less than `λ t` when `r < t`.
private theorem geometricWeight_lt {r lam t : ℝ} (hr : 0 < r) (hlam : 1 < lam) (ht : r < t) :
    geometricWeight r lam t < lam * t := by
  set S := {k : ℕ | t ≤ r * lam ^ k} with hS
  have hne : S.Nonempty := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / r) hlam
    exact ⟨k, by simp only [hS, Set.mem_ofPred_eq]; rw [div_lt_iff₀ hr] at hk; linarith⟩
  have hk0 : sInf S ≠ 0 := by
    intro h
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    simp only [hS, Set.mem_ofPred_eq, pow_zero, mul_one] at hmem
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hnot : j ∉ S := Nat.notMem_of_lt_sInf (by omega)
  simp only [hS, Set.mem_ofPred_eq, not_le] at hnot
  rw [geometricWeight, ← hS, hj, pow_succ, ← mul_assoc, mul_comm _ lam]
  exact mul_lt_mul_of_pos_left hnot (by linarith)

-- The casewise inversion for one function, from the properties of its weight.
private theorem inversion {a b T B r K η w : ℝ} (hB : 0 < B) (hTB : T ≤ B * a) (hr : 0 < r)
    (hK : 1 < K) (hw0 : 0 < w) (hη : 0 < η) (hdev : r / w * (a - b) ≤ r / (η * B * K))
    (hle : T ≤ r → w = r) (hgt : r < T → w ≤ η * T) :
    (T ≤ r → a ≤ b + r / (η * B * K)) ∧ (r < T → a ≤ K / (K - 1) * b) := by
  have hK0 : 0 < K := by linarith
  have h1 : a - b ≤ w / (η * B * K) := by
    have h := mul_le_mul_of_nonneg_right hdev (div_pos hw0 hr).le
    have e1 : r / w * (a - b) * (w / r) = a - b := by field_simp
    have e2 : r / (η * B * K) * (w / r) = w / (η * B * K) := by field_simp
    rwa [e1, e2] at h
  refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · rw [hle hT] at h1
    linarith
  · have h2 : w / (η * B * K) ≤ a / K := by
      rw [div_le_div_iff₀ (by positivity) hK0]
      calc w * K ≤ η * T * K := mul_le_mul_of_nonneg_right (hgt hT) hK0.le
        _ ≤ η * (B * a) * K := by gcongr
        _ = a * (η * B * K) := by ring
    have h3 : a * (K - 1) ≤ K * b := by
      have h4 : a - b ≤ a / K := h1.trans h2
      rw [le_div_iff₀ hK0] at h4
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith

/-- **Let $P$ be a measure on a measurable space $\mathcal X$, and fix $n\ge0$ points
$x_1,\ldots,x_n$ in $\mathcal X$. Write $Pf=\int f\,dP$ and $P_nf=n^{-1}\sum_{i=1}^n f(x_i)$.
Let $\mathcal F$ be a class of real functions and $T$ a real functional with $T(f)\le B Pf$ for
all $f\in\mathcal F$, where $B>0$. Fix $r>0$ and $K>1$. For the whole class choose either
$w(f)=\max\{r,T(f)\}$ with $\eta=1$, or $w(f)=r\lambda^k$ for the least nonnegative integer $k$
with $T(f)\le r\lambda^k$, with one fixed $\eta=\lambda>1$. If
$(r/w(f))(Pf-P_nf)\le r/(\eta BK)$ for every $f\in\mathcal F$, then each such $f$ satisfies
$Pf\le P_nf+r/(\eta BK)$ for $T(f)\le r$ and $Pf\le K P_nf/(K-1)$ for $T(f)>r$.** Here $Pf=0$
for a nonintegrable function, and $P_nf=0$ for an empty sample.

Source: in substance, P. L. Bartlett, O. Bousquet and S. Mendelson, *Local Rademacher
complexities*, Ann. Statist. 33(4) (2005), 1497–1537,
<https://doi.org/10.1214/009053605000000282>, Section 3.2, proof of Lemma 3.8. -/
theorem le_of_weighted_deviation_le {X : Type*} [MeasurableSpace X] (P : Measure X) {n : ℕ}
    (x : Fin n → X) {F : Set (X → ℝ)} {T : (X → ℝ) → ℝ} {B : ℝ} (hB : 0 < B)
    (hTB : ∀ f ∈ F, T f ≤ B * ∫ y, f y ∂P) {r K : ℝ} (hr : 0 < r) (hK : 1 < K)
    {w : (X → ℝ) → ℝ} {η : ℝ}
    (hw : (w = (fun f ↦ max r (T f)) ∧ η = 1) ∨
      ∃ lam, 1 < lam ∧ w = (fun f ↦ geometricWeight r lam (T f)) ∧ η = lam)
    (hdev : ∀ f ∈ F,
      r / w f * ((∫ y, f y ∂P) - sampleMean (fun i ↦ f (x i))) ≤ r / (η * B * K)) :
    ∀ f ∈ F, (T f ≤ r → (∫ y, f y ∂P) ≤ sampleMean (fun i ↦ f (x i)) + r / (η * B * K)) ∧
      (r < T f → (∫ y, f y ∂P) ≤ K / (K - 1) * sampleMean (fun i ↦ f (x i))) := by
  intro f hf
  rcases hw with ⟨rfl, rfl⟩ | ⟨lam, hlam, rfl, rfl⟩
  · refine inversion hB (hTB f hf) hr hK (lt_of_lt_of_le hr (le_max_left _ _)) one_pos
      (hdev f hf) (fun h ↦ max_eq_left h) (fun h ↦ ?_)
    rw [max_eq_right h.le, one_mul]
  · exact inversion hB (hTB f hf) hr hK (geometricWeight_pos hr hlam) (by linarith) (hdev f hf)
      geometricWeight_of_le (fun h ↦ (geometricWeight_lt hr hlam h).le)

end CSLibExt.MachineLearning.GeneralizationBounds
