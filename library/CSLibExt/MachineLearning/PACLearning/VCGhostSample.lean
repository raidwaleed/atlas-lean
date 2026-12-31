/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.GrowthFunction
public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import CSLibExt.MachineLearning.RademacherComplexity
public import MathlibExt.Probability.UniformLawsSeparable
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The ghost sample and the growth function

Let $\mathcal H$ be a class of binary classifiers on $X$ with the 0-1 loss, let $D$ be a probability
law on $X \times \{0, 1\}$, and let $S, S'$ be two independent samples of $m \ge 1$ draws from
$D$, with empirical risks $L_S, L_{S'}$ and risk $L_D$.

* Ghost sample (`integral_uniformDeviation_le_integral_ghostDeviation`): for a pointwise
  separable class of measurable functions with values in $[0, 1]$,
  $\mathbb{E}_S \sup_h |L_D(h) - L_S(h)| \le \mathbb{E}_{S, S'} \sup_h |L_{S'}(h) - L_S(h)|$.
* Growth function (`integral_ghostDeviation_zeroOneLoss_le`): if $X$ has $2m$ points,
  $\mathbb{E}_{S, S'} \sup_h |L_{S'}(h) - L_S(h)| \le \sqrt{2 \log(2\tau_{\mathcal H}(2m))/m}$,
  where $\tau_{\mathcal H}$ is the growth function.
* Together (`integral_uniformDeviation_zeroOneLoss_le`): the expected uniform deviation is at most
  $\sqrt{2 \log(2\tau_{\mathcal H}(2m))/m} \le (4 + 2\sqrt{\log \tau_{\mathcal H}(2m)})/\sqrt{2m}$.

The second bound swaps the coordinates of the two samples by random signs, which preserves their
joint law, and applies Massart's finite-class lemma to the at most $2\tau_{\mathcal H}(2m)$ signed
vectors of loss differences on the $2m$ sample points.

The printed form of the second bound, with $(4 + \sqrt{\log \tau_{\mathcal H}(2m)})/\sqrt{2m}$, is
false for large $m$: for the indicators of the subsets of $\mathbb{N}$ with at most $2m$ points, a
class of VC dimension $2m$ with $\tau_{\mathcal H}(2m) = 2^{2m}$, and under the uniform law on
$\{0, \dots, N - 1\} \times \{0\}$ with $N = 10^9$ and $m = 1000$, the $2m$ sample points are
distinct with probability at least $1 - 4m^2/N = 0.996$; then the indicator of the points of $S$ has
$L_S = 1$ and $L_{S'} = 0$, so the expectation is at least $0.996$, while the printed bound is
$(4 + \sqrt{2000 \log 2})/\sqrt{2000} < 0.93$. The printed proof applies Hoeffding's inequality as
$\Pr(|\theta| > \rho) \le 2e^{-2m\rho^2}$ to an average $\theta$ of $m$ terms with range $2$, where
the exponent is $-m\rho^2/2$; with that exponent the argument gives the factor $2$ in front of
$\sqrt{\log \tau_{\mathcal H}(2m)}$ stated here.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014).
-/

@[expose] public section

open MeasureTheory Real
open Cslib.MachineLearning.Rademacher
open MathlibExt.Probability.UniformLawsWanted
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

/-! ### The ghost sample -/

/-- **Ghost-sample bound for a pointwise separable class: for measurable functions
$f_j : \mathcal X \to [0, 1]$, $j \in \iota$, a countable subfamily of which approximates every
$f_j$ pointwise along a sequence, a probability measure $P$ and $n \ge 1$, the expected uniform
deviation $\mathbb{E} \sup_j |\frac1n \sum_k f_j(x_k) - \mathbb{E}_P f_j|$ over a sample $x$ of $n$
independent draws from $P$ is at most the expected
$\sup_j |\frac1n \sum_k (f_j(x_k) - f_j(x'_k))|$ over two independent such samples $x, x'$.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem integral_uniformDeviation_le_integral_ghostDeviation {𝓧 ι : Type*} [MeasurableSpace 𝓧]
    (P : Measure 𝓧) [IsProbabilityMeasure P] {F : ι → 𝓧 → ℝ} (hF : ∀ j, Measurable (F j))
    (hFb : ∀ j z, F j z ∈ Set.Icc (0 : ℝ) 1) (hsep : PointwiseSeparable F) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ x, uniformDeviation P F hn x ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      ∫ p, ghostDeviation F p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  obtain ⟨s, hs, hdense⟩ := hsep
  have : Countable s := hs.to_subtype
  have h1 : (fun x ↦ uniformDeviation P F hn x) =
      fun x ↦ uniformDeviation P (fun j : s ↦ F j) hn x :=
    funext fun x ↦ uniformDeviation_eq_subclass hF hFb hdense hn x
  have h2 : (fun p : (Fin n → 𝓧) × (Fin n → 𝓧) ↦ ghostDeviation F p.1 p.2) =
      fun p ↦ ghostDeviation (fun j : s ↦ F j) p.1 p.2 :=
    funext fun p ↦ ghostDeviation_eq_subclass hFb hdense p.1 p.2
  rw [h1, h2]
  refine integral_uniformDeviation_le_integral_ghost P (fun j : s ↦ F j) (fun j ↦ hF j)
    (b := 1) (fun j z ↦ ?_) hn
  rw [abs_le]
  constructor <;> linarith [(hFb j z).1, (hFb j z).2]

/-! ### The growth function -/

-- For a fixed pair of samples, the signed vectors of loss differences number at most twice the
-- growth function at `2m`, and the average over sign swaps of the ghost deviation is at most the
-- Rademacher complexity of these vectors.
private theorem sum_ghostDeviation_signSwap_le {X : Type*} {H : ConceptClass X Bool} [Nonempty H]
    {m : ℕ} (hm : 1 ≤ m) (hX : ∃ u : Finset X, u.card = 2 * m)
    (x x' : Fin m → X × Bool) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool,
        ghostDeviation (fun (h : H) ↦ zeroOneLoss (h : X → Bool))
          (fun k ↦ if s k then x k else x' k) (fun k ↦ if s k then x' k else x k) ≤
      √(2 * log (2 * growthFunction H (2 * m)) / m) := by
  have : DecidableEq X := Classical.decEq X
  set F : H → X × Bool → ℝ := fun h ↦ zeroOneLoss (h : X → Bool) with hFdef
  set v : H → Fin m → ℝ := fun h k ↦ F h (x k) - F h (x' k) with hv
  set W : Set (Fin m → ℝ) := Set.range v ∪ Set.range (fun h ↦ -v h) with hW
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- The sample points lie in a set of exactly `2m` points.
  set t := (Finset.univ.image fun k ↦ (x k).1) ∪ (Finset.univ.image fun k ↦ (x' k).1) with ht
  obtain ⟨u, hu⟩ := hX
  have htc : t.card ≤ 2 * m := (Finset.card_union_le _ _).trans (by
    have h1 := Finset.card_image_le (s := Finset.univ) (f := fun k ↦ (x k).1)
    have h2 := Finset.card_image_le (s := Finset.univ) (f := fun k ↦ (x' k).1)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega)
  obtain ⟨t', htt', -, ht'⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_union_left
    (s₂ := u)) htc (by rw [← hu]; exact Finset.card_le_card Finset.subset_union_right)
  have hxt : ∀ k, (x k).1 ∈ t' := fun k ↦
    htt' (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hx't : ∀ k, (x' k).1 ∈ t' := fun k ↦
    htt' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  -- The loss differences are determined by the traces on `t'`.
  set g : Finset t' → Fin m → ℝ := fun τ k ↦
    zeroOneLoss (fun z ↦ if hz : z ∈ t' then decide (⟨z, hz⟩ ∈ τ) else false) (x k) -
      zeroOneLoss (fun z ↦ if hz : z ∈ t' then decide (⟨z, hz⟩ ∈ τ) else false) (x' k) with hg
  have hvg : Set.range v ⊆ g '' (traceFamily H t' : Set (Finset t')) := by
    rintro _ ⟨h, rfl⟩
    refine ⟨Finset.univ.filter fun z : t' ↦ (h : X → Bool) z = true,
      mem_traceFamily.2 ⟨h, h.2, fun z ↦ by simp⟩, ?_⟩
    funext k
    have e1 : (fun z ↦ if hz : z ∈ t' then decide ((⟨z, hz⟩ : t') ∈
        Finset.univ.filter fun z : t' ↦ (h : X → Bool) z = true) else false) (x k).1 =
        (h : X → Bool) (x k).1 := by simp [hxt k]
    have e2 : (fun z ↦ if hz : z ∈ t' then decide ((⟨z, hz⟩ : t') ∈
        Finset.univ.filter fun z : t' ↦ (h : X → Bool) z = true) else false) (x' k).1 =
        (h : X → Bool) (x' k).1 := by simp [hx't k]
    simp only [hg, hv, hFdef, zeroOneLoss, Set.indicator_apply, Set.mem_ofPred_eq, e1, e2]
  have hvfin : (Set.range v).Finite :=
    ((traceFamily H t').finite_toSet.image g).subset hvg
  have hvcard : (Set.range v).ncard ≤ growthFunction H (2 * m) := by
    calc (Set.range v).ncard ≤ (g '' (traceFamily H t' : Set (Finset t'))).ncard :=
          Set.ncard_le_ncard hvg ((traceFamily H t').finite_toSet.image g)
      _ ≤ (traceFamily H t' : Set (Finset t')).ncard := Set.ncard_image_le
          (traceFamily H t').finite_toSet
      _ = (traceFamily H t').card := Set.ncard_coe_finset _
      _ ≤ growthFunction H t'.card := traceFamily_card_le_growthFunction H t'
      _ = growthFunction H (2 * m) := by rw [ht']
  -- The signed vectors: finitely many, at most `2 τ(2m)`, each of norm at most `√m`.
  have hneg : Set.range (fun h ↦ -v h) = Neg.neg '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  have hWfin : W.Finite := hvfin.union (by rw [hneg]; exact hvfin.image _)
  have hWcard : (W.ncard : ℝ) ≤ 2 * growthFunction H (2 * m) := by
    have h1 : W.ncard ≤ (Set.range v).ncard + (Set.range fun h ↦ -v h).ncard :=
      Set.ncard_union_le _ _
    have h2 : (Set.range fun h ↦ -v h).ncard ≤ (Set.range v).ncard := by
      rw [hneg]; exact Set.ncard_image_le hvfin
    exact_mod_cast (by omega : W.ncard ≤ 2 * growthFunction H (2 * m))
  obtain ⟨h₀⟩ := ‹Nonempty H›
  have hWne : W.Nonempty := ⟨v h₀, Or.inl ⟨h₀, rfl⟩⟩
  have hvb : ∀ h k, |v h k| ≤ 1 := fun h k ↦ by
    have hI : ∀ z, zeroOneLoss (h : X → Bool) z ∈ Set.Icc 0 1 := fun z ↦
      ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
        Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one⟩
    have h1 := hI (x k)
    have h2 := hI (x' k)
    simp only [hv, hFdef, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hWb : ∀ a ∈ W, ∀ k, |a k| ≤ 1 := by
    rintro a (⟨h, rfl⟩ | ⟨h, rfl⟩) k
    · exact hvb h k
    · simpa using hvb h k
  have hWnorm : ∀ a ∈ W, ∑ k, a k ^ 2 ≤ √(m : ℝ) ^ 2 := by
    intro a ha
    rw [Real.sq_sqrt hmR.le]
    calc _ ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          rw [← sq_abs]
          nlinarith [hWb a ha k, abs_nonneg (a k)]
      _ = m := by simp
  have hmassart := rademacherComplexity_le_of_finite hWfin hWne (Real.sqrt_nonneg _) hWnorm
  -- The Rademacher complexity of the signed vectors.
  have hR : Cslib.MachineLearning.Rademacher.rademacherComplexity W ≤
      √(2 * log (2 * growthFunction H (2 * m)) / m) := by
    refine hmassart.trans ?_
    have hN1 : (1 : ℝ) ≤ W.ncard := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos hWfin).2 hWne).ne'
    have hlog : log W.ncard ≤ log (2 * growthFunction H (2 * m)) :=
      Real.log_le_log (by linarith) hWcard
    rw [div_eq_mul_inv, mul_comm, ← mul_assoc]
    calc ((m : ℝ))⁻¹ * √(m : ℝ) * √(2 * log W.ncard)
        = √(2 * log W.ncard / m) := by
          rw [Real.sqrt_div' _ hmR.le]
          field_simp
          rw [Real.sq_sqrt hmR.le]
      _ ≤ √(2 * log (2 * growthFunction H (2 * m)) / m) := by gcongr
  -- Each ghost deviation after a sign swap is at most the supremum of the correlations.
  have hbdd : ∀ ε : Fin m → Bool, BddAbove (signCorr ε '' W) := fun ε ↦
    (hWfin.image _).bddAbove
  have hterm : ∀ s : Fin m → Bool,
      ghostDeviation F (fun k ↦ if s k then x k else x' k) (fun k ↦ if s k then x' k else x k) ≤
        (m : ℝ)⁻¹ * supCorr W s := by
    intro s
    refine ciSup_le fun h ↦ ?_
    have hsum : (1 / (m : ℝ)) * ∑ k, (F h (if s k then x k else x' k) -
        F h (if s k then x' k else x k)) = (m : ℝ)⁻¹ * signCorr s (v h) := by
      rw [one_div]
      congr 1
      unfold signCorr
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : s k <;>
        simp [MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign, hk, hv]
    rw [hsum, abs_mul, abs_of_pos (inv_pos.2 hmR)]
    gcongr
    rcases abs_cases (signCorr s (v h)) with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
      exact le_csSup (hbdd s) ⟨v h, Or.inl ⟨h, rfl⟩, rfl⟩
    · have hn : signCorr s (-v h) = -signCorr s (v h) := by
        simp [signCorr, Finset.sum_neg_distrib]
      rw [h1, ← hn]
      exact le_csSup (hbdd s) ⟨-v h, Or.inr ⟨h, rfl⟩, rfl⟩
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, ghostDeviation F
          (fun k ↦ if s k then x k else x' k) (fun k ↦ if s k then x' k else x k)
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, (m : ℝ)⁻¹ * supCorr W s := by
        gcongr with s
        exact hterm s
    _ = Cslib.MachineLearning.Rademacher.rademacherComplexity W := by
        unfold Cslib.MachineLearning.Rademacher.rademacherComplexity
        rw [← Finset.mul_sum]
        ring
    _ ≤ _ := hR

/-- **Ghost sample and growth function: let $\mathcal H$ be a class of binary classifiers on a
measurable space $X$ with measurable misclassification sets and pointwise separable 0-1 losses,
let $D$ be a probability law on $X \times \{0, 1\}$ and $m \ge 1$, and assume that $X$ has at
least $2m$ points. Then for two independent samples $S, S'$ of $m$ draws from $D$,
$$
\mathbb{E}_{S, S'} \sup_{h \in \mathcal H} |L_S(h) - L_{S'}(h)| \le
\sqrt{2 \log(2\tau_{\mathcal H}(2m))/m},
$$
where $\tau_{\mathcal H}$ is the growth function.** The
bound printed with $(4 + \sqrt{\log \tau_{\mathcal H}(2m)})/\sqrt{2m}$ is false for large $m$
(see the module documentation); this repaired form gives
$(4 + 2\sqrt{\log \tau_{\mathcal H}(2m)})/\sqrt{2m}$. The assumption on the size of $X$ makes
$\tau_{\mathcal H}(2m)$, a maximum over sets of exactly $2m$ points, count the traces on the
sample.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014); the statement is modified, the
printed constant being false. -/
theorem integral_ghostDeviation_zeroOneLoss_le {X : Type*} [MeasurableSpace X]
    {H : ConceptClass X Bool} (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (hX : ∃ u : Finset X, u.card = 2 * m) :
    ∫ p, ghostDeviation (fun (h : H) ↦ zeroOneLoss (h : X → Bool)) p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ D).prod (Measure.pi fun _ : Fin m ↦ D)) ≤
      √(2 * log (2 * growthFunction H (2 * m)) / m) := by
  set F : H → X × Bool → ℝ := fun h ↦ zeroOneLoss (h : X → Bool) with hFdef
  set μ := Measure.pi fun _ : Fin m ↦ D
  set G : (Fin m → X × Bool) × (Fin m → X × Bool) → ℝ := fun p ↦ ghostDeviation F p.1 p.2
    with hG
  rcases isEmpty_or_nonempty H with hH0 | hH0
  · have : G = fun _ ↦ 0 := funext fun p ↦ by simp [hG, ghostDeviation]
    rw [this]
    simp only [integral_const, smul_zero]
    exact Real.sqrt_nonneg _
  have hF : ∀ h, Measurable (F h) := fun h ↦ measurable_const.indicator (hmeas h h.2)
  have hFb : ∀ h z, F h z ∈ Set.Icc 0 1 := fun h z ↦
    ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
      Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one⟩
  have hGm : Measurable G := measurable_ghostDeviation_of_pointwiseSeparable hF hFb hsep
  have hGb : ∀ p, |G p| ≤ 1 := fun p ↦ by
    refine abs_ciSup_le fun h ↦ ?_
    rw [abs_abs]
    refine abs_one_div_mul_sum_le hm fun k ↦ ?_
    rw [abs_le]
    constructor <;> linarith [(hFb h (p.1 k)).1, (hFb h (p.1 k)).2, (hFb h (p.2 k)).1,
      (hFb h (p.2 k)).2]
  have hGi : Integrable G (μ.prod μ) := integrable_of_abs_le hGm hGb
  set T : (Fin m → Bool) → (Fin m → X × Bool) × (Fin m → X × Bool) →
      (Fin m → X × Bool) × (Fin m → X × Bool) := fun s p ↦
    ((fun k ↦ if s k then p.1 k else p.2 k), fun k ↦ if s k then p.2 k else p.1 k) with hT
  have hTm : ∀ s, MeasurePreserving (T s) (μ.prod μ) (μ.prod μ) := fun s ↦
    measurePreserving_signSwap D s
  -- The sign swaps preserve the law of the two samples.
  have hswap : ∀ s, ∫ p, G (T s p) ∂(μ.prod μ) = ∫ p, G p ∂(μ.prod μ) := fun s ↦ by
    conv_rhs => rw [← (hTm s).map_eq]
    exact (integral_map (hTm s).measurable.aemeasurable
      (by rw [(hTm s).map_eq]; exact hGm.aestronglyMeasurable)).symm
  have hGTi : ∀ s, Integrable (fun p ↦ G (T s p)) (μ.prod μ) := fun s ↦
    integrable_of_abs_le (hGm.comp (hTm s).measurable) fun p ↦ hGb (T s p)
  have havg : ∫ p, G p ∂(μ.prod μ) =
      ∫ p, ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, G (T s p) ∂(μ.prod μ) := by
    rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ hGTi s]
    simp_rw [hswap]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  change ∫ p, G p ∂(μ.prod μ) ≤ _
  rw [havg]
  calc ∫ p, ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool, G (T s p) ∂(μ.prod μ)
      ≤ ∫ _p, √(2 * log (2 * growthFunction H (2 * m)) / m) ∂(μ.prod μ) :=
        integral_mono ((integrable_finsetSum _ fun s _ ↦ hGTi s).const_mul _)
          (integrable_const _) fun p ↦ sum_ghostDeviation_signSwap_le hm hX p.1 p.2
    _ = √(2 * log (2 * growthFunction H (2 * m)) / m) := by simp

/-- **Expected uniform deviation through the growth function: let $\mathcal H$ be a class of binary
classifiers on a measurable space $X$ with measurable misclassification sets and pointwise separable
0-1 losses, let $D$ be a probability law on $X \times \{0, 1\}$ and $m \ge 1$, and assume that $X$
has at least $2m$ points. Then over a sample $S$ of $m$ independent draws from $D$,
$$
\mathbb{E}_S \sup_{h \in \mathcal H} |L_S(h) - L_D(h)| \le
(4 + 2\sqrt{\log \tau_{\mathcal H}(2m)})/\sqrt{2m},
$$
where $\tau_{\mathcal H}$ is the growth function.** The factor $2$ in front of the root replaces the
printed factor $1$, which is false (see the module documentation).

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014); the statement is modified, the
printed constant being false. -/
theorem integral_uniformDeviation_zeroOneLoss_le {X : Type*} [MeasurableSpace X]
    {H : ConceptClass X Bool} (hmeas : ∀ h ∈ H, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (hsep : PointwiseSeparable fun (h : H) ↦ zeroOneLoss (h : X → Bool))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    (hX : ∃ u : Finset X, u.card = 2 * m) :
    ∫ x, uniformDeviation D (fun (h : H) ↦ zeroOneLoss (h : X → Bool)) hm x
        ∂(Measure.pi fun _ : Fin m ↦ D) ≤
      (4 + 2 * √(log (growthFunction H (2 * m)))) / √(2 * m) := by
  have hF : ∀ h : H, Measurable (zeroOneLoss (h : X → Bool)) := fun h ↦
    measurable_const.indicator (hmeas h h.2)
  refine (integral_uniformDeviation_le_integral_ghostDeviation D hF
    (fun h z ↦ ⟨Set.indicator_apply_nonneg fun _ ↦ zero_le_one,
      Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one⟩) hsep hm).trans
    ((integral_ghostDeviation_zeroOneLoss_le hmeas hsep D hm hX).trans ?_)
  set τ := (growthFunction H (2 * m) : ℝ) with hτ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : √(2 * (m : ℝ)) = √2 * √m := Real.sqrt_mul (by norm_num) _
  have hs2 : 0 < √(2 * (m : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rcases Nat.eq_zero_or_pos (growthFunction H (2 * m)) with h0 | h0
  · rw [hτ, h0]
    simp only [Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero, add_zero, zero_div]
    positivity
  have hτ1 : (1 : ℝ) ≤ τ := by rw [hτ]; exact Nat.one_le_cast.2 h0
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlτ : 0 ≤ log τ := Real.log_nonneg hτ1
  -- `√(2 log (2τ) / m) = 2 √(log 2 + log τ) / √(2m)`.
  have heq : √(2 * log (2 * τ) / m) = 2 * √(log 2 + log τ) / √(2 * m) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hL : 0 ≤ log 2 + log τ := by positivity
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * √(log 2 + log τ) / √(2 * m)), div_pow, mul_pow,
      Real.sq_sqrt hL, Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
  rw [heq]
  gcongr
  have hsq : √(log 2 + log τ) ≤ √(log 2) + √(log τ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), Real.sq_sqrt hlτ,
      Real.sqrt_nonneg (log 2), Real.sqrt_nonneg (log τ),
      mul_nonneg (Real.sqrt_nonneg (log 2)) (Real.sqrt_nonneg (log τ))]
  have hs2' : √(log 2) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    linarith
  linarith

end Cslib.MachineLearning.PACLearning
