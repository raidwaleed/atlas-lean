/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import MathlibExt.Analysis.Convex.FinsetSum
import MathlibExt.Analysis.Convex.StrongConvexMinimizer
import MathlibExt.Analysis.Convex.UniformConvexMinimizer
import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import MathlibExt.Probability.Statistics.PoissonLikelihood

/-!
# Ridge stabilization of nonnegative Poisson inversion

The unknown vector lies in the nonnegative orthant, without a sum constraint. The operators
are real matrices acting between Euclidean spaces. Preserving the orthant is equivalent to
having nonnegative entries: test the coordinate vectors in one direction and take nonnegative
linear combinations in the other. The quadratic penalty involving $D$ is fixed throughout.
-/

@[expose] public section

open Set Filter Metric
open scoped Topology InnerProductSpace NNReal
open MathlibExt.Analysis.InnerProductSpace.ConvexProjection
open MathlibExt.Analysis.Convex.FinsetSum
open MathlibExt.Analysis.Convex.StrongConvexMinimizer
open MathlibExt.Probability.Statistics.PoissonLikelihood

namespace RidgePoisson

/-- Real Euclidean space with $n$ coordinates, allowing dimension zero. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n k m : ℕ}

/-- The closed nonnegative orthant of real Euclidean $n$-space. -/
def cone (n : ℕ) : Set (E n) := Ici 0

/-- The sum of $y_i-N_i\log y_i$ over bins, for $y=Ax+b$, plus the fixed penalty
$\|Dx\|^2$. Only positive means occur in the optimization results. Outside that setting
`Real.log` takes zero at zero and the logarithm of the absolute value at negative inputs. -/
noncomputable def cost (A : E n →L[ℝ] E k) (D : E n →L[ℝ] E m) (b N : E k) (x : E n) : ℝ :=
  (∑ i, (A x i + b i - N i * Real.log (A x i + b i))) + ‖D x‖ ^ 2

/-- The Poisson cost with its fixed penalty and the additional ridge $\lambda\|x\|^2/2$. -/
noncomputable def ridge (A : E n →L[ℝ] E k) (D : E n →L[ℝ] E m) (b N : E k) (l : ℝ)
    (x : E n) : ℝ := cost A D b N x + l / 2 * ‖x‖ ^ 2

private theorem least_norm_limit {F : E n → ℝ} (hc : ConvexOn ℝ (cone n) F)
    (hf : ContinuousOn F (cone n)) :
    let S := {x ∈ cone n | IsMinOn F (cone n) x}
    S.Nonempty → ∃ u ∈ S, (∀ v ∈ S, ‖u‖ ≤ ‖v‖) ∧ (∀ v ∈ S, ‖v‖ ≤ ‖u‖ → v = u) ∧
      ∀ f : ℝ → E n, (∀ l > 0, f l ∈ cone n ∧
        IsMinOn (fun x => F x + l / 2 * ‖x‖ ^ 2) (cone n) (f l)) →
        Tendsto f (𝓝[>] 0) (𝓝 u) := by
  intro S hS
  obtain ⟨z, hz, hmin⟩ := hS
  have hclosed : IsClosed (cone n) := isClosed_Ici
  have hsub : S = {x ∈ cone n | F x ≤ F z} := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2 hz⟩, fun h => ⟨h.1, isMinOn_iff.mpr fun y hy =>
      h.2.trans (hmin hy)⟩⟩
  have hcs : IsClosed S := hsub.symm ▸ hclosed.isClosed_le hf continuousOn_const
  have hcv : Convex ℝ S := hsub.symm ▸ hc.convex_le (F z)
  obtain ⟨u, ⟨hu, he⟩, huniq⟩ :=
    exists_unique_nearest_point_of_complete_convex (K := S) ⟨z, hz, hmin⟩ hcs.isComplete hcv 0
  simp only [zero_sub, norm_neg] at he huniq
  have hleast (v : E n) (hv : v ∈ S) : ‖u‖ ≤ ‖v‖ := by
    rw [he]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨v, hv⟩ : S)
  have hsingle (v : E n) (hv : v ∈ S) (h : ‖v‖ ≤ ‖u‖) : v = u :=
    huniq v ⟨hv, (le_antisymm h (hleast v hv)).trans he⟩
  refine ⟨u, hu, hleast, hsingle, ?_⟩
  intro f h
  have hcmp (l : ℝ) (hl : 0 < l) :
      ‖f l‖ ≤ ‖u‖ ∧ F (f l) ≤ F u + l / 2 * ‖u‖ ^ 2 := by
    have hreg : F (f l) + l / 2 * ‖f l‖ ^ 2 ≤ F u + l / 2 * ‖u‖ ^ 2 := (h l hl).2 hu.1
    have hcost : F u ≤ F (f l) := hu.2 (h l hl).1
    constructor
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      apply le_of_mul_le_mul_left _ (half_pos hl)
      linarith only [hreg, hcost]
    · exact (le_add_of_nonneg_right (mul_nonneg (half_pos hl).le (sq_nonneg _))).trans hreg
  have hpos : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := eventually_mem_nhdsWithin
  have hK := (isCompact_closedBall (0 : E n) ‖u‖).inter_left hclosed
  apply hK.tendsto_nhds_of_unique_mapClusterPt
    (hpos.mono fun l hl => ⟨(h l hl).1, by simpa using (hcmp l hl).1⟩)
  rintro v ⟨hv, hnorm⟩ hcluster
  apply hsingle v _ (by simpa using hnorm)
  rw [hsub]
  refine ⟨hv, ?_⟩
  by_contra! hlt
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hlt
  have ht : Tendsto (fun l : ℝ => F u + l / 2 * ‖u‖ ^ 2) (𝓝[>] 0) (𝓝 (F u)) := by
    have hlim := (show Continuous (fun l : ℝ => F u + l / 2 * ‖u‖ ^ 2) by fun_prop).tendsto 0
    simpa using hlim.mono_left (nhdsWithin_le_nhds (a := 0) (s := Ioi 0))
  have hmem : ∀ᶠ l in 𝓝[>] (0 : ℝ), f l ∈ {x ∈ cone n | F x ≤ c} := by
    filter_upwards [hpos, ht.eventually (gt_mem_nhds ((hu.2 hz).trans_lt hc₁))] with l hl hlt'
    exact ⟨(h l hl).1, (hcmp l hl).2.trans hlt'.le⟩
  exact hc₂.not_ge ((hclosed.isClosed_le hf continuousOn_const).mem_of_mapClusterPt hcluster hmem).2

variable {A : E n →L[ℝ] E k} {D : E n →L[ℝ] E m} {b N : E k} {l : ℝ}

private theorem mean_pos (hA : MapsTo A (cone n) (cone k)) (hb : ∀ i, 0 < b i)
    {x : E n} (hx : x ∈ cone n) (i : Fin k) : 0 < A x i + b i :=
  add_pos_of_nonneg_of_pos (hA hx i) (hb i)

private theorem continuousOn_cost (hA : MapsTo A (cone n) (cone k)) (hb : ∀ i, 0 < b i) :
    ContinuousOn (cost A D b N) (cone n) := by
  unfold cost
  refine ContinuousOn.add (continuousOn_finsetSum _ ?_) (D.continuous.norm.pow 2).continuousOn
  intro i _
  have hy : ContinuousOn (fun x => A x i + b i) (cone n) :=
    (((PiLp.continuous_apply 2 _ i).comp A.continuous).add continuous_const).continuousOn
  exact hy.sub (continuousOn_const.mul (hy.log fun x hx => (mean_pos hA hb hx i).ne'))

private theorem convexOn_cost (hA : MapsTo A (cone n) (cone k)) (hb : ∀ i, 0 < b i)
    (hN : N ∈ cone k) : ConvexOn ℝ (cone n) (cost A D b N) := by
  have hK : Convex ℝ (cone n) := fun x hx y hy a c ha hc _ i =>
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hc (hy i))
  have hD := ((convexOn_univ_norm (E := E m)).pow (fun x _ => norm_nonneg x) 2).comp_linearMap
    D.toLinearMap
  have hsum : ConvexOn ℝ (cone n) (fun x => ∑ i, (A x i + b i - N i * Real.log (A x i + b i))) := by
    apply convexOn_finset_sum hK
    intro i _
    let p : E n →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap.comp A.toLinearMap
    let y := p.toAffineMap + AffineMap.const ℝ (E n) (b i)
    have hlog : ConcaveOn ℝ (cone n) (Real.log ∘ y) :=
      (strictConcaveOn_log_Ioi.concaveOn.comp_affineMap y).subset
        (fun _ hx => mean_pos hA hb hx i) hK
    exact ((p.convexOn hK).add_const (b i)).sub (hlog.smul (hN i))
  exact hsum.add (hD.subset (fun _ _ => mem_univ _) hK)

private theorem strongConvexOn_ridge (hA : MapsTo A (cone n) (cone k)) (hb : ∀ i, 0 < b i)
    (hN : N ∈ cone k) : StrongConvexOn (cone n) l (ridge A D b N l) := by
  rw [strongConvexOn_iff_convex]
  simpa only [ridge, add_sub_cancel_right] using (convexOn_cost (D := D) hA hb hN)

private theorem unique_minimum {F : E n → ℝ} (hc : StrongConvexOn (cone n) l F)
    (hl : 0 < l) (hf : ContinuousOn F (cone n)) :
    ∃! x, x ∈ cone n ∧ IsMinOn F (cone n) x := by
  obtain ⟨x, hx, hmin⟩ := UniformConvexOn.exists_isMinOn hc (fun r hr => by positivity)
    isClosed_Ici ⟨0, fun _ => le_refl _⟩ hf
  exact ⟨x, ⟨hx, hmin⟩, fun y hy => (hc.strictConvexOn hl).eq_of_isMinOn hy.2 hmin hy.1 hx⟩

/-- Let $A$ preserve the nonnegative orthant, let $D$ be arbitrary, and take positive offsets
$b_i$, nonnegative real counts $N_i$, and $\lambda>0$. On that orthant the ridge objective is
$\lambda$-strongly convex and has exactly one minimizer. With no bins zero minimizes it, and
with no unknowns the orthant is a singleton. For natural counts $t_i=N_i$, the negative log
of the independent Poisson mass at $t$ with means $y=Ax+b$ equals the data term plus
$\sum_i\log(t_i!)$. No rank condition or normalization of $x$ is required. -/
theorem strongConvex_and_unique_minimum (A : E n →L[ℝ] E k) (D : E n →L[ℝ] E m)
    (b N : E k) (l : ℝ) (hA : MapsTo A (cone n) (cone k)) (hb : ∀ i, 0 < b i)
    (hN : N ∈ cone k) (hl : 0 < l) :
    StrongConvexOn (cone n) l (ridge A D b N l) ∧
    (∃! x, x ∈ cone n ∧ IsMinOn (ridge A D b N l) (cone n) x) ∧
    (k = 0 → IsMinOn (ridge A D b N l) (cone n) 0) ∧ (n = 0 → cone n = {0}) ∧
    (∀ t : Fin k → ℕ, (∀ i, N i = (t i : ℝ)) → ∀ x ∈ cone n,
      let y := fun i => A x i + b i;
      -Real.log (∏ i, Real.exp (-y i) * (y i) ^ (t i) / (t i).factorial) =
        (∑ i, (y i - N i * Real.log (y i))) + ∑ i, Real.log (t i).factorial) := by
  have hc : StrongConvexOn (cone n) l (ridge A D b N l) := strongConvexOn_ridge hA hb hN
  refine ⟨hc, unique_minimum hc hl ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_cost hA hb).add (continuousOn_const.mul (continuousOn_id.norm.pow 2))
  · rintro rfl
    refine isMinOn_iff.mpr fun x _ => ?_
    simpa [ridge, cost] using (show 0 ≤ ‖D x‖ ^ 2 + l / 2 * ‖x‖ ^ 2 by positivity)
  · rintro rfl
    ext x
    simp [cone, Subsingleton.elim x 0]
  · intro t ht x hx y
    let μ : Fin k → ℝ≥0 := fun i => ⟨y i, (mean_pos hA hb hx i).le⟩
    have h := log_pi_poissonMeasure_real_singleton μ (fun i => mean_pos hA hb hx i) t
    rw [pi_poissonMeasure_real_singleton] at h
    change Real.log (∏ i, Real.exp (-y i) * (y i) ^ (t i) / (t i).factorial) =
      poissonLogLik y t at h
    rw [h, poissonLogLik, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht]
    ring

private theorem sensitivity {L : ℝ} (hA : MapsTo A (cone n) (cone k)) (hL : 0 < L)
    (hLb : ∀ i, L ≤ b i) {N' : E k} {x y : E n} (hN : N ∈ cone k) (hN' : N' ∈ cone k)
    (hl : 0 < l) (hx : x ∈ cone n) (hy : y ∈ cone n)
    (hmin : IsMinOn (ridge A D b N l) (cone n) x)
    (hmin' : IsMinOn (ridge A D b N' l) (cone n) y) :
    ‖x - y‖ ≤ ‖A‖ / (l * L) * ‖N - N'‖ := by
  by_cases hxy : x = y
  · rw [hxy, sub_self, norm_zero]
    positivity
  let v : E k := WithLp.toLp 2 fun i => Real.log (A x i + b i) - Real.log (A y i + b i)
  have hv : L * ‖v‖ ≤ ‖A‖ * ‖x - y‖ := by
    rw [← abs_of_pos hL, ← Real.norm_eq_abs, ← norm_smul]
    refine le_trans (norm_le_norm_of_abs_le_abs ?_) (A.le_opNorm (x - y))
    intro i
    change |L * (Real.log (A x i + b i) - Real.log (A y i + b i))| ≤ |A (x - y) i|
    have h := Real.abs_log_sub_log_le hL ((hLb i).trans (le_add_of_nonneg_left (hA hx i)))
      ((hLb i).trans (le_add_of_nonneg_left (hA hy i)))
    rw [abs_mul, abs_of_pos hL, mul_comm, map_sub, PiLp.sub_apply]
    rw [add_sub_add_right_eq_sub] at h
    exact (le_div_iff₀ hL).mp h
  have hg : l * ‖x - y‖ ^ 2 ≤ ⟪N - N', v⟫_ℝ := by
    have hb (i : Fin k) := hL.trans_le (hLb i)
    have h₁ := add_sq_le_of_isMinOn (strongConvexOn_ridge hA hb hN) hx hmin hy
    have h₂ := add_sq_le_of_isMinOn (strongConvexOn_ridge hA hb hN') hy hmin' hx
    rw [norm_sub_rev] at h₁
    have he : ⟪N - N', v⟫_ℝ = (ridge A D b N' l x - ridge A D b N l x) -
        (ridge A D b N' l y - ridge A D b N l y) := by
      simp only [ridge, cost, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Real.inner_apply, PiLp.sub_apply, v]
      ring
    rw [he]
    linarith only [h₁, h₂]
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hl hL)]
  apply le_of_mul_le_mul_right _ (norm_sub_pos_iff.mpr hxy)
  calc
    _ = L * (l * ‖x - y‖ ^ 2) := by ring
    _ ≤ L * (‖N - N'‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hg.trans (real_inner_le_norm _ _)) hL.le
    _ = ‖N - N'‖ * (L * ‖v‖) := mul_left_comm _ _ _
    _ ≤ ‖N - N'‖ * (‖A‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = _ := by ring

/-- Suppose there is at least one bin, $A$ preserves the nonnegative orthant, and $b_i>0$.
For any fixed $D$, including zero, constrained ridge minimizers for nonnegative data $N,N'$
at the same $\lambda>0$ differ by at most $\|A\|\,\|N-N'\|/(\lambda\min_i b_i)$ in Euclidean
norm, with the induced operator norm on $A$. If the cost without the ridge attains its minimum,
it has a unique minimizer of least norm. Every choice of ridge minimizers converges to that
point as $\lambda$ decreases to zero, with $D$ unchanged. -/
theorem sensitivity_and_least_norm_limit [NeZero k] (A : E n →L[ℝ] E k) (D : E n →L[ℝ] E m)
    (b : E k) (hA : MapsTo A (cone n) (cone k)) (hb : ∀ i, 0 < b i) :
    let low := Finset.univ.inf' Finset.univ_nonempty (fun i => b i)
    (∀ (N N' : E k) (l : ℝ) (x y : E n), N ∈ cone k → N' ∈ cone k → 0 < l →
      x ∈ cone n → y ∈ cone n → IsMinOn (ridge A D b N l) (cone n) x →
      IsMinOn (ridge A D b N' l) (cone n) y → ‖x - y‖ ≤ ‖A‖ / (l * low) * ‖N - N'‖) ∧
    (∀ N ∈ cone k, let S := {x ∈ cone n | IsMinOn (cost A D b N) (cone n) x}
      S.Nonempty → ∃ u ∈ S, (∀ v ∈ S, ‖u‖ ≤ ‖v‖) ∧ (∀ v ∈ S, ‖v‖ ≤ ‖u‖ → v = u) ∧
        ∀ f : ℝ → E n, (∀ l > 0, f l ∈ cone n ∧ IsMinOn (ridge A D b N l) (cone n) (f l)) →
          Tendsto f (𝓝[>] 0) (𝓝 u)) := by
  intro low
  have hlow : 0 < low := (Finset.lt_inf'_iff _).mpr fun i _ => hb i
  exact ⟨fun _ _ _ _ _ => sensitivity hA hlow (fun i => Finset.inf'_le _ (Finset.mem_univ i)),
    fun _ hN => least_norm_limit (convexOn_cost hA hb hN) (continuousOn_cost hA hb)⟩

end RidgePoisson
