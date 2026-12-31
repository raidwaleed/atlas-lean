/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.PairwiseComparisonRanking
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases

/-!
**Three-strategy rank changes under imitation.** Antisymmetric games give constant advantages
along each edge of a dominance cycle. For two fixed edges the third has a tie threshold that
varies with selection intensity. A nonzero slope of that threshold gives a strict crossing,
not merely a tie between two opposite rankings. Write $U(x)$ for fixation under constant
scaled advantage $x$ and $D(x)=U(x)-U(-x)$. With cycle advantages $a,b,c$, two tree weights
are equal precisely when
$D(\beta a)=[U(\beta b)U(\beta c)-U(-\beta b)U(-\beta c)]/[U(\beta c)+U(-\beta b)]$.
Taking $b=1/k$ and $c=k$ sends the right side to the same interior value at intensities one
and two. The tie threshold for $a$ therefore has different limits at those intensities.
The mean value theorem supplies a transverse crossing, and rescaling the matrix places that
crossing at $\beta^*$ without disturbing either uniform limit.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Theorem 1; Supplement, §§4–5)][wuEtAl2013weak] (not read; unverified).
The constant-advantage construction is derived here.
-/

@[expose] public section

namespace Domains.Biology.PopulationDynamics.CyclicImitation

open Domains.Biology.Ecology.PairwiseComparisonRanking
open Filter Finset Set Matrix
open scoped Topology

private noncomputable def ratio (f : ℝ → ℝ) (x : ℝ) : ℝ := f (-x) / f x

private noncomputable def edge (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ range N, ratio f x ^ k)⁻¹

private lemma const_fix (f : ℝ → ℝ) (N : ℕ) (x β : ℝ) :
    fixation f β N (fun _ => x) = edge f N (β * x) := by
  simp [fixation_eq, edge, ratio, div_pow]

private lemma edge_slope {f : ℝ → ℝ} (hp : ∀ x, 0 < f x) (hd : ∀ x, 0 < deriv f x)
    (hf : Differentiable ℝ f) {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    ∃ u > 0, HasDerivAt (edge f N) u x := by
  have hq := (((hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).div (hf x).hasDerivAt (hp x).ne')
  have hq' : HasDerivAt (ratio f) ((-deriv f (-x) * f x - f (-x) * deriv f x) / f x ^ 2) x := by
    unfold ratio
    simpa [Function.comp_def, Pi.div_def, neg_mul] using hq
  have hneg : (-deriv f (-x) * f x - f (-x) * deriv f x) / f x ^ 2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hd _))
      (hp _)).trans (mul_pos (hp _) (hd _)))) (sq_pos_of_pos (hp _))
  have hpos : 0 < ratio f x := div_pos (hp _) (hp _)
  have hgeom := HasDerivAt.fun_sum (u := range N) fun k _ => hq'.pow k
  have hcoef : 0 < ∑ k ∈ range N, (k : ℝ) * ratio f x ^ (k - 1) := by
    apply sum_pos' (fun k _ => by positivity)
    exact ⟨1, mem_range.mpr (by omega), by simp⟩
  have hsum : 0 < ∑ k ∈ range N, ratio f x ^ k :=
    sum_pos (fun k _ => pow_pos hpos k) ⟨0, mem_range.mpr (by omega)⟩
  have h := hgeom.inv hsum.ne'
  rw [← Finset.sum_mul] at h
  refine ⟨_, ?_, h⟩
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hcoef hneg)) (sq_pos_of_pos hsum)

private lemma edge_limits {f : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) (hp : ∀ x, 0 < f x)
    (hb : Tendsto f atBot (𝓝 0)) (ht : Tendsto f atTop (𝓝 1)) :
    Tendsto (edge f N) atTop (𝓝 1) ∧ Tendsto (edge f N) atBot (𝓝 0) := by
  have hq : Tendsto (ratio f) atTop (𝓝 0) := by
    unfold ratio
    simpa [Function.comp_def, Pi.div_def] using (hb.comp tendsto_neg_atTop_atBot).div ht one_ne_zero
  have hs := tendsto_finsetSum (range N) fun k _ => hq.pow k
  have hs0 : ∑ k ∈ range N, (0 : ℝ) ^ k = 1 := by simp [zero_pow_eq, show 0 < N by omega]
  rw [hs0] at hs
  have hu : Tendsto (edge f N) atTop (𝓝 1) := by
    unfold edge
    simpa using hs.inv₀ one_ne_zero
  refine ⟨hu, ?_⟩
  have hrev (x : ℝ) : edge f N (-x) = edge f N x * ratio f x ^ (N - 1) := by
    have he := fixation_reverse (β := x) (Δ := fun _ => 1) hp (N := N) (by omega)
    simpa [const_fix, ratio, div_pow] using he
  have hn : N - 1 ≠ 0 := by omega
  have hv : Tendsto (fun x => edge f N (-x)) atTop (𝓝 0) := by
    simpa [hrev, hn] using hu.mul (hq.pow (N - 1))
  simpa [Function.comp_def] using hv.comp tendsto_neg_atBot_atTop

private noncomputable def net (u : ℝ → ℝ) (x : ℝ) : ℝ := u x - u (-x)

private noncomputable def target (u : ℝ → ℝ) (b c : ℝ) : ℝ :=
  (u b * u c - u (-b) * u (-c)) / (u c + u (-b))

private lemma target_mem {u : ℝ → ℝ} (hm : StrictMono u) (hp : ∀ x, 0 < u x)
    (hu : ∀ x, u x < 1) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : target u b c ∈ Set.Ioo 0 1 := by
  have hprod := mul_lt_mul_of_pos_left (hm (neg_lt_self hc)) (hp (-b))
  have hprod' := mul_lt_mul_of_pos_right (hm (neg_lt_self hb)) (hp c)
  have hupper := mul_lt_mul_of_pos_right (hu b) (hp c)
  rw [one_mul] at hupper
  refine ⟨div_pos (sub_pos.mpr (hprod.trans hprod')) (add_pos (hp _) (hp _)), ?_⟩
  apply (div_lt_one (add_pos (hp _) (hp _))).mpr
  linarith [mul_pos (hp (-b)) (hp (-c)), hp (-b)]

private lemma inverse_on_unit {g : ℝ → ℝ} (hd : ∀ x, ∃ v > 0, HasDerivAt g v x)
    (hz : g 0 = 0) (ht : Tendsto g atTop (𝓝 1)) :
    ∀ y ∈ Set.Ioo (0 : ℝ) 1, g (Function.invFun g y) = y ∧ 0 < Function.invFun g y ∧
      DifferentiableAt ℝ (Function.invFun g) y := by
  have hg : ∀ x, 0 < deriv g x := by
    intro x
    obtain ⟨v, hv, h⟩ := hd x
    rwa [h.deriv]
  have hm := strictMono_of_deriv_pos hg
  have hc : Continuous g := continuous_iff_continuousAt.mpr
    fun x => (hd x).choose_spec.2.continuousAt
  have heq (y : ℝ) (hy : y ∈ Set.Ioo 0 1) : g (Function.invFun g y) = y := by
    obtain ⟨b, hby, hb⟩ := ((ht.eventually_const_lt hy.2).and (eventually_gt_atTop 0)).exists
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hb.le hc.continuousOn
      (show y ∈ Set.Icc (g 0) (g b) from ⟨by simpa only [hz] using hy.1.le, hby.le⟩)
    exact Function.invFun_eq ⟨x, hx⟩
  intro y hy
  have he := heq y hy
  have hnear : ∀ᶠ t in 𝓝 y, g (Function.invFun g t) = t := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht'
    exact heq t ht'
  have hinv : ContinuousAt (Function.invFun g) y := by
    apply tendsto_order.mpr
    constructor
    · intro z hz'
      have hlt : g z < y := he ▸ hm hz'
      filter_upwards [Ioi_mem_nhds hlt, hnear] with t (hz0 : g z < t) he'
      exact hm.lt_iff_lt.mp (by simpa only [he'] using hz0)
    · intro z hz'
      have hlt : y < g z := he ▸ hm hz'
      filter_upwards [Iio_mem_nhds hlt, hnear] with t (hz0 : t < g z) he'
      exact hm.lt_iff_lt.mp (by simpa only [he'] using hz0)
  obtain ⟨v, hv, hdv⟩ := hd (Function.invFun g y)
  exact ⟨he, hm.lt_iff_lt.mp (by simpa only [hz, he] using hy.1),
    (HasDerivAt.of_local_left_inverse hinv hdv hv.ne' hnear).differentiableAt⟩

private noncomputable def threshold (u : ℝ → ℝ) (k t : ℝ) : ℝ :=
  Function.invFun (net u) (target u (t / k) (t * k)) / t

private lemma threshold_limit {u : ℝ → ℝ} (hc : Continuous u) (ht : Tendsto u atTop (𝓝 1))
    (hb : Tendsto u atBot (𝓝 0)) (hp : 0 < u 0)
    (hi : ContinuousAt (Function.invFun (net u)) (u 0 / (1 + u 0))) {t : ℝ} (ht0 : 0 < t) :
    Tendsto (fun k => threshold u k t) atTop
      (𝓝 (Function.invFun (net u) (u 0 / (1 + u 0)) / t)) := by
  have h1 : Tendsto (fun k : ℝ => t / k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul t
  have h2 : Tendsto (fun k : ℝ => t * k) atTop atTop := tendsto_id.const_mul_atTop ht0
  have h3 := hc.continuousAt.tendsto.comp h1
  have h4 := hc.continuousAt.tendsto.comp h1.neg
  have h5 := ht.comp h2
  have h6 := hb.comp (tendsto_neg_atTop_atBot.comp h2)
  have htarg : Tendsto (fun k => target u (t / k) (t * k)) atTop (𝓝 (u 0 / (1 + u 0))) := by
    simpa [target, Function.comp_def, Pi.div_def] using
      ((h3.mul h5).sub (h4.mul h6)).div (h5.add h4) (by simpa using (add_pos one_pos hp).ne')
  exact (hi.tendsto.comp htarg).div_const t

private lemma local_drop {s : ℝ → ℝ} {x v : ℝ} (hd : HasDerivAt s v x) (hv : v < 0) :
    ∃ ε > 0, (∀ y ∈ Set.Ioo (x - ε) x, s x < s y) ∧ ∀ y ∈ Set.Ioo x (x + ε), s y < s x := by
  have h := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  obtain ⟨l, hl, hleft⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h.1.eventually_lt_const hv)
  obtain ⟨r, hr, hright⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.2.eventually_lt_const hv)
  refine ⟨min (x - l) (r - x), lt_min (sub_pos.mpr hl) (sub_pos.mpr hr), ?_, ?_⟩
  · intro y hy
    have hly : l < y := by linarith [min_le_left (x - l) (r - x), hy.1]
    have hs : slope s x y < 0 := hleft ⟨hly, hy.2⟩
    rw [slope_def_field] at hs
    rcases div_neg_iff.mp hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith [hy.2]
  · intro y hy
    have hyr : y < r := by linarith [min_le_right (x - l) (r - x), hy.2]
    have hs : slope s x y < 0 := hright ⟨hy.1, hyr⟩
    rw [slope_def_field] at hs
    rcases div_neg_iff.mp hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> linarith [hy.1]

private lemma crossing_edges {u : ℝ → ℝ} (hd : ∀ x, ∃ v > 0, HasDerivAt u v x)
    (ht : Tendsto u atTop (𝓝 1)) (hb : Tendsto u atBot (𝓝 0)) {βstar : ℝ} (hβ : 0 < βstar) :
    ∃ a > 0, ∃ b > 0, ∃ c > 0, ∃ ε > 0,
      (∀ β ∈ Set.Ioo (βstar - ε) βstar, net u (β * a) < target u (β * b) (β * c)) ∧
      ∀ β ∈ Set.Ioo βstar (βstar + ε), target u (β * b) (β * c) < net u (β * a) := by
  have hdif : Differentiable ℝ u := fun x => (hd x).choose_spec.2.differentiableAt
  have hm := strictMono_of_deriv_pos (f := u) fun x => by
    rw [(hd x).choose_spec.2.deriv]
    exact (hd x).choose_spec.1
  have hp (x : ℝ) : 0 < u x := (hm.monotone.le_of_tendsto hb (x - 1)).trans_lt
    (hm (sub_lt_self x one_pos))
  have hu (x : ℝ) : u x < 1 := (hm (lt_add_one x)).trans_le (hm.monotone.ge_of_tendsto ht (x + 1))
  have hnd (x : ℝ) : ∃ v > 0, HasDerivAt (net u) v x := by
    obtain ⟨p, hp', hpx⟩ := hd x
    obtain ⟨q, hq', hqx⟩ := hd (-x)
    refine ⟨p + q, add_pos hp' hq', ?_⟩
    unfold net
    simpa [Function.comp_def, Pi.sub_def] using hpx.sub (hqx.comp x (hasDerivAt_neg x))
  have hnm : StrictMono (net u) := fun _ _ h => sub_lt_sub (hm h) (hm (neg_lt_neg h))
  have hnt : Tendsto (net u) atTop (𝓝 1) := by
    unfold net
    simpa [Function.comp_def, Pi.sub_def] using ht.sub (hb.comp tendsto_neg_atTop_atBot)
  have hi := inverse_on_unit hnd (by simp [net]) hnt
  have hy : u 0 / (1 + u 0) ∈ Set.Ioo 0 1 :=
    ⟨div_pos (hp 0) (by linarith [hp 0]), (div_lt_one (by linarith [hp 0])).mpr (by linarith)⟩
  have hlim {t : ℝ} (h : 0 < t) :=
    threshold_limit hdif.continuous ht hb (hp 0) (hi _ hy).2.2.continuousAt h
  have hlt := (hlim (t := 2) two_pos).eventually_lt (hlim one_pos) (by linarith [(hi _ hy).2.1])
  obtain ⟨k, hk, hkpos⟩ := (hlt.and (eventually_gt_atTop 0)).exists
  have hmem (t : ℝ) (ht0 : 0 < t) := target_mem hm hp hu (div_pos ht0 hkpos) (mul_pos ht0 hkpos)
  have htd (t : ℝ) (ht0 : 0 < t) : DifferentiableAt ℝ (threshold u k) t := by
    have htr : DifferentiableAt ℝ (fun y => target u (y / k) (y * k)) t := by
      unfold target
      apply DifferentiableAt.div
      · fun_prop
      · fun_prop
      · exact (add_pos (hp _) (hp _)).ne'
    exact (((hi _ (hmem t ht0)).2.2.comp t htr).div differentiableAt_id ht0.ne')
  obtain ⟨t, htI, hder⟩ := exists_deriv_eq_slope (threshold u k) one_lt_two
    (fun x hx => (htd x (one_pos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (htd x (one_pos.trans hx.1)).differentiableWithinAt)
  have ht0 := one_pos.trans htI.1
  set s := t / βstar with hs
  have hspos : 0 < s := div_pos ht0 hβ
  have hsval : s * βstar = t := div_mul_cancel₀ _ hβ.ne'
  have hderneg : deriv (threshold u k) t < 0 := hder ▸ div_neg_of_neg_of_pos (sub_neg.mpr hk)
    (by norm_num)
  have hcross := ((htd t ht0).hasDerivAt.comp_of_eq βstar
    ((hasDerivAt_id βstar).const_mul s) hsval.symm)
  obtain ⟨ε, hε, hleft, hright⟩ := local_drop hcross (mul_neg_of_neg_of_pos hderneg
    (by simpa using hspos))
  have he (x : ℝ) (hx : 0 < x) : net u (threshold u k x * x) = target u (x / k) (x * k) := by
    rw [threshold, div_mul_cancel₀ _ hx.ne']
    exact (hi _ (hmem x hx)).1
  have ha : 0 < threshold u k t := div_pos (hi _ (hmem t ht0)).2.1 ht0
  refine ⟨s * threshold u k t, mul_pos hspos ha, s / k, div_pos hspos hkpos, s * k,
    mul_pos hspos hkpos, min ε βstar, lt_min hε hβ, ?_, ?_⟩
  · intro β hI
    have hβ0 : 0 < β := by linarith [min_le_right ε βstar, hI.1]
    have hh := hleft β ⟨by linarith [min_le_left ε βstar, hI.1], hI.2⟩
    change threshold u k (s * βstar) < threshold u k (s * β) at hh
    rw [hsval] at hh
    have hh' := hnm (mul_lt_mul_of_pos_right hh (mul_pos hspos hβ0))
    rw [he _ (mul_pos hspos hβ0)] at hh'
    convert hh' using 2 <;> ring
  · intro β hI
    have hβ0 := hβ.trans hI.1
    have hh := hright β ⟨hI.1, by linarith [min_le_left ε βstar, hI.2]⟩
    change threshold u k (s * β) < threshold u k (s * βstar) at hh
    rw [hsval] at hh
    have hh' := hnm (mul_lt_mul_of_pos_right hh (mul_pos hspos hβ0))
    rw [he _ (mul_pos hspos hβ0)] at hh'
    convert hh' using 2 <;> ring

private def cycleMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -a, c; a, 0, -b; -c, b, 0]

private noncomputable def game (N : ℕ) (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (((N : ℝ) - 1) / N) * cycleMatrix a b c i j

private lemma advantage_game {N : ℕ} (hN : 2 ≤ N) (a b c : ℝ) (i j : Fin 3) :
    matrixAdvantage (game N a b c) N i j = fun _ => cycleMatrix a b c i j := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := (zero_lt_one.trans hNr).ne'
  have hN1 := (sub_pos.mpr hNr).ne'
  have hdiag (i : Fin 3) : cycleMatrix a b c i i = 0 := by fin_cases i <;> rfl
  have hskew : cycleMatrix a b c j i = -cycleMatrix a b c i j := by
    fin_cases i <;> fin_cases j <;> simp [cycleMatrix]
  funext k
  simp only [matrixAdvantage, Domains.Biology.Ecology.MoranGameGraphShapes.fitA,
    Domains.Biology.Ecology.MoranGameGraphShapes.fitB, game, of_apply, hdiag]
  rw [hskew]
  field_simp
  ring

-- In order: three forward rates and three backward rates around the same cycle.
private def trees (a b c p q r : ℝ) : Fin 3 → ℝ :=
  ![p * c + p * q + b * c, a * q + a * c + r * q, r * b + a * b + r * p]

private noncomputable def law (a b c p q r : ℝ) (i : Fin 3) : ℝ :=
  trees a b c p q r i / ∑ j, trees a b c p q r j

private lemma tree_stationary {a b c p q r d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (∀ i, 0 ≤ law a b c p q r i) ∧ ∑ i, law a b c p q r i = 1 ∧
      law a b c p q r ᵥ* embeddedChain μ !![d, p, c; a, d, q; r, b, d] = law a b c p q r := by
  have ht (i : Fin 3) : 0 < trees a b c p q r i := by fin_cases i <;> dsimp [trees] <;> positivity
  have hsum := Finset.sum_pos (s := univ) (fun i _ => ht i) univ_nonempty
  refine ⟨fun i => (div_pos (ht i) hsum).le, ?_, ?_⟩
  · simp only [law, ← Finset.sum_div, div_self hsum.ne']
  · funext i
    fin_cases i <;> simp [vecMul, dotProduct, embeddedChain, law, trees,
      show (univ : Finset (Fin 3)) = {0, 1, 2} by decide] <;> ring

private noncomputable def abundance (u : ℝ → ℝ) (a b c β : ℝ) : Fin 3 → ℝ :=
  law (u (β * a)) (u (β * b)) (u (β * c)) (u (-(β * a))) (u (-(β * b))) (u (-(β * c)))

private lemma abundance_zero {u : ℝ → ℝ} (hp : 0 < u 0) (a b c : ℝ) :
    abundance u a b c 0 = fun _ => 1 / 3 := by
  funext i
  fin_cases i <;> simp [abundance, law, trees, Fin.sum_univ_three] <;> field_simp <;> ring

private lemma abundance_top {u : ℝ → ℝ} (ht : Tendsto u atTop (𝓝 1))
    (hb : Tendsto u atBot (𝓝 0)) {a b c : ℝ} (ha : 0 < a) (hb' : 0 < b) (hc : 0 < c) :
    Tendsto (abundance u a b c) atTop (𝓝 fun _ => 1 / 3) := by
  have hu {v : ℝ} (hv : 0 < v) : Tendsto (fun β => u (β * v)) atTop (𝓝 1) :=
    ht.comp (tendsto_id.atTop_mul_const hv)
  have hv {v : ℝ} (h : 0 < v) : Tendsto (fun β => u (-(β * v))) atTop (𝓝 0) :=
    hb.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const h))
  have htree (i : Fin 3) : Tendsto (fun β => trees (u (β * a)) (u (β * b)) (u (β * c))
      (u (-(β * a))) (u (-(β * b))) (u (-(β * c))) i) atTop (𝓝 1) := by
    fin_cases i
    · simpa [trees] using
        (((hv ha).mul (hu hc)).add ((hv ha).mul (hv hb'))).add ((hu hb').mul (hu hc))
    · simpa [trees] using
        (((hu ha).mul (hv hb')).add ((hu ha).mul (hu hc))).add ((hv hc).mul (hv hb'))
    · simpa [trees] using
        (((hv hc).mul (hu hb')).add ((hu ha).mul (hu hb'))).add ((hv hc).mul (hv ha))
  apply tendsto_pi_nhds.mpr
  intro i
  have hsum := tendsto_finsetSum univ fun j _ => htree j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hsum
  exact (htree i).div hsum (by norm_num)

private lemma abundance_cmp {u : ℝ → ℝ} (hp : ∀ x, 0 < u x) (a b c β : ℝ) :
    (abundance u a b c β 1 < abundance u a b c β 0 ↔
      net u (β * a) < target u (β * b) (β * c)) ∧
    (abundance u a b c β 0 < abundance u a b c β 1 ↔
      target u (β * b) (β * c) < net u (β * a)) := by
  have ht (i : Fin 3) : 0 < trees (u (β * a)) (u (β * b)) (u (β * c))
      (u (-(β * a))) (u (-(β * b))) (u (-(β * c))) i := by
    fin_cases i <;> dsimp [trees] <;> apply add_pos (add_pos (mul_pos (hp _) (hp _))
      (mul_pos (hp _) (hp _))) (mul_pos (hp _) (hp _))
  have hsum := sum_pos (s := univ) (fun j _ => ht j) univ_nonempty
  have hden := add_pos (hp (β * c)) (hp (-(β * b)))
  simp only [abundance, law, div_lt_div_iff_of_pos_right hsum]
  simp only [net, target, lt_div_iff₀ hden, div_lt_iff₀ hden, trees, cons_val_one, cons_val_zero]
  constructor <;> constructor <;> intro h <;> linarith

private lemma abundance_stationary {f : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hp : ∀ x, 0 < f x) (a b c β μ : ℝ) :
    (∀ i, 0 ≤ abundance (edge f N) a b c β i) ∧ ∑ i, abundance (edge f N) a b c β i = 1 ∧
      abundance (edge f N) a b c β ᵥ* embeddedChain μ
        (fun i j => fixation f β N (matrixAdvantage (game N a b c) N i j)) =
        abundance (edge f N) a b c β := by
  set u := edge f N with hu
  have hpos (x : ℝ) : 0 < u x := by
    simpa [hu, const_fix] using fixation_pos (β := 1) (Δ := fun _ => x) hp (N := N) (by omega)
  have hρ : (fun i j => fixation f β N (matrixAdvantage (game N a b c) N i j)) =
      !![u 0, u (-(β * a)), u (β * c); u (β * a), u 0, u (-(β * b));
        u (-(β * c)), u (β * b), u 0] := by
    funext i j
    rw [advantage_game hN, const_fix]
    fin_cases i <;> fin_cases j <;> simp [cycleMatrix, hu]
  rw [hρ]
  exact tree_stationary (hpos _) (hpos _) (hpos _) (hpos _) (hpos _) (hpos _)

/-- **A strict three-strategy reversal for every population of size at least two.** Suppose
$f$ is twice continuously differentiable, $f'(x)>0$ everywhere and its limits at negative and
positive infinity are $0$ and $1$. Given $0<\mu\le 1$ and $\beta^*>0$, for every $N\ge2$
there is a payoff matrix $A$ on three strategies such that the stationary abundance
$z(\beta)$ of the chain with off-diagonal transitions $M_{ji}=(\mu/3)\rho_{ij}$ satisfies
$z(0)=(1/3,1/3,1/3)$ and $z(\beta)\to(1/3,1/3,1/3)$ as $\beta\to\infty$. For some pair
$i,j$ and $\varepsilon>0$, the sign of $z_i-z_j$ is strictly negative throughout
$(\beta^*-\varepsilon,\beta^*)$ and strictly positive throughout $(\beta^*,\beta^*+\varepsilon)$.
Each $\rho_{ij}$ is the fixation probability starting with one mutant of type $i$.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Theorem 1; Methods; Supplement, §§4–5)][wuEtAl2013weak] (not read; unverified).
The bound $N\ge2$ is derived here; the construction uses only first derivatives. -/
theorem exists_rank_change_three_strategy_of_two_le {f : ℝ → ℝ} (hderiv : ∀ x, 0 < deriv f x)
    (hf : ContDiff ℝ 2 f) (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 1))
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {βstar : ℝ} (hβ : 0 < βstar) :
    ∀ N : ℕ, 2 ≤ N → ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ z : ℝ → Fin 3 → ℝ,
      (∀ β, (∀ i, 0 ≤ z β i) ∧ ∑ i, z β i = 1 ∧
        z β ᵥ* embeddedChain μ (fun i j => fixation f β N (matrixAdvantage A N i j)) = z β) →
      z 0 = (fun _ => 1 / 3) ∧ Tendsto z atTop (𝓝 fun _ => 1 / 3) ∧
        ∃ i j : Fin 3, ∃ ε > 0, (∀ β ∈ Set.Ioo (βstar - ε) βstar, z β i < z β j) ∧
          ∀ β ∈ Set.Ioo βstar (βstar + ε), z β j < z β i := by
  intro N hN
  have hm := strictMono_of_deriv_pos hderiv
  have hp (x : ℝ) : 0 < f x := (hm.monotone.le_of_tendsto hbot (x - 1)).trans_lt
    (hm (sub_lt_self x one_pos))
  have hud := edge_slope hp hderiv (hf.differentiable (by decide)) hN
  obtain ⟨hut, hub⟩ := edge_limits hN hp hbot htop
  obtain ⟨a, ha, b, hb, c, hc, ε, hε, hl, hr⟩ := crossing_edges hud hut hub hβ
  refine ⟨game N a b c, fun z hz => ?_⟩
  have heq : z = abundance (edge f N) a b c := by
    funext β
    exact (existsUnique_stationary_matrix_game hm hbot (by omega) hμ0 hμ1 _ β).unique (hz β)
      (abundance_stationary hN hp a b c β μ)
  have hpos (x : ℝ) : 0 < edge f N x := by
    simpa [const_fix] using fixation_pos (β := 1) (Δ := fun _ => x) hp (N := N) (by omega)
  rw [heq]
  exact ⟨abundance_zero (hpos 0) a b c, abundance_top hut hub ha hb hc, 1, 0, ε, hε,
    fun β h => (abundance_cmp hpos a b c β).1.mpr (hl β h),
    fun β h => (abundance_cmp hpos a b c β).2.mpr (hr β h)⟩

/-- **A strict rank reversal at a prescribed intensity.** Let $f$ be twice continuously
differentiable with $f'>0$ and limits $0$ and $1$ at negative and positive infinity. Given
$0<\mu\le1$ and $\beta^*>0$, for every sufficiently large $N$ some three-strategy payoff matrix
gives a stationary law for $M_{ji}=(\mu/3)\rho_{ij}$ off the diagonal with
$z(0)=\lim_{\beta\to\infty}z(\beta)=(1/3,1/3,1/3)$. For some $i,j$ and $\varepsilon>0$,
$z_i<z_j$ throughout $(\beta^*-\varepsilon,\beta^*)$ and $z_j<z_i$ throughout
$(\beta^*,\beta^*+\varepsilon)$.

Source: [B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in
evolutionary games* (Theorem 1; Methods; Supplement, §§4–5)][wuEtAl2013weak] (not read; unverified).
-/
theorem exists_rank_change_three_strategy {f : ℝ → ℝ} (hderiv : ∀ x, 0 < deriv f x)
    (hf : ContDiff ℝ 2 f) (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto f atTop (𝓝 1))
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {βstar : ℝ} (hβ : 0 < βstar) :
    ∀ᶠ N in atTop, ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ z : ℝ → Fin 3 → ℝ,
      (∀ β, (∀ i, 0 ≤ z β i) ∧ ∑ i, z β i = 1 ∧
        z β ᵥ* embeddedChain μ (fun i j => fixation f β N (matrixAdvantage A N i j)) = z β) →
      z 0 = (fun _ => 1 / 3) ∧ Tendsto z atTop (𝓝 fun _ => 1 / 3) ∧
        ∃ i j : Fin 3, ∃ ε > 0, (∀ β ∈ Set.Ioo (βstar - ε) βstar, z β i < z β j) ∧
          ∀ β ∈ Set.Ioo βstar (βstar + ε), z β j < z β i :=
  eventually_atTop.2 ⟨2, exists_rank_change_three_strategy_of_two_le hderiv hf hbot htop hμ0 hμ1 hβ⟩

end Domains.Biology.PopulationDynamics.CyclicImitation

namespace WantedExt.Biology.Ecology.PairwiseComparisonRankingWanted

-- Preserve the name of the target after retiring its statement-only module.
@[inherit_doc Domains.Biology.PopulationDynamics.CyclicImitation.exists_rank_change_three_strategy]
alias exists_rank_change_three_strategy :=
  Domains.Biology.PopulationDynamics.CyclicImitation.exists_rank_change_three_strategy

end WantedExt.Biology.Ecology.PairwiseComparisonRankingWanted
