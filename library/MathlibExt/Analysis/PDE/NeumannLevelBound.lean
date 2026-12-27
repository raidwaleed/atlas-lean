/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.InwardPatches
import MathlibExt.Analysis.PDE.SupportEstimate
import MathlibExt.Analysis.PDE.RobinTrace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A level-set bound for the weak Neumann equation

On an inward cover in dimension at most three, the cost of averaging over balls of
radius proportional to `2⁻ʲ` grows at most as `8ʲ`. Testing the equation at increasing
levels makes the superlevel measures decay fast enough to absorb this cost.
-/

namespace MathlibExt.Analysis.PDE.NeumannLevelBound

open MeasureTheory Set Metric Filter Topology
open scoped Pointwise RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.InwardPatches

variable {d : ℕ} {Ω : Set (E d)}

/-- For every simultaneous `L²(Ω)` limit `(u,D)` of compact smooth tests and their partials,
if `u` vanishes almost everywhere on `Ω ∖ S` for a measurable `S ⊆ Ω`, its squared norm
is at most `K 4⁻ʲ` times the gradient energy plus `K 8ʲ |S|` times its own squared norm,
for every nonnegative integer `j`. Here `|S|` is `volume.real S`, zero for infinite volume. -/
@[expose] public def Sparse (Ω : Set (E d)) (K : ℝ) : Prop :=
  ∀ (u : E d → ℝ) (D : Fin d → E d → ℝ), MemLp u 2 (volume.restrict Ω) →
    (∀ i, MemLp (D i) 2 (volume.restrict Ω)) → Approximable Ω u D →
    ∀ S ⊆ Ω, MeasurableSet S → (∀ᵐ x ∂volume.restrict Ω, x ∉ S → u x = 0) →
    ∀ j : ℕ, (∫ x in Ω, u x ^ 2) ≤
      K * (1 / 4 : ℝ) ^ j * (∑ i, ∫ x in Ω, D i x ^ 2) +
      K * 8 ^ j * volume.real S * (∫ x in Ω, u x ^ 2)

private theorem local_bound (hd : d ≤ 3) (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {P : Set (E d)} (hp : IsOpen P) {a : E d} {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ x ∈ closure Ω ∩ P, ∀ v ∈ ball a δ, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • v ∈ Ω) :
    ∃ K ≥ (0 : ℝ), ∀ (u : E d → ℝ) (D : Fin d → E d → ℝ), MemLp u 2 (volume.restrict Ω) →
      (∀ i, MemLp (D i) 2 (volume.restrict Ω)) → Approximable Ω u D →
      ∀ S ⊆ Ω, MeasurableSet S → ∀ j : ℕ, (∫ x in S ∩ P, u x ^ 2) ≤
        K * (1/4 : ℝ)^j * (∑ i, ∫ x in Ω, D i x ^ 2) +
        K * 8^j * volume.real S * (∫ x in Ω, u x ^ 2) := by
  let B := volume.real (ball (0 : E d) δ)
  have hb : 0 < B := ENNReal.toReal_pos (measure_ball_pos volume _ hδ).ne'
    measure_ball_lt_top.ne
  let C := ‖a‖ + δ
  let K := max (2 * C^2) (2/B)
  have hK : 0 ≤ K := (by positivity : 0 ≤ 2 * C^2).trans (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  rintro u D hu hD ⟨φ, hφ, ha, hg⟩ S hs hS j
  let t := (1/2 : ℝ)^j
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let V := ball (t • a) (t * δ)
  have hV : V = t • ball a δ := by rw [smul_ball ht.ne', Real.norm_of_nonneg ht.le]
  have hv : volume.real V = t^d * B := by
    unfold V B
    rw [measureReal_def, Measure.addHaar_ball_mul_of_pos volume _ ht,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [E, measureReal_def]
  have hvp : 0 < volume.real V := hv.symm ▸ mul_pos (pow_pos ht _) hb
  have hr (v) (hv' : v ∈ V) : ‖v‖ ≤ t * C := by
    rw [hV] at hv'
    obtain ⟨w, hw, rfl⟩ := mem_smul_set.mp hv'
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (norm_le_norm_add_norm_sub a w).trans (add_le_add le_rfl
      (by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hw).le))
  have hy (x) (hx : x ∈ S ∩ P) (v) (hv' : v ∈ V) (s) (hs' : s ∈ Ioc (0 : ℝ) 1) :
      x + s • v ∈ Ω := by
    rw [hV] at hv'
    obtain ⟨w, hw, rfl⟩ := mem_smul_set.mp hv'
    rw [smul_smul]
    exact hin x ⟨subset_closure (hs hx.1), hx.2⟩ w hw _
      ⟨mul_pos hs'.1 ht, (mul_le_of_le_one_left ht.le hs'.2).trans ht₁⟩
  have hpow : 1 ≤ t ^ d * 8 ^ j := by
    have h₁ : (2 : ℝ) ^ d ≤ 8 := by
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd).trans (by norm_num)
    rw [show t ^ d = ((2 : ℝ) ^ d)⁻¹ ^ j by
      unfold t; rw [one_div, ← pow_mul, mul_comm, pow_mul, inv_pow], ← mul_pow]
    exact one_le_pow₀ (by rw [← div_eq_inv_mul]; exact (one_le_div (by positivity)).mpr h₁)
  have hc : 2 ≤ K * 8^j * volume.real V := by
    have he : 2 ≤ K * B := (div_le_iff₀ hb).mp (le_max_right _ _)
    rw [hv]
    nlinarith only [he, mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hb.le)]
  have hm := measureReal_mono (μ := volume) (inter_subset_left (s := S) (t := P))
    (hΩ.subset hs).measure_lt_top.ne
  have ht₂ : t ^ 2 = (1/4 : ℝ)^j := by
    unfold t; rw [← pow_mul, mul_comm j, pow_mul]; norm_num
  apply le_of_mul_le_mul_left _ hvp
  refine (SupportEstimate.patch_bound ho.measurableSet hΩ (hS.inter hp.measurableSet)
    (inter_subset_left.trans hs) measurableSet_ball hr hy hu hD hφ ha hg).trans ?_
  rw [mul_add (volume.real V), mul_pow t, ht₂]
  apply add_le_add
  · have hG : 0 ≤ ∑ i, ∫ x in Ω, D i x ^ 2 :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
    have hk : 2 * C^2 ≤ K := le_max_left _ _
    nlinarith only [mul_le_mul_of_nonneg_right hk
      (mul_nonneg (mul_nonneg hvp.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) j)) hG)]
  · have he : 0 ≤ ∫ x in Ω, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hc hm measureReal_nonneg
      (by positivity)) he]

/-- Every bounded open set in dimension at most three with an inward cover satisfies the
dyadic small-support inequality `Sparse` with a single constant `K ≥ 1` for all scales. -/
public theorem sparse (hd : d ≤ 3) (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) : ∃ K ≥ (1 : ℝ), Sparse Ω K := by
  classical
  obtain ⟨U, hcov, hp⟩ := hc
  have hl (i : U) := (hp i.val i.property).2
  choose a δ hδ hin using hl
  choose K hK hlocal using fun i : U =>
    local_bound hd ho hΩ (hp i.val i.property).1 (hδ i) (hin i)
  have hn : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
  refine ⟨1 + ∑ i, K i, by linarith, ?_⟩
  intro u D hu hD ha S hs hS hz j
  let F (i : U) := (S ∩ i.val).indicator (fun x => u x ^ 2)
  have hm (i : U) := hS.inter (hp i.val i.property).1.measurableSet
  have hi (i) : Integrable (F i) (volume.restrict Ω) := hu.integrable_sq.indicator (hm i)
  have he (i : U) : (∫ x in Ω, F i x) = ∫ x in S ∩ i.val, u x ^ 2 := by
    unfold F
    rw [setIntegral_indicator (hm i), inter_eq_self_of_subset_right (inter_subset_left.trans hs)]
  have hb : (∫ x in Ω, u x ^ 2) ≤ ∑ i : U, ∫ x in S ∩ i.val, u x ^ 2 := by
    simp_rw [← he]
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_mono_ae hu.integrable_sq (integrable_finsetSum _ (fun i _ => hi i))
    filter_upwards [hz, ae_restrict_mem ho.measurableSet] with x hx hy
    have hn' (i) (_ : i ∈ Finset.univ) : 0 ≤ F i x := indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases h : x ∈ S
    · obtain ⟨P, hP, hp'⟩ := mem_iUnion₂.mp (hcov (subset_closure hy))
      refine le_trans ?_ (Finset.single_le_sum hn' (Finset.mem_univ (⟨P, hP⟩ : U)))
      exact le_of_eq (indicator_of_mem (show x ∈ S ∩ P from ⟨h, hp'⟩) (fun x => u x ^ 2)).symm
    · simpa [hx h] using Finset.sum_nonneg hn'
  refine hb.trans ((Finset.sum_le_sum (fun i _ => hlocal i u D hu hD ha S hs hS j)).trans ?_)
  rw [Finset.sum_add_distrib]
  simp only [← Finset.sum_mul]
  have hG : 0 ≤ ∑ i, ∫ x in Ω, D i x ^ 2 :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hu' : 0 ≤ ∫ x in Ω, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hk : ∑ i, K i ≤ 1 + ∑ i, K i := by linarith
  gcongr

private theorem level_iteration {K M A : ℝ} (hK : 1 ≤ K) (hM : 0 < M) (hA : 0 < A)
    (hscale : 64 * K ^ 3 * A ≤ M ^ 2) (m e g : ℕ → ℝ)
    (hm : ∀ j, 0 ≤ m j) (he : ∀ j, 0 ≤ e j) (hinit : M ^ 2 * m 0 ≤ A)
    (havg : ∀ j, e j ≤ K * (1 / 4 : ℝ) ^ j * g j + K * 8 ^ j * m j * e j)
    (htest : ∀ j, g j ^ 2 ≤ A * e j)
    (hstep : ∀ j, M ^ 2 * (9 / 16 : ℝ) ^ j * m (j + 1) ≤ e j) :
    Tendsto m atTop (𝓝 0) := by
  have hK0 : 0 < K := by linarith
  have hmajor : ∀ j, 2*K*8^j*m j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, mul_one]
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hM)
      have h' : 2*K*A ≤ M^2 := by
        have hcube : K ≤ K^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg K)]
        exact (mul_le_mul_of_nonneg_right (by linarith : 2*K ≤ 64*K^3) hA.le).trans hscale
      nlinarith [mul_le_mul_of_nonneg_left hinit (show 0 ≤ 2*K by positivity)]
    | succ j ih =>
      have hE : e j ≤ 2*K*(1/4:ℝ)^j*g j := by
        linarith [havg j, mul_le_mul_of_nonneg_right ih (he j)]
      have hsq : e j ≤ 4*K^2*(1/16:ℝ)^j*A := by
        rcases (he j).eq_or_lt with h|h
        · rw [← h]; positivity
        apply le_of_mul_le_mul_right _ h
        have hu := mul_self_le_mul_self (he j) hE
        have hu' := mul_le_mul_of_nonneg_left (htest j) (sq_nonneg (2*K*(1/4:ℝ)^j))
        have hp : (2*K*(1/4:ℝ)^j)^2 = 4*K^2*(1/16:ℝ)^j := by
          rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]; ring
        rw [← pow_two (2*K*(1/4:ℝ)^j*g j), mul_pow, hp] at hu
        rw [hp] at hu'
        linarith
      have hs := mul_le_mul_of_nonneg_left ((hstep j).trans hsq)
        (show 0 ≤ 2*K*8^(j+1) by positivity)
      have hpow : (8:ℝ)^j*(1/16:ℝ)^j ≤ (9/16:ℝ)^j := by
        rw [← mul_pow]; gcongr; norm_num
      apply le_of_mul_le_mul_left _ (show 0 < M^2*(9/16:ℝ)^j by positivity)
      rw [pow_succ (8:ℝ)] at hs ⊢
      linarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 64*K^3*A by positivity),
        mul_le_mul_of_nonneg_right hscale (show 0 ≤ (9/16:ℝ)^j by positivity)]
  have hsmall : Tendsto (fun j : ℕ => (8:ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero hm (fun j => ?_) hsmall
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  have h := hmajor j
  nlinarith [mul_nonneg (show 0 ≤ 2*K-1 by linarith)
    (show 0 ≤ 8^j*m j by exact mul_nonneg (by positivity) (hm j))]

private theorem excess (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω) (hc : HasInwardCover Ω)
    {u q : E d → ℝ} {D : Fin d → E d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hq : MemLp q 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (D i))
    (ht : ∀ φ, IsTestFunctionOn univ φ →
      (∫ x in Ω, q x * φ x) + (∑ i, ∫ x in Ω, D i x * partialDeriv i φ x) = 0)
    (k : ℝ) :
    let v := fun x => max (u x - k) 0
    let G := fun i => {x | k < u x}.indicator (D i)
    (∑ i, ∫ x in Ω, G i x ^ 2) ^ 2 ≤ (∫ x in Ω, q x ^ 2) * ∫ x in Ω, v x ^ 2 := by
  let v := fun x => max (u x - k) 0
  let G := fun i => {x | k < u x}.indicator (D i)
  obtain ⟨hv, hg, φ, hφ, ha, hd⟩ := positive_part ho hΩ hc hu hD k
  have h := RobinTrace.test_limit hq (fun i => (hD i).1) ht hv hg hφ ha hd
  change (∫ x in Ω, q x * v x) + (∑ i, ∫ x in Ω, D i x * G i x) = 0 at h
  have hgg : (∑ i, ∫ x in Ω, G i x ^ 2) = -(∫ x in Ω, q x * v x) := by
    refine Eq.trans ?_ (eq_neg_of_add_eq_zero_right h)
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : k < u x <;> simp [G, hx, sq]
  have he {w z : E d → ℝ} (hw : MemLp w 2 (volume.restrict Ω))
      (hz : MemLp z 2 (volume.restrict Ω)) :
      ⟪hw.toLp w, hz.toLp z⟫ = ∫ x in Ω, w x * z x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hz.coeFn_toLp] with x hx hy
    rw [hx, hy, Real.inner_apply]
  change (∑ i, ∫ x in Ω, G i x ^ 2) ^ 2 ≤ _
  rw [hgg, neg_sq]
  simpa only [he hq hv, he hq hq, he hv hv, sq] using
    real_inner_mul_inner_self_le (hq.toLp _) (hv.toLp _)

private theorem upper (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω) (hc : HasInwardCover Ω)
    {K : ℝ} (hK : 1 ≤ K) (hk : Sparse Ω K) {u q : E d → ℝ} {D : Fin d → E d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hq : MemLp q 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (D i))
    (ht : ∀ φ, IsTestFunctionOn univ φ →
      (∫ x in Ω, q x * φ x) + (∑ i, ∫ x in Ω, D i x * partialDeriv i φ x) = 0) :
    ∀ᵐ x ∂volume.restrict Ω, u x ≤
      5 * √(64 * K^3 * ((∫ y in Ω, u y ^ 2) + ∫ y in Ω, q y ^ 2)) := by
  let μ := volume.restrict Ω
  let A := (∫ y, u y ^ 2 ∂μ) + ∫ y, q y ^ 2 ∂μ
  let M := √(64 * K^3 * A)
  have hu₀ : 0 ≤ ∫ y, u y ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hq₀ : 0 ≤ ∫ y, q y ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hK₀ := zero_lt_one.trans_le hK
  change ∀ᵐ x ∂μ, u x ≤ 5 * M
  by_cases hA : 0 < A
  swap
  · have hz : (∫ y, u y ^ 2 ∂μ) = 0 := by unfold A at hA; linarith
    have he := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x =>
      sq_nonneg (u x)) hu.integrable_sq).mp hz
    filter_upwards [he] with x hx
    have h : u x = 0 := sq_eq_zero_iff.mp hx
    rw [h]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hM : 0 < M := by unfold M; positivity
  have hMsq : M ^ 2 = 64 * K^3 * A := Real.sq_sqrt (by positivity)
  let k (j : ℕ) := 5 * M - 4 * M * (3/4 : ℝ)^j
  let v (j : ℕ) (x : E d) := max (u x - k j) 0
  let G (j : ℕ) (i : Fin d) := {x | k j < u x}.indicator (D i)
  let e j := ∫ x, v j x ^ 2 ∂μ
  let g j := ∑ i, ∫ x, G j i x ^ 2 ∂μ
  let w := hu.aestronglyMeasurable.mk u
  have hw : Measurable w := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : u =ᵐ[μ] w := hu.aestronglyMeasurable.ae_eq_mk
  let S r := {x | r < w x} ∩ Ω
  have hS (r) : MeasurableSet (S r) := (measurableSet_lt measurable_const hw).inter ho.measurableSet
  let m j := volume.real (S (k j))
  have hsub (r) : S r ⊆ Ω := inter_subset_right
  have hc' (j) := positive_part ho hΩ hc hu hD (k j)
  have he (j) : 0 ≤ e j := integral_nonneg fun _ => sq_nonneg _
  have hm (j) : 0 ≤ m j := measureReal_nonneg
  have hcheb {f : E d → ℝ} (hf : MemLp f 2 μ) {r b : ℝ}
      (hle : ∀ x ∈ Ω, u x = w x → r < u x → b ≤ f x ^ 2) :
      b * volume.real (S r) ≤ ∫ x, f x ^ 2 ∂μ := by
    let : IsFiniteMeasure (volume.restrict (S r)) :=
      isFiniteMeasure_restrict.mpr (hΩ.subset (hsub r)).measure_lt_top.ne
    have hμ : volume.restrict (S r) ≤ μ := Measure.restrict_mono_set _ (hsub r)
    have hh : (∫ _ in S r, b) ≤ ∫ x in S r, f x ^ 2 := by
      apply integral_mono_ae (integrable_const _) (hf.integrable_sq.mono_measure hμ)
      filter_upwards [ae_restrict_mem (hS r), ae_mono hμ heq] with x hx hx'
      exact hle x hx.2 hx' (hx'.symm ▸ (show r < w x from hx.1))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hh
    exact hh.trans (setIntegral_mono_set hf.integrable_sq (Eventually.of_forall fun x =>
      sq_nonneg _) (Eventually.of_forall fun x hx => hsub r hx))
  have hi : M^2 * m 0 ≤ A := by
    refine (hcheb hu (r := k 0) (b := M^2) ?_).trans (le_add_of_nonneg_right hq₀)
    intro x _ _ hx
    have hk₀ : k 0 = M := by unfold k; ring
    exact pow_le_pow_left₀ hM.le (hk₀ ▸ hx.le) 2
  have avg (j) : e j ≤ K * (1/4 : ℝ)^j * g j + K * 8^j * m j * e j := by
    obtain ⟨hv, hg, ha⟩ := hc' j
    refine hk (v j) (G j) hv hg ha (S (k j)) (hsub _) (hS _) ?_ j
    filter_upwards [heq, ae_restrict_mem ho.measurableSet] with x hx hx' hn
    exact max_eq_right (sub_nonpos.mpr (not_lt.mp fun h => hn ⟨h.trans_eq hx, hx'⟩))
  have test (j) : g j ^ 2 ≤ A * e j :=
    (excess ho hΩ hc hu hq hD ht (k j)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu₀) (he j))
  have step (j) : M^2 * (9/16 : ℝ)^j * m (j+1) ≤ e j := by
    refine hcheb (f := v j) (hc' j).1 (r := k (j+1)) ?_
    intro x _ _ hx
    have hh : M * (3/4 : ℝ)^j ≤ v j x := by
      refine le_max_of_le_left ?_
      unfold k at hx ⊢
      rw [pow_succ] at hx
      linarith
    have hp : (M * (3/4 : ℝ)^j)^2 = M^2 * (9/16 : ℝ)^j := by
      rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]; norm_num
    rw [← hp]
    exact pow_le_pow_left₀ (by positivity) hh 2
  have hsmall := level_iteration hK hM hA hMsq.ge m e g hm he hi avg test step
  have hz : volume.real (S (5*M)) = 0 := by
    refine le_antisymm (ge_of_tendsto' hsmall fun j => ?_) measureReal_nonneg
    refine measureReal_mono ?_ (hΩ.subset (hsub (k j))).measure_lt_top.ne
    intro x hx
    exact ⟨lt_of_le_of_lt (sub_le_self _ (by positivity : 0 ≤ 4*M*(3/4 : ℝ)^j))
      (show 5*M < w x from hx.1), hx.2⟩
  have hw' : ∀ᵐ x ∂μ, w x ≤ 5 * M := by
    rw [ae_iff, show {x | ¬ w x ≤ 5*M} = {x | 5*M < w x} by ext; simp]
    rw [show μ = volume.restrict Ω from rfl,
      Measure.restrict_apply (measurableSet_lt measurable_const hw)]
    exact (measureReal_eq_zero_iff (hΩ.subset (hsub _)).measure_lt_top.ne).mp hz
  exact heq.le.trans hw'

/-- On a bounded open set with an inward cover in dimension at most three there is a
positive constant `C` such that each `L²` function `u` with `L²` weak partials `D` and
`L²` Neumann Laplacian `q` satisfies `u² ≤ C (‖u‖₂² + ‖q‖₂²)` almost everywhere.
The Neumann identity is tested against all compact smooth whole-space functions. -/
public theorem exists_sq_bound (hd : d ≤ 3) (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) :
    ∃ C > (0 : ℝ), ∀ (u q : E d → ℝ) (D : Fin d → E d → ℝ),
      MemLp u 2 (volume.restrict Ω) → MemLp q 2 (volume.restrict Ω) →
      (∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (D i)) →
      (∀ φ, IsTestFunctionOn univ φ →
        (∫ x in Ω, q x * φ x) + (∑ i, ∫ x in Ω, D i x * partialDeriv i φ x) = 0) →
      ∀ᵐ x ∂volume.restrict Ω, u x ^ 2 ≤ C * ((∫ y in Ω, u y ^ 2) + ∫ y in Ω, q y ^ 2) := by
  obtain ⟨K, hK, hk⟩ := sparse hd ho hΩ hc
  have hK' := zero_lt_one.trans_le hK
  refine ⟨25 * (64 * K^3), by positivity, ?_⟩
  intro u q D hu hq hD ht
  have h₁ := upper ho hΩ hc hK hk hu hq hD ht
  have h₂ := upper ho hΩ hc hK hk hu.neg hq.neg (D := fun i => -D i)
    (fun i => ⟨(hD i).1.neg, fun φ hφ => by
      simpa only [Pi.neg_apply, neg_mul, integral_neg] using congrArg Neg.neg ((hD i).2 φ hφ)⟩)
    (fun φ hφ => by
      simpa only [Pi.neg_apply, neg_mul, integral_neg, Finset.sum_neg_distrib, ← neg_add,
        neg_zero] using congrArg Neg.neg (ht φ hφ))
  simp only [Pi.neg_apply, neg_sq] at h₂
  filter_upwards [h₁, h₂] with x hx hy
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_le'.mpr ⟨hx, hy⟩) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h
  linarith

end MathlibExt.Analysis.PDE.NeumannLevelBound
