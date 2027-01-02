/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.ContinuousMap

@[expose] public section

open scoped ENNReal

section
namespace MathlibExt.Analysis.FunctionalAnalysis.KreinRutmanWanted

-- N1
private theorem kr_pos_opNorm_le_norm_apply_one
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hA : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (A f) x) :
    ‖A‖ ≤ ‖A 1‖ := by
  refine A.opNorm_le_bound (norm_nonneg _) fun f =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  have hf : ∀ y, |f y| ≤ ‖f‖ := f.norm_coe_le_norm
  have g1 := hA (‖f‖ • 1 - f) (fun y => by simpa using (abs_le.1 (hf y)).2) x
  have g2 := hA (‖f‖ • 1 + f) (fun y => by
    simpa using neg_le_iff_add_nonneg'.1 (abs_le.1 (hf y)).1) x
  simp only [map_sub, map_add, map_smul, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul] at g1 g2
  have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A 1).norm_coe_le_norm x))
    (norm_nonneg f)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Let `K` be a compact topological space and let `A` be a positive continuous linear operator on
`C(K, ℝ)` with `‖A‖ < 1`. Then `Ring.inverse (1 - A)` is positive. -/
private theorem kr_inverse_one_sub_pos
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hA : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (A f) x)
    (hlt : ‖A‖ < 1) :
    ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (Ring.inverse (1 - A) f) x := by
  intro f hf x
  have hpow : ∀ n : ℕ, ∀ x, 0 ≤ ((A ^ n) f) x := fun n => by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [pow_succ']
      exact hA _ ih
  have hs := (summable_geometric_of_norm_lt_one (x := A) hlt).hasSum
  rw [geom_series_eq_inverse A hlt] at hs
  exact HasSum.nonneg (fun n => hpow n x) ((hs.mapL (ContinuousLinearMap.apply ℝ _ f)).mapL
    (ContinuousMap.evalCLM ℝ x))

-- N3
private theorem kr_resolvent_sub_eq
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (S : A) (ν : ℝ) (hν : ν ∈ resolventSet ℝ S) (t : ℝ)
    (ht : ‖t • resolvent S ν‖ < 1) :
    ν - t ∈ resolventSet ℝ S ∧
    resolvent S (ν - t) = Ring.inverse (1 - t • resolvent S ν) * resolvent S ν := by
  have hu : IsUnit (algebraMap ℝ A ν - S) := hν
  have h1 : (algebraMap ℝ A ν - S) * resolvent S ν = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : resolvent S ν * (algebraMap ℝ A ν - S) = 1 := Ring.inverse_mul_cancel _ hu
  have hcomm : Commute (algebraMap ℝ A ν - S) (1 - t • resolvent S ν) :=
    (Commute.one_right _).sub_right (Commute.smul_right (h1.trans h2.symm) t)
  have hkey : algebraMap ℝ A (ν - t) - S = (algebraMap ℝ A ν - S) * (1 - t • resolvent S ν) := by
    rw [mul_sub, mul_one, mul_smul_comm, h1, map_sub, Algebra.algebraMap_eq_smul_one t]
    abel
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_resolventSet_iff, hkey]
    exact hu.mul ⟨_, Units.val_oneSub _ ht⟩
  · rw [resolvent, hkey, Ring.mul_inverse_rev' hcomm]
    rfl

-- N12
private theorem kr_pos_eigenvector_of_sq
    {K : Type*} [TopologicalSpace K]
    (T : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hT : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (T f) x)
    (r : ℝ) (hr : 0 ≤ r)
    (g : C(K, ℝ)) (hg0 : g ≠ 0) (hg : ∀ x, 0 ≤ g x)
    (hgg : (T ^ 2) g = (r ^ 2) • g) :
    ∃ f : C(K, ℝ), f ≠ 0 ∧ (∀ x, 0 ≤ f x) ∧ T f = r • f := by
  have hTT : T (T g) = (r ^ 2) • g := by rw [← hgg, pow_two]; rfl
  rcases hr.eq_or_lt with rfl | hr
  · by_cases hTg : T g = 0
    · exact ⟨g, hg0, hg, by rw [hTg, zero_smul]⟩
    · exact ⟨T g, hTg, hT g hg, by simpa using hTT⟩
  · refine ⟨T g + r • g, fun h => hg0 (ContinuousMap.ext fun x => ?_),
      fun x => add_nonneg (hT g hg x) (mul_nonneg hr.le (hg x)), ?_⟩
    · have hx : (T g) x + r * g x = 0 := DFunLike.congr_fun h x
      have h0 : r * g x = 0 := by linarith [hT g hg x, mul_nonneg hr.le (hg x)]
      exact (mul_eq_zero.1 h0).resolve_left hr.ne'
    · rw [map_add, map_smul, hTT, smul_add, smul_smul, pow_two, add_comm]

-- N6
private theorem kr_one_le_norm_resolvent_mul
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (S : A) (ρ μ : ℝ)
    (hρ : ρ ∈ spectrum ℝ S) (hμ : μ ∈ resolventSet ℝ S) :
    1 ≤ ‖resolvent S μ‖ * |μ - ρ| := by
  by_contra! hcon
  have hmem := (kr_resolvent_sub_eq S μ hμ (μ - ρ) (by
    rwa [norm_smul, Real.norm_eq_abs, mul_comm])).1
  rw [sub_sub_cancel] at hmem
  exact hρ hmem

-- N4
private theorem kr_resolvent_pos_of_norm_lt
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (S : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hS : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (S f) x)
    (μ : ℝ) (hμ : ‖S‖ < μ) :
    ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (resolvent S μ f) x := by
  intro f hf x
  have hμpos : 0 < μ := lt_of_le_of_lt (norm_nonneg S) hμ
  have hform : μ • resolvent S μ = Ring.inverse (1 - μ⁻¹ • S) := by
    simpa [resolvent, Units.smul_def] using
      spectrum.units_smul_resolvent_self (r := Units.mk0 μ hμpos.ne') (a := S)
  have h := kr_inverse_one_sub_pos (μ⁻¹ • S)
    (fun f hf x => mul_nonneg (inv_pos.mpr hμpos).le (hS f hf x))
    ((norm_smul_of_nonneg (inv_pos.mpr hμpos).le S).trans_lt ((inv_mul_lt_one₀ hμpos).2 hμ)) f hf x
  rw [← hform] at h
  exact nonneg_of_mul_nonneg_right h hμpos

-- N5
private theorem kr_resolvent_pos_sub
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (S : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (ν : ℝ) (hν : ν ∈ resolventSet ℝ S)
    (hRpos : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (resolvent S ν f) x)
    (t : ℝ) (ht0 : 0 ≤ t) (ht : t * ‖resolvent S ν‖ < 1) :
    ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (resolvent S (ν - t) f) x := by
  intro f hf
  have hnorm := (norm_smul_of_nonneg ht0 (resolvent S ν)).trans_lt ht
  -- Applying the lemma to `S` and `ν` alone first keeps the instance unification fast.
  have hsub := kr_resolvent_sub_eq S ν
  rw [(hsub hν t hnorm).2]
  exact kr_inverse_one_sub_pos (t • resolvent S ν)
    (fun g hg x => mul_nonneg ht0 (hRpos g hg x)) hnorm (resolvent S ν f) (hRpos f hf)

/-- In a complete normed ring that is a normed algebra over `ℝ`, the spectral radius of every
element over `ℝ` is finite. -/
private theorem kr_spectralRadius_ne_top
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a : A) :
    spectralRadius ℝ a ≠ ⊤ :=
  (lt_of_le_of_lt (spectralRadius_le_eNorm _ a) ENNReal.coe_lt_top).ne

-- N11
private theorem kr_sq_spectralRadius_mem_spectrum_sq
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) (hne : (spectrum ℝ a).Nonempty) :
    (spectralRadius ℝ a).toReal ^ 2 ∈ spectrum ℝ (a ^ 2) ∧
    ∀ μ : ℝ, (spectralRadius ℝ a).toReal ^ 2 < μ → μ ∈ resolventSet ℝ (a ^ 2) := by
  have hfin := kr_spectralRadius_ne_top a
  refine ⟨?_, fun μ hμ => ?_⟩
  · rcases Real.spectralRadius_mem_spectrum_or (a := a) hne with h | h
    · exact spectrum.pow_mem_pow a 2 h
    · simpa only [neg_sq] using spectrum.pow_mem_pow a 2 h
  have hrs := (Real.lt_sqrt ENNReal.toReal_nonneg).mpr hμ
  have hres : ∀ k : ℝ, |k| = Real.sqrt μ → IsUnit (algebraMap ℝ A k - a) := fun k hk =>
    spectrum.mem_resolventSet_of_spectralRadius_lt
      ((ENNReal.toReal_lt_toReal hfin ENNReal.coe_ne_top).1 (by
        rwa [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs, hk]))
  have hfac : algebraMap ℝ A μ - a ^ 2 =
      (algebraMap ℝ A (Real.sqrt μ) - a) * -(algebraMap ℝ A (-Real.sqrt μ) - a) := by
    nth_rw 1 [← Real.sq_sqrt ((sq_nonneg _).trans hμ.le)]
    rw [map_pow, map_neg, neg_sub, sub_neg_eq_add, pow_two, pow_two, sub_mul, mul_add, mul_add,
      Algebra.commutes (Real.sqrt μ) a]
    abel
  rw [spectrum.mem_resolventSet_iff, hfac]
  exact (hres _ (abs_of_nonneg (Real.sqrt_nonneg μ))).mul
    (hres _ (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg μ)])).neg

/-- In a complete normed ring that is a normed algebra over `ℝ`, the resolvent of `S` is continuous
at every point `ν` of the resolvent set of `S` over `ℝ`. -/
private theorem kr_continuousAt_resolvent
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (S : A) {ν : ℝ} (hν : ν ∈ resolventSet ℝ S) : ContinuousAt (resolvent S) ν :=
  (NormedRing.inverse_continuousAt hν.unit).comp (f := fun μ => algebraMap ℝ A μ - S)
    ((continuous_algebraMap ℝ A).continuousAt.sub continuousAt_const)

-- N7
private theorem kr_resolvent_pos_of_gt
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (S : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hS : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (S f) x)
    (ρ : ℝ)
    (hres : ∀ μ : ℝ, ρ < μ → μ ∈ resolventSet ℝ S) :
    ∀ μ : ℝ, ρ < μ → ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (resolvent S μ f) x := by
  by_contra hcon
  -- The set `B` of all `μ > ρ` whose resolvent is not positive is bounded above. The resolvent at
  -- `sSup B` is positive by continuity, and hence so is the resolvent just below `sSup B`.
  set B : Set ℝ := {μ | ρ < μ ∧ ¬ ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (resolvent S μ f) x} with
      hBdef
  have hBne : B.Nonempty := by simpa [hBdef, Set.Nonempty] using hcon
  have hBdd : BddAbove B := ⟨‖S‖, fun b hb => not_lt.1 fun hlt =>
    hb.2 (kr_resolvent_pos_of_norm_lt S hS b hlt)⟩
  obtain ⟨b₀, hb₀⟩ := hBne
  have hrs : ρ < sSup B := lt_of_lt_of_le hb₀.1 (le_csSup hBdd hb₀)
  have hcont : ContinuousAt (resolvent S) (sSup B) := kr_continuousAt_resolvent S (hres _ hrs)
  have hs_pos : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (resolvent S (sSup B) f) x := by
    intro f hf x
    have htend : Filter.Tendsto (fun μ => (resolvent S μ f) x)
        (nhdsWithin (sSup B) (Set.Ioi (sSup B))) (nhds ((resolvent S (sSup B) f) x)) :=
      (((continuous_eval_const x).comp (continuous_eval_const f)).continuousAt.comp
        hcont).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun μ hμ => ?_)
    by_contra hnc
    exact (le_csSup hBdd ⟨hrs.trans hμ, fun h => hnc (h f hf x)⟩).not_gt hμ
  have hδ : 0 < (‖resolvent S (sSup B)‖ + 1)⁻¹ := by positivity
  obtain ⟨b, hb, hlt⟩ := exists_lt_of_lt_csSup ⟨b₀, hb₀⟩ (sub_lt_self (sSup B) hδ)
  refine hb.2 (sub_sub_cancel (sSup B) b ▸ kr_resolvent_pos_sub S (sSup B) (hres _ hrs) hs_pos
    (sSup B - b) (sub_nonneg.2 (le_csSup hBdd hb)) ?_)
  calc _ ≤ (‖resolvent S (sSup B)‖ + 1)⁻¹ * ‖resolvent S (sSup B)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (resolvent S (sSup B)))
    _ < 1 := by
        rw [inv_mul_lt_one₀ (by positivity)]
        exact lt_add_one _

-- N8
private theorem kr_exists_approx_pos_eigenvector
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (S : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hS : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (S f) x)
    (ρ : ℝ) (hρ : ρ ∈ spectrum ℝ S)
    (hres : ∀ μ : ℝ, ρ < μ → μ ∈ resolventSet ℝ S)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : C(K, ℝ), (∀ x, 0 ≤ v x) ∧ ‖v‖ = 1 ∧ ‖S v - ρ • v‖ ≤ 2 * δ := by
  have hμρ : ρ < ρ + δ := lt_add_of_pos_right _ hδ
  have hRpos := kr_resolvent_pos_of_gt S hS ρ hres (ρ + δ) hμρ
  set u := resolvent S (ρ + δ) 1
  have hu_ge : 1 ≤ ‖u‖ * δ := by
    have h := kr_one_le_norm_resolvent_mul S ρ (ρ + δ) hρ (hres _ hμρ)
    rw [add_sub_cancel_left, abs_of_pos hδ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (kr_pos_opNorm_le_norm_apply_one _ hRpos) hδ.le)
  have hu_pos : 0 < ‖u‖ := pos_of_mul_pos_left (one_pos.trans_le hu_ge) hδ.le
  have hv_norm : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  have key : (ρ + δ) • u - S u = 1 := DFunLike.congr_fun (Ring.mul_inverse_cancel _
    (spectrum.mem_resolventSet_iff.mp (hres _ hμρ))) (1 : C(K, ℝ))
  refine ⟨‖u‖⁻¹ • u, fun x => mul_nonneg (inv_pos.mpr hu_pos).le (hRpos 1 (fun x => by simp) x),
    hv_norm, ?_⟩
  have hmain : S (‖u‖⁻¹ • u) - ρ • (‖u‖⁻¹ • u)
      = δ • (‖u‖⁻¹ • u) - ‖u‖⁻¹ • (1 : C(K, ℝ)) := by
    rw [map_smul, ← key]
    module
  have hone : ‖(1 : C(K, ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by simp
  rw [hmain]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hv_norm, norm_smul, norm_inv, norm_norm, Real.norm_of_nonneg hδ.le]
  have hinv : ‖u‖⁻¹ ≤ δ := by rwa [inv_le_iff_one_le_mul₀ hu_pos, mul_comm]
  nlinarith [mul_le_mul_of_nonneg_left hone (inv_pos.mpr hu_pos).le]

-- N9
private theorem kr_exists_eigenvector_of_approx
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (S : C(K, ℝ) →L[ℝ] C(K, ℝ)) (hS : IsCompactOperator S)
    (ρ : ℝ) (hρ : ρ ≠ 0)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ v : C(K, ℝ), (∀ x, 0 ≤ v x) ∧ ‖v‖ = 1 ∧ ‖S v - ρ • v‖ ≤ ε) :
    ∃ v : C(K, ℝ), v ≠ 0 ∧ (∀ x, 0 ≤ v x) ∧ S v = ρ • v := by
  choose vn hpos hnorm hvn using fun n : ℕ =>
    happrox (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨w, -, φ, hφmono, hφlim⟩ := (hS.isCompact_closure_image_closedBall 1).tendsto_subseq
    fun n => subset_closure ⟨vn n, mem_closedBall_zero_iff.2 (hnorm n).le, rfl⟩
  have he : Filter.Tendsto (fun k : ℕ => S (vn (φ k)) - ρ • vn (φ k)) Filter.atTop (nhds 0) :=
    (squeeze_zero_norm hvn tendsto_one_div_add_atTop_nhds_zero_nat).comp hφmono.tendsto_atTop
  have hlim : Filter.Tendsto (fun k : ℕ => vn (φ k)) Filter.atTop (nhds (ρ⁻¹ • w)) := by
    simpa [Function.comp_def, smul_smul, inv_mul_cancel₀ hρ] using (hφlim.sub he).const_smul ρ⁻¹
  refine ⟨ρ⁻¹ • w, fun hz => ?_, fun x => ge_of_tendsto
    (((continuous_eval_const x).tendsto _).comp hlim) (Filter.Eventually.of_forall fun k =>
      hpos (φ k) x), ?_⟩
  · have h1 := tendsto_nhds_unique hlim.norm (by simpa only [hnorm] using tendsto_const_nhds)
    rw [hz, norm_zero] at h1
    exact zero_ne_one h1
  · rw [smul_inv_smul₀ hρ]
    exact tendsto_nhds_unique ((S.continuous.tendsto _).comp hlim) hφlim

/--
**Krein–Rutman theorem for $C(K)$.** Let $K$ be a compact topological space (not necessarily
Hausdorff) and let $T$ be a compact
bounded linear operator on the real Banach space $C(K, \mathbb{R})$ of continuous real functions
on $K$ that is positive: $Tf \ge 0$ pointwise whenever $f \ge 0$ pointwise. Let $r(T)$ be the
spectral radius of $T$, the supremum of $|\lambda|$ over the real spectrum of $T$. If $r(T) > 0$,
then there is a nonzero $f \in C(K, \mathbb{R})$ with $f \ge 0$ pointwise and $Tf = r(T) f$.
The usual statement for a compact Hausdorff space $K$ is the special case.

Proves `Wanted` entry `krein_rutman`.

Source: M. G. Krein and M. A. Rutman,
Linear operators leaving invariant a cone in a Banach space,
Uspekhi Mat. Nauk 3 (1948), 1–95, positive compact operator principal eigenvalue; Deimling,
Nonlinear Functional Analysis; Lean states `C(K, ℝ)` compact positive case with spectralRadius
eigenvector and nonnegativity.
-/
theorem krein_rutman
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (T : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hT_compact : IsCompactOperator T)
    (hT_pos : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (T f) x)
    (hr : (0 : ℝ≥0∞) < spectralRadius ℝ T) :
    ∃ f : C(K, ℝ), f ≠ 0 ∧ (∀ x, 0 ≤ f x) ∧ T f = (spectralRadius ℝ T).toReal • f := by
  have hr_pos : 0 < (spectralRadius ℝ T).toReal := ENNReal.toReal_pos hr.ne'
    (kr_spectralRadius_ne_top T)
  have hne : (spectrum ℝ T).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    simp [spectralRadius_eq_of_unital, hcon] at hr
  have hN11 := kr_sq_spectralRadius_mem_spectrum_sq T hne
  have hT2_pos : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ ((T ^ 2) f) x := fun f hf => by
    rw [pow_two]
    exact hT_pos _ (hT_pos _ hf)
  obtain ⟨g, hg0, hgpos, hgg⟩ := kr_exists_eigenvector_of_approx (T ^ 2)
    (by rw [pow_two]; exact hT_compact.comp_clm T) ((spectralRadius ℝ T).toReal ^ 2)
    (pow_pos hr_pos 2).ne' fun ε hε => by
      simpa [mul_div_cancel₀] using
        kr_exists_approx_pos_eigenvector (T ^ 2) hT2_pos _ hN11.1 hN11.2 (ε / 2) (half_pos hε)
  exact kr_pos_eigenvector_of_sq T hT_pos _ hr_pos.le g hg0 hgpos hgg

end MathlibExt.Analysis.FunctionalAnalysis.KreinRutmanWanted
end
