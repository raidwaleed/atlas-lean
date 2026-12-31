/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.Analysis.Complex.Hurwitz
import MathlibExt.Analysis.Complex.LocalNormalForm
import MathlibExt.Analysis.Complex.NormalFamilies

/-!
# Riemann mapping theorem

`riemannMapping_normalized`: if `U ≠ ℂ` is open and simply connected and `z₀ ∈ U`, then some
function, holomorphic on `U`, maps `U` bijectively onto the open unit disc, sends `z₀` to `0` and
has positive real derivative at `z₀`. Any two such functions agree on `U`.

The proof fixes a point `z₁ ≠ z₀` of `U` and studies the *extremal family* of all functions that are
holomorphic and injective on `U`, map `U` into the disc and send `z₀` to `0`.

* The family is nonempty: for `a ∉ U`, a holomorphic square root of `z - a` on `U` omits a disc.
* Some `f` in the family has the largest `‖f z₁‖`, by the theorems of Montel and Hurwitz and the
  maximum principle. As `f` is injective, `deriv f z₀ ≠ 0`, so after a rotation it is positive.
* Such an `f` maps `U` onto the disc. Otherwise a square root, taken between two Möbius maps, gives
  `f = Ψ ∘ F` on `U` with `F` in the family and `Ψ` a holomorphic self-map of the disc that fixes
  `0` and is not injective. Then `‖f z₁‖ < ‖F z₁‖` by the Schwarz lemma.
* If `g` in the family also maps `U` onto the disc, then `f = k ∘ g` on `U` for a holomorphic
  self-map `k` of the disc that fixes `0`. As `‖g z₁‖ ≤ ‖f z₁‖`, the Schwarz lemma makes `k` a
  rotation. If `deriv g z₀` is positive too, this rotation is the identity.
-/

namespace MathlibExt.Analysis.Complex.RiemannMappingWanted

open Filter Metric Set
open scoped ComplexConjugate ComplexOrder Topology

/-- The extremal family: holomorphic injective maps `U → ball 0 1` sending `z₀` to `0`. -/
private def rmap_Fam (U : Set ℂ) (z₀ : ℂ) : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f U ∧ Set.InjOn f U ∧ Set.MapsTo f U (ball 0 1) ∧ f z₀ = 0}

/-- For `a` in the unit disc there are holomorphic self-maps `φ` and `ψ` of the disc such that
`φ a = 0` and `ψ (φ w) = w` for every `w` in the disc. -/
private lemma rmap_exists_mob {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : ∃ φ ψ : ℂ → ℂ, φ a = 0 ∧
    (DifferentiableOn ℂ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (ball 0 1)) ∧
    (DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) (ball 0 1)) ∧
    LeftInvOn ψ φ (ball 0 1) := by
  have hlt : ∀ b ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, ‖w - b‖ < ‖1 - w * conj b‖ := by
    intro b hb w hw
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _)] at hb hw
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im] at hb hw ⊢
    nlinarith [mul_pos (sub_pos.2 hb) (sub_pos.2 hw)]
  have hne : ∀ b ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, 1 - w * conj b ≠ 0 := fun b hb w hw =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (hlt b hb w hw))
  have hmob : ∀ b ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun w => (w - b) / (1 - w * conj b)) (ball 0 1) ∧
      MapsTo (fun w => (w - b) / (1 - w * conj b)) (ball 0 1) (ball 0 1) := fun b hb =>
    ⟨.fun_div (by fun_prop) (by fun_prop) (hne b hb), fun w hw => by
      rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 (hne b hb w hw))]
      exact hlt b hb w hw⟩
  -- `φ w = (w - a) / (1 - w ā)`, and `ψ` is the same map for `-a`.
  have ha' : -a ∈ ball (0 : ℂ) 1 := by simpa using ha
  refine ⟨_, _, by simp, hmob a ha, hmob (-a) ha', fun w hw => ?_⟩
  have h1 := hne a ha w hw
  have h2 := hne (-a) ha' _ ((hmob a ha).2 hw)
  simp only [map_neg] at h2 ⊢
  rw [div_eq_iff h2]
  field_simp
  ring

/-- Let `U` be open and simply connected, and let `G` be holomorphic, nowhere zero and injective on
`U`. Then some `s`, holomorphic and injective on `U`, satisfies `s z ^ 2 = G z` for every `z`. -/
private lemma rmap_exists_sqrt {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U) (hG0 : ∀ z ∈ U, G z ≠ 0) (hinj : InjOn G U) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ InjOn s U ∧ ∀ z, s z ^ 2 = G z := by
  obtain ⟨s, hsc, hsq⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hG.continuousOn
    (fun ⟨z, hz, h⟩ => hG0 z hz h) two_ne_zero
  refine ⟨s, fun x hx => ?_, fun z hz w hw h => hinj hz hw (by rw [← hsq z, ← hsq w, h]), hsq⟩
  -- Near `x`, `s` is `G` followed by a local inverse of `w ↦ w ^ 2` at `s x ≠ 0`.
  have hxU := hUo.mem_nhds hx
  have h2 : 2 * s x ≠ 0 := mul_ne_zero two_ne_zero fun h => hG0 x hx (by simp [← hsq x, h])
  have hp : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * s x) (s x) := by
    simpa using hasStrictDerivAt_pow 2 (s x)
  have hl := (hp.to_localInverse h2).hasDerivAt.differentiableAt
  rw [hsq x] at hl
  refine ((hl.comp x (hG.differentiableAt hxU)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(hsc.continuousAt hxU).eventually (hp.eventually_left_inverse h2)] with y hy
  rw [Function.comp_apply, ← hsq y, hy]

/-- A function that is holomorphic and injective on an open set `U` has nonzero derivative at every
point of `U`. -/
private lemma rmap_deriv_ne_zero_of_injOn {U : Set ℂ} (hUo : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U)
    {a : ℂ} (ha : a ∈ U) : deriv f a ≠ 0 := by
  have haU := hUo.mem_nhds ha
  -- Near `a`, `f = f a + k ^ n` with `k` a local coordinate and `n ≥ 1`.
  obtain ⟨n, hn, k, s, hs, has, hk0, hκ, hk, -, hnf⟩ :=
    (hf.analyticAt haU).exists_eq_add_pow fun hev => by
      obtain ⟨z, ⟨hz, hzU⟩, hne⟩ :=
        (infinite_of_mem_nhds a (hev.and haU)).nontrivial.exists_ne a
      exact hne (hinj hzU ha hz)
  have hkS : k '' (U ∩ s) ∈ 𝓝 (0 : ℂ) := by
    rw [← hk0, ← (hk a has).hasStrictDerivAt.map_nhds_eq hκ]
    exact image_mem_map (inter_mem haU (hs.mem_nhds has))
  -- For a primitive `n`-th root of unity `ζ`, some `t ≠ 0` and `ζ * t` are values of `k` on
  -- `U ∩ s`. As `f` takes the same value at the two points, `ζ = 1` and `n = 1`.
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  obtain ⟨t, ⟨⟨z₁, h₁, hk₁⟩, z₂, h₂, hk₂⟩, ht⟩ := (infinite_of_mem_nhds 0 (inter_mem hkS
    ((continuous_const_mul _).tendsto' 0 0 (mul_zero _) hkS))).nontrivial.exists_ne 0
  have h12 : z₁ = z₂ := hinj h₁.1 h₂.1 (by
    rw [hnf _ h₁.2, hnf _ h₂.2, hk₁, hk₂, mul_pow, hζ.pow_eq_one, one_mul])
  rw [← h12, hk₁] at hk₂
  obtain rfl : n = 1 :=
    hζ.unique (IsPrimitiveRoot.one_right_iff.2 ((mul_eq_right₀ ht).1 hk₂.symm))
  rw [(eventuallyEq_of_mem (hs.mem_nhds has) hnf).deriv_eq]
  simpa using hκ

/-- For an open simply connected set `U ≠ ℂ` and `z₀ ∈ U`, the extremal family is nonempty. -/
private lemma rmap_fam_nonempty {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    (rmap_Fam U z₀).Nonempty := by
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem _).1 hU
  have ha0 : ∀ z ∈ U, z - a ≠ 0 := fun z hz h => ha (sub_eq_zero.1 h ▸ hz)
  obtain ⟨s, hsd, hsi, hsq⟩ := rmap_exists_sqrt hUo hUc (G := fun z => z - a) (by fun_prop) ha0
    sub_left_injective.injOn
  -- `s '' U` contains a closed ball about `s z₀`, but no point `-s z` with `z ∈ U`.
  have hsU : s '' U ∈ 𝓝 (s z₀) := by
    rw [← (hsd.analyticAt (hUo.mem_nhds hz₀)).hasStrictDerivAt.map_nhds_eq
      (rmap_deriv_ne_zero_of_injOn hUo hsd hsi hz₀)]
    exact image_mem_map (hUo.mem_nhds hz₀)
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hsU
  have hlt : ∀ z ∈ U, r < ‖s z₀ + s z‖ := fun z hz => by
    by_contra! hle
    obtain ⟨w, hw, hws⟩ := hrs (show -s z ∈ closedBall (s z₀) r by
      rwa [mem_closedBall_iff_norm', sub_neg_eq_add])
    obtain rfl : w = z := sub_left_injective (b := a) (by simp only [← hsq, hws, neg_sq])
    exact ha0 w hw (by rw [← hsq, self_eq_neg.1 hws, zero_pow two_ne_zero])
  -- So `g = r / (s z₀ + s)` maps `U` into the disc.
  set g : ℂ → ℂ := fun z => r / (s z₀ + s z)
  have hg : DifferentiableOn ℂ g U := (differentiableOn_const _).fun_div (hsd.const_add _)
    fun z hz => norm_pos_iff.1 (hr.trans (hlt z hz))
  have hgi : InjOn g U := fun z hz w hw h =>
    hsi hz hw (by simpa [g, div_eq_mul_inv, hr.ne'] using h)
  have hgm : MapsTo g U (ball 0 1) := fun z hz => by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (div_lt_one (hr.trans (hlt z hz))).2 (hlt z hz)
  obtain ⟨φ, ψ, hφ0, ⟨hφ, hφm⟩, -, hψφ⟩ := rmap_exists_mob (hgm hz₀)
  exact ⟨φ ∘ g, hφ.comp hg hgm, hψφ.injOn.comp hgi hgm, hφm.comp hgm, hφ0⟩

/-- Let `U ≠ ℂ` be open and simply connected, and let `z₀ ≠ z₁` be points of `U`. Then some `f` in
the extremal family of `U` and `z₀` satisfies `‖g z₁‖ ≤ ‖f z₁‖` for every `g` in the family. -/
private lemma rmap_exists_maximizer {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ U) (hz₁ : z₁ ∈ U)
    (hne : z₁ ≠ z₀) : ∃ f ∈ rmap_Fam U z₀, ∀ g ∈ rmap_Fam U z₀, ‖g z₁‖ ≤ ‖f z₁‖ := by
  obtain ⟨f₀, hf₀⟩ := rmap_fam_nonempty hUo hUc hU hz₀
  have hle : ∀ f ∈ rmap_Fam U z₀, ∀ z ∈ U, ‖f z‖ ≤ 1 := fun f hf z hz =>
    (mem_ball_zero_iff.1 (hf.2.2.1 hz)).le
  have hbdd : BddAbove ((fun f => ‖f z₁‖) '' rmap_Fam U z₀) :=
    ⟨1, forall_mem_image.2 fun f hf => hle f hf z₁ hz₁⟩
  -- A maximizing sequence has a locally uniformly convergent subsequence, by Montel's theorem.
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup (Set.Nonempty.image _ ⟨f₀, hf₀⟩) hbdd
  choose F hF hFu using huS
  obtain ⟨φ, hφ, f, hfd, hlim⟩ := NormalFamilies.montel hUo F (fun n => (hF n).1)
    (NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le hUo zero_le_one
      fun n => hle _ (hF n))
  have hf0 : f z₀ = 0 := tendsto_nhds_unique (hlim.tendsto_at hz₀)
    (tendsto_const_nhds.congr fun n => (hF (φ n)).2.2.2.symm)
  have hmax : ∀ g ∈ rmap_Fam U z₀, ‖g z₁‖ ≤ ‖f z₁‖ := fun g hg => by
    rw [tendsto_nhds_unique (hlim.tendsto_at hz₁).norm
      ((hu.congr fun n => (hFu n).symm).comp hφ.tendsto_atTop)]
    exact le_csSup hbdd ⟨g, hg, rfl⟩
  have hf1 : f z₁ ≠ 0 := fun h =>
    hne (hf₀.2.1 hz₁ hz₀ (by simpa [h, hf₀.2.2.2] using hmax f₀ hf₀))
  have hfle : ∀ z ∈ U, ‖f z‖ ≤ 1 := fun z hz =>
    le_of_tendsto' (hlim.tendsto_at hz).norm fun n => hle _ (hF _) z hz
  have hUp : IsPreconnected U := hUc.isPathConnected.isConnected.isPreconnected
  refine ⟨f, ⟨hfd, fun a ha b hb hab => ?_, fun z hz => ?_, hf0⟩, hmax⟩
  · -- If `a ≠ b`, then `F n - F n a` has no zero in some ball about `b`. As `f b = f a`, Hurwitz's
    -- theorem makes `f` constant on this ball, hence on `U`, but `f z₀ = 0 ≠ f z₁`.
    by_contra hab'
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hUo.sdiff (isClosed_singleton (x := a))) b
      ⟨hb, Ne.symm hab'⟩
    have hsubU : ball b ε ⊆ U := fun z hz => (hsub hz).1
    have hconv := (hlim.mono hsubU).sub
      ((hlim.tendsto_at ha).tendstoUniformlyOn_const (ball b ε)).tendstoLocallyUniformlyOn
    refine hconv.ne_zero_of_exists_ne_zero (.of_forall fun n => ((hF _).1.sub_const _).mono hsubU)
      isOpen_ball (convex_ball b ε).isPreconnected (.of_forall fun n z hz h =>
        (hsub hz).2 ((hF _).2.1 (hsubU hz) ha (sub_eq_zero.1 h))) ?_ b (mem_ball_self hε)
      (sub_eq_zero.2 hab.symm)
    by_contra! h
    have heq := (hfd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hUp hb (eventuallyEq_of_mem (ball_mem_nhds b hε) fun z hz => sub_eq_zero.1 (h z hz))
    exact hf1 ((heq hz₁).trans ((heq hz₀).symm.trans hf0))
  · -- If `‖f z‖ = 1`, then `f` is constant on `U` by the maximum principle, but `f z₀ = 0`.
    refine mem_ball_zero_iff.2 ((hfle z hz).lt_of_ne fun h => ?_)
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUp hUo hfd hz
      (fun w hw => by simpa [h] using hfle w hw) hz₀
    simp [show f z = 0 from heq.symm.trans hf0] at h

/-- Equality in the Schwarz lemma: let `h` be a holomorphic self-map of the unit disc with
`h 0 = 0`, and let `‖w‖ ≤ ‖h w‖` for some `w ≠ 0` in the disc. Then `h` is multiplication by a
constant of norm `1` on the disc. -/
private lemma rmap_schwarz {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hm : MapsTo h (ball 0 1) (ball 0 1)) (h0 : h 0 = 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hw0 : w ≠ 0) (hle : ‖w‖ ≤ ‖h w‖) :
    ∃ C : ℂ, ‖C‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, h z = z * C := by
  have hm' : MapsTo h (ball 0 1) (closedBall (h 0) 1) :=
    h0.symm ▸ hm.mono_right ball_subset_closedBall
  have hC : ‖dslope h 0 w‖ = 1 / 1 :=
    (Complex.norm_dslope_le_div_of_mapsTo_ball hd hm' hw).antisymm (by
      rw [dslope_of_ne _ hw0, slope_def_field, h0, sub_zero, sub_zero, norm_div, div_one]
      exact (one_le_div (norm_pos_iff.2 hw0)).2 hle)
  exact ⟨dslope h 0 w, by simpa using hC, fun z hz => by
    simpa [h0] using Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hm' hw hC hz⟩

/-- Let `U` be open and simply connected, let `z₀ ≠ z₁` be points of `U`, and let `f` in the
extremal family of `U` and `z₀` satisfy `‖g z₁‖ ≤ ‖f z₁‖` for every `g` in the family. Then `f` maps
`U` bijectively onto the unit disc. -/
private lemma rmap_maximizer_bijOn {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ U) (hz₁ : z₁ ∈ U) (hne : z₁ ≠ z₀)
    {f : ℂ → ℂ} (hf : f ∈ rmap_Fam U z₀) (hmax : ∀ g ∈ rmap_Fam U z₀, ‖g z₁‖ ≤ ‖f z₁‖) :
    BijOn f U (ball 0 1) := by
  obtain ⟨hfd, hfi, hfm, hf0⟩ := hf
  refine ⟨hfm, hfi, fun c hc => ?_⟩
  by_contra hcf
  -- If `f` misses `c`, take a square root `s` of `φ ∘ f`, where `φ c = 0`, and move `s z₀` to `0`.
  obtain ⟨φ, ψ, hφc, ⟨hφ, hφm⟩, ⟨hψ, hψm⟩, hψφ⟩ := rmap_exists_mob hc
  have hφf : ∀ z ∈ U, φ (f z) ≠ 0 := fun z hz h =>
    hcf ⟨z, hz, hψφ.injOn (hfm hz) hc (h.trans hφc.symm)⟩
  obtain ⟨s, hsd, hsi, hsq⟩ := rmap_exists_sqrt hUo hUc (G := fun z => φ (f z))
    (hφ.comp hfd hfm) hφf (hψφ.injOn.comp hfi hfm)
  have hsqm : ∀ w : ℂ, w ^ 2 ∈ ball (0 : ℂ) 1 ↔ w ∈ ball (0 : ℂ) 1 := fun w => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_pow, sq_lt_one_iff₀ (norm_nonneg _)]
  have hsm : MapsTo s U (ball 0 1) := fun z hz => (hsqm _).1 (hsq z ▸ hφm (hfm hz))
  obtain ⟨φ', ψ', hφs, ⟨hφ', hφm'⟩, ⟨hψ', hψm'⟩, hψφ'⟩ := rmap_exists_mob (hsm hz₀)
  have hF : (fun z => φ' (s z)) ∈ rmap_Fam U z₀ :=
    ⟨hφ'.comp hsd hsm, hψφ'.injOn.comp hsi hsm, hφm'.comp hsm, hφs⟩
  -- Then `f = Ψ ∘ φ' ∘ s` on `U` for the self-map `Ψ w = ψ (ψ' w ^ 2)` of the disc, which is a
  -- rotation as `f` is a maximizer.
  have hΨ : ∀ z ∈ U, ψ (ψ' (φ' (s z)) ^ 2) = f z := fun z hz => by
    rw [hψφ' (hsm hz), hsq, hψφ (hfm hz)]
  obtain ⟨C, hC, hE⟩ := rmap_schwarz (h := fun w => ψ (ψ' w ^ 2))
    (hψ.comp (hψ'.fun_pow 2) fun w hw => (hsqm _).2 (hψm' hw))
    (fun w hw => hψm ((hsqm _).2 (hψm' hw))) (by simpa only [hφs, hf0] using hΨ z₀ hz₀)
    (hF.2.2.1 hz₁) (fun h => hne (hF.2.1 hz₁ hz₀ (h.trans hφs.symm)))
    (by simpa only [hΨ z₁ hz₁] using hmax _ hF)
  -- But `Ψ` takes the same value at `φ' (s z₀)` and `φ' (-s z₀)`, and `s z₀ ≠ 0`.
  have hsm' : -s z₀ ∈ ball (0 : ℂ) 1 := by simpa using hsm hz₀
  have h0 : φ' (-s z₀) * C = φ' (s z₀) * C := by
    rw [← hE _ (hφm' hsm'), ← hE _ (hφm' (hsm hz₀)), hψφ' hsm', hψφ' (hsm hz₀), neg_sq]
  have h1 := hψφ'.injOn hsm' (hsm hz₀) (mul_right_cancel₀ (norm_pos_iff.1 (hC ▸ one_pos)) h0)
  exact hφf z₀ hz₀ (by rw [← hsq, neg_eq_self.1 h1, zero_pow two_ne_zero])

/-- Let `U` be open, let `f` be holomorphic on `U` and map `U` bijectively onto the unit disc, and
let `g` be holomorphic on `U` with values in the unit disc. Then `g = h ∘ f` on `U` for some
holomorphic self-map `h` of the disc. -/
private lemma rmap_exists_comp_eq {U : Set ℂ} (hUo : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hfb : BijOn f U (ball 0 1))
    (hg : DifferentiableOn ℂ g U) (hgm : MapsTo g U (ball 0 1)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧
      ∀ z ∈ U, h (f z) = g z := by
  have hinv := hfb.injOn.leftInvOn_invFunOn
  refine ⟨g ∘ Function.invFunOn f U, fun w hw => ?_, hgm.comp hfb.surjOn.mapsTo_invFunOn,
    fun z hz => congrArg g (hinv hz)⟩
  obtain ⟨z, hz, rfl⟩ := hfb.surjOn hw
  have hzU := hUo.mem_nhds hz
  have hd := (hf.analyticAt hzU).hasStrictDerivAt.to_local_left_inverse
    (rmap_deriv_ne_zero_of_injOn hUo hf hfb.injOn hz) (eventually_of_mem hzU fun y hy => hinv hy)
  refine (DifferentiableAt.comp _ ?_ hd.hasDerivAt.differentiableAt).differentiableWithinAt
  rw [hinv hz]
  exact hg.differentiableAt hzU

/--
**Riemann mapping theorem.** Let $U$ be a simply connected open subset of $\mathbb{C}$ with
$U \ne \mathbb{C}$, and let $z_0 \in U$. Then there is a function $f : \mathbb{C} \to \mathbb{C}$,
holomorphic on $U$, that maps $U$ bijectively onto the open unit disc $\{w : |w| < 1\}$, with
$f(z_0) = 0$ and $f'(z_0)$ a positive real number. It is unique on $U$: every function
$g : \mathbb{C} \to \mathbb{C}$ with the same four properties agrees with $f$ at every point of $U$.

Source:
same as Riemann mapping; B. Riemann thesis 1851; W. F. Osgood Trans. Amer. Math. Soc. 1 (1900),
310–314, DOI 10.2307/1986285; C. Carathéodory Math. Ann. 72 (1912), 107–144, DOI
10.1007/BF01456892; Ahlfors; Lean adds f z₀=0 positive real derivative via im=0 re>0 and EqOn
uniqueness on U.

Proves `Wanted` entry `riemannMapping_normalized`.
-/
public theorem riemannMapping_normalized
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hU : U ≠ Set.univ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ Set.BijOn f U (Metric.ball (0 : ℂ) 1) ∧
      f z₀ = 0 ∧ (deriv f z₀).im = 0 ∧ 0 < (deriv f z₀).re ∧
      ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → Set.BijOn g U (Metric.ball (0 : ℂ) 1) →
        g z₀ = 0 → (deriv g z₀).im = 0 → 0 < (deriv g z₀).re →
        Set.EqOn f g U := by
  obtain ⟨z₁, hz₁, hne⟩ := (infinite_of_mem_nhds z₀ (hUo.mem_nhds hz₀)).nontrivial.exists_ne z₀
  obtain ⟨f, hf, hmax⟩ := rmap_exists_maximizer hUo hUc hU hz₀ hz₁ hne
  -- Rotate the maximizer `f` so that its derivative at `z₀` becomes `‖deriv f z₀‖`.
  have hd := rmap_deriv_ne_zero_of_injOn hUo hf.1 hf.2.1 hz₀
  obtain ⟨c, hc, hcd⟩ := Complex.exists_norm_eq_mul_self (deriv f z₀)
  have hF : (fun z => c * f z) ∈ rmap_Fam U z₀ := ⟨hf.1.const_mul c,
    fun z hz w hw h => hf.2.1 hz hw (mul_left_cancel₀ (norm_pos_iff.1 (hc ▸ one_pos)) h),
    fun z hz => by simpa [hc] using hf.2.2.1 hz, by simp [hf.2.2.2]⟩
  have hFmax : ∀ g ∈ rmap_Fam U z₀, ‖g z₁‖ ≤ ‖c * f z₁‖ := by simpa [hc] using hmax
  have hFb := rmap_maximizer_bijOn hUo hUc hz₀ hz₁ hne hF hFmax
  have hFd : deriv (fun z => c * f z) z₀ = ‖deriv f z₀‖ := by rw [deriv_const_mul_field, hcd]
  refine ⟨_, hF.1, hFb, hF.2.2.2, by simp [hFd], by simpa [hFd] using hd,
    fun g hg hgb hg0 hgim hgre => ?_⟩
  -- `c * f = k ∘ g` for a self-map `k` of the disc, which is a rotation as `c * f` is a maximizer.
  obtain ⟨k, hk, hkm, hkg⟩ := rmap_exists_comp_eq hUo hg hgb hF.1 hFb.mapsTo
  obtain ⟨C, hC, hE⟩ := rmap_schwarz hk hkm
    (by simpa only [hg0] using (hkg z₀ hz₀).trans hF.2.2.2) (hgb.mapsTo hz₁)
    (fun h => hne (hgb.injOn hz₁ hz₀ (h.trans hg0.symm)))
    (by rw [hkg z₁ hz₁]; exact hFmax g ⟨hg, hgb.injOn, hgb.mapsTo, hg0⟩)
  have hFg : ∀ z ∈ U, c * f z = g z * C := fun z hz =>
    (hkg z hz).symm.trans (hE _ (hgb.mapsTo hz))
  -- Both derivatives at `z₀` are positive, so the rotation is the identity.
  have h1 : deriv g z₀ * C = ‖deriv f z₀‖ := by
    rw [← hFd, (eventuallyEq_of_mem (hUo.mem_nhds hz₀) hFg).deriv_eq, deriv_mul_const_field]
  have h2 : 0 ≤ C := le_of_mul_le_mul_left (by simp [h1]) (Complex.pos_iff.2 ⟨hgre, hgim.symm⟩)
  exact fun z hz => (hFg z hz).trans (by
    rw [Complex.eq_coe_norm_of_nonneg h2, hC, Complex.ofReal_one, mul_one])

end MathlibExt.Analysis.Complex.RiemannMappingWanted
