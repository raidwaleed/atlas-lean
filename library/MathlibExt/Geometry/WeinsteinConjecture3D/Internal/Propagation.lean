/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.GlobalSystem

import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Propagation of the small set of the first component

For a large parameter `r`, the function `|u|²` of a solution has no point where it lies in
`(1/2, 1 - δ]`, its first derivatives are bounded and the sum of its second derivatives is bounded
below. So near every point where `|u|² ≤ 3/4` there is a point where `|u|² ≤ 1/2`.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompleteSpace E] [I.Boundaryless] [CompactSpace M] {r B : ℝ}

open GlobalSystem

omit [CompleteSpace E] [I.Boundaryless] [CompactSpace M] in
/- The real part of the derivative of `|f|²`. -/
theorem re_der_Nm {X : Fin 3 → SmoothVectorField I (M := M)} {A : Fin 3 → Sm I M}
    (hA : ∀ j, Sm.conj (A j) = A j) (j : Fin 3) (f : Sm I M) (x : M) :
    ((der (X j) (Nm f)).1 x).re = 2 * (conj (f.1 x) * (Pd X A j f).1 x).re := by
  rw [der_Nm hA]
  simp only [Sm.add_apply, Sm.mul_apply, Sm.conj_apply, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/- The bound for the covariant derivative of `u` along the field `X p 0` of a global system and for
the combination of those along `X p 1` and `X p 2` in the Dirac equation. -/
noncomputable def cR (B : ℝ) : ℝ := 2 * √(cW B) + 2 * B

namespace GlobalSystem

private theorem n1_w_le (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) (p : S.κ) {x : M}
    (hx : x ∈ S.V p) : n1 (S.X p) (S.A' p) (S.w p) x ≤ √(cW B) :=
  Real.le_sqrt_of_sq_le (S.n1_w_sq_le hr p hx)

/- The covariant derivative of `u` along the first field `X p 0` of the system, the Reeb field in
the application, is at most `cR B`, independently of `r`. -/
theorem norm_Pd_zero_u_le (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) (p : S.κ) {x : M}
    (hx : x ∈ S.V p) : ‖(Pd (S.X p) (S.A p) 0 (S.u p)).1 x‖ ≤ cR B := by
  have hB := (S.sys p).one_le
  have h1 := (S.sys p).dirac₁ x hx
  have h2 := S.n1_w_le hr p hx
  have h3 := (S.norm_le_two (by nlinarith) p hx).2
  unfold cR
  nlinarith

/- The antiholomorphic derivative of `u` is bounded independently of `r`. -/
private theorem norm_dbar_u_le (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) (p : S.κ) {x : M}
    (hx : x ∈ S.V p) : ‖(Pd (S.X p) (S.A p) 1 (S.u p)).1 x +
      Complex.I * (Pd (S.X p) (S.A p) 2 (S.u p)).1 x‖ ≤ cR B := by
  have hB := (S.sys p).one_le
  have h1 := (S.sys p).dirac₂ x hx
  have h2 := S.n1_w_le hr p hx
  have h3 := (S.norm_le_two (by nlinarith) p hx).2
  have h4 := Real.sqrt_nonneg (cW B)
  unfold cR
  nlinarith

end GlobalSystem

/- If `z ȳ₁`, `z ȳ₂` have small real parts and `y₁ + i y₂` is small, and `z` is not small, then
`y₁` and `y₂` are bounded. -/
private theorem sq_norm_add_sq_norm_le {z y₁ y₂ : ℂ} {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hz : 1 / 2 ≤ ‖z‖ ^ 2) (hz2 : ‖z‖ ≤ 2) (h1 : |2 * (conj z * y₁).re| ≤ K)
    (h2 : |2 * (conj z * y₂).re| ≤ K) (h : ‖y₁ + Complex.I * y₂‖ ≤ c) :
    ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 ≤ 8 * (K + 2 * c) ^ 2 := by
  have e1 : ∀ y : ℂ, ‖conj z * y‖ ^ 2 = (conj z * y).re ^ 2 + (conj z * y).im ^ 2 := by
    intro y
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have e2 : ‖conj z * (y₁ + Complex.I * y₂)‖ ≤ 2 * c := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hz2 h (norm_nonneg _) (by norm_num)
  have e3 := (Complex.abs_re_le_norm (conj z * (y₁ + Complex.I * y₂))).trans e2
  have e4 := (Complex.abs_im_le_norm (conj z * (y₁ + Complex.I * y₂))).trans e2
  have e5 : (conj z * (y₁ + Complex.I * y₂)).re = (conj z * y₁).re - (conj z * y₂).im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  have e6 : (conj z * (y₁ + Complex.I * y₂)).im = (conj z * y₁).im + (conj z * y₂).re := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [e5] at e3
  rw [e6] at e4
  rw [abs_le] at h1 h2 e3 e4
  have b1 : ‖conj z * y₁‖ ^ 2 ≤ 2 * (K + 2 * c) ^ 2 := by
    rw [e1]
    have q1 : (conj z * y₁).re ^ 2 ≤ (K + 2 * c) ^ 2 := by apply sq_le_sq' <;> linarith
    have q2 : (conj z * y₁).im ^ 2 ≤ (K + 2 * c) ^ 2 := by apply sq_le_sq' <;> linarith
    linarith
  have b2 : ‖conj z * y₂‖ ^ 2 ≤ 2 * (K + 2 * c) ^ 2 := by
    rw [e1]
    have q1 : (conj z * y₂).re ^ 2 ≤ (K + 2 * c) ^ 2 := by apply sq_le_sq' <;> linarith
    have q2 : (conj z * y₂).im ^ 2 ≤ (K + 2 * c) ^ 2 := by apply sq_le_sq' <;> linarith
    linarith
  rw [norm_mul, Complex.norm_conj, mul_pow] at b1 b2
  nlinarith [sq_nonneg ‖y₁‖, sq_nonneg ‖y₂‖]

/- **No interior point of intermediate size.** For `r` large in terms of `B`, `δ` and `K`, there
is no point where `1/2 ≤ |u|² ≤ 1 - δ`, the derivatives of `|u|²` along the three fields are at
most `K` and the sum of its second derivatives is at least `-K`. -/
private theorem exists_param_bound (B δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K) : ∃ r₁ : ℝ, ∀ r : ℝ,
    18 * B ^ 2 ≤ r → ∀ (S : GlobalSystem I M r B) (p : S.κ), ∀ x ∈ S.V p,
      1 / 2 ≤ ‖(S.u p).1 x‖ ^ 2 → ‖(S.u p).1 x‖ ^ 2 ≤ 1 - δ →
      (∀ j, |((der (S.X p j) (Nm (S.u p))).1 x).re| ≤ K) →
      -K ≤ ((Lap (S.X p) (Nm (S.u p))).1 x).re → r ≤ r₁ := by
  set P := √(cR B ^ 2 + 8 * (K + 2 * cR B) ^ 2) with hP
  refine ⟨(K + 2 * P ^ 2 + 390 * B ^ 2 + 12 * B * (P + √(cW B)) + 16 * B) / δ,
    fun r hr S p x hx ha1 ha2 hd hL ↦ ?_⟩
  have hsys := S.sys p
  have hB := hsys.one_le
  have hr0 : 0 < r := by nlinarith
  obtain ⟨ha3, hb3⟩ := S.norm_le_two (by nlinarith) p hx
  have hcR : 0 ≤ cR B := by unfold cR; positivity
  have hq := S.n1_w_le hr p hx
  have hq0 := n1_nonneg (X := S.X p) (A := S.A' p) (S.w p) x
  have hp0 := n1_nonneg (X := S.X p) (A := S.A p) (S.u p) x
  have hb := S.mul_sq_w_le hr p hx
  have hPp : n1 (S.X p) (S.A p) (S.u p) x ≤ P := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three]
    have h0 := S.norm_Pd_zero_u_le hr p hx
    have h0' : ‖(Pd (S.X p) (S.A p) 0 (S.u p)).1 x‖ ^ 2 ≤ cR B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h0 2
    have h1 := hd 1
    have h2 := hd 2
    rw [re_der_Nm hsys.real] at h1 h2
    have h3 := sq_norm_add_sq_norm_le hK hcR ha1 ha3 h1 h2 (S.norm_dbar_u_le hr p hx)
    linarith
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  -- the second derivatives are bounded above in terms of `r`
  rw [re_Lap_Nm hsys.real] at hL
  set z := (PLap (S.X p) (S.A p) (S.u p)).1 x +
    r * (1 - ‖(S.u p).1 x‖ ^ 2 - ‖(S.w p).1 x‖ ^ 2) * (S.u p).1 x with hz
  have h1 : (PLap (S.X p) (S.A p) (S.u p)).1 x =
      z - ((r * (1 - ‖(S.u p).1 x‖ ^ 2 - ‖(S.w p).1 x‖ ^ 2) : ℝ) : ℂ) * (S.u p).1 x := by
    rw [hz]; push_cast; ring
  have h2 := hsys.norm_PLap_u hx
  rw [← hz] at h2
  have h3 : (conj ((S.u p).1 x) * z).re ≤ ‖(S.u p).1 x‖ * ‖z‖ := by
    have h := Complex.abs_re_le_norm (conj ((S.u p).1 x) * z)
    rw [norm_mul, Complex.norm_conj] at h
    exact (abs_le.1 h).2
  have h4 : (conj ((S.u p).1 x) * (PLap (S.X p) (S.A p) (S.u p)).1 x).re =
      (conj ((S.u p).1 x) * z).re -
      r * (1 - ‖(S.u p).1 x‖ ^ 2 - ‖(S.w p).1 x‖ ^ 2) * ‖(S.u p).1 x‖ ^ 2 := by
    rw [h1, mul_sub, Complex.sub_re]
    congr 1
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [h4] at hL
  have h5 : ‖z‖ ≤ 3 * B * (P + √(cW B)) + 4 * B := by nlinarith
  have h6 : ‖(S.u p).1 x‖ * ‖z‖ ≤ 2 * (3 * B * (P + √(cW B)) + 4 * B) :=
    mul_le_mul ha3 h5 (norm_nonneg _) (by norm_num)
  have h7 : n1 (S.X p) (S.A p) (S.u p) x ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hp0 hPp 2
  have h8 : r * δ - 390 * B ^ 2 ≤
      2 * (r * (1 - ‖(S.u p).1 x‖ ^ 2 - ‖(S.w p).1 x‖ ^ 2) * ‖(S.u p).1 x‖ ^ 2) := by
    have e1 : r * δ ≤ r * (1 - ‖(S.u p).1 x‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
    have e2 : r * (1 - ‖(S.u p).1 x‖ ^ 2) ≤
        2 * (r * (1 - ‖(S.u p).1 x‖ ^ 2) * ‖(S.u p).1 x‖ ^ 2) := by
      have : 0 ≤ r * (1 - ‖(S.u p).1 x‖ ^ 2) := by
        have : 0 ≤ r * δ := by positivity
        linarith
      nlinarith
    have e3 : r * ‖(S.w p).1 x‖ ^ 2 * ‖(S.u p).1 x‖ ^ 2 ≤ 195 * B ^ 2 * ‖(S.u p).1 x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    have e4 : ‖(S.u p).1 x‖ ^ 2 ≤ 1 := by linarith
    have e5 : 195 * B ^ 2 * ‖(S.u p).1 x‖ ^ 2 ≤ 195 * B ^ 2 := by nlinarith [sq_nonneg B]
    linarith
  rw [le_div_iff₀ hδ]
  linarith

omit [IsManifold I ∞ M] [CompleteSpace E] [I.Boundaryless] in
/- Finitely many smooth functions on a compact manifold have a common bound. -/
theorem exists_common_bound {ι : Type*} [Finite ι] (f : ι → Sm I M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i x, ‖(f i).1 x‖ ≤ K := by
  classical
  cases nonempty_fintype ι
  have h : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖(f i).1 x‖ ≤ K := by
    intro i
    have hc : Continuous (f i).1 := (f i).2.continuous
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max K 0, le_max_right _ _, fun x ↦ (hK x (mem_univ x)).trans (le_max_left _ _)⟩
  choose K hK0 hK using h
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK0 i, fun i x ↦ (hK i x).trans ?_⟩
  exact Finset.single_le_sum (fun i _ ↦ hK0 i) (Finset.mem_univ i)

/- A point of intermediate size forces a point where `|u|² ≤ 1/2` in the support of a cutoff
function `ψ`, for a large parameter: the general form of the propagation argument. -/
private theorem exists_le_half_of_cutoff {ι : Type*} [Finite ι]
    (𝒳 : ι → Fin 3 → SmoothVectorField I (M := M)) (B δ : ℝ) (hδ : 0 < δ) (ψ : Sm I M) (m : ℝ)
    (hψ : ∀ x, (ψ.1 x).re ≤ m) :
    ∃ r₁ : ℝ, ∀ r : ℝ, r₁ ≤ r → ∀ S : GlobalSystem I M r B, (∀ p, ∃ i, S.X p = 𝒳 i) →
      (∃ p, ∃ y ∈ S.V p, (ψ.1 y).re = m ∧ ‖(S.u p).1 y‖ ^ 2 ≤ 1 - δ) →
      ∃ p, ∃ z ∈ S.V p, m - (1 - δ) ≤ (ψ.1 z).re ∧ ‖(S.u p).1 z‖ ^ 2 ≤ 1 / 2 := by
  obtain ⟨K₁, hK₁, hb₁⟩ := exists_common_bound (fun a : ι × Fin 3 ↦ der (𝒳 a.1 a.2) ψ)
  obtain ⟨K₂, hK₂, hb₂⟩ := exists_common_bound (fun a : ι ↦ Lap (𝒳 a) ψ)
  obtain ⟨r₁, hr₁⟩ := exists_param_bound (I := I) (M := M) B δ (max K₁ K₂) hδ
    (hK₁.trans (le_max_left _ _))
  refine ⟨max (18 * B ^ 2) (r₁ + 1), fun r hr S hX ⟨p, y, hy, hy1, hy2⟩ ↦ ?_⟩
  have hr18 : 18 * B ^ 2 ≤ r := (le_max_left _ _).trans hr
  have hr1 : r₁ < r := by linarith [(le_max_right (18 * B ^ 2) (r₁ + 1)).trans hr]
  have : Nonempty M := ⟨y⟩
  by_contra! hcon
  obtain ⟨p₀, x₀, hx₀, hmax, hlap, hder⟩ := exists_max_of_cover (fun p ↦ (S.sys p).isOpen) S.cover
    (fun p ↦ ψ + Sm.const I M ((-1 : ℝ) : ℂ) * Nm (S.u p)) (fun p q x hx ↦ by
      simp only [Sm.add_apply, Complex.add_re, re_const_mul, re_Nm]
      rw [S.norm_u p q x hx])
  have h1 := hmax p y hy
  simp only [Sm.add_apply, Complex.add_re, re_const_mul, re_Nm] at h1
  have h2 : m - (1 - δ) ≤ (ψ.1 x₀).re - ‖(S.u p₀).1 x₀‖ ^ 2 := by linarith
  have h3 : m - (1 - δ) ≤ (ψ.1 x₀).re := by linarith [sq_nonneg ‖(S.u p₀).1 x₀‖]
  have h4 := hcon p₀ x₀ hx₀ h3
  have h5 : ‖(S.u p₀).1 x₀‖ ^ 2 ≤ 1 - δ := by linarith [hψ x₀]
  obtain ⟨i, hi⟩ := hX p₀
  have h6 : ∀ j, |((der (S.X p₀ j) (Nm (S.u p₀))).1 x₀).re| ≤ max K₁ K₂ := by
    intro j
    have e1 := hder (S.X p₀ j)
    have e2 : der (S.X p₀ j) (Sm.const I M ((-1 : ℝ) : ℂ) * Nm (S.u p₀)) =
        Sm.const I M ((-1 : ℝ) : ℂ) * der (S.X p₀ j) (Nm (S.u p₀)) := by
      rw [Derivation.leibniz, der_const, smul_zero, add_zero, smul_eq_mul]
    rw [map_add, e2, Sm.add_apply, Complex.add_re, re_const_mul] at e1
    have e3 : ((der (S.X p₀ j) (Nm (S.u p₀))).1 x₀).re = ((der (S.X p₀ j) ψ).1 x₀).re := by
      linarith
    rw [e3, hi]
    exact (Complex.abs_re_le_norm _).trans ((hb₁ (i, j) x₀).trans (le_max_left _ _))
  have h7 : -(max K₁ K₂) ≤ ((Lap (S.X p₀) (Nm (S.u p₀))).1 x₀).re := by
    have e1 := hlap (S.X p₀)
    rw [Lap_add, Lap_const_mul, Sm.add_apply, Complex.add_re, re_const_mul] at e1
    have e2 : -(max K₁ K₂) ≤ ((Lap (S.X p₀) ψ).1 x₀).re := by
      rw [hi]
      have e3 := (Complex.abs_re_le_norm _).trans ((hb₂ i x₀).trans (le_max_right K₁ K₂))
      exact (abs_le.1 e3).1
    linarith
  exact absurd (hr₁ r hr18 S p₀ x₀ hx₀ h4.le h5 h6 h7) (not_le.2 hr1)

/- **Propagation.** Near a point where `|u|² ≤ 3/4` there is, for a large parameter, a point where
`|u|² ≤ 1/2`. -/
theorem exists_le_half_near [FiniteDimensional ℝ E] [T2Space M] {ι : Type*} [Finite ι]
    (𝒳 : ι → Fin 3 → SmoothVectorField I (M := M)) (B : ℝ) (x₀ : M) {O : Set M} (hO : O ∈ 𝓝 x₀) :
    ∃ r₁ : ℝ, ∃ O' ∈ 𝓝 x₀, ∀ r : ℝ, r₁ ≤ r → ∀ S : GlobalSystem I M r B,
      (∀ p, ∃ i, S.X p = 𝒳 i) → (∃ p, ∃ y ∈ S.V p, y ∈ O' ∧ ‖(S.u p).1 y‖ ^ 2 ≤ 3 / 4) →
      ∃ p, ∃ z ∈ S.V p, z ∈ O ∧ ‖(S.u p).1 z‖ ^ 2 ≤ 1 / 2 := by
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 hO
  let ψc : Sm I M :=
    ⟨fun x ↦ ((ψ x : ℝ) : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp ψ.contMDiff⟩
  have hre : ∀ x, (ψc.1 x).re = ψ x := fun x ↦ Complex.ofReal_re _
  obtain ⟨r₁, hr₁⟩ := exists_le_half_of_cutoff 𝒳 B (1 / 4) (by norm_num) ψc 1
    (fun x ↦ by rw [hre]; exact ψ.le_one)
  refine ⟨r₁, {x | ψ x = 1}, ψ.eventuallyEq_one, fun r hr S hX ⟨p, y, hy, hy1, hy2⟩ ↦ ?_⟩
  obtain ⟨q, z, hz, hz1, hz2⟩ := hr₁ r hr S hX ⟨p, y, hy, by rw [hre]; exact hy1, by linarith⟩
  refine ⟨q, z, hz, hψ (subset_tsupport _ ?_), hz2⟩
  rw [hre] at hz1
  exact ne_of_gt (by linarith)

/- If `|u|² ≤ 1 - δ` somewhere then `|u|² ≤ 1/2` somewhere, for a large parameter. -/
theorem exists_le_half {ι : Type*} [Finite ι] (𝒳 : ι → Fin 3 → SmoothVectorField I (M := M))
    (B δ : ℝ) (hδ : 0 < δ) :
    ∃ r₁ : ℝ, ∀ r : ℝ, r₁ ≤ r → ∀ S : GlobalSystem I M r B, (∀ p, ∃ i, S.X p = 𝒳 i) →
      (∃ p, ∃ y ∈ S.V p, ‖(S.u p).1 y‖ ^ 2 ≤ 1 - δ) →
      ∃ p, ∃ z ∈ S.V p, ‖(S.u p).1 z‖ ^ 2 ≤ 1 / 2 := by
  obtain ⟨r₁, hr₁⟩ := exists_le_half_of_cutoff 𝒳 B δ hδ 0 0 (fun x ↦ by simp)
  refine ⟨r₁, fun r hr S hX ⟨p, y, hy, hy2⟩ ↦ ?_⟩
  obtain ⟨q, z, hz, -, hz2⟩ := hr₁ r hr S hX ⟨p, y, hy, by simp, hy2⟩
  exact ⟨q, z, hz, hz2⟩

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
