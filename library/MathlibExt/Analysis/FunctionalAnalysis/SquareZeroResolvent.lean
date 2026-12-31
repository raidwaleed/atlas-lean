/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.FunctionalAnalysis.RankOneSpectrum

/-!
# The resolvent of a rank-one square-zero operator

The shift here is $T-zI$, not $zI-T$. This sign affects the inverse but not its norm.
We compute the norm on the whole Hilbert space by splitting off one coordinate, then
exhibit a maximizing vector in the two-dimensional block.
-/

open Filter InnerProductSpace
open scoped Topology ComplexConjugate

namespace SquareZeroResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inverse of $T-zI$ for a bounded operator on a complex inner product space.
It is defined to be zero when the shift is not invertible. -/
@[expose] public noncomputable def invShift (T : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  Ring.inverse (T - z • (1 : H →L[ℂ] H))

private lemma invShift_eq_smul {T : H →L[ℂ] H} (hT : T ^ 2 = 0) {z : ℂ} (hz : z ≠ 0) :
    invShift T z = (-(z⁻¹) ^ 2) • (z • (1 : H →L[ℂ] H) + T) := by
  have hc : Commute T (z • (1 : H →L[ℂ] H)) := (Commute.one_right T).smul_right z
  have hleft : (-(z⁻¹) ^ 2) • (z • (1 : H →L[ℂ] H) + T) * (T - z • 1) = 1 := by
    rw [smul_mul_assoc, add_comm, ← hc.sq_sub_sq, hT, smul_pow, one_pow, zero_sub,
      neg_smul, smul_neg, neg_neg, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz),
      one_smul]
  have hcomm := (hc.symm.add_left (Commute.refl T)).sub_right
    ((Commute.refl _).add_left hc)
  exact Ring.inverse_unit ⟨_, _, (hcomm.smul_left (-(z⁻¹) ^ 2)).eq.symm.trans hleft, hleft⟩

/-- **Rank-one square-zero resolvent block.** Let $T$ be a bounded operator with
one-dimensional range on a complex Hilbert space and $T^2=0$. Then $a=\|T\|>0$ and
$\sigma(T)=\{0\}$. There is an orthonormal pair $e,f$ with
$Tx=a\langle f,x\rangle e$, using the inner product linear in its second variable.
In particular $Tf=ae$ and $T$ vanishes on $f^\perp$. For $z\ne 0$ the inverse of $T-zI$
is $-z^{-1}I-z^{-2}T$. In the ordered basis $e,f$ of their span its matrix is
$-z^{-2}\begin{pmatrix}z&a\\0&z\end{pmatrix}$, and on the orthogonal complement it
acts by $-1/z$. The reduction to this block and the inverse formula are derived here.

Source: [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed.,
(2.69)–(2.71), printed p. 83) (not read; unverified)][teschl2014mathematical],
for the resolvent convention only. -/
public theorem exists_resolvent_block [CompleteSpace H] (T : H →L[ℂ] H)
    (hr : Module.finrank ℂ (LinearMap.range T.toLinearMap) = 1) (hT : T ^ 2 = 0) :
    let a := ‖T‖
    0 < a ∧ spectrum ℂ T = {0} ∧
    ∃ e f : H, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ inner ℂ e f = 0 ∧
      (∀ x, T x = ((a : ℂ) * inner ℂ f x) • e) ∧ T f = (a : ℂ) • e ∧
      (∀ x, inner ℂ f x = 0 → T x = 0) ∧
      ∀ z : ℂ, z ≠ 0 →
        invShift T z = (-z⁻¹) • (1 : H →L[ℂ] H) - (z⁻¹) ^ 2 • T ∧
        (∀ u v : ℂ, invShift T z (u • e + v • f) =
          (-(z⁻¹) ^ 2) • ((z * u + a * v) • e + (z * v) • f)) ∧
        (∀ x ∈ (Submodule.span ℂ ({e, f} : Set H))ᗮ, invShift T z x = (-z⁻¹) • x) := by
  -- Take a unit vector in the range, then recover the coefficient functional by projection.
  let R := LinearMap.range T.toLinearMap
  have : Nontrivial R := Module.nontrivial_of_finrank_pos (hr.symm ▸ zero_lt_one)
  let _ := NormedSpace.restrictScalars ℝ ℂ R
  obtain ⟨e, he⟩ := exists_norm_eq R zero_le_one
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (he ▸ one_ne_zero)
  have he' : ‖(e : H)‖ = 1 := he
  have heH : (e : H) ≠ 0 := norm_ne_zero_iff.mp (he' ▸ one_ne_zero)
  obtain ⟨y, hy⟩ := e.property
  have ha : 0 < ‖T‖ := norm_pos_iff.mpr fun h => heH (hy.symm.trans (DFunLike.congr_fun h y))
  let L := (innerSL ℂ (e : H)).comp T
  have hL : T = L.smulRight (e : H) := by
    ext x
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hr he0 (T.toLinearMap.rangeRestrict x)
    have hcx : c • (e : H) = T x := congrArg Subtype.val hc
    change T x = inner ℂ (e : H) (T x) • (e : H)
    rw [← hcx, inner_smul_right, inner_self_eq_one_of_norm_eq_one he', mul_one]
  have hLe : L e = 0 := by
    have hTe : T e = 0 := by
      rw [← hy]
      change (T ^ 2) y = 0
      rw [hT, zero_apply]
    change inner ℂ (e : H) (T e) = 0
    rw [hTe, inner_zero_right]
  have hσ : spectrum ℂ T = {0} := by
    rw [hL]
    exact MathlibExt.Analysis.FunctionalAnalysis.RankOneSpectrum.spectrum_smulRight_of_apply_eq_zero
      heH hLe
  -- Normalize the Riesz vector of L.
  let g := (toDual ℂ H).symm L
  have hg : ‖g‖ = ‖T‖ := by
    rw [hL, ContinuousLinearMap.norm_smulRight_apply, he', mul_one]
    exact (toDual ℂ H).symm.norm_map L
  let _ := NormedSpace.restrictScalars ℝ ℂ H
  let f := NormedSpace.normalize g
  have hf : ‖f‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp (hg.symm ▸ ha))
  have hgf : (‖T‖ : ℂ) • f = g := by
    rw [← hg, Complex.coe_smul]
    exact NormedSpace.norm_smul_normalize g
  have hcoeff (x : H) : L x = (‖T‖ : ℂ) * inner ℂ f x := by
    calc
      L x = inner ℂ g x := toDual_symm_apply.symm
      _ = _ := by rw [← hgf, inner_smul_left, Complex.conj_ofReal]
  have hfe : inner ℂ f e = 0 := by
    rw [hcoeff] at hLe
    exact (mul_eq_zero.mp hLe).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne')
  have hrep (x : H) : T x = ((‖T‖ : ℂ) * inner ℂ f x) • (e : H) := by
    rw [← hcoeff]
    exact DFunLike.congr_fun hL x
  have hkill (x : H) (hx : inner ℂ f x = 0) : T x = 0 := by rw [hrep, hx, mul_zero, zero_smul]
  have hTf : T f = (‖T‖ : ℂ) • (e : H) := by
    rw [hrep, inner_self_eq_one_of_norm_eq_one hf, mul_one]
  refine ⟨ha, hσ, e, f, he', hf, inner_eq_zero_symm.mp hfe, hrep, hTf, hkill, ?_⟩
  intro z hz
  have hinv : invShift T z = (-z⁻¹) • (1 : H →L[ℂ] H) - (z⁻¹) ^ 2 • T := by
    rw [invShift_eq_smul hT hz, smul_add, smul_smul, neg_mul, sq, mul_assoc,
      inv_mul_cancel₀ hz, mul_one, neg_smul _ T, sub_eq_add_neg]
  refine ⟨hinv, ?_, ?_⟩
  · intro u v
    rw [invShift_eq_smul hT hz, smul_apply]
    congr 1
    change z • (u • (e : H) + v • f) + T _ = _
    rw [map_add, map_smul, map_smul, hkill _ hfe, hTf, smul_zero, zero_add,
      smul_add, smul_smul, smul_smul, smul_smul, mul_comm v, add_right_comm, ← add_smul]
  · intro x hx
    have hx' : inner ℂ f x = 0 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (by simp)) hx
    rw [hinv, sub_apply, smul_apply, smul_apply, hkill x hx', smul_zero, sub_zero,
      one_apply_eq_self]

-- The positive root of s² = r² + as is the sharp bound. Completing the square
-- keeps the estimate valid when the vector has a component outside the block.
private lemma block_bound {a r s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (h : s ^ 2 = r ^ 2 + a * s) (u v : ℝ) :
    (r * u + a * v) ^ 2 + (r * v) ^ 2 ≤ s ^ 2 * (u ^ 2 + v ^ 2) := by
  apply le_of_mul_le_mul_left _ hs
  rw [← sub_nonneg]
  have gap : s * (s ^ 2 * (u ^ 2 + v ^ 2)) - s * ((r * u + a * v) ^ 2 + (r * v) ^ 2) =
      a * (s * u - r * v) ^ 2 := by
    linear_combination (s * (u ^ 2 + v ^ 2) + a * v ^ 2) * h
  rw [gap]
  exact mul_nonneg ha (sq_nonneg _)

private lemma norm_block {e f : H} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℂ e f = 0)
    {a s : ℝ} {z : ℂ} (ha : 0 ≤ a) (hs : 0 < s) (h : s ^ 2 = ‖z‖ ^ 2 + a * s)
    (B : H →L[ℂ] H) (hB : ∀ x, B x = z • x + ((a : ℂ) * inner ℂ f x) • e) :
    ‖B‖ = s := by
  have split (y : H) (v : ℂ) (hy : inner ℂ y f = 0) :
      ‖y + v • f‖ ^ 2 = ‖y‖ ^ 2 + ‖v‖ ^ 2 := by
    have horth : inner ℂ y (v • f) = 0 := by rw [inner_smul_right, hy, mul_zero]
    simpa only [sq, norm_smul, hf, mul_one] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hff := inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) hf
  apply le_antisymm
  · refine B.opNorm_le_bound hs.le fun x => ?_
    let v := inner ℂ f x
    let y := x - v • f
    have hy : inner ℂ y f = 0 := by
      apply inner_eq_zero_symm.mp
      simp only [y, inner_sub_right, inner_smul_right, hff, mul_one, v, sub_self]
    have hx : x = y + v • f := (sub_add_cancel x _).symm
    let w := z • y + ((a : ℂ) * v) • e
    have hw : inner ℂ w f = 0 := by simp [w, inner_add_left, inner_smul_left, hy, hef]
    have hBx : B x = w + (z * v) • f := by
      rw [hB]
      change z • x + ((a : ℂ) * v) • e = _
      rw [hx, smul_add, smul_smul, add_right_comm]
    have hw' : ‖w‖ ≤ ‖z‖ * ‖y‖ + a * ‖v‖ := by
      simpa only [norm_smul, norm_mul, Complex.norm_of_nonneg ha, he, mul_one] using
        norm_add_le (z • y) (((a : ℂ) * v) • e)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hBx, split w _ hw, norm_mul, mul_pow s, hx, split y _ hy]
    exact (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hw' 2) _).trans
      (block_bound ha hs h _ _)
  · -- The vector with coordinates (conj z, s) realizes the bound.
    let x := conj z • e + (s : ℂ) • f
    have plane (u v : ℂ) : ‖u • e + v • f‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [split _ _ (by rw [inner_smul_left, hef, mul_zero]), norm_smul, he, mul_one]
    have hx : ‖x‖ ^ 2 = ‖z‖ ^ 2 + s ^ 2 := by
      dsimp only [x]
      rw [plane, Complex.norm_conj, Complex.norm_of_nonneg hs.le]
    have hxpos : 0 < ‖x‖ := by
      apply hs.trans_le
      rw [← sq_le_sq₀ hs.le (norm_nonneg _), hx]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hc : z * conj z + (a : ℂ) * s = (s : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast h.symm
    have hBx : B x = (s : ℂ) ^ 2 • e + (z * s) • f := by
      rw [hB]
      simp only [x, inner_add_right, inner_smul_right, inner_eq_zero_symm.mp hef, hff,
        mul_zero, mul_one, zero_add, smul_add, smul_smul]
      rw [add_right_comm, ← add_smul, hc]
    have hnorm : ‖B x‖ = s * ‖x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [hBx, plane, norm_pow, norm_mul, Complex.norm_of_nonneg hs.le, mul_pow s, hx]
      ring
    exact le_of_mul_le_mul_right (hnorm.symm.le.trans (B.le_opNorm x)) hxpos

private lemma radius_asymptotic {a : ℝ} (ha : 0 < a) :
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ)) (fun ε => Real.sqrt (ε * (a + ε)))
      (fun ε => Real.sqrt (a * ε)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h : Tendsto (fun ε => Real.sqrt ((a + ε) / a)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [ha.ne'] using ((ht.const_add a).div_const a).sqrt
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [Pi.div_apply, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

/-- **Closed pseudospectral disk of a rank-one square-zero operator.** Let $T$ be a
bounded rank-one operator on a complex Hilbert space with $T^2=0$. Then $a=\|T\|>0$,
$\sigma(T)=\{0\}$, and for $z\ne 0$ the norm of the inverse of $T-zI$ is
$2/(\sqrt{a^2+4|z|^2}-a)$. For each $\varepsilon>0$ the spectrum together with the
points off it where this norm is at least $1/\varepsilon$ is the closed disk centered
at zero of radius $\sqrt{\varepsilon(a+\varepsilon)}$. The norm equals $1/\varepsilon$
on the boundary, and the radius is asymptotic to $\sqrt{a\varepsilon}$ as
$\varepsilon\downarrow 0$. The full operator norm, closed disk, and asymptotic are derived here.

Source: [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed.,
(2.69)–(2.71), printed p. 83) (not read; unverified)][teschl2014mathematical],
for the resolvent convention only. F. Gong, O. Meyerson, J. Meza, M. Stoiciu, and A. Ward,
*Explicit bounds for the pseudospectra of various classes of matrices and operators*,
Involve 9 (2016), 517–540, Proposition 3.1 and (3-1), pp. 523–524, and Definition 2.1,
p. 518 (not read; unverified), for the open disk of a nondiagonalizable two-dimensional
block under the strict convention. -/
public theorem pseudospectrum_eq_closedBall [CompleteSpace H] (T : H →L[ℂ] H)
    (hr : Module.finrank ℂ (LinearMap.range T.toLinearMap) = 1) (hT : T ^ 2 = 0) :
    let a := ‖T‖
    let radius := fun ε : ℝ => Real.sqrt (ε * (a + ε))
    0 < a ∧ spectrum ℂ T = {0} ∧
    (∀ z : ℂ, z ≠ 0 → ‖invShift T z‖ = 2 / (Real.sqrt (a ^ 2 + 4 * ‖z‖ ^ 2) - a)) ∧
    (∀ ε : ℝ, 0 < ε →
      {z : ℂ | z ∈ spectrum ℂ T ∨ (z ∉ spectrum ℂ T ∧ 1 / ε ≤ ‖invShift T z‖)} =
        {z : ℂ | ‖z‖ ≤ radius ε} ∧
      ∀ z : ℂ, ‖z‖ = radius ε → ‖invShift T z‖ = 1 / ε) ∧
    Asymptotics.IsEquivalent (𝓝[>] (0 : ℝ)) radius (fun ε => Real.sqrt (a * ε)) := by
  obtain ⟨ha, hσ, e, f, he, hf, hef, hrep, _⟩ := exists_resolvent_block T hr hT
  let a := ‖T‖
  have hden (z : ℂ) (hz : z ≠ 0) : 0 < Real.sqrt (a ^ 2 + 4 * ‖z‖ ^ 2) - a := by
    rw [sub_pos, Real.lt_sqrt ha.le]
    exact lt_add_of_pos_right _ (by positivity)
  have hnorm (z : ℂ) (hz : z ≠ 0) :
      ‖invShift T z‖ = 2 / (Real.sqrt (a ^ 2 + 4 * ‖z‖ ^ 2) - a) := by
    let s := (Real.sqrt (a ^ 2 + 4 * ‖z‖ ^ 2) + a) / 2
    have hs : 0 < s := by unfold s a; positivity
    have hroot := Real.sq_sqrt (show 0 ≤ a ^ 2 + 4 * ‖z‖ ^ 2 by positivity)
    have h : s ^ 2 = ‖z‖ ^ 2 + a * s := by unfold s; nlinarith only [hroot]
    have hB : ‖z • (1 : H →L[ℂ] H) + T‖ = s := by
      apply norm_block he hf hef ha.le hs h
      intro x
      rw [add_apply, smul_apply, one_apply_eq_self, hrep]
    rw [invShift_eq_smul hT hz, norm_smul, norm_neg, norm_pow, norm_inv, hB, inv_pow,
      ← div_eq_inv_mul, div_eq_div_iff (by positivity) (hden z hz).ne']
    unfold s
    nlinarith only [hroot]
  refine ⟨ha, hσ, hnorm, ?_, radius_asymptotic ha⟩
  intro ε hε
  have hradius : 0 < ε * (a + ε) := mul_pos hε (add_pos ha hε)
  constructor
  · ext z
    by_cases hz : z = 0
    · simp [hz, hσ, Real.sqrt_nonneg]
    simp only [Set.mem_ofPred_eq, hσ, Set.mem_singleton_iff, hz, not_false_eq_true,
      true_and, false_or]
    rw [hnorm z hz, div_le_div_iff₀ hε (hden z hz), one_mul, sub_le_iff_le_add,
      Real.sqrt_le_left (by positivity), Real.le_sqrt (norm_nonneg _) hradius.le]
    constructor <;> intro h <;> nlinarith only [h]
  · intro z hz
    have hz' : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ Real.sqrt_pos.mpr hradius)
    have hsq : a ^ 2 + 4 * ‖z‖ ^ 2 = (a + 2 * ε) ^ 2 := by
      rw [hz, Real.sq_sqrt hradius.le]
      ring
    rw [hnorm z hz', hsq, Real.sqrt_sq (by positivity), add_sub_cancel_left]
    field_simp

end SquareZeroResolvent
