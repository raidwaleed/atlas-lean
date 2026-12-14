/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.SymmedianPoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The symmedian point minimizes the sum of squared side distances

This module proves Johnson's *Modern Geometry* (§349) variational characterization of the
symmedian (Lemoine) point of a nondegenerate triangle $ABC$ in a two-dimensional real Euclidean
affine space:

* Let $f(X) = d(X, BC)^2 + d(X, CA)^2 + d(X, AB)^2$ be the sum of squared distances from $X$ to
  the three side lines.
* Transporting to $\mathbb{C}$ via an affine isometry and writing $X = A + r(B - A) + s(C - A)$
  via Cramer's rule gives
  $$f(X) = \Delta^2 \left(\frac{(1 - r - s)^2}{a^2} + \frac{r^2}{b^2} + \frac{s^2}{c^2}\right).$$
* The exact Cauchy–Schwarz sum-of-squares identity
  $$(a^2 + b^2 + c^2)\left(\frac{u^2}{a^2} + \frac{v^2}{b^2} + \frac{w^2}{c^2}\right)
    - (u + v + w)^2 = \left(\frac{b u}{a} - \frac{a v}{b}\right)^2
    + \left(\frac{c v}{b} - \frac{b w}{c}\right)^2
    + \left(\frac{a w}{c} - \frac{c u}{a}\right)^2$$
  shows that $f$ has a unique global minimizer $K$ with barycentric weights $(a^2 : b^2 : c^2)$,
  which coincides with the symmedian point from `EuclideanGeometry.symmedian_point`.

## References

* R. A. Johnson, *Modern Geometry* (1929), §349, pp. 216–217.
-/

@[expose] public section

namespace MathlibExt.Geometry.SymmedianPointMinimizerWanted

open scoped ComplexConjugate RealInnerProductSpace

section Helpers

private def crossC (u v : ℂ) : ℝ := (conj u * v).im

private lemma norm_eq_abs_im_of_re_zero {z : ℂ} (h : z.re = 0) : ‖z‖ = |z.im| := by
  have hz : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, h]
  conv_lhs => rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma mul_sub_lineMap (a b z : ℂ) (hne : b - a ≠ 0) (r : ℝ) :
    ((z - a) / (b - a) - (r : ℂ)) * (b - a) = z - AffineMap.lineMap a b r := by
  rw [sub_mul, div_mul_cancel₀ _ hne, ← Complex.real_smul, AffineMap.lineMap_apply]
  change (z - a) - r • (b - a) = z - (r • (b - a) + a)
  abel

private lemma infDist_side_sq (a b z : ℂ) (hne : b ≠ a) :
    (Metric.infDist z (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ)) ^ 2 =
      (crossC (b - a) (z - a)) ^ 2 / ‖b - a‖ ^ 2 := by
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hne
  have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hratio : Metric.infDist z (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) =
      |((z - a) / (b - a)).im| * ‖b - a‖ := by
    let w : ℂ := (z - a) / (b - a)
    have hdist (r : ℝ) : dist z (AffineMap.lineMap a b r) = ‖w - (r : ℂ)‖ * ‖b - a‖ := by
      rw [dist_eq_norm, ← mul_sub_lineMap a b z hu, norm_mul]
    apply le_antisymm
    · have h := Metric.infDist_le_dist_of_mem (x := z)
        (AffineMap.lineMap_mem_affineSpan_pair w.re a b)
      rw [hdist, norm_eq_abs_im_of_re_zero (by simp)] at h
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h
    · refine (Metric.le_infDist ⟨a, left_mem_affineSpan_pair ℝ a b⟩).2 ?_
      intro y hy
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
      rw [hdist]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
        Complex.abs_im_le_norm (w - (r : ℂ))
  have hside : Metric.infDist z (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) =
      |crossC (b - a) (z - a)| / ‖b - a‖ := by
    rw [hratio, crossC, Complex.div_im, ← Complex.sq_norm]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have hx : (z - a).im * (b - a).re - (z - a).re * (b - a).im =
        (b - a).re * (z - a).im + -(b - a).im * (z - a).re := by ring
    rw [← sub_div, hx, abs_div, abs_of_nonneg (sq_nonneg ‖b - a‖)]
    field_simp [hn]
  rw [hside, div_pow, sq_abs]

private lemma cramer_barycentric (A B C z : ℂ) (hΔ : crossC (B - A) (C - A) ≠ 0) :
    ∃ r s : ℝ, z = A + r • (B - A) + s • (C - A) := by
  let Δ := crossC (B - A) (C - A)
  let r : ℝ := crossC (z - A) (C - A) / Δ
  let s : ℝ := crossC (B - A) (z - A) / Δ
  refine ⟨r, s, ?_⟩
  have hΔ0 : Δ ≠ 0 := hΔ
  apply Complex.ext
  · apply mul_right_cancel₀ hΔ0
    have hre : (A + r • (B - A) + s • (C - A)).re * Δ =
        A.re * Δ + crossC (z - A) (C - A) * (B - A).re + crossC (B - A) (z - A) * (C - A).re := by
      simp only [r, s, Complex.add_re, Complex.smul_re, smul_eq_mul]
      field_simp [hΔ0]
    rw [hre]
    simp only [Δ, crossC, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]
    ring
  · apply mul_right_cancel₀ hΔ0
    have him : (A + r • (B - A) + s • (C - A)).im * Δ =
        A.im * Δ + crossC (z - A) (C - A) * (B - A).im + crossC (B - A) (z - A) * (C - A).im := by
      simp only [r, s, Complex.add_im, Complex.smul_im, smul_eq_mul]
      field_simp [hΔ0]
    rw [him]
    simp only [Δ, crossC, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]
    ring

private lemma crossC_barycentric (A B C : ℂ) (r s : ℝ) :
    let X : ℂ := A + r • (B - A) + s • (C - A)
    let Δ := crossC (B - A) (C - A)
    crossC (C - B) (X - B) = (1 - r - s) * Δ ∧
      crossC (A - C) (X - C) = r * Δ ∧ crossC (B - A) (X - A) = s * Δ := by
  dsimp only
  simp only [crossC, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma complex_cross_ne_zero {A B C : ℂ} (h : AffineIndependent ℝ ![A, B, C]) :
    crossC (B - A) (C - A) ≠ 0 := by
  intro h0
  have hBA : B - A ≠ 0 := by
    intro hBA
    have hEq : B = A := sub_eq_zero.mp hBA
    have := h.injective (show (![A, B, C] : Fin 3 → ℂ) 1 = ![A, B, C] 0 by simpa using hEq)
    norm_num at this
  have him : ((C - A) / (B - A)).im = 0 := by
    rw [Complex.div_im, ← Complex.sq_norm]
    have h0' : crossC (B - A) (C - A) = 0 := h0
    simp only [crossC, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0'
    have hnum : (C - A).im * (B - A).re - (C - A).re * (B - A).im = 0 := by linarith
    rw [← sub_div, hnum, zero_div]
  let t : ℝ := ((C - A) / (B - A)).re
  have hCA : C - A = t • (B - A) := by
    have hdiv : (C - A) / (B - A) = (t : ℂ) := by
      apply Complex.ext <;> simp [t, him]
    rw [← div_mul_cancel₀ (C - A) hBA, hdiv, Complex.real_smul]
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)).mp h
  have hcomb :
      t • ((![A, B, C] : Fin 3 → ℂ) 1 -ᵥ ![A, B, C] 0) +
        (-1 : ℝ) • ((![A, B, C] : Fin 3 → ℂ) 2 -ᵥ ![A, B, C] 0) = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, vsub_eq_sub, neg_one_smul]
    rw [hCA]
    abel
  have hmem : (⟨1, by decide⟩ : {i : Fin 3 // i ≠ 0}) ≠ ⟨2, by decide⟩ := by decide
  have hpair := linearIndependent_iff'.mp hlin
    ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset {i : Fin 3 // i ≠ 0})
    (fun i => if i = ⟨1, by decide⟩ then t else -1)
    (by
      rw [Finset.sum_pair hmem]
      simpa using hcomb)
    ⟨2, by decide⟩ (by simp)
  simp [hmem.symm] at hpair

private lemma weighted_sq_sum_strict_min {a b c r s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hne : r ≠ b ^ 2 / (a ^ 2 + b ^ 2 + c ^ 2) ∨ s ≠ c ^ 2 / (a ^ 2 + b ^ 2 + c ^ 2)) :
    1 / (a ^ 2 + b ^ 2 + c ^ 2) < (1 - r - s) ^ 2 / a ^ 2 + r ^ 2 / b ^ 2 + s ^ 2 / c ^ 2 := by
  set S : ℝ := a ^ 2 + b ^ 2 + c ^ 2
  have hS : 0 < S := by positivity
  set u : ℝ := 1 - r - s
  have hid :
      S * (u ^ 2 / a ^ 2 + r ^ 2 / b ^ 2 + s ^ 2 / c ^ 2) - 1 =
        (b * u / a - a * r / b) ^ 2 + (c * r / b - b * s / c) ^ 2 +
          (a * s / c - c * u / a) ^ 2 := by
    have huvw : u + r + s = 1 := by ring
    calc S * (u ^ 2 / a ^ 2 + r ^ 2 / b ^ 2 + s ^ 2 / c ^ 2) - 1
        = S * (u ^ 2 / a ^ 2 + r ^ 2 / b ^ 2 + s ^ 2 / c ^ 2) - (u + r + s) ^ 2 := by
          rw [huvw, one_pow]
      _ = (b * u / a - a * r / b) ^ 2 + (c * r / b - b * s / c) ^ 2 +
            (a * s / c - c * u / a) ^ 2 := by
          dsimp only [S]
          field_simp [ha.ne', hb.ne', hc.ne']
          ring
  have hpos : 0 < (b * u / a - a * r / b) ^ 2 + (c * r / b - b * s / c) ^ 2 +
      (a * s / c - c * u / a) ^ 2 := by
    have hnonneg : 0 ≤ (b * u / a - a * r / b) ^ 2 + (c * r / b - b * s / c) ^ 2 +
        (a * s / c - c * u / a) ^ 2 := by positivity
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    have h1 : b * u / a - a * r / b = 0 := by
      nlinarith [sq_nonneg (b * u / a - a * r / b),
        sq_nonneg (c * r / b - b * s / c), sq_nonneg (a * s / c - c * u / a)]
    have h2 : c * r / b - b * s / c = 0 := by
      nlinarith [sq_nonneg (b * u / a - a * r / b),
        sq_nonneg (c * r / b - b * s / c), sq_nonneg (a * s / c - c * u / a)]
    have hu_eq : u * b ^ 2 = r * a ^ 2 := by
      have h1' : b * u / a = a * r / b := sub_eq_zero.mp h1
      have hmul := congrArg (fun x => x * (a * b)) h1'
      field_simp [ha.ne', hb.ne'] at hmul
      linarith
    have hs_eq : s * b ^ 2 = r * c ^ 2 := by
      have h2' : c * r / b = b * s / c := sub_eq_zero.mp h2
      have hmul := congrArg (fun x => x * (b * c)) h2'
      field_simp [hb.ne', hc.ne'] at hmul
      linarith
    have hr_eq : r = b ^ 2 / S := by
      rw [eq_div_iff hS.ne']
      have hsum : (u + r + s) * b ^ 2 = r * S := by
        dsimp only [S]
        linarith
      have huvw : u + r + s = 1 := by ring
      rw [huvw, one_mul] at hsum
      exact hsum.symm
    have hs_eq' : s = c ^ 2 / S := by
      rw [eq_div_iff hS.ne']
      have hmul : s * S * b ^ 2 = c ^ 2 * b ^ 2 := by
        calc s * S * b ^ 2 = s * b ^ 2 * S := by ring
          _ = r * c ^ 2 * S := by rw [hs_eq]
          _ = b ^ 2 / S * c ^ 2 * S := by rw [hr_eq]
          _ = c ^ 2 * b ^ 2 := by field_simp [hS.ne']
      exact mul_right_cancel₀ (pow_ne_zero 2 hb.ne') hmul
    rcases hne with hr_ne | hs_ne
    · exact hr_ne hr_eq
    · exact hs_ne hs_eq'
  rw [div_lt_iff₀ hS]
  linarith

private lemma infDist_line_map_isom {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] ℂ) (X Y Z : P) :
    Metric.infDist (e X) (affineSpan ℝ ({e Y, e Z} : Set ℂ) : Set ℂ) =
      Metric.infDist X (affineSpan ℝ ({Y, Z} : Set P) : Set P) := by
  let g : P →ᵃ[ℝ] ℂ := e.toAffineEquiv.toAffineMap
  have hg : (g : P → ℂ) = e := rfl
  have hImg : (e : P → ℂ) '' (affineSpan ℝ ({Y, Z} : Set P) : Set P) =
      (affineSpan ℝ ({e Y, e Z} : Set ℂ) : Set ℂ) := by
    rw [← hg, ← AffineSubspace.coe_map, AffineSubspace.map_span]
    simp
  rw [← hImg]
  exact Metric.infDist_image e.isometry

end Helpers

/-- **The symmedian point minimizes the sum of squared distances to the side lines.** In a
two-dimensional real Euclidean affine space, let `A, B, C` be affinely independent, so `ABC`
is a nondegenerate triangle. For a point `X`, let `f X` be the sum of the squared distances
from `X` to the three side lines `BC`, `CA`, `AB`, where distance is `Metric.infDist` to the
affine span of the two vertices. Then `f` has exactly one minimizer `K` over the whole plane:
`f K < f X` for every `X ≠ K`. Moreover `K` lies on each of the three symmedians: at a vertex
`X` with other vertices `Y, Z`, the displacement `K -ᵥ X` is a real multiple of the reflection
of `(Y -ᵥ X) + (Z -ᵥ X)` (twice the median displacement) in the line spanned by the sum of the
two unit side directions at `X`. The minimizer is the symmedian point.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §349, pp. 216–217,
https://archive.org/details/bwb_P9-AFM-481; Wikipedia, *Lemoine point*,
https://en.wikipedia.org/w/index.php?title=Lemoine_point&oldid=1300801495. -/
public theorem symmedianPointMinimizer_wanted
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let f : P → ℝ := fun X ↦
      (Metric.infDist X (affineSpan ℝ ({B, C} : Set P) : Set P)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({C, A} : Set P) : Set P)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({A, B} : Set P) : Set P)) ^ 2
    let onSymmedian : P → P → P → P → Prop := fun K X Y Z ↦
      ∃ t : ℝ, K -ᵥ X = t • (Submodule.reflection
        (ℝ ∙ (NormedSpace.normalize (Y -ᵥ X) + NormedSpace.normalize (Z -ᵥ X))))
        ((Y -ᵥ X) + (Z -ᵥ X))
    ∃ K : P, (∀ X, X ≠ K → f K < f X) ∧
      onSymmedian K A B C ∧ onSymmedian K B C A ∧ onSymmedian K C A B := by
  intro f onSymmedian
  obtain ⟨K, hK_bary, _, _, _, hSymA, hSymB, hSymC⟩ :=
    EuclideanGeometry.symmedian_point hdim A B C hABC
  refine ⟨K, ?_, hSymA, hSymB, hSymC⟩
  let instFD : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  let φ : V ≃ₗᵢ[ℝ] ℂ :=
    (stdOrthonormalBasis ℝ V).equiv Complex.orthonormalBasisOneI (finCongr hdim)
  let e : P ≃ᵃⁱ[ℝ] ℂ := (AffineIsometryEquiv.vaddConst ℝ A).symm.trans φ.toAffineIsometryEquiv
  have hI : AffineIndependent ℝ ![e A, e B, e C] := by
    have hMap : (e.toAffineEquiv.toAffineMap : P → ℂ) ∘ ![A, B, C] = ![e A, e B, e C] := by
      ext i
      fin_cases i <;> rfl
    rw [← hMap]
    exact hABC.map' e.toAffineEquiv.toAffineMap e.injective
  have hΔ : crossC (e B - e A) (e C - e A) ≠ 0 := complex_cross_ne_zero hI
  have hCB : e C ≠ e B := by
    intro h; exact hΔ (by simp [crossC, h, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring)
  have hAC : e A ≠ e C := by
    intro h; exact hΔ (by simp [crossC, h])
  have hBA : e B ≠ e A := by
    intro h; exact hΔ (by simp [crossC, h])
  set a : ℝ := ‖e C - e B‖
  set b : ℝ := ‖e A - e C‖
  set c : ℝ := ‖e B - e A‖
  set S : ℝ := a ^ 2 + b ^ 2 + c ^ 2
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hCB)
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hAC)
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr hBA)
  have hS : 0 < S := by positivity
  have hnorm (X Y : P) : ‖e X - e Y‖ = dist X Y := by
    rw [← dist_eq_norm, e.isometry.dist_eq]
  have hf_bary : ∀ (X : P) (r s : ℝ), e X = e A + r • (e B - e A) + s • (e C - e A) →
      f X = (crossC (e B - e A) (e C - e A)) ^ 2 *
        ((1 - r - s) ^ 2 / a ^ 2 + r ^ 2 / b ^ 2 + s ^ 2 / c ^ 2) := by
    intro X r s hX
    have h1 := infDist_line_map_isom e X B C
    have h2 := infDist_line_map_isom e X C A
    have h3 := infDist_line_map_isom e X A B
    dsimp only [f]
    rw [← h1, ← h2, ← h3, infDist_side_sq _ _ _ hCB, infDist_side_sq _ _ _ hAC,
      infDist_side_sq _ _ _ hBA, hX]
    obtain ⟨hcA, hcB, hcC⟩ := crossC_barycentric (e A) (e B) (e C) r s
    rw [hcA, hcB, hcC]
    dsimp only [a, b, c]
    ring
  have heK : e K = e A + (b ^ 2 / S) • (e B - e A) + (c ^ 2 / S) • (e C - e A) := by
    have hcoords : e (((dist A C ^ 2 / (dist C B ^ 2 + dist A C ^ 2 + dist B A ^ 2)) • (B -ᵥ A) +
        (dist B A ^ 2 / (dist C B ^ 2 + dist A C ^ 2 + dist B A ^ 2)) • (C -ᵥ A)) +ᵥ A) =
        e A + (b ^ 2 / S) • (e B - e A) + (c ^ 2 / S) • (e C - e A) := by
      rw [e.map_vadd, map_add, map_smul, map_smul, e.map_vsub, e.map_vsub]
      simp only [← hnorm, a, b, c, S]
      change (b ^ 2 / S) • (e B - e A) + (c ^ 2 / S) • (e C - e A) + e A = _
      abel
    rw [hK_bary]
    exact hcoords
  have hfK : f K = (crossC (e B - e A) (e C - e A)) ^ 2 * (1 / S) := by
    rw [hf_bary K (b ^ 2 / S) (c ^ 2 / S) heK]
    congr 1
    dsimp only [S]
    field_simp [ha.ne', hb.ne', hc.ne', hS.ne']
    ring
  intro X hXK
  obtain ⟨r, s, hX⟩ := cramer_barycentric (e A) (e B) (e C) (e X) hΔ
  have hne : r ≠ b ^ 2 / S ∨ s ≠ c ^ 2 / S := by
    by_contra h
    push Not at h
    rcases h with ⟨hr, hs⟩
    apply hXK
    apply e.injective
    rw [hX, heK, hr, hs]
  rw [hfK, hf_bary X r s hX]
  exact mul_lt_mul_of_pos_left (weighted_sq_sum_strict_min ha hb hc hne) (sq_pos_of_ne_zero hΔ)

end MathlibExt.Geometry.SymmedianPointMinimizerWanted
