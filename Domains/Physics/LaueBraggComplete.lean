/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.Crystallography.MillerIndices
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equivalence of the Laue condition and Bragg's law -/

namespace WantedExt.Physics

open Real InnerProductGeometry
open scoped RealInnerProductSpace

section Helpers

private lemma inner_of_elastic {lam θ : ℝ} (hlam : 0 < lam)
    {k k' : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam)
    (hangle : angle k k' = 2 * θ) :
    ⟪k, k'⟫ = (2 * π / lam) ^ 2 * cos (2 * θ) := by
  have hcos := InnerProductGeometry.cos_angle k k'
  rw [hangle, hk, hk'] at hcos
  have hden : (2 * π / lam) * (2 * π / lam) ≠ 0 := by positivity
  have hmul := (div_eq_iff hden).mp hcos.symm
  calc ⟪k, k'⟫ = cos (2 * θ) * ((2 * π / lam) * (2 * π / lam)) := hmul
    _ = (2 * π / lam) ^ 2 * cos (2 * θ) := by ring

private lemma norm_sub_of_elastic {lam θ : ℝ} (hlam : 0 < lam)
    {k k' : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ) :
    ‖k' - k‖ = 4 * π * sin θ / lam := by
  have hθ_pos : 0 < θ := by linarith [hθ.1]
  have hθ_le : θ ≤ π / 2 := by linarith [hθ.2]
  have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hinner := inner_of_elastic hlam hk hk' hangle
  have hsq : ‖k' - k‖ ^ 2 = (4 * π * sin θ / lam) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm, hinner, hk, hk', Real.cos_two_mul', Real.cos_sq']
    have hlam0 : lam ≠ 0 := ne_of_gt hlam
    field_simp [hlam0]
    ring
  have hnonneg : 0 ≤ 4 * π * sin θ / lam := by positivity
  have h1 : √(‖k' - k‖ ^ 2) = √((4 * π * sin θ / lam) ^ 2) := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnonneg] at h1

private lemma inner_neg_sub_of_elastic {lam θ : ℝ} (hlam : 0 < lam)
    {k k' : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ) :
    ⟪-k, k' - k⟫ = ‖k‖ * ‖k' - k‖ * sin θ := by
  have hnorm := norm_sub_of_elastic hlam hk hk' hθ hangle
  have hinner := inner_of_elastic hlam hk hk' hangle
  rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hinner, hk, hnorm,
    Real.cos_two_mul', Real.cos_sq']
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  field_simp [hlam0]
  ring

private lemma inner_sub_right_of_elastic {lam θ : ℝ} (hlam : 0 < lam)
    {k k' : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ) :
    ⟪k' - k, k'⟫ = ‖k' - k‖ * ‖k'‖ * sin θ := by
  have hnorm := norm_sub_of_elastic hlam hk hk' hθ hangle
  have hinner := inner_of_elastic hlam hk hk' hangle
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hinner, hk', hnorm,
    Real.cos_two_mul', Real.cos_sq']
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  field_simp [hlam0]
  ring

private lemma angles_and_reflection_of_smul {lam θ : ℝ} (hlam : 0 < lam)
    {k k' v : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam) (hne : k' ≠ k)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ)
    {c : ℝ} (hc : 0 < c) (hv : k' - k = c • v) :
    angle (-k) v = π / 2 - θ ∧
    angle v k' = π / 2 - θ ∧
    (ℝ ∙ v)ᗮ.reflection k = k' := by
  have hk_pos : 0 < ‖k‖ := by rw [hk]; positivity
  have hk'_pos : 0 < ‖k'‖ := by rw [hk']; positivity
  have hsub_ne : k' - k ≠ 0 := sub_ne_zero.mpr hne
  have hsub_pos : 0 < ‖k' - k‖ := norm_pos_iff.mpr hsub_ne
  have hv_norm : ‖k' - k‖ = c * ‖v‖ := by
    rw [hv, norm_smul, Real.norm_of_nonneg (le_of_lt hc)]
  have hv_pos : 0 < ‖v‖ := by
    have : 0 < c * ‖v‖ := hv_norm ▸ hsub_pos
    exact pos_of_mul_pos_right this (le_of_lt hc)
  have hθ_mem : π / 2 - θ ∈ Set.Icc 0 π := by
    constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  have hang1 : angle (-k) v = π / 2 - θ := by
    apply Real.injOn_cos
    · exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    · exact hθ_mem
    · rw [Real.cos_pi_div_two_sub, InnerProductGeometry.cos_angle, norm_neg]
      have h1 : ⟪-k, k' - k⟫ = c * ⟪-k, v⟫ := by rw [hv, inner_smul_right]
      have h2 := inner_neg_sub_of_elastic hlam hk hk' hθ hangle
      rw [h1, hv_norm] at h2
      have hne_den : ‖k‖ * ‖v‖ ≠ 0 := mul_ne_zero (ne_of_gt hk_pos) (ne_of_gt hv_pos)
      rw [div_eq_iff hne_den]
      nlinarith [hc]
  have hang2 : angle v k' = π / 2 - θ := by
    apply Real.injOn_cos
    · exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    · exact hθ_mem
    · rw [Real.cos_pi_div_two_sub, InnerProductGeometry.cos_angle]
      have h1 : ⟪k' - k, k'⟫ = c * ⟪v, k'⟫ := by rw [hv, inner_smul_left]; simp
      have h2 := inner_sub_right_of_elastic hlam hk hk' hθ hangle
      rw [h1, hv_norm] at h2
      have hne_den : ‖v‖ * ‖k'‖ ≠ 0 := mul_ne_zero (ne_of_gt hv_pos) (ne_of_gt hk'_pos)
      rw [div_eq_iff hne_den]
      nlinarith [hc]
  have hrefl : (ℝ ∙ v)ᗮ.reflection k = k' := by
    let m : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (k + k')
    let d : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (k' - k)
    have hk_eq : k = m - d := by
      simp only [m, d]
      module
    have hk'_eq : k' = m + d := by
      simp only [m, d]
      module
    have hm_mem : m ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hmul : c * ⟪v, m⟫ = 0 := by
        calc c * ⟪v, m⟫ = ⟪c • v, m⟫ := by rw [real_inner_smul_left]
          _ = ⟪k' - k, (1 / 2 : ℝ) • (k + k')⟫ := by rw [← hv]
          _ = (1 / 2 : ℝ) * ⟪k' - k, k' + k⟫ := by rw [real_inner_smul_right, add_comm k k']
          _ = (1 / 2 : ℝ) * (‖k'‖ ^ 2 - ‖k‖ ^ 2) := by
            rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
              real_inner_self_eq_norm_sq, real_inner_comm k k']
            ring
          _ = 0 := by rw [hk, hk']; ring
      rw [real_inner_comm]
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hc)
    have hd_mem : d ∈ ((ℝ ∙ v)ᗮ)ᗮ := by
      rw [Submodule.orthogonal_orthogonal]
      rw [Submodule.mem_span_singleton]
      refine ⟨(1 / 2 : ℝ) * c, ?_⟩
      simp only [d, hv, smul_smul]
    have hrefl_d : (ℝ ∙ v)ᗮ.reflection d = -d :=
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hd_mem
    rw [hk_eq, map_sub, Submodule.reflection_mem_subspace_eq_self hm_mem, hrefl_d,
      sub_neg_eq_add, hk'_eq]
  exact ⟨hang1, hang2, hrefl⟩

private lemma gcd_smul_cancel {h : Fin 3 → ℤ} (h0 : h ≠ 0) :
    let g := Finset.univ.gcd h
    1 ≤ g ∧ (∀ i : Fin 3, g * (h i / g) = h i) ∧
      Finset.univ.gcd (fun i : Fin 3 => h i / g) = 1 := by
  intro g
  have hnorm : normalize g = g := Finset.normalize_gcd
  have hg_nonneg : 0 ≤ g := by
    by_contra hlt
    push Not at hlt
    have hneg : normalize g = -g := Int.normalize_of_nonpos (le_of_lt hlt)
    linarith
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply h0
    funext i
    have hdvd : g ∣ h i := Finset.gcd_dvd (Finset.mem_univ i)
    rw [hg0] at hdvd
    exact zero_dvd_iff.mp hdvd
  have hg_ge : 1 ≤ g := by omega
  have hdiv : ∀ i : Fin 3, g * (h i / g) = h i := fun i =>
    Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hgcd1 : Finset.univ.gcd (fun i : Fin 3 => h i / g) = 1 := by
    have hmul : g = g * Finset.univ.gcd (fun i : Fin 3 => h i / g) := by
      have h1 : Finset.univ.gcd h = Finset.univ.gcd (fun i : Fin 3 => g * (h i / g)) := by
        congr 1; funext i; exact (hdiv i).symm
      conv_lhs => rw [show g = Finset.univ.gcd h from rfl, h1, Finset.gcd_mul_left, hnorm]
    exact mul_left_cancel₀ hg_ne (by linarith)
  exact ⟨hg_ge, hdiv, hgcd1⟩

end Helpers

/-- For nontrivial elastic scattering in a Bravais lattice, with wavelength `lam > 0`, wavevector
norms `2π / lam`, and scattering angle `2θ ∈ (0, π]`, the Laue condition is equivalent to Bragg's
law for a primitive Miller index and a positive integer reflection order. Reciprocal vectors use
the crystallographic convention without `2π`; the Laue condition includes this factor, as in
`Crystallography.BravaisLattice.reciprocalVector_eq_phys_smul`. Primitivity means that the gcd of
the three integer components is one, and the reciprocal normal has the orientation of `k' - k`.

For any matching Laue index `h` and Bragg witnesses `h₀, n`, one has `h = n • h₀`. The normal
`G_h₀` bisects the angle between `-k` and `k'`, with both angles equal to `π / 2 - θ`. Reflection
across its orthogonal plane sends `k` to `k'`. The spacing of `n • h₀` is `d_h₀ / n`; the same
scattering is first order for this unreduced index. Backscattering is included. These are
geometric statements and do not determine diffraction intensities.

Sources: W. H. Bragg and W. L. Bragg, *The reflection of X-rays by crystals*, Proceedings of the
Royal Society of London A 88(605), 428–438 (1913), https://doi.org/10.1098/rspa.1913.0040;
TU Delft, *Open Solid State Notes*, “X-ray diffraction”, “The Laue condition” and the derivation
of Bragg's law, https://solidstate.quantumtinkerer.tudelft.nl/10_xray/. -/
public theorem laue_iff_bragg (Λ : Crystallography.BravaisLattice) {lam θ : ℝ}
    (hlam : 0 < lam) (k k' : EuclideanSpace ℝ (Fin 3))
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam) (hne : k' ≠ k)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ) :
    let laue : (Fin 3 → ℤ) → Prop := fun h =>
      h ≠ 0 ∧ k' - k = (2 * π) • Λ.reciprocalVector h
    let bragg : (Fin 3 → ℤ) → ℤ → Prop := fun h₀ n =>
      Finset.univ.gcd h₀ = 1 ∧ 1 ≤ n ∧
        (∃ c : ℝ, 0 < c ∧ k' - k = c • Λ.reciprocalVector h₀) ∧
        2 * Λ.interplanarSpacing h₀ * sin θ = (n : ℝ) * lam
    ((∃ h : Fin 3 → ℤ, laue h) ↔ ∃ (h₀ : Fin 3 → ℤ) (n : ℤ), bragg h₀ n) ∧
    (∀ (h h₀ : Fin 3 → ℤ) (n : ℤ), laue h → bragg h₀ n →
      h = n • h₀ ∧
      angle (-k) (Λ.reciprocalVector h₀) = π / 2 - θ ∧
      angle (Λ.reciprocalVector h₀) k' = π / 2 - θ ∧
      (ℝ ∙ Λ.reciprocalVector h₀)ᗮ.reflection k = k' ∧
      Λ.interplanarSpacing (n • h₀) = Λ.interplanarSpacing h₀ / (n : ℝ) ∧
      laue (n • h₀) ∧
      2 * Λ.interplanarSpacing (n • h₀) * sin θ = lam ∧
      (ℝ ∙ Λ.reciprocalVector (n • h₀))ᗮ.reflection k = k') := by
  intro laue bragg
  have hnorm_sub : ‖k' - k‖ = 4 * π * sin θ / lam :=
    norm_sub_of_elastic hlam hk hk' hθ hangle
  have bragg_implies_laue : ∀ (h₀ : Fin 3 → ℤ) (n : ℤ), bragg h₀ n → laue (n • h₀) := by
    rintro h₀ n ⟨hgcd, hn, ⟨c, hc_pos, hkc⟩, hbragg⟩
    have hh₀_ne : h₀ ≠ 0 := by
      intro h0
      rw [h0] at hgcd
      have hz : Finset.univ.gcd (0 : Fin 3 → ℤ) = 0 := by decide
      rw [hz] at hgcd
      omega
    have hn_ne : n ≠ 0 := by omega
    have hnh₀_ne : n • h₀ ≠ 0 := by
      intro h0
      apply hh₀_ne
      funext i
      have hi : n * h₀ i = 0 := congrFun h0 i
      exact (mul_eq_zero.mp hi).resolve_left hn_ne
    have hG_ne : Λ.reciprocalVector h₀ ≠ 0 := fun hG0 =>
      hh₀_ne (Λ.reciprocalVector_injective (by rw [hG0, Λ.reciprocalVector_zero]))
    have hG_pos : 0 < ‖Λ.reciprocalVector h₀‖ := norm_pos_iff.mpr hG_ne
    have hc_eq : c = 2 * π * (n : ℝ) := by
      have h1 : c * ‖Λ.reciprocalVector h₀‖ = 4 * π * sin θ / lam := by
        rw [← hnorm_sub, hkc, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
      have h2 : 2 * sin θ / ‖Λ.reciprocalVector h₀‖ = (n : ℝ) * lam := by
        simpa [Crystallography.BravaisLattice.interplanarSpacing, div_eq_mul_inv,
          mul_comm, mul_left_comm, mul_assoc] using hbragg
      have hG0 : ‖Λ.reciprocalVector h₀‖ ≠ 0 := ne_of_gt hG_pos
      have hlam0 : lam ≠ 0 := ne_of_gt hlam
      have hsin : sin θ = (n : ℝ) * lam * ‖Λ.reciprocalVector h₀‖ / 2 := by
        field_simp [hG0] at h2
        linarith
      rw [hsin] at h1
      field_simp [hlam0, hG0] at h1
      linarith
    refine ⟨hnh₀_ne, ?_⟩
    rw [hkc, hc_eq, Λ.reciprocalVector_smul, smul_smul]
  constructor
  · constructor
    · rintro ⟨h, hh_ne, hkh⟩
      obtain ⟨hg_ge, hdiv, hgcd1⟩ := gcd_smul_cancel hh_ne
      let g := Finset.univ.gcd h
      let h₀ : Fin 3 → ℤ := fun i => h i / g
      have hh_eq : h = g • h₀ := by
        funext i
        exact (hdiv i).symm
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < g)
      have hh₀_ne : h₀ ≠ 0 := by
        intro h0
        have hgcd1' : Finset.univ.gcd h₀ = 1 := hgcd1
        rw [h0] at hgcd1'
        have hz : Finset.univ.gcd (0 : Fin 3 → ℤ) = 0 := by decide
        rw [hz] at hgcd1'
        omega
      have hG_ne : Λ.reciprocalVector h₀ ≠ 0 := fun hG0 =>
        hh₀_ne (Λ.reciprocalVector_injective (by rw [hG0, Λ.reciprocalVector_zero]))
      have hG_pos : 0 < ‖Λ.reciprocalVector h₀‖ := norm_pos_iff.mpr hG_ne
      have hkc : k' - k = (2 * π * (g : ℝ)) • Λ.reciprocalVector h₀ := by
        rw [hkh, hh_eq, Λ.reciprocalVector_smul, smul_smul]
      refine ⟨h₀, g, hgcd1, hg_ge, ⟨2 * π * (g : ℝ), by positivity, hkc⟩, ?_⟩
      have hnorm : (2 * π * (g : ℝ)) * ‖Λ.reciprocalVector h₀‖ = 4 * π * sin θ / lam := by
        rw [← hnorm_sub, hkc, norm_smul, Real.norm_of_nonneg (by positivity)]
      simp only [Crystallography.BravaisLattice.interplanarSpacing]
      have hG0 : ‖Λ.reciprocalVector h₀‖ ≠ 0 := ne_of_gt hG_pos
      have hlam0 : lam ≠ 0 := ne_of_gt hlam
      have hpi0 : π ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hG0, hlam0] at hnorm ⊢
      nlinarith [Real.pi_pos]
    · rintro ⟨h₀, n, hbragg⟩
      exact ⟨n • h₀, bragg_implies_laue h₀ n hbragg⟩
  · intro h h₀ n hlaue hbragg
    have hlaue_n : laue (n • h₀) := bragg_implies_laue h₀ n hbragg
    have hh_eq : h = n • h₀ := by
      have h1 : (2 * π) • Λ.reciprocalVector h = (2 * π) • Λ.reciprocalVector (n • h₀) := by
        rw [← hlaue.2, ← hlaue_n.2]
      have h2 : Λ.reciprocalVector h = Λ.reciprocalVector (n • h₀) :=
        smul_right_injective _ (by positivity : (2 * π : ℝ) ≠ 0) h1
      exact Λ.reciprocalVector_injective h2
    rcases hbragg with ⟨hgcd, hn, ⟨c, hc_pos, hkc⟩, hbragg_eq⟩
    have hh₀_ne : h₀ ≠ 0 := by
      intro h0
      rw [h0] at hgcd
      have hz : Finset.univ.gcd (0 : Fin 3 → ℤ) = 0 := by decide
      rw [hz] at hgcd
      omega
    obtain ⟨hang1, hang2, hrefl1⟩ :=
      angles_and_reflection_of_smul hlam hk hk' hne hθ hangle hc_pos hkc
    obtain ⟨_, _, hrefl2⟩ :=
      angles_and_reflection_of_smul hlam hk hk' hne hθ hangle (by positivity) hlaue_n.2
    have hspac : Λ.interplanarSpacing (n • h₀) = Λ.interplanarSpacing h₀ / (n : ℝ) := by
      rw [Λ.interplanarSpacing_smul n h₀ (by omega) hh₀_ne]
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
      rw [abs_of_nonneg hn_nonneg]
    have hfirst_order : 2 * Λ.interplanarSpacing (n • h₀) * sin θ = lam := by
      rw [hspac]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn_ne]
      linarith [hbragg_eq]
    exact ⟨hh_eq, hang1, hang2, hrefl1, hspac, hlaue_n, hfirst_order, hrefl2⟩

end WantedExt.Physics
