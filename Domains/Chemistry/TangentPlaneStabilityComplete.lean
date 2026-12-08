/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SupportingGradient
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The tangent-plane test for stability against phase splitting -/

open Chemistry.Amounts MathlibExt.SupportingGradient

namespace WantedExt.Chemistry

/-- At fixed temperature and pressure, let `g` be the finite, real-valued molar Gibbs energy
of one phase model, neglecting interfacial energy. The closed composition simplex `S` includes
boundary compositions. Strictly positive component amounts `n` give a relative-interior feed
`z = moleFraction n`.

The hypothesis `hdiff` requires differentiability only within the affine hull `∑ i, w i = 1`.
The ambient functional `L` represents its derivative on zero-sum directions; its values on
other directions are immaterial.

The tangent-plane distance is `D_z(w) = g w - g z - L (w - z)`. Nonnegativity at every `w ∈ S`,
expressed by `IsSupportingGradient`, is equivalent to every finite material-balanced split
having energy at least `g z`. Fractions may be zero. No convexity of `g` is assumed; equality
permits coexistence. All phases use the same model `g`.

Sources: M. L. Michelsen, *The isothermal flash problem. Part I. Stability*,
Fluid Phase Equilibria 9 (1982), 1–19; J. Gernert, A. Jäger and R. Span,
*Calculation of phase equilibria for multi-component mixtures using highly accurate Helmholtz
energy equations of state*, Fluid Phase Equilibria 375 (2014), 209–218, §3.1.3. -/
public theorem tangent_plane_stability {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : (ι → ℝ) → ℝ) (n : ι → ℝ) (hn : ∀ i, 0 < n i)
    (L : (ι → ℝ) →L[ℝ] ℝ)
    (hdiff : HasFDerivWithinAt g L {w : ι → ℝ | ∑ i, w i = 1} (moleFraction n)) :
    let z := moleFraction n
    let S : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    IsSupportingGradient g S z L ↔
      ∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → ι → ℝ),
        (∀ j, 0 ≤ lam j) → (∀ j, w j ∈ S) →
        (∑ j, lam j = 1) → (∑ j, lam j • w j = z) →
        g z ≤ ∑ j, lam j * g (w j) := by
  intro z S
  have hsum_n : 0 < ∑ i, n i := Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
  have hz_pos : ∀ i, 0 < z i := fun i => div_pos (hn i) hsum_n
  have hz_sum : ∑ i, z i = 1 := by
    simp only [z, moleFraction, ← Finset.sum_div, div_self hsum_n.ne']
  constructor
  · intro hsupp m lam w hlam hw hsum_lam hbal
    have hsum_ineq : ∑ j : Fin m, lam j * (g z + L (w j - z)) ≤ ∑ j : Fin m, lam j * g (w j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsupp (w j) (hw j)) (hlam j)
    have hLzero : ∑ j : Fin m, lam j * L (w j - z) = 0 := by
      have h1 : ∑ j : Fin m, lam j * L (w j - z) =
          L (∑ j : Fin m, lam j • (w j - z)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      have h2 : ∑ j : Fin m, lam j • (w j - z) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hbal, hsum_lam, one_smul,
          sub_self]
      rw [h1, h2, map_zero]
    have hlhs : ∑ j : Fin m, lam j * (g z + L (w j - z)) = g z := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_lam, one_mul, hLzero,
        add_zero]
    linarith
  · intro hstab w hw
    have hw_le_one : ∀ i, w i ≤ 1 := by
      intro i
      calc w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
    let δ : ℝ := z i₀
    have hδ_pos : 0 < δ := hz_pos i₀
    let γ : ℝ → ι → ℝ := fun s => z + s • (w - z)
    have hγ_mem : ∀ s : ℝ, γ s ∈ {u : ι → ℝ | ∑ i, u i = 1} := by
      intro s
      simp only [Set.mem_ofPred_eq, γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hz_sum, hw.2, sub_self,
        mul_zero, add_zero]
    have hγ_deriv : HasDerivAt γ (w - z) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • (w - z)) ((1 : ℝ) • (w - z)) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (w - z)
      simpa [γ, one_smul] using h1.const_add z
    have hcomp : HasDerivAt (g ∘ γ) (L (w - z)) 0 := by
      have h0 : γ 0 = z := by simp [γ]
      have hdiff' : HasFDerivWithinAt g L {w : ι → ℝ | ∑ i, w i = 1} (γ 0) := by
        rwa [h0]
      exact hdiff'.comp_hasDerivAt 0 hγ_deriv (Filter.Eventually.of_forall hγ_mem)
    have hslope : Filter.Tendsto (fun t : ℝ => (-t)⁻¹ * (g (γ (-t)) - g (γ 0)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (L (w - z))) := by
      have hneg : Filter.Tendsto (fun t : ℝ => -t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact neg_ne_zero.mpr ht.ne'
      have hbase := hcomp.tendsto_slope_zero
      simpa [Function.comp_def, smul_eq_mul, zero_add] using hbase.comp hneg
    have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (-t)⁻¹ * (g (γ (-t)) - g (γ 0)) ≤ g w - g z := by
      have hIoo : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT hδ_pos
      filter_upwards [hIoo] with t ⟨ht_pos, ht_lt⟩
      let v : ι → ℝ := z - t • (w - z)
      have hv_mem : v ∈ S := by
        refine ⟨fun i => ?_, ?_⟩
        · have hzi : δ ≤ z i := hi₀ i (Finset.mem_univ i)
          have hwi : w i ≤ 1 := hw_le_one i
          have h1 : v i = (1 + t) * z i - t * w i := by
            simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [h1]
          nlinarith
        · simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hz_sum, hw.2, sub_self, mul_zero, sub_zero]
      have h1t : 0 < 1 + t := by linarith
      let lam : Fin 2 → ℝ := ![t / (1 + t), 1 / (1 + t)]
      let ws : Fin 2 → ι → ℝ := ![w, v]
      have hlam_nn : ∀ j : Fin 2, 0 ≤ lam j := by
        intro j
        fin_cases j
        · exact div_nonneg ht_pos.le h1t.le
        · exact div_nonneg zero_le_one h1t.le
      have hws_mem : ∀ j : Fin 2, ws j ∈ S := by
        intro j
        fin_cases j
        · exact hw
        · exact hv_mem
      have hlam_sum : ∑ j : Fin 2, lam j = 1 := by
        simp only [Fin.sum_univ_two, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [h1t.ne']
        ring
      have hws_bal : ∑ j : Fin 2, lam j • ws j = z := by
        funext i
        simp only [Fin.sum_univ_two, lam, ws, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [h1t.ne']
        ring
      have hineq := hstab 2 lam ws hlam_nn hws_mem hlam_sum hws_bal
      simp only [Fin.sum_univ_two, lam, ws, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hineq
      have hγ_eq : γ (-t) = v := by
        funext i
        simp only [γ, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hγ0 : γ 0 = z := by simp [γ]
      rw [hγ_eq, hγ0]
      have hmul : (1 + t) * g z ≤ t * g w + g v := by
        have h := mul_le_mul_of_nonneg_left hineq h1t.le
        have hR : (1 + t) * (t / (1 + t) * g w + 1 / (1 + t) * g v) = t * g w + g v := by
          field_simp [h1t.ne']
        linarith
      rw [inv_neg, neg_mul, ← div_eq_inv_mul, neg_le, neg_sub]
      rw [le_div_iff₀ ht_pos]
      linarith
    have hlim : L (w - z) ≤ g w - g z := le_of_tendsto hslope hbound
    linarith

end WantedExt.Chemistry
