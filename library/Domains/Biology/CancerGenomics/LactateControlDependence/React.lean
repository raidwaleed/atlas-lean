/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.Damage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for the reaction terms

The uptake fraction has a denominator bounded away from zero. Its difference can be
estimated without bounding the numerator uniformly in the two solutions.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl.Model

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl.ControlProblem (strain)

variable {d : ℕ} {P : Model d} {R : ℝ}

private theorem product_bound {a b a' b' A B L K r : ℝ}
    (ha : |a| ≤ A) (hb : |b'| ≤ B) (h₁ : |a - a'| ≤ L * r) (h₂ : |b - b'| ≤ K * r) :
    |a * b - a' * b'| ≤ (A * K + B * L) * r := by
  rw [show a * b - a' * b' = a * (b - b') + b' * (a - a') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul ha h₂ (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb h₁ (abs_nonneg _) ((abs_nonneg _).trans hb))).trans_eq (by ring)

private theorem fraction_bound {a b q s c L r : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b)
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hd : |a - b| ≤ L * r) (hv : |q - s| ≤ r) :
    |q / (a + q) - s / (b + s)| ≤ ((2 + L) / c) * r := by
  have hq' := add_pos_of_pos_of_nonneg (hc.trans_le ha) hq
  have hs' := add_pos_of_pos_of_nonneg (hc.trans_le hb) hs
  have hfrac : |s / (b + s)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hs hs'.le)]
    exact (div_le_one hs').mpr (le_add_of_nonneg_left (hc.le.trans hb))
  have he : (q / (a + q) - s / (b + s)) * (a + q) =
      (q - s) - s / (b + s) * ((a - b) + (q - s)) := by field_simp; ring
  have hp : |q / (a + q) - s / (b + s)| * c ≤ (2 + L) * r := by
    refine (mul_le_mul_of_nonneg_left (ha.trans (le_add_of_nonneg_right hq))
      (abs_nonneg _)).trans ?_
    rw [← show |(q / (a + q) - s / (b + s)) * (a + q)| =
      |q / (a + q) - s / (b + s)| * (a + q) by rw [abs_mul, abs_of_pos hq'], he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h := mul_le_of_le_one_left (abs_nonneg ((a-b)+(q-s))) hfrac
    linarith only [h, abs_add_le (a-b) (q-s), hd, hv]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr hp

private theorem phase_bound (hP : P.Hypotheses) (R : ℝ) :
    ∃ K : ℝ, ∀ {y y' q q' z z' u u' r : ℝ},
      y ∈ Icc 0 P.N → y' ∈ Icc 0 P.N → |u| ≤ R →
      |y - y'| ≤ r → |q - q'| ≤ r → |z - z'| ≤ r → |u - u'| ≤ r →
      |P.source y q z u - P.source y' q' z' u'| ≤ K * r := by
  obtain ⟨A, -, hp⟩ := hP.p_bounds
  obtain ⟨B, -, hg⟩ := hP.g_bounds
  obtain ⟨L, hl⟩ := hP.p_lipschitz
  obtain ⟨K, hk⟩ := hP.g_lipschitz
  refine ⟨((A + R) * 1 + P.N * (L + 1)) + (B * 1 + P.N * K), ?_⟩
  intro y y' q q' z z' u u' r hy hy' hu h₁ h₂ h₃ h₄
  have hm : dist (q,z) (q',z') ≤ r := by simpa [Prod.dist_eq, Real.dist_eq] using And.intro h₂ h₃
  have hpd : |P.p q z - P.p q' z'| ≤ L * r := by
    simpa [Real.dist_eq] using
      (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hm L.coe_nonneg)
  have hgd : |P.g q z - P.g q' z'| ≤ K * r := by
    simpa [Real.dist_eq] using
      (hk.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hm K.coe_nonneg)
  have hp₁ : |P.p q z - u| ≤ A + R := (abs_sub _ _).trans
    (add_le_add ((abs_of_nonneg (hp q z).1).le.trans (hp q z).2) hu)
  have hp₂ : |(P.p q z - u) - (P.p q' z' - u')| ≤ (L + 1 : ℝ) * r := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hpd h₄).trans_eq (by ring))
  let F (x : ℝ) := x * (1 - x / P.N)
  have hN := hP.N_pos
  have hF : |F y'| ≤ P.N := by
    have h' := (div_le_one hN).mpr hy'.2
    unfold F
    rw [abs_mul, abs_of_nonneg hy'.1,
      abs_of_nonneg (sub_nonneg.mpr h')]
    exact (mul_le_of_le_one_right hy'.1 (sub_le_self _ (div_nonneg hy'.1 hN.le))).trans hy'.2
  have hdiff : |F y - F y'| ≤ 1 * r := by
    rw [show F y - F y' = (y - y') * (1 - (y + y') / P.N) by unfold F; ring,
      abs_mul, one_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) ?_).trans h₁
    have h₀ := div_nonneg (add_nonneg hy.1 hy'.1) hN.le
    have ht : (y + y') / P.N ≤ 2 := (div_le_iff₀ hN).mpr (by linarith [hy.2, hy'.2])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog := product_bound hp₁ hF hp₂ hdiff
  have hg' := product_bound ((abs_of_nonneg (hg q z).1).le.trans (hg q z).2)
    ((abs_of_nonneg hy'.1).le.trans hy'.2) hgd (show |y - y'| ≤ 1 * r by simpa using h₁)
  rw [show P.source y q z u - P.source y' q' z' u' =
      ((P.p q z - u) * F y - (P.p q' z' - u') * F y') -
      (P.g q z * y - P.g q' z' * y') by unfold source F; ring]
  exact (abs_sub _ _).trans ((add_le_add hlog hg').trans_eq (by ring))

private theorem feed_bound (hP : P.Hypotheses) (R : ℝ) :
    ∃ K : ℝ, ∀ {y y' q q' z z' u u' r : ℝ},
      0 ≤ q → 0 ≤ q' → |u| ≤ R → |y - y'| ≤ r → |q - q'| ≤ r →
      |z - z'| ≤ r → |u - u'| ≤ r →
      |(u * P.S y z - P.uptake y q z) - (u' * P.S y' z' - P.uptake y' q' z')| ≤ K * r := by
  obtain ⟨A, hA⟩ := hP.k₁_bounds
  obtain ⟨B, hB⟩ := hP.S_bounds
  obtain ⟨c, _, hc, hC⟩ := hP.k₂_bounds
  obtain ⟨L, hl⟩ := hP.k₁_lipschitz
  obtain ⟨K, hk⟩ := hP.k₂_lipschitz
  obtain ⟨J, hj⟩ := hP.S_lipschitz
  refine ⟨(R * J + B * 1) + (A * ((2 + K) / c) + 1 * L), ?_⟩
  intro y y' q q' z z' u u' r hq hq' hu hy hq₁ hz hu₁
  have hm : dist (y,z) (y',z') ≤ r := by simpa [Prod.dist_eq, Real.dist_eq] using And.intro hy hz
  have hlip {f : ℝ → ℝ → ℝ} {K} (h : LipschitzWith K (Function.uncurry f)) :
      |f y z - f y' z'| ≤ K * r := by
    simpa [Real.dist_eq] using (h.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hm K.coe_nonneg)
  have hsrc := product_bound hu ((abs_of_nonneg (hB y' z').1).le.trans (hB y' z').2)
    (show |u - u'| ≤ 1 * r by simpa using hu₁) (hlip hj)
  have hfrac := fraction_bound hc (hC y z).1 (hC y' z').1 hq hq' (hlip hk) hq₁
  have hk₂ := hc.trans_le (hC y' z').1
  have h₁ : |q' / (P.k₂ y' z' + q')| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hq' (add_nonneg hk₂.le hq'))]
    exact (div_le_one (add_pos_of_pos_of_nonneg hk₂ hq')).mpr (le_add_of_nonneg_left hk₂.le)
  have hup := product_bound ((abs_of_nonneg (hA y z).1).le.trans (hA y z).2) h₁
    (hlip hl) hfrac
  rw [sub_sub_sub_comm]
  simp only [uptake, mul_div_assoc]
  exact (abs_sub _ _).trans ((add_le_add hsrc hup).trans_eq (by ring))

private theorem damage_bound (hP : P.Hypotheses) : ∃ K : ℝ,
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
      P.IsWeakSolution χ s → P.IsWeakSolution χ' s' →
      ∀ᵐ t ∂volume.restrict (Ioc 0 P.T), ∀ᵐ x ∂volume.restrict P.dom.carrier, ∀ r : ℝ,
        |s.φ t x - s'.φ t x| ≤ r → |s.z t x - s'.z t x| ≤ r →
        (∀ i j, |s.Du i j t x - s'.Du i j t x| ≤ r) →
        |P.damageForce s t x - P.damageForce s' t x| ≤ K * r := by
  obtain ⟨K, hK₀, hK⟩ := beta_difference hP
  obtain ⟨L, hL⟩ := hP.perturb_lipschitz
  obtain ⟨C, hC, hΨ⟩ := hP.Ψ_lipschitz
  refine ⟨2*C + L + K, ?_⟩
  intro χ χ' s s' hs hs'
  filter_upwards [hK hs hs'] with t ht
  filter_upwards [ht, ae_restrict_mem P.dom.isOpen.measurableSet] with x hx ho r hy hz hu
  have hr := (abs_nonneg _).trans hy
  have hstrain : ‖strain s.Du t x - strain s'.Du t x‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro j
    simp only [Real.norm_eq_abs, Pi.sub_apply, strain]
    have h₁ := abs_le.mp (hu i j)
    have h₂ := abs_le.mp (hu j i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hψ := (hΨ x ho (s.φ t x) (s'.φ t x) (strain s.Du t x) (strain s'.Du t x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hy hstrain) hC.le)
  have hp := (hL.norm_sub_le (s.z t x) (s'.z t x)).trans
    (mul_le_mul_of_nonneg_left hz L.coe_nonneg)
  rw [Real.norm_eq_abs] at hp
  have hk := hx.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  unfold damageForce regularForce
  rw [sub_sub_sub_comm, sub_sub_sub_comm (P.ι t x - _), sub_sub_sub_cancel_left]
  rw [abs_sub_comm] at hψ
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hψ hp)) hk).trans_eq
    (by ring))

/-- The sum of the squared pointwise differences of both controls, the three scalar
states and every spatial partial of the displacement. -/
@[expose] public noncomputable def loadSq
    (χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s s' : State d) (t : ℝ) (x : E d) :=
  ((χ.1 t x - χ'.1 t x) ^ 2 + (χ.2 t x - χ'.2 t x) ^ 2) +
  ((s.φ t x - s'.φ t x) ^ 2 + (s.σ t x - s'.σ t x) ^ 2 + (s.z t x - s'.z t x) ^ 2) +
  ∑ i, ∑ j, (s.Du i j t x - s'.Du i j t x) ^ 2

/-- With the model hypotheses, for any real control bound `R` one positive constant
bounds the sum of the three squared scalar source differences by `loadSq` times that
constant, for every pair of weak solutions with the first control bounded by `R`, almost
everywhere in time and almost everywhere in space. -/
public theorem source_differences (hP : P.Hypotheses) (R : ℝ) : ∃ C > (0 : ℝ),
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
      P.ControlBound R χ → P.IsWeakSolution χ s → P.IsWeakSolution χ' s' →
      ∀ᵐ t ∂volume.restrict (Ioc 0 P.T), ∀ᵐ x ∂volume.restrict P.dom.carrier,
        (P.phaseForce χ s t x - P.phaseForce χ' s' t x) ^ 2 +
        (P.feed χ s t x - P.feed χ' s' t x) ^ 2 +
        (P.damageForce s t x - P.damageForce s' t x) ^ 2 ≤ C * loadSq χ χ' s s' t x := by
  obtain ⟨A, hA⟩ := phase_bound hP R
  obtain ⟨B, hB⟩ := feed_bound hP R
  obtain ⟨L, hL⟩ := damage_bound hP
  refine ⟨1 + A ^ 2 + B ^ 2 + L ^ 2, by positivity, ?_⟩
  intro χ χ' s s' hχ hs hs'
  have hc := hχ.2.2
  have hy := hs.φ_bounds
  have hy' := hs'.φ_bounds
  obtain ⟨_, hq⟩ := hs.σ_bounds
  obtain ⟨_, hq'⟩ := hs'.σ_bounds
  rw [P.dom.cylinder_measure] at hc hy hy' hq hq'
  filter_upwards [hL hs hs', Measure.ae_ae_of_ae_prod hc, Measure.ae_ae_of_ae_prod hy,
    Measure.ae_ae_of_ae_prod hy', Measure.ae_ae_of_ae_prod hq, Measure.ae_ae_of_ae_prod hq']
    with t hlt hct ht ht' hn hn'
  filter_upwards [hlt, hct, ht, ht', hn, hn'] with x hl hb hx hx' hi hi'
  let r := √(loadSq χ χ' s s' t x)
  have hU : 0 ≤ ∑ i, ∑ j, (s.Du i j t x - s'.Du i j t x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ loadSq χ χ' s s' t x := by unfold loadSq; positivity
  have hr' : r ^ 2 = loadSq χ χ' s s' t x := Real.sq_sqrt hr
  have bound (a : ℝ) (ha : a ^ 2 ≤ loadSq χ χ' s s' t x) : |a| ≤ r :=
    Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  have hc₁ := sq_nonneg (χ.1 t x - χ'.1 t x)
  have hc₂ := sq_nonneg (χ.2 t x - χ'.2 t x)
  have hy₁ := sq_nonneg (s.φ t x - s'.φ t x)
  have hy₂ := sq_nonneg (s.σ t x - s'.σ t x)
  have hy₃ := sq_nonneg (s.z t x - s'.z t x)
  have h₁ := bound (χ.1 t x - χ'.1 t x) (by unfold loadSq; linarith)
  have h₂ := bound (χ.2 t x - χ'.2 t x) (by unfold loadSq; linarith)
  have h₃ := bound (s.φ t x - s'.φ t x) (by unfold loadSq; linarith)
  have h₄ := bound (s.σ t x - s'.σ t x) (by unfold loadSq; linarith)
  have h₅ := bound (s.z t x - s'.z t x) (by unfold loadSq; linarith)
  have hd (i j) : |s.Du i j t x - s'.Du i j t x| ≤ r := by
    apply bound
    have h := Finset.single_le_sum (f := fun i => ∑ j, (s.Du i j t x - s'.Du i j t x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    unfold loadSq
    refine le_trans (Finset.single_le_sum (f := fun l => (s.Du i l t x - s'.Du i l t x) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) (h.trans (le_add_of_nonneg_left ?_))
    positivity
  have hsq {a K : ℝ} (h : |a| ≤ K * r) : a ^ 2 ≤ K ^ 2 * loadSq χ χ' s s' t x := by
    simpa only [sq_abs, mul_pow, hr'] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have ha : (P.phaseForce χ s t x - P.phaseForce χ' s' t x) ^ 2 ≤ A ^ 2 * loadSq χ χ' s s' t x :=
    hsq (hA hx hx' hb.1 h₃ h₄ h₅ h₁)
  have hq : (P.feed χ s t x - P.feed χ' s' t x) ^ 2 ≤ B ^ 2 * loadSq χ χ' s s' t x :=
    hsq (hB hi.1 hi'.1 hb.2 h₃ h₄ h₅ h₂)
  linarith only [ha, hq, hsq (hl r h₃ h₅ hd), hr]

end Domains.Biology.CancerGenomics.LactateDamageControl.Model
