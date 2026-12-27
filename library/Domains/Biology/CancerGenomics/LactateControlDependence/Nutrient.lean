/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.NutrientBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lactate difference energy

The two first-order contributions of the extended normal field are absorbed by the
gradient term. This only requires the field and its divergence to be bounded on the domain.
-/

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.TimePrimitive
open MathlibExt.Analysis.PDE.WeakEnergy

variable {d : ℕ}

private theorem integrate_energy {X : Type*} [MeasurableSpace X] {m : Measure X}
    {p z w : X → ℝ} {v g : Fin d → X → ℝ} {C : ℝ}
    (hp : Integrable p m) (hz : Integrable z m) (hw : Integrable w m)
    (hv : ∀ i, Integrable (v i) m) (hg : ∀ i, Integrable (g i) m)
    (he : ∀ᵐ x ∂m, 2 * (p x + ∑ i, v i x) + (∑ i, g i x) ≤ z x + C * w x) :
    2 * ((∫ x, p x ∂m) + ∑ i, ∫ x, v i x ∂m) + (∑ i, ∫ x, g i x ∂m) ≤
      (∫ x, z x ∂m) + C * ∫ x, w x ∂m := by
  have hi := integrable_finsetSum Finset.univ (fun i _ => hv i)
  have hj := integrable_finsetSum Finset.univ (fun i _ => hg i)
  have hl : Integrable (fun x => p x + ∑ i, v i x) m := hp.add hi
  have h := integral_mono_ae ((hl.const_mul 2).add hj) (hz.add (hw.const_mul C)) he
  simp only [Pi.add_apply] at h
  rw [integral_add (hl.const_mul 2) hj, integral_const_mul, integral_add hp hi,
    integral_add hz (hw.const_mul C), integral_const_mul, integral_finsetSum _ (fun i _ => hv i),
    integral_finsetSum _ (fun i _ => hg i)] at h
  exact h

namespace C2Domain

variable {D : C2Domain d} {T : ℝ} {u f F : ℝ → E d → ℝ} {G g : Fin d → ℝ → E d → ℝ}
local notation "μ" => volume.restrict D.carrier
local notation "ν" => volume.restrict (Ioc 0 T)

/-- For a scalar weak primitive on the model cylinder with `L²` slices, spatial slice
derivatives `G`, and `L²` coefficients `f,g`, suppose twice the energy pairing plus the
squared gradient is at most `F² + C u²` for almost every time and spatial point, with `F`
square integrable. The integrated energy estimate holds at almost every terminal time. -/
public theorem energy_estimate {C : ℝ} (hu : OnCylinder μ T u) (hf : OnCylinder μ T f)
    (hg : ∀ i, OnCylinder μ T (g i)) (hF : OnCylinder μ T F)
    (hs : ∀ t ∈ Ioc 0 T, MemLp (u t) 2 μ) (hG : ∀ i, D.IsSliceDeriv T i u (G i))
    (he : WeakPrimitive D.carrier T u f g)
    (hp : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 2 * (f t x * u t x + ∑ i, g i t x * G i t x) +
      (∑ i, G i t x ^ 2) ≤ F t x ^ 2 + C * u t x ^ 2) :
    ∀ᵐ S ∂ν, D.mass u S + (∫ t in Ioc 0 S, D.gradientMass G t) ≤
      (∫ t in Ioc 0 S, D.mass F t) + C * ∫ t in Ioc 0 S, D.mass u t := by
  have hd (i) := (hG i).data.2.1
  have henergy := primitive_energy D.isOpen D.isBounded D.inward hu hf hg hs he hd
    (fun i => (hG i).data.2.2)
  filter_upwards [henergy, ae_restrict_mem measurableSet_Ioc] with S hb hS
  have hi : IntegrableOn (fun t => ∫ x, f t x * u t x ∂μ) (Ioc 0 S) :=
    ((on_prefix hf hS.2).integrable_mul (on_prefix hu hS.2)).integral_prod_left
  have hj (i) : IntegrableOn (fun t => ∫ x, g i t x * G i t x ∂μ) (Ioc 0 S) :=
    ((on_prefix (hg i) hS.2).integrable_mul (on_prefix (hd i) hS.2)).integral_prod_left
  have hm (i) := mass_integrable (hd i) hS.2
  unfold gradientMass
  rw [integral_finsetSum _ (fun i _ => hm i)]
  refine (add_le_add hb le_rfl).trans (integrate_energy hi (mass_integrable hF hS.2)
    (mass_integrable hu hS.2) hj hm ?_)
  apply ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hS.2))
  filter_upwards [hp, slices hu, slices hf, slices hF, ae_all_iff.mpr fun i => slices (hg i),
    ae_all_iff.mpr fun i => slices (hd i)] with t ht ha hb hc h₁ h₂
  exact integrate_energy (hb.integrable_mul ha) hc.integrable_sq ha.integrable_sq
    (fun i => (h₁ i).integrable_mul (h₂ i)) (fun i => (h₂ i).integrable_sq) ht

end C2Domain

namespace Model

variable {P : Model d} {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d}

private theorem robin_bound (P : Model d) : ∃ C ≥ (1 : ℝ),
    ∀ (χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s s' : State d) t, ∀ x ∈ P.dom.carrier,
      let u := s.σ t x - s'.σ t x
      let G := fun i => s.Dσ i t x - s'.Dσ i t x
      2 * ((P.robinValue χ s t x - P.robinValue χ' s' t x) * u +
        ∑ i, (robinFlux s P.dom i t x - robinFlux s' P.dom i t x) * G i) +
        (∑ i, G i ^ 2) ≤ (P.feed χ s t x - P.feed χ' s' t x) ^ 2 + C * u ^ 2 := by
  let B := P.dom.field
  let A (i : Fin d) := partialDeriv i (B i)
  let H (x : E d) := ∑ i, (4 * B i x ^ 2 - 2 * A i x)
  have hcont : Continuous H := by
    apply continuous_finsetSum
    intro i _
    have ha : Continuous (A i) :=
      ((P.dom.field_contDiff i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (continuous_const.mul ((P.dom.field_contDiff i).continuous.pow 2)).sub
      (continuous_const.mul ha)
  obtain ⟨K, hK⟩ := P.dom.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨1 + |K|, le_add_of_nonneg_right (abs_nonneg _), ?_⟩
  intro χ χ' s s' t x hx u G
  have hk : H x ≤ |K| := (le_abs_self _).trans
    ((hK x (subset_closure hx)).trans (le_abs_self K))
  let L (s : State d) (i : Fin d) := s.σ t x * A i x + s.Dσ i t x * B i x
  let V (i : Fin d) := (robinFlux s P.dom i t x - robinFlux s' P.dom i t x) * G i
  have h (i) : 2 * (V i - (L s i - L s' i) * u) + G i ^ 2 ≤
      (4 * B i x ^ 2 - 2 * A i x) * u ^ 2 := by
    have h := sq_nonneg (G i + 2 * B i x * u)
    unfold V L G u B robinFlux at *
    linarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib] at hsum
  let z := P.feed χ s t x - P.feed χ' s' t x
  have hsrc : 2 * z * u ≤ z ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (z-u)]
  have heq : P.robinValue χ s t x - P.robinValue χ' s' t x =
      z - ((∑ i, L s i) - ∑ i, L s' i) := by
    unfold robinValue z L A B
    ring
  rw [heq]
  change 2 * (_ * u + ∑ i, V i) + (∑ i, G i ^ 2) ≤ z ^ 2 + _
  unfold H at hk
  linarith only [hsrc, hsum, mul_le_mul_of_nonneg_right hk (sq_nonneg u)]

/-- Under (H1)–(H9), one model constant `C ≥ 1` bounds the lactate difference energy for two weak
solutions with controls bounded by the same `R`, for every real `R`. At almost every time,
the squared spatial norm plus the integrated gradient energy is bounded by the integrated
squared source difference plus the constant times the integrated squared lactate difference. -/
public theorem nutrient_energy (hP : P.Hypotheses) : ∃ C ≥ (1 : ℝ), ∀ {R : ℝ}
    {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
    P.ControlBound R χ → P.ControlBound R χ' → P.IsWeakSolution χ s → P.IsWeakSolution χ' s' →
    ∀ᵐ S ∂volume.restrict (Ioc 0 P.T), P.dom.mass (s.σ - s'.σ) S +
      (∫ t in Ioc 0 S, P.dom.gradientMass (s.Dσ - s'.Dσ) t) ≤
      (∫ t in Ioc 0 S, P.dom.mass (P.feed χ s - P.feed χ' s') t) +
      C * ∫ t in Ioc 0 S, P.dom.mass (s.σ - s'.σ) t := by
  obtain ⟨C, hC, hbound⟩ := robin_bound P
  refine ⟨C, hC, ?_⟩
  intro R χ χ' s s' hχ hχ' hs hs'
  have hd (i) := (hs.σ_grad i).sub (hs'.σ_grad i)
  let i : Fin d := ⟨0, by rcases hP.dim with h|h <;> omega⟩
  obtain ⟨hL, hf, hg⟩ := hs.robin_mem hP hχ
  obtain ⟨hL', hf', hg'⟩ := hs'.robin_mem hP hχ'
  refine C2Domain.energy_estimate (f := P.robinValue χ s - P.robinValue χ' s')
    (g := fun j => robinFlux s P.dom j - robinFlux s' P.dom j)
    (F := P.feed χ s - P.feed χ' s') (hd i).data.1 (hf.sub hf')
    (fun j => (hg j).sub (hg' j)) (hL.sub hL')
    (fun t ht => (hs.σ_slice t (Ioc_subset_Icc_self ht)).sub
      (hs'.σ_slice t (Ioc_subset_Icc_self ht))) hd (hs.lactate_primitive hs' hP hχ hχ') ?_
  filter_upwards with t
  filter_upwards [ae_restrict_mem P.dom.isOpen.measurableSet] with x hx
  exact hbound χ χ' s s' t x hx

end Model
end Domains.Biology.CancerGenomics.LactateDamageControl
