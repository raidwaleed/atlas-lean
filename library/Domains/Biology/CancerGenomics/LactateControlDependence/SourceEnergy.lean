/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.LactateControlDependence.React
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Integrated source bounds for differences of weak solutions -/

namespace Domains.Biology.CancerGenomics.LactateDamageControl

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.TimePrimitive

variable {d : ℕ}

namespace C2Domain

/-- Sum of the squared spatial `L²` norms of the entries of a matrix field at a given time. -/
@[expose] public noncomputable def matrixMass (D : C2Domain d)
    (U : Fin d → Fin d → ℝ → E d → ℝ) (t : ℝ) := ∑ i, D.gradientMass (U i) t

/-- The squared gradient energy of any scalar field is nonnegative. -/
public theorem gradientMass_nonneg (D : C2Domain d) (U : Fin d → ℝ → E d → ℝ) (t : ℝ) :
    0 ≤ D.gradientMass U t := Finset.sum_nonneg fun _ _ => D.mass_nonneg _ _

/-- A matrix field has nonnegative squared spatial energy at each time. -/
public theorem matrixMass_nonneg (D : C2Domain d) (U : Fin d → Fin d → ℝ → E d → ℝ) (t : ℝ) :
    0 ≤ D.matrixMass U t := Finset.sum_nonneg fun _ _ => D.gradientMass_nonneg _ _

/-- The squared spatial energy of a matrix field with square-integrable entries on the
model cylinder is integrable up to any `S ≤ T`. -/
public theorem matrixMass_integrable {D : C2Domain d} {T S : ℝ}
    {U : Fin d → Fin d → ℝ → E d → ℝ}
    (hU : ∀ i j, OnCylinder (volume.restrict D.carrier) T (U i j)) (hs : S ≤ T) :
    IntegrableOn (D.matrixMass U) (Ioc 0 S) :=
  integrable_finsetSum _ fun i _ => gradientMass_integrable (hU i) hs

end C2Domain

namespace Model

open C2Domain

variable (P : Model d) (χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s s' : State d)

/-- Sum of squared spatial norms of the two control differences. -/
@[expose] public noncomputable def inputMass (t : ℝ) :=
  P.dom.mass (χ.1 - χ'.1) t + P.dom.mass (χ.2 - χ'.2) t

/-- Sum of squared spatial norms of the three scalar state differences. -/
@[expose] public noncomputable def scalarMass (t : ℝ) :=
  P.dom.mass (s.φ - s'.φ) t + P.dom.mass (s.σ - s'.σ) t + P.dom.mass (s.z - s'.z) t

/-- Sum of squared spatial norms of the input, scalar state and displacement gradient
changes. The gradient represents all entries, not just the symmetric part. -/
@[expose] public noncomputable def load (t : ℝ) :=
  P.inputMass χ χ' t + P.scalarMass s s' t + P.dom.matrixMass (s.Du - s'.Du) t

variable {P χ χ' s s'} {R : ℝ}
local notation "μ" => volume.restrict P.dom.carrier
local notation "ν" => volume.restrict (Ioc 0 P.T)

/-- The combined input and state error is nonnegative at each time. -/
public theorem load_nonneg (P : Model d) (χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ))
    (s s' : State d) (t : ℝ) : 0 ≤ P.load χ χ' s s' t := by
  have h := P.dom.mass_nonneg
  exact add_nonneg (add_nonneg (add_nonneg (h _ _) (h _ _))
    (add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _))) (P.dom.matrixMass_nonneg _ _)

/-- For two bounded controls and their weak solutions in positive dimension, both the
input energy and the combined input and state error are integrable in time. -/
public theorem load_integrable (hd : 0 < d) (hχ : P.ControlBound R χ)
    (hχ' : P.ControlBound R χ') (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s') :
    IntegrableOn (P.inputMass χ χ') (Ioc 0 P.T) ∧
    IntegrableOn (P.load χ χ' s s') (Ioc 0 P.T) := by
  let i : Fin d := ⟨0, hd⟩
  have h₁ : OnCylinder μ P.T (χ.1 - χ'.1) :=
    (hχ.onCylinder hd).1.sub (hχ'.onCylinder hd).1
  have h₂ : OnCylinder μ P.T (χ.2 - χ'.2) :=
    (hχ.onCylinder hd).2.sub (hχ'.onCylinder hd).2
  have hi : IntegrableOn (P.inputMass χ χ') (Ioc 0 P.T) :=
    (mass_integrable h₁ le_rfl).add (mass_integrable h₂ le_rfl)
  have hy := ((hs.φ_grad i).sub (hs'.φ_grad i)).data.1
  have hq := ((hs.σ_grad i).sub (hs'.σ_grad i)).data.1
  have hz := ((hs.z_grad i).sub (hs'.z_grad i)).data.1
  have hu (j l) : OnCylinder μ P.T ((s.Du - s'.Du) j l) :=
    ((hs.u_grad j l).sub (hs'.u_grad j l)).data.2.1
  have ha : IntegrableOn (P.scalarMass s s') (Ioc 0 P.T) :=
    ((mass_integrable hy le_rfl).add (mass_integrable hq le_rfl)).add (mass_integrable hz le_rfl)
  exact ⟨hi, (hi.add ha).add (matrixMass_integrable hu le_rfl)⟩

private theorem load_integral (hd : 0 < d) (hχ : P.ControlBound R χ)
    (hχ' : P.ControlBound R χ') (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ' s') :
    ∀ᵐ t ∂ν, Integrable (loadSq χ χ' s s' t) μ ∧
      (∫ x, loadSq χ χ' s s' t x ∂μ) = P.load χ χ' s s' t := by
  let i : Fin d := ⟨0, hd⟩
  have h₁ : OnCylinder μ P.T (χ.1 - χ'.1) :=
    (hχ.onCylinder hd).1.sub (hχ'.onCylinder hd).1
  have h₂ : OnCylinder μ P.T (χ.2 - χ'.2) :=
    (hχ.onCylinder hd).2.sub (hχ'.onCylinder hd).2
  have hy := ((hs.φ_grad i).sub (hs'.φ_grad i)).data.1
  have hq := ((hs.σ_grad i).sub (hs'.σ_grad i)).data.1
  have hz := ((hs.z_grad i).sub (hs'.z_grad i)).data.1
  have hu (j l) : OnCylinder μ P.T ((s.Du - s'.Du) j l) :=
    ((hs.u_grad j l).sub (hs'.u_grad j l)).data.2.1
  filter_upwards [slices h₁, slices h₂, slices hy, slices hq, slices hz,
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun l => slices (hu j l)] with t ha hb hc he hg hU
  let q (u : ℝ → E d → ℝ) (x : E d) := u t x ^ 2
  let W (j l : Fin d) := q ((s.Du - s'.Du) j l)
  have hw (j l) : Integrable (W j l) μ := (hU j l).integrable_sq
  have hws (j) := integrable_finsetSum Finset.univ fun l _ => hw j l
  have hw' := integrable_finsetSum Finset.univ fun j _ => hws j
  have hI : Integrable (fun x => q (χ.1 - χ'.1) x + q (χ.2 - χ'.2) x) μ :=
    ha.integrable_sq.add hb.integrable_sq
  have hJ : Integrable (fun x => q (s.φ - s'.φ) x + q (s.σ - s'.σ) x) μ :=
    hc.integrable_sq.add he.integrable_sq
  have hJ' : Integrable (fun x => q (s.φ - s'.φ) x + q (s.σ - s'.σ) x + q (s.z - s'.z) x) μ :=
    hJ.add hg.integrable_sq
  refine ⟨(hI.add hJ').add hw', ?_⟩
  refine Eq.trans (integral_add (hI.add hJ') hw') (congrArg₂ (· + ·) ?_ ?_)
  · refine Eq.trans (integral_add hI hJ') (congrArg₂ (· + ·) ?_ ?_)
    · exact integral_add ha.integrable_sq hb.integrable_sq
    · exact (integral_add hJ hg.integrable_sq).trans
        (congrArg₂ (· + ·) (integral_add hc.integrable_sq he.integrable_sq) rfl)
  · exact (integral_finsetSum Finset.univ (fun j _ => hws j)).trans
      (Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun l _ => hw j l)

/-- Under (H1)–(H9), one positive constant for each real control bound controls the sum
of the three integrated squared source differences by the integrated input, scalar and
displacement gradient error on every time prefix for any two corresponding weak solutions. -/
public theorem source_energy (hP : P.Hypotheses) (R : ℝ) : ∃ C > (0 : ℝ),
    ∀ {χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)} {s s' : State d},
    P.ControlBound R χ → P.ControlBound R χ' → P.IsWeakSolution χ s → P.IsWeakSolution χ' s' →
    ∀ S ≤ P.T,
      (∫ t in Ioc 0 S, P.dom.mass (P.phaseForce χ s - P.phaseForce χ' s') t) +
      (∫ t in Ioc 0 S, P.dom.mass (P.feed χ s - P.feed χ' s') t) +
      (∫ t in Ioc 0 S, P.dom.mass (P.damageForce s - P.damageForce s') t) ≤
        C * ∫ t in Ioc 0 S, P.load χ χ' s s' t := by
  obtain ⟨C, hC, hb⟩ := source_differences hP R
  refine ⟨C, hC, ?_⟩
  intro χ χ' s s' hc hc' hs hs' S hS
  have hd : 0 < d := by rcases hP.dim with h|h <;> omega
  have hl := (load_integrable hd hc hc' hs hs').2
  have hi := load_integral hd hc hc' hs hs'
  let y := P.phaseForce χ s - P.phaseForce χ' s'
  let w := P.feed χ s - P.feed χ' s'
  let z := P.damageForce s - P.damageForce s'
  have hy : OnCylinder μ P.T y := (hs.phase_heat hP hc).source.sub (hs'.phase_heat hP hc').source
  have hw : OnCylinder μ P.T w := (hs.robin_mem hP hc).1.sub (hs'.robin_mem hP hc').1
  have hz : OnCylinder μ P.T z := (hs.damage_heat hP).source.sub (hs'.damage_heat hP).source
  have ha := mass_integrable hy hS
  have hb' := mass_integrable hw hS
  have hc'' := mass_integrable hz hS
  rw [← integral_add ha hb', ← integral_add (f := fun t => P.dom.mass y t + P.dom.mass w t)
    (ha.add hb') hc'', ← integral_const_mul]
  apply integral_mono_ae ((ha.add hb').add hc'')
    ((hl.mono_set (Ioc_subset_Ioc_right hS)).const_mul C)
  apply ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hS))
  filter_upwards [hb hc hs hs', hi, slices hy, slices hw, slices hz] with t ht hI h₁ h₂ h₃
  change (∫ x, y t x ^ 2 ∂μ) + (∫ x, w t x ^ 2 ∂μ) + (∫ x, z t x ^ 2 ∂μ) ≤ C * P.load χ χ' s s' t
  rw [← integral_add h₁.integrable_sq h₂.integrable_sq, ← integral_add
    (f := fun x => y t x ^ 2 + w t x ^ 2) (h₁.integrable_sq.add h₂.integrable_sq)
    h₃.integrable_sq, ← hI.2, ← integral_const_mul]
  exact integral_mono_ae ((h₁.integrable_sq.add h₂.integrable_sq).add h₃.integrable_sq)
    (hI.1.const_mul _) ht

end Model
end Domains.Biology.CancerGenomics.LactateDamageControl
