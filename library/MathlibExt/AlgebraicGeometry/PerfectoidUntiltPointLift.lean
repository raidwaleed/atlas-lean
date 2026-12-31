/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltEmbedding
public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltBaseChange
import MathlibExt.AlgebraicGeometry.PerfectoidGeometricPoints

/-!
# The spectrum of a Witt untilt

Each point of the perfect pair lifts to the untilt. Over a field pair with a closed point,
compactness gives a valuation that detects the full plus subring, including higher ranks.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.Presentation

open MathlibExt.RingTheory.CompleteHuberPairModels
open AffinePerfectoidVSite AffineAdicSpectra IntegralTiltModels CategoryTheory

variable {p : ℕ} [hp : Fact p.Prime] {C : CharPPerfectoidPair p} (P : Presentation C)

private theorem field_point {m : Space p C} (hm : IsClosedPoint C m) :
    ∃ v : P.model.untilt.Space, ∀ d : C.ring, v.1.relation.vle (P.sharpMap d) 1 ↔ d ∈ C.plus := by
  classical
  let _ := hm.1.toField
  let _ := m.1.relation
  let I := {a : C.ring // a ∉ C.plus}
  let E (d : I) := {v : P.model.untilt.Space | ¬v.1.relation.vle (P.sharpMap d.val) 1}
  have hc (d : I) : IsClosed (E d) := by
    have ho : IsOpen (basicOpen (P.sharpMap d.val) 1) :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, rfl⟩
    have he : E d = (Subtype.val ⁻¹' basicOpen (P.sharpMap d.val) 1 :
        Set P.model.untilt.Space)ᶜ := by
      ext v
      simp only [E, basicOpen, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage,
        v.1.relation.not_vle_one_zero, not_false_eq_true, and_true]
    rw [he]
    exact (ho.preimage continuous_subtype_val).isClosed_compl
  have hne (d : I) : (E d).Nonempty := by
    have hd := mt P.sharp_mem_plus.mp d.property
    rw [HuberPair.mem_plus_iff_forall_vle_one, not_forall] at hd
    exact hd
  have hi : (P.model.ϖ : C.ring)⁻¹ ∉ C.plus := by
    rw [← hm.2.2, ValuativeRel.inv_vle_one P.unit.ne_zero]
    exact C.toHuberPair.not_one_vle P.nilpotent m
  let t : I := ⟨_, hi⟩
  have hfin (s : Finset I) : (Set.univ ∩ ⋂ i ∈ s, E i).Nonempty := by
    obtain ⟨d, _, hd⟩ := (insert t s).exists_min_image
      (fun i : I ↦ ValuativeRel.valuation C.ring i.val) (Finset.insert_nonempty _ _)
    obtain ⟨v, hv⟩ := hne d
    refine ⟨v, trivial, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    have h0 : i.val ≠ 0 := fun h ↦ i.property (h.symm ▸ C.plus.zero_mem)
    have hdiv : d.val / i.val ∈ C.plus := by
      rw [← hm.2.2, ValuativeRel.div_vle_one_iff h0]
      exact (ValuativeRel.valuation C.ring).vle_iff_le.mpr (hd i (Finset.mem_insert_of_mem hi))
    intro h
    have hl := v.2.2 _ (P.sharp_mem_plus.mpr hdiv)
    have hmul := v.1.relation.mul_vle_mul_left hl (P.sharpMap i.val)
    rw [← map_mul, div_mul_cancel₀ _ h0, one_mul] at hmul
    exact hv (v.1.relation.vle_trans hmul h)
  obtain ⟨v, _, hv⟩ := P.model.untilt.isCompact_space.inter_iInter_nonempty E hc hfin
  exact ⟨v, fun a ↦ ⟨fun h ↦ by
    by_contra ha
    exact (Set.mem_iInter.mp hv ⟨a, ha⟩) h, fun h ↦ v.2.2 _ (P.sharp_mem_plus.mpr h)⟩⟩

private theorem lift_closed {m : Space p C} (hm : IsClosedPoint C m) :
    ∃ v, P.point v = m := by
  obtain ⟨v, hv⟩ := P.field_point hm
  let _ := hm.1.toField
  refine ⟨v, Subtype.ext (Spectrum.ext (ValuativeRel.ext ?_))⟩
  funext a b
  apply propext
  by_cases hb : b = 0
  · subst b
    exact (@ValuativeRel.vle_zero_iff _ _ (P.point v).1.relation a).trans (hm.2.1 a).symm
  · let := (P.point v).1.relation
    rw [← ValuativeRel.div_vle_one_iff hb, P.point_vle, map_one, hv, ← hm.2.2]
    let := m.1.relation
    exact ValuativeRel.div_vle_one_iff hb

/-- Every point of the characteristic-p spectrum lifts to a point on the Witt untilt. -/
theorem point_surjective : Function.Surjective P.point := by
  intro y
  obtain ⟨L, g, m, hm, rfl, _⟩ := exists_geometricPoint C y
  obtain ⟨Q, f, hf⟩ := P.exists_map g
  obtain ⟨v, rfl⟩ := Q.lift_closed hm
  refine ⟨f.spa v, Subtype.ext (Spectrum.ext (ValuativeRel.ext ?_))⟩
  funext a b
  apply propext
  change (P.point (f.spa v)).1.relation.vle a b ↔
    (Q.point v).1.relation.vle (g.hom a) (g.hom b)
  rw [P.point_vle, Q.point_vle, ← hf, ← hf]
  rfl

/-- The spectra of the Witt untilt and the perfect pair are homeomorphic via sharp. -/
def homeomorph : P.model.untilt.Space ≃ₜ C.toHuberPair.Space where
  toEquiv := Equiv.ofBijective P.point ⟨P.inducing_point.injective, P.point_surjective⟩
  continuous_toFun := P.continuous_point
  continuous_invFun := by
    let e := Equiv.ofBijective P.point ⟨P.inducing_point.injective, P.point_surjective⟩
    apply P.inducing_point.continuous_iff.mpr
    change Continuous (P.point ∘ e.symm)
    rw [show P.point ∘ e.symm = id from funext e.apply_symm_apply]
    exact continuous_id

/-- Suppose the integral identification for the chosen integral input on the Witt untilt of
$C$ sends the model parameter to the prescribed root element. The homeomorphism from the
untilt spectrum to the spectrum of $C$ compares the images of any two integral tilt elements
at the image point exactly as their sharps compare at the original point. -/
def points [D : IntegralInput p P.model.perfectoid]
    (hr : P.model.tiltEquiv P.model.ϖ = rootElement p P.model.perfectoid) :
    TiltingPoints p P.model.perfectoid (P.tilt hr) where
  homeomorph := P.homeomorph
  comparison v x y := by
    obtain ⟨a, rfl⟩ := P.model.tiltEquiv.surjective x
    obtain ⟨b, rfl⟩ := P.model.tiltEquiv.surjective y
    change (P.point v).1.relation.vle
      (TiltModel.integralMap p P.model.perfectoid (P.tilt hr) (P.model.toTilt a))
      (TiltModel.integralMap p P.model.perfectoid (P.tilt hr) (P.model.toTilt b)) ↔
      v.1.relation.vle (sharp p P.model.perfectoid (P.model.toTilt a))
        (sharp p P.model.perfectoid (P.model.toTilt b))
    rw [P.integralMap_toTilt, P.integralMap_toTilt]
    have h := P.point_vle v a b
    rw [P.sharp_coe, P.sharp_coe, ← P.model.sharp_toTilt, ← P.model.sharp_toTilt] at h
    exact h

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.Presentation
