/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltTate
public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltSpectrum

/-!
# Pulling valuations back along sharp

Sharp extends multiplicatively to the Tate ring and detects membership in its plus ring.
At each point of the untilt this gives a continuous valuation on the original perfect ring.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.Presentation

open MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open AffineAdicSpectra

variable {p : ℕ} [hp : Fact p.Prime] {C : CharPPerfectoidPair p} (P : Presentation C)

/-- The multiplicative sharp map on the Tate ring, obtained by inverting the parameter. -/
def sharpMap : C.ring →* P.model.untilt.ring := by
  have := HuberPair.isLocalization_powerbounded P.model.ϖ P.unit P.nilpotent
  let f := IsLocalization.toLocalizationMap (Submonoid.powers P.model.ϖ) C.ring
  let g : C.powerbounded →* P.model.untilt.ring :=
    P.model.untilt.powerbounded.subtype.toMonoidHom.comp P.model.integralSharp
  refine f.lift (g := g) ?_
  rintro ⟨a, n, rfl⟩
  rw [map_pow]
  exact (P.model.isUnit_inc_root 0).pow n

/-- Sharp on the Tate ring agrees with the images of integral Teichmüller representatives. -/
theorem sharp_coe (a : C.powerbounded) : P.sharpMap a = P.model.sh a := by
  have := HuberPair.isLocalization_powerbounded P.model.ϖ P.unit P.nilpotent
  unfold sharpMap
  exact Submonoid.LocalizationMap.lift_eq _ _ a

/-- The multiplicative extension of sharp to the Tate ring sends zero to zero. -/
@[simp] theorem sharp_zero : P.sharpMap 0 = 0 :=
  (P.sharp_coe 0).trans P.model.sh_zero

/-- Sharp detects power-boundedness even away from the given integral ring. -/
theorem sharp_mem_powerbounded {x : C.ring} :
    P.sharpMap x ∈ P.model.untilt.powerbounded ↔ x ∈ C.powerbounded := by
  constructor
  · obtain ⟨n, h⟩ := HuberPair.exists_pow_mul_mem_powerbounded P.nilpotent x
    induction n with
    | zero => simpa using fun _ : P.sharpMap x ∈ P.model.untilt.powerbounded ↦ h
    | succ n ih =>
      intro hx
      apply ih _ hx
      let a : C.powerbounded := ⟨_, h⟩
      have hd : P.model.integralSharp P.model.ϖ ∣ P.model.integralSharp a := by
        refine ⟨P.model.integralSharp P.model.ϖ ^ n * ⟨_, hx⟩, Subtype.ext ?_⟩
        change P.model.sh a = P.model.sh P.model.ϖ * (P.model.sh P.model.ϖ ^ n * P.sharpMap x)
        rw [← P.sharp_coe, ← P.sharp_coe]
        change P.sharpMap ((P.model.ϖ : C.ring) ^ (n + 1) * x) = _
        rw [map_mul, map_pow, pow_succ', mul_assoc]
      obtain ⟨b, hb⟩ := (P.model.integralSharp_dvd _).mp hd
      have he : (P.model.ϖ : C.ring) * ((P.model.ϖ : C.ring) ^ n * x) =
          P.model.ϖ * (b : C.ring) := by
        rw [← mul_assoc, ← pow_succ']
        exact congrArg Subtype.val hb
      rw [P.unit.mul_left_cancel he]
      exact b.2
  · intro hx
    rw [P.sharp_coe ⟨x, hx⟩]
    exact P.model.inc_mem _

/-- The plus subring of the characteristic-p pair is the inverse image of that of the untilt. -/
theorem sharp_mem_plus {x : C.ring} : P.sharpMap x ∈ P.model.untilt.plus ↔ x ∈ C.plus := by
  by_cases h : x ∈ C.powerbounded
  · change P.sharpMap (⟨x, h⟩ : C.powerbounded) ∈ P.model.untilt.plus ↔ x ∈ C.plus
    rw [P.sharp_coe, P.model.sh_mem_plus_iff]
    exact P.plus _
  · exact iff_of_false (fun hx ↦ h (P.sharp_mem_powerbounded.mp (P.model.untilt.plus_bound hx)))
      (fun hx ↦ h (C.plus_bound hx))

variable (v : P.model.untilt.Space)

/-- The ultrametric inequality on the Tate ring follows by clearing a common denominator. -/
theorem sharp_add_le (x y : C.ring) : P.model.val v (P.sharpMap (x + y)) ≤
    max (P.model.val v (P.sharpMap x)) (P.model.val v (P.sharpMap y)) := by
  have := HuberPair.isLocalization_powerbounded P.model.ϖ P.unit P.nilpotent
  obtain ⟨a, b, t, ha, hb⟩ := IsLocalization.surj₂ (Submonoid.powers P.model.ϖ) C.ring x y
  let d := algebraMap C.powerbounded C.ring (t : C.powerbounded)
  have hpos : 0 < P.model.val v (P.sharpMap d) := zero_lt_iff.mpr
    (((IsLocalization.map_units C.ring t).map P.sharpMap).map (P.model.val v)).ne_zero
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [← max_mul_mul_right, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  change P.model.val v (P.sharpMap ((x + y) * algebraMap C.powerbounded C.ring t.val)) ≤ _
  dsimp only [d]
  rw [add_mul, ha, hb, ← map_add]
  change P.model.val v (P.sharpMap (↑(a + b : C.powerbounded))) ≤
    max (P.model.val v (P.sharpMap a)) (P.model.val v (P.sharpMap b))
  rw [P.sharp_coe, P.sharp_coe, P.sharp_coe]
  exact P.model.val_sh_add v a b

/-- The valuation of a point of the untilt, pulled back to the perfect Tate ring. -/
def valuation : Valuation C.ring
    (@ValuativeRel.ValueGroupWithZero P.model.untilt.ring _ v.1.relation) where
  toFun a := P.model.val v (P.sharpMap a)
  map_one' := by rw [map_one, map_one]
  map_zero' := by rw [P.sharp_zero, map_zero]
  map_mul' a b := by rw [map_mul, map_mul]
  map_add_le_max' := P.sharp_add_le v

private theorem exists_point : ∃ w : C.toHuberPair.Space,
    w.val = ⟨ValuativeRel.ofValuation (P.valuation v)⟩ := by
  obtain ⟨u, hu⟩ := P.unit
  refine C.toHuberPair.exists_space_eq (ValuativeRel.ofValuation (P.valuation v))
    (fun a ha ↦ ?_) (s := u) ?_ (fun x hx ↦ ?_)
  · change P.valuation v a ≤ P.valuation v 1
    rw [map_one]
    let := v.1.relation
    exact (P.model.val v).vle_one_iff.mp (v.2.2 _ (P.sharp_mem_plus.mpr ha))
  · change ¬P.valuation v 1 ≤ P.valuation v u
    rw [map_one, hu]
    change ¬1 ≤ P.model.val v (P.sharpMap P.model.ϖ)
    rw [P.sharp_coe]
    let := v.1.relation
    exact fun h ↦ P.model.untilt.not_one_vle P.model.isTopologicallyNilpotent_inc_root_zero v
      ((P.model.val v).one_vle_iff.mpr h)
  · change ¬P.valuation v x ≤ P.valuation v 0 at hx
    rw [map_zero] at hx
    let := v.1.relation
    have h : ¬v.1.relation.vle (P.sharpMap x) 0 := by
      rw [(P.model.val v).vle_iff_le, map_zero]
      exact hx
    obtain ⟨n, hn⟩ := P.model.isTopologicallyNilpotent_inc_root_zero.exists_pow_mem_of_mem_nhds
      ((v.2.1 (P.sharpMap x)).mem_nhds h)
    refine ⟨u ^ n, ?_⟩
    change P.valuation v ((u ^ n : C.ringˣ) : C.ring) ≤ P.valuation v x
    rw [Units.val_pow_eq_pow_val, hu]
    change P.model.val v (P.sharpMap ((P.model.ϖ : C.ring) ^ n)) ≤ _
    rw [map_pow, P.sharp_coe]
    exact (P.model.val v).vle_iff_le.mp (show v.1.relation.vlt _ (P.sharpMap x) from hn).vle

/-- A point on the original characteristic-p pair obtained from the sharp valuation. -/
@[no_expose] def point : C.toHuberPair.Space := (P.exists_point v).choose

/-- Comparison at the tilted point is comparison of the two sharp representatives. -/
theorem point_vle (a b : C.ring) :
    (P.point v).1.relation.vle a b ↔ v.1.relation.vle (P.sharpMap a) (P.sharpMap b) := by
  rw [point, (P.exists_point v).choose_spec]
  let := v.1.relation
  exact (P.model.val v).vle_iff_le.symm

/-- The all-rank map of spectra defined by sharp is continuous. -/
theorem continuous_point : Continuous P.point := by
  rw [continuous_iff_continuousAt]
  intro w
  apply (C.toHuberPair.le_nhds_iff _ _).mpr
  intro a b h
  have he : ∀ x, (P.point x).1 ∈ basicOpen a b ↔ x.1 ∈ basicOpen (P.sharpMap a) (P.sharpMap b) :=
    fun x ↦ by simp only [basicOpen, Set.mem_ofPred_eq, P.point_vle, P.sharp_zero]
  rw [Filter.eventually_map]
  exact Filter.Eventually.mono ((P.model.untilt.le_nhds_iff _ w).mp le_rfl _ _ ((he w).mp h))
    fun x hx ↦ (he x).mpr hx

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.Presentation
