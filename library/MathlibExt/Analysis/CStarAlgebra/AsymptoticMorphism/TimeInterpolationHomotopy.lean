/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.Reparametrization
public import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.Homotopy

/-!
# The uniform interpolation homotopy for time changes

Every interpolated time is eventually above any fixed threshold, uniformly
in the literal unit interval. This controls the four raw asymptotic defects
in the supremum norm of the whole path. The resulting homotopies identify
all proper time changes on actual asymptotic homotopy classes.
-/

public section

open Filter Topology
open scoped CStarAlgebra

noncomputable section

namespace AsymptoticMorphism

/-- The continuous convex interpolation from the first time change to the second. -/
def blendTimeChanges (r p : C(AsymptoticTime, AsymptoticTime)) :
    C(AsymptoticTime × unitInterval, AsymptoticTime) where
  toFun z := blendTime (fun _ => r z.1) (p z.1) z.2
  continuous_toFun := by
    have hs : Continuous (fun z : AsymptoticTime × unitInterval => (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hr : Continuous (fun z : AsymptoticTime × unitInterval => (r z.1 : ℝ)) :=
      continuous_subtype_val.comp (r.continuous.comp continuous_fst)
    have hp : Continuous (fun z : AsymptoticTime × unitInterval => (p z.1 : ℝ)) :=
      continuous_subtype_val.comp (p.continuous.comp continuous_fst)
    have hOne : Continuous (fun _ : AsymptoticTime × unitInterval => (1 : ℝ)) := continuous_const
    exact ((hs.mul hp).add ((hOne.sub hs).mul hr)).subtype_mk
      (fun z => (blendTime (fun _ => r z.1) (p z.1) z.2).property)

theorem blendTimeChanges_apply (r p : C(AsymptoticTime, AsymptoticTime))
    (t : AsymptoticTime) (s : unitInterval) :
    blendTimeChanges r p (t, s) = blendTime (fun _ => r t) (p t) s := by
  unfold blendTimeChanges
  rfl

/-- The blended rate has the original affine real value. -/
theorem blendTimeChanges_coe (r p : C(AsymptoticTime, AsymptoticTime))
    (t : AsymptoticTime) (s : unitInterval) :
    (blendTimeChanges r p (t, s) : ℝ) =
      (1 - (s : ℝ)) * (r t : ℝ) + (s : ℝ) * (p t : ℝ) := by
  rw [blendTimeChanges_apply, blendTime_coe, add_comm]

@[simp]
theorem blendTimeChanges_zero (r p : C(AsymptoticTime, AsymptoticTime)) (t : AsymptoticTime) :
    blendTimeChanges r p (t, 0) = r t := by
  rw [blendTimeChanges_apply, blendTime_zero]

@[simp]
theorem blendTimeChanges_one (r p : C(AsymptoticTime, AsymptoticTime)) (t : AsymptoticTime) :
    blendTimeChanges r p (t, 1) = p t := by
  rw [blendTimeChanges_apply, blendTime_one]

/-- A lower bound for both endpoint rates holds at every interpolated slice. -/
theorem le_blendTimeChanges (r p : C(AsymptoticTime, AsymptoticTime)) (t : AsymptoticTime)
    (s : unitInterval) {lower : ℝ} (hr : lower ≤ (r t : ℝ)) (hp : lower ≤ (p t : ℝ)) :
    lower ≤ (blendTimeChanges r p (t, s) : ℝ) := by
  rw [blendTimeChanges_coe]
  calc
    lower = (1 - (s : ℝ)) * lower + (s : ℝ) * lower := by rw [← add_mul, sub_add_cancel, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr s.property.2))
      (mul_le_mul_of_nonneg_left hp s.property.1)

/-- Both ends tending to infinity controls the entire interval of interpolated times. -/
theorem eventually_le_blendTimeChanges (r p : C(AsymptoticTime, AsymptoticTime))
    (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop) (R : AsymptoticTime) :
    ∀ᶠ t in atTop, ∀ s : unitInterval, R ≤ blendTimeChanges r p (t, s) := by
  filter_upwards [hr.eventually_ge_atTop R, hp.eventually_ge_atTop R] with t hrt hpt
  intro s
  change (R : ℝ) ≤ (blendTimeChanges r p (t, s) : ℝ)
  exact le_blendTimeChanges r p t s hrt hpt

/-- Follow a continuous time orbit along all interpolated times at once. -/
def blendTimeOrbit {E : Type*} [TopologicalSpace E] (r p : C(AsymptoticTime, AsymptoticTime))
    (f : C(AsymptoticTime, E)) : C(AsymptoticTime, C(unitInterval, E)) :=
  (f.comp (blendTimeChanges r p)).curry

@[simp]
theorem blendTimeOrbit_apply {E : Type*} [TopologicalSpace E]
    (r p : C(AsymptoticTime, AsymptoticTime)) (f : C(AsymptoticTime, E))
    (t : AsymptoticTime) (s : unitInterval) :
    blendTimeOrbit r p f t s = f (blendTimeChanges r p (t, s)) := by
  unfold blendTimeOrbit
  rw [ContinuousMap.curry_apply, ContinuousMap.comp_apply]

/-- A norm-null orbit remains null in the supremum norm along the whole interpolated path. -/
theorem tendsto_blendTimeOrbit_zero {E : Type*} [NormedAddCommGroup E]
    (r p : C(AsymptoticTime, AsymptoticTime))
    (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop)
    (f : C(AsymptoticTime, E)) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (blendTimeOrbit r p f) atTop (𝓝 (0 : C(unitInterval, E))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf ε hε)
  filter_upwards [eventually_le_blendTimeChanges r p hr hp R] with t ht
  rw [dist_zero_right]
  refine (ContinuousMap.norm_lt_iff _ hε).2 fun s => ?_
  simpa only [blendTimeOrbit_apply, dist_zero_right] using hR _ (ht s)

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The raw interpolated family has all four defects tending to zero uniformly on the interval. -/
def blendTimeMorphism (φ : AsymptoticMorphism A B)
    (r p : C(AsymptoticTime, AsymptoticTime))
    (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop) :
    AsymptoticMorphism A C(unitInterval, B) := by
  let orbit (a : A) : C(AsymptoticTime, B) := ⟨fun t => φ t a, φ.continuous_orbit a⟩
  refine { toFun := fun t a => blendTimeOrbit r p (orbit a) t
           continuous_orbit := fun a => (blendTimeOrbit r p (orbit a)).continuous
           add_defect_tendsto := ?_
           smul_defect_tendsto := ?_
           mul_defect_tendsto := ?_
           star_defect_tendsto := ?_ }
  · intro a b
    let d : C(AsymptoticTime, B) :=
      ⟨fun t => φ t (a + b) - (φ t a + φ t b),
        (φ.continuous_orbit (a + b)).sub ((φ.continuous_orbit a).add (φ.continuous_orbit b))⟩
    refine (tendsto_blendTimeOrbit_zero r p hr hp d (φ.add_defect_tendsto a b)).congr fun t => ?_
    apply ContinuousMap.ext
    intro s
    change blendTimeOrbit r p d t s =
      blendTimeOrbit r p (orbit (a + b)) t s -
        (blendTimeOrbit r p (orbit a) t s + blendTimeOrbit r p (orbit b) t s)
    simp only [blendTimeOrbit_apply, d, orbit, ContinuousMap.coe_mk]
  · intro z a
    let d : C(AsymptoticTime, B) :=
      ⟨fun t => φ t (z • a) - z • φ t a,
        (φ.continuous_orbit (z • a)).sub ((φ.continuous_orbit a).const_smul z)⟩
    refine (tendsto_blendTimeOrbit_zero r p hr hp d (φ.smul_defect_tendsto z a)).congr fun t => ?_
    apply ContinuousMap.ext
    intro s
    change blendTimeOrbit r p d t s =
      blendTimeOrbit r p (orbit (z • a)) t s - z • blendTimeOrbit r p (orbit a) t s
    simp only [blendTimeOrbit_apply, d, orbit, ContinuousMap.coe_mk]
  · intro a b
    let d : C(AsymptoticTime, B) :=
      ⟨fun t => φ t (a * b) - φ t a * φ t b,
        (φ.continuous_orbit (a * b)).sub ((φ.continuous_orbit a).mul (φ.continuous_orbit b))⟩
    refine (tendsto_blendTimeOrbit_zero r p hr hp d (φ.mul_defect_tendsto a b)).congr fun t => ?_
    apply ContinuousMap.ext
    intro s
    change blendTimeOrbit r p d t s =
      blendTimeOrbit r p (orbit (a * b)) t s -
        blendTimeOrbit r p (orbit a) t s * blendTimeOrbit r p (orbit b) t s
    simp only [blendTimeOrbit_apply, d, orbit, ContinuousMap.coe_mk]
  · intro a
    let d : C(AsymptoticTime, B) :=
      ⟨fun t => φ t (star a) - star (φ t a),
        (φ.continuous_orbit (star a)).sub (φ.continuous_orbit a).star⟩
    refine (tendsto_blendTimeOrbit_zero r p hr hp d (φ.star_defect_tendsto a)).congr fun t => ?_
    apply ContinuousMap.ext
    intro s
    change blendTimeOrbit r p d t s =
      blendTimeOrbit r p (orbit (star a)) t s - star (blendTimeOrbit r p (orbit a) t s)
    simp only [blendTimeOrbit_apply, d, orbit, ContinuousMap.coe_mk]

@[simp]
theorem blendTimeMorphism_apply (φ : AsymptoticMorphism A B)
    (r p : C(AsymptoticTime, AsymptoticTime))
    (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop)
    (t : AsymptoticTime) (a : A) (s : unitInterval) :
    blendTimeMorphism φ r p hr hp t a s = φ (blendTimeChanges r p (t, s)) a := by
  let f : C(AsymptoticTime, B) := ⟨fun t => φ t a, φ.continuous_orbit a⟩
  unfold blendTimeMorphism
  change blendTimeOrbit r p f t s = _
  exact blendTimeOrbit_apply r p f t s

/-- The actual whole-interval homotopy between the two reparameterized raw families. -/
def reparamInterpolation (φ : AsymptoticMorphism A B)
    (r p : C(AsymptoticTime, AsymptoticTime))
    (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop) :
    Homotopy (φ.reparam r r.continuous hr) (φ.reparam p p.continuous hp) where
  family := blendTimeMorphism φ r p hr hp
  start t a := by simp only [blendTimeMorphism_apply, blendTimeChanges_zero, reparam_apply]
  finish t a := by simp only [blendTimeMorphism_apply, blendTimeChanges_one, reparam_apply]

theorem reparamInterpolation_family_apply (φ : AsymptoticMorphism A B)
    (r p : C(AsymptoticTime, AsymptoticTime))
    (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop)
    (t : AsymptoticTime) (a : A) (s : unitInterval) :
    (reparamInterpolation φ r p hr hp).family t a s = φ (blendTimeChanges r p (t, s)) a := by
  unfold reparamInterpolation
  exact blendTimeMorphism_apply φ r p hr hp t a s

/-- Continuous time changes tending to infinity give the same native homotopy class. -/
theorem mkClass_reparam_eq_of_timeChanges (φ : AsymptoticMorphism A B)
    (r p : C(AsymptoticTime, AsymptoticTime))
    (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop) :
    mkClass (φ.reparam r r.continuous hr) = mkClass (φ.reparam p p.continuous hp) :=
  (mkClass_eq_mkClass_iff _ _).mpr ⟨reparamInterpolation φ r p hr hp⟩

/-- Reparameterizing an asymptotic morphism by a continuous time change tending to
infinity preserves its native homotopy class. -/
theorem mkClass_reparam_eq (φ : AsymptoticMorphism A B)
    (r : C(AsymptoticTime, AsymptoticTime)) (hr : Tendsto r atTop atTop) :
    mkClass (φ.reparam r r.continuous hr) = mkClass φ := by
  have hId : Tendsto (ContinuousMap.id AsymptoticTime) atTop atTop := tendsto_id
  have hEq : φ.reparam (ContinuousMap.id AsymptoticTime) continuous_id hId = φ := by
    ext t a
    rfl
  calc
    _ = mkClass (φ.reparam (ContinuousMap.id AsymptoticTime) continuous_id hId) :=
      mkClass_reparam_eq_of_timeChanges φ r (ContinuousMap.id AsymptoticTime) hr hId
    _ = _ := congrArg mkClass hEq

end AsymptoticMorphism
