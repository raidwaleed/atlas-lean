/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Separation.Connected

/-!
# Circle coordinates of an ergodic map

A countable family of normalized eigenfunctions gives a factor with the image measure.
This law need not be the product of its marginals.
-/

public section

open MeasureTheory Set

namespace EigenCircleLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

private lemma rotation_ergodic (m : Measure Circle) [m.IsHaarMeasure] [IsProbabilityMeasure m]
    {α : ℝ} (hα : Irrational α) : Ergodic (Circle.exp (2 * Real.pi * α) * ·) m := by
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have hd : DenseRange (fun n : ℤ => n • (α : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hα)
  apply ergodic_mul_left_of_denseRange_zpow _ m
  convert e.surjective.denseRange.comp hd e.continuous using 1
  funext n
  change _ = AddCircle.homeomorphCircle one_ne_zero (n • (α : AddCircle (1 : ℝ)))
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
    AddCircle.toCircle_apply_mk, div_one]

private lemma square_law (m : Measure Circle) [m.IsHaarMeasure] :
    m.map (fun z : Circle => z ^ 2) = m := by
  have hp : MeasurePreserving (powMonoidHom (α := Circle) 2) m m :=
    MonoidHom.measurePreserving (continuous_id.pow 2)
      (Circle.isQuotientCoveringMap_npow 2).surjective rfl
  exact hp.map_eq

private lemma graph_masses (m : Measure Circle) [m.IsHaarMeasure] [IsProbabilityMeasure m] :
    let Q := fun z : Circle => (z, z ^ 2)
    let G := {p : Circle × Circle | p.2 = p.1 ^ 2}
    m.map Q G = 1 ∧ (m.prod m) G = 0 := by
  intro Q G
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (measurable_fst.pow_const 2)
  have hQ : Measurable Q := measurable_id.prodMk (measurable_id.pow_const 2)
  constructor
  · rw [Measure.map_apply hQ hG, show Q ⁻¹' G = univ from Set.eq_univ_of_forall fun _ => rfl,
      measure_univ]
  · have hs (x : Circle) : Prod.mk x ⁻¹' G = {x ^ 2} := rfl
    have : Nontrivial Circle := ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩
    rw [Measure.prod_apply hG]
    simp only [hs, measure_singleton, lintegral_zero]

private lemma ergodic_image {Y : Type*} [MeasurableSpace Y] {Q : X → Y} {R : Y → Y}
    (hT : Ergodic T μ) (hQ : Measurable Q) (hR : Measurable R)
    (h : ∀ᵐ x ∂μ, Q (T x) = R (Q x)) : Ergodic R (μ.map Q) := by
  have hq : MeasurePreserving Q μ (μ.map Q) := ⟨hQ, rfl⟩
  refine ⟨⟨hR, ?_⟩, ⟨fun s hs hi => ?_⟩⟩
  · have he : Q ∘ T =ᵐ[μ] R ∘ Q := h
    rw [Measure.map_map hR hQ, ← Measure.map_congr he, ← Measure.map_map hQ hT.measurable,
      hT.map_eq]
  · rw [← hq.aeconst_preimage hs]
    refine hT.aeconst_set (hs.preimage hq.quasiMeasurePreserving) ?_
    have him := hq.quasiMeasurePreserving.preimage_ae_eq hi
    filter_upwards [h, him] with x hx hmem
    change Q (T x) ∈ s ↔ Q x ∈ s
    rw [hx]
    exact hmem

/-- A complex unit vector in $L^2(\mu)$ that satisfies $f\circ T=af$ almost everywhere. -/
@[expose] def IsUnitEigen (T : X → X) (a : ℂ) (f : Lp ℂ 2 μ) : Prop :=
  ‖f‖ = 1 ∧ ∀ᵐ x ∂μ, f (T x) = a * f x

/-- A measurable circle-valued representative of the complex $L^2(\mu)$ class $f$. -/
@[expose] def Represents (f : Lp ℂ 2 μ) (q : X → Circle) : Prop :=
  Measurable q ∧ (fun x => (q x : ℂ)) =ᵐ[μ] ⇑f

private lemma transfer {a : ℂ} {f g : X → ℂ} (hT : MeasurePreserving T μ μ)
    (he : ∀ᵐ x ∂μ, f (T x) = a * f x) (hg : g =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, g (T x) = a * g x := by
  filter_upwards [he, hg, hT.quasiMeasurePreserving.ae_eq_comp hg] with x hx h₁ h₂
  exact h₂.trans (hx.trans (congrArg (a * ·) h₁.symm))

private lemma norm_of_ae_const [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) {c : ℝ}
    (hc : ∀ᵐ x ∂μ, ‖f x‖ = c) : ‖f‖ = c := by
  have hn : 0 ≤ c := by
    obtain ⟨x, hx⟩ := hc.exists
    exact hx ▸ norm_nonneg (f x)
  rw [Lp.norm_def, ← eLpNorm_norm _ (Lp.aestronglyMeasurable f),
    eLpNorm_congr_ae (show (fun x => ‖f x‖) =ᵐ[μ] fun _ => c from hc),
    eLpNorm_const' _ (by norm_num) (by simp)]
  simp [Real.norm_eq_abs, abs_of_nonneg hn]

/-- **Modulus of normalized eigenfunctions of an ergodic map.** On a probability space, if the
complex unit vector $f$ in $L^2$ satisfies $f\circ T=af$ almost everywhere and $T$ is ergodic,
then $|a|=1$ and $|f|=1$ almost everywhere. The same modulus and eigenfunction equations hold
for any representative equal to $f$ almost everywhere. Invertibility is not required.
The result is derived here. The reference concerns the coordinate map of an eigenfunction family.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (2026–27, E.53(1–5), pp. 166–167 and
174–175)][paulin2026ergodic] (not read; unverified). -/
theorem unit_modulus_and_ae_versions [IsProbabilityMeasure μ] {a : ℂ} {f : Lp ℂ 2 μ}
    (hT : Ergodic T μ) (hf : IsUnitEigen T a f) :
    ‖a‖ = 1 ∧ (∀ᵐ x ∂μ, ‖f x‖ = 1) ∧
      ∀ g : X → ℂ, g =ᵐ[μ] ⇑f → (∀ᵐ x ∂μ, ‖g x‖ = 1) ∧ (∀ᵐ x ∂μ, g (T x) = a * g x) := by
  have he : Lp.compMeasurePreserving T hT.toMeasurePreserving f = a • f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f hT.toMeasurePreserving, Lp.coeFn_smul a f,
      hf.2] with x h₁ h₂ hx
    exact h₁.trans (hx.trans h₂.symm)
  have ha : ‖a‖ = 1 := by
    have hn := congrArg norm he
    rwa [Lp.norm_compMeasurePreserving, norm_smul, hf.1, mul_one, eq_comm] at hn
  have hi : (fun x => ‖f x‖) ∘ T =ᵐ[μ] fun x => ‖f x‖ := by
    filter_upwards [hf.2] with x hx
    simp only [Function.comp_apply, hx, norm_mul, ha, one_mul]
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable f).norm hi
  have hc1 : c = 1 := (norm_of_ae_const f hc).symm.trans hf.1
  have h1 : ∀ᵐ x ∂μ, ‖f x‖ = 1 := hc.mono fun _ hx => hx.trans hc1
  refine ⟨ha, h1, fun g hg => ⟨?_, transfer hT.toMeasurePreserving hf.2 hg⟩⟩
  filter_upwards [hg, h1] with x hx hn
  rw [hx, hn]

private lemma circle_version (f : Lp ℂ 2 μ) (hf : ∀ᵐ x ∂μ, ‖f x‖ = 1) :
    ∃ q : X → Circle, Represents f q := by
  have hs : ∀ᵐ x ∂μ, f x ∈ Metric.sphere (0 : ℂ) 1 :=
    hf.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  obtain ⟨g, hg, hr, he⟩ := (Lp.aestronglyMeasurable f).aemeasurable.exists_ae_eq_range_subset
    hs ⟨1, mem_sphere_zero_iff_norm.mpr (norm_one : ‖(1 : ℂ)‖ = 1)⟩
  exact ⟨fun x => ⟨g x, hr (mem_range_self x)⟩, Circle.measurable_iff.mpr hg, he.symm⟩

private lemma of_circle_map [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {a : Circle} {q : X → Circle} (hq : Measurable q) (he : ∀ x, q (T x) = a * q x) :
    ∃ f : Lp ℂ 2 μ, IsUnitEigen T (a : ℂ) f ∧ Represents f q := by
  let g (x : X) : ℂ := q x
  have hg : MemLp g 2 μ := MemLp.of_bound
    (Circle.measurable_iff.mp hq).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (Circle.norm_coe (q x)).le)
  have heq : ∀ᵐ x ∂μ, g (T x) = (a : ℂ) * g x := Filter.Eventually.of_forall fun x =>
    congrArg (fun z : Circle => (z : ℂ)) (he x)
  refine ⟨hg.toLp g, ⟨norm_of_ae_const _ ?_, transfer hT heq hg.coeFn_toLp⟩, hq,
    hg.coeFn_toLp.symm⟩
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]
  exact Circle.norm_coe _

/-- **The joint circle law of countably many eigenfunctions.** For an ergodic map of a
probability space, take a countable family of complex unit eigenfunctions in $L^2$. Their
eigenvalues have modulus one. Measurable circle-valued representatives exist, and every such
choice gives a measurable map $Q$ to the product of circles with its product Borel σ-algebra.
The map intertwines the original action almost everywhere with coordinatewise multiplication
by the eigenvalues. The image law is an invariant probability measure for which the rotation
is ergodic. No pointwise surjectivity is asserted. The empty product is a singleton.

The law need not be a product. For an irrational rotation by $2\pi\alpha$ with Haar probability,
the normalized eigenfunctions $z$ and $z^2$ have Haar marginals. Their joint law assigns mass one
to the graph of squaring, which has product measure zero. These results are derived here.
The reference is for the coordinate map only.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques
et différentiables* (2026–27, E.53(1–5), pp. 166–167 and
174–175)][paulin2026ergodic] (not read; unverified). -/
theorem joint_rotation_factor :
    (∀ {X J : Type*} [MeasurableSpace X] [Countable J]
      (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (a : J → ℂ) (f : J → Lp ℂ 2 μ),
      Ergodic T μ → (∀ j, IsUnitEigen T (a j) (f j)) →
      (∀ j, ‖a j‖ = 1) ∧ (∃ q : J → X → Circle, ∀ j, Represents (f j) (q j)) ∧
      (∀ q : J → X → Circle, (∀ j, Represents (f j) (q j)) →
        let Q := fun x j => q j x
        ∃ R : (J → Circle) → (J → Circle), (∀ z j, (R z j : ℂ) = a j * z j) ∧
          Measurable Q ∧ (∀ᵐ x ∂μ, Q (T x) = R (Q x)) ∧ IsProbabilityMeasure (μ.map Q) ∧
          MeasurePreserving R (μ.map Q) (μ.map Q) ∧ Ergodic R (μ.map Q)) ∧
      (IsEmpty J → Subsingleton (J → Circle))) ∧
    (∀ (m : Measure Circle) [m.IsHaarMeasure] [IsProbabilityMeasure m]
      (α : ℝ), Irrational α →
      let a := Circle.exp (2 * Real.pi * α)
      let T := fun z : Circle => a * z
      let Q := fun z : Circle => (z, z ^ 2)
      let G := {p : Circle × Circle | p.2 = p.1 ^ 2}
      Ergodic T m ∧ (∀ z, Q (T z) = (a * z, a ^ 2 * z ^ 2)) ∧
      (∃ f : Lp ℂ 2 m, IsUnitEigen T (a : ℂ) f ∧ Represents f id) ∧
      (∃ g : Lp ℂ 2 m, IsUnitEigen T ((a ^ 2 : Circle) : ℂ) g ∧
        Represents g (fun z => z ^ 2)) ∧
      m.map id = m ∧ m.map (fun z : Circle => z ^ 2) = m ∧ m.map Q G = 1 ∧ (m.prod m) G = 0) := by
  constructor
  · intro X J _ _ μ _ T a f hT hf
    have facts (j : J) := unit_modulus_and_ae_versions hT (hf j)
    refine ⟨fun j => (facts j).1, ?_, ?_, fun _ => inferInstance⟩
    · exact Classical.axiomOfChoice fun j => circle_version (f j) (facts j).2.1
    · intro q hq Q
      let b (j : J) : Circle := ⟨a j, mem_sphere_zero_iff_norm.mpr (facts j).1⟩
      let R (z : J → Circle) (j : J) := b j * z j
      have hQ : Measurable Q := measurable_pi_iff.mpr fun j => (hq j).1
      have hR : Measurable R := measurable_pi_iff.mpr fun j =>
        measurable_const.mul (measurable_pi_apply j)
      have he (j : J) : ∀ᵐ x ∂μ, q j (T x) = b j * q j x := by
        filter_upwards [((facts j).2.2 _ (hq j).2).2] with x hx
        exact Circle.ext hx
      have hi : ∀ᵐ x ∂μ, Q (T x) = R (Q x) :=
        (ae_all_iff.mpr he).mono fun _ hx => funext hx
      have hν := ergodic_image hT hQ hR hi
      exact ⟨R, fun _ _ => rfl, hQ, hi,
        (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).mpr inferInstance,
        hν.toMeasurePreserving, hν⟩
  · intro m _ _ α hα a T Q G
    have hT : Ergodic T m := rotation_ergodic m hα
    exact ⟨hT, fun z => Prod.ext rfl (mul_pow a z 2),
      of_circle_map hT.toMeasurePreserving measurable_id (fun _ => rfl),
      of_circle_map hT.toMeasurePreserving (measurable_id.pow_const 2) (fun z => mul_pow a z 2),
      Measure.map_id, square_law m, graph_masses m⟩

end EigenCircleLaw
