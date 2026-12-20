/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
public import MathlibExt.Geometry.MoserWormCover.HalfDisk
public import MathlibExt.Geometry.MoserWormCover.HalfSemidisk
public import MathlibExt.Geometry.MoserWormCover.MinimalConvexCover
public import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour
public import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundWetzel1973Holds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Positivity of Moser's nonconvex worm cover constant

`MoserConvexWormCoverConstant.nonconvexStrictPositivity_holds` proves a uniform positive lower
bound on the outer measure of sets that cover all unit arcs. For an open set of sufficiently
small area, we take the union of its integer translates and build a branching family of squares.
At each fine level, the average fraction of the placed squares occupied by this union is at most
one half, uniformly over rigid motions. A single unit arc passes through all the branch limits.
If the open set contained a placement of that arc, compactness would force all sufficiently
fine squares to have density one in that placement.

Source: Optimization Problems, constant 13a. The nested density argument uses the approach of
Fässler and Orponen, Curve packing and modulus estimates (2018), Sections 2–3.
-/

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace MoserConvexWormCoverConstant

/-- The integer translation represented by a lattice point. -/
private def lattice (m : ℤ × ℤ) : ℂ := ⟨m.1, m.2⟩

/-- The half-open fundamental square of the integer translation lattice. -/
private def tile : Set ℂ := {z | z.re ∈ Ico 0 1 ∧ z.im ∈ Ico 0 1}

private theorem sub_lattice_mem_tile (z : ℂ) :
    z - lattice (⌊z.re⌋, ⌊z.im⌋) ∈ tile := by
  have h (t : ℝ) : t - ⌊t⌋ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  exact ⟨h z.re, h z.im⟩

/-- The union of the integer translates of a set. -/
private def periodic (U : Set ℂ) : Set ℂ := ⋃ m : ℤ × ℤ, (· + lattice m) ⁻¹' U

private theorem isOpen_periodic {U : Set ℂ} (hU : IsOpen U) : IsOpen (periodic U) :=
  isOpen_iUnion fun _ => hU.preimage (continuous_id.add continuous_const)

private theorem add_mem_periodic {U : Set ℂ} {z : ℂ} (hz : z ∈ periodic U) (m : ℤ × ℤ) :
    z + lattice m ∈ periodic U := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨k - m, ?_⟩
  change z + lattice m + lattice (k - m) ∈ U
  have h : lattice m + lattice (k - m) = lattice k := by
    apply Complex.ext <;> simp [lattice]
  rwa [add_assoc, h]

private theorem volume_periodic_tile {U : Set ℂ} (hU : MeasurableSet U) :
    volume (periodic U ∩ tile) ≤ volume U := by
  let T : ℤ × ℤ → Set ℂ := fun m => {z | ⌊z.re⌋ = m.1 ∧ ⌊z.im⌋ = m.2}
  have hT (m) : MeasurableSet (T m) :=
    (Int.measurable_floor.comp Complex.continuous_re.measurable
      (measurableSet_singleton _)).inter
      (Int.measurable_floor.comp Complex.continuous_im.measurable
        (measurableSet_singleton _))
  have hdis : Pairwise (Disjoint on fun m => U ∩ T m) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun z hz hn => hmn ?_
    exact Prod.ext (hz.2.1.symm.trans hn.2.1) (hz.2.2.symm.trans hn.2.2)
  have hpre (m : ℤ × ℤ) : (· + lattice m) ⁻¹' (U ∩ T m) =
      (· + lattice m) ⁻¹' U ∩ tile := by
    ext z
    have hre : ⌊(z + lattice m).re⌋ = ⌊z.re⌋ + m.1 := by
      simp [lattice, Int.floor_add_intCast]
    have him : ⌊(z + lattice m).im⌋ = ⌊z.im⌋ + m.2 := by
      simp [lattice, Int.floor_add_intCast]
    simp only [mem_preimage, mem_inter_iff, T, mem_ofPred_eq, tile, hre, him,
      add_eq_right, Int.floor_eq_zero_iff]
  calc
    volume (periodic U ∩ tile) =
        volume (⋃ m : ℤ × ℤ, (· + lattice m) ⁻¹' (U ∩ T m)) := by
      congr 1
      simp only [periodic, iUnion_inter, hpre]
    _ ≤ ∑' m : ℤ × ℤ, volume ((· + lattice m) ⁻¹' (U ∩ T m)) := measure_iUnion_le _
    _ = ∑' m : ℤ × ℤ, volume (U ∩ T m) := by
      simp only [measure_preimage_add_right]
    _ ≤ volume U := by
      rw [← measure_iUnion₀ (fun _ _ h => (hdis h).aedisjoint)]
      · exact measure_mono (iUnion_subset fun _ => inter_subset_left)
      · exact fun m => (hU.inter (hT m)).nullMeasurableSet

/-- A half-open square described by its lower left corner and side length. -/
private def square (x : ℂ) (r : ℝ) : Set ℂ :=
  {z | z.re ∈ Ico x.re (x.re + r) ∧ z.im ∈ Ico x.im (x.im + r)}

private theorem measurableSet_square (x : ℂ) (r : ℝ) : MeasurableSet (square x r) :=
  (Complex.continuous_re.measurable measurableSet_Ico).inter
    (Complex.continuous_im.measurable measurableSet_Ico)

private theorem volume_square (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (square x r) = ENNReal.ofReal (r ^ 2) := by
  change volume (Complex.measurableEquivRealProd ⁻¹'
    (Ico x.re (x.re + r) ×ˢ Ico x.im (x.im + r))) = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    add_sub_cancel_left, add_sub_cancel_left, ← ENNReal.ofReal_mul hr, pow_two]

private theorem dist_le_of_mem_square {x z : ℂ} {r : ℝ} (hz : z ∈ square x r) :
    dist z x ≤ 2 * r := by
  rw [dist_eq_norm]
  have h := Complex.norm_le_abs_re_add_abs_im (z - x)
  rw [Complex.sub_re, Complex.sub_im, abs_of_nonneg (sub_nonneg.mpr hz.1.1),
    abs_of_nonneg (sub_nonneg.mpr hz.2.1)] at h
  linarith [hz.1.2, hz.2.2]

/-- A motion with its translation in the fundamental square. -/
private abbrev Frame := {g : ℂ × ℂ // ‖g.1‖ = 1 ∧ g.2 ∈ tile}

/-- The measure-preserving equivalence associated to a frame. -/
private noncomputable def placement (g : Frame) : ℂ ≃ᵐ ℂ :=
  let u : Circle := ⟨g.val.1, show dist g.val.1 0 = 1 from (dist_zero_right _).trans g.property.1⟩
  (rotation u).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.addRight g.val.2)

private theorem placement_apply (g : Frame) (z : ℂ) : placement g z = g.val.1 * z + g.val.2 :=
  rfl

private theorem placement_preserves (g : Frame) :
    MeasurePreserving (placement g) volume volume := by
  apply (measurePreserving_add_right volume g.val.2).comp
  exact (rotation _).measurePreserving

private theorem volume_placement (g : Frame) (s : Set ℂ) :
    volume (placement g '' s) = volume s := by
  simpa only [preimage_image_eq s (placement g).injective] using
    ((placement_preserves g).measure_preimage_equiv (placement g '' s)).symm

private theorem placement_isometry (g : Frame) : Isometry (placement g) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [placement_apply, dist_eq_norm, ← mul_sub, g.property.1]

/-- The area fraction in a placed square occupied by the given set. -/
private noncomputable def density (E : Set ℂ) (g : Frame) (x : ℂ) (r : ℝ) : ℝ :=
  volume.real (E ∩ placement g '' square x r) / r ^ 2

private theorem density_mem (E : Set ℂ) (g : Frame) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    density E g x r ∈ Icc 0 1 := by
  have hvol : volume (placement g '' square x r) = ENNReal.ofReal (r ^ 2) := by
    rw [volume_placement, volume_square x hr.le]
  refine ⟨by unfold density; exact div_nonneg measureReal_nonneg (sq_nonneg _), ?_⟩
  rw [density, div_le_iff₀ (by positivity), one_mul]
  have h := measureReal_mono (μ := (volume : Measure ℂ))
    (inter_subset_right : E ∩ _ ⊆ placement g '' square x r) (by simp [hvol])
  simpa [Measure.real, hvol, ENNReal.toReal_ofReal (sq_nonneg r)] using h

private theorem norm_sub_le_of_coordinates {z : ℂ} {d : ℝ}
    (hr : |z.re| ≤ d) (hi : |z.im| ≤ d) : ‖z‖ ≤ 2 * d :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

private theorem placement_dist_le {g h : Frame} {z : ℂ} {δ : ℝ}
    (hu : dist g.val.1 h.val.1 ≤ δ) (hb : dist g.val.2 h.val.2 ≤ δ) (hz : ‖z‖ ≤ 1) :
    dist (placement g z) (placement h z) ≤ 2 * δ := by
  rw [placement_apply, placement_apply, dist_eq_norm]
  have he : g.val.1 * z + g.val.2 - (h.val.1 * z + h.val.2) =
      (g.val.1 - h.val.1) * z + (g.val.2 - h.val.2) := by ring
  rw [he]
  rw [dist_eq_norm] at hu hb
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg (g.val.1 - h.val.1))]

private theorem density_le_of_dist {E : Set ℂ} {g h : Frame} {x : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ ≤ r / 2)
    (hu : dist g.val.1 h.val.1 ≤ δ) (hb : dist g.val.2 h.val.2 ≤ δ)
    (hx : ∀ z ∈ square x r, ‖z‖ ≤ 1) :
    density E g x r ≤ density E h x r + 16 * δ / r := by
  let d := 2 * δ
  let S := square x r
  let S' := square (x - ⟨d, d⟩) (r + 2 * d)
  have hmem (y z : ℂ) (hy : y ∈ S) (hz : dist z y ≤ d) : z ∈ S' := by
    rw [dist_eq_norm] at hz
    have h₁ := abs_le.mp ((Complex.abs_re_le_norm (z - y)).trans hz)
    have h₂ := abs_le.mp ((Complex.abs_im_le_norm (z - y)).trans hz)
    simp only [Complex.sub_re, Complex.sub_im] at h₁ h₂
    change z.re ∈ Ico (x.re - d) (x.re - d + (r + 2 * d)) ∧
      z.im ∈ Ico (x.im - d) (x.im - d + (r + 2 * d))
    exact ⟨⟨by linarith [hy.1.1, h₁.1], by linarith [hy.1.2, h₁.2]⟩,
      ⟨by linarith [hy.2.1, h₂.1], by linarith [hy.2.2, h₂.2]⟩⟩
  have hS : S ⊆ S' := fun y hy => hmem y y hy (by simpa [d] using hδ)
  have hmaps : placement g '' S ⊆ placement h '' S' := by
    rintro _ ⟨y, hy, rfl⟩
    let z := (placement h).symm (placement g y)
    have hzh : placement h z = placement g y := (placement h).apply_symm_apply _
    refine ⟨z, hmem y z hy ?_, hzh⟩
    rw [← (placement_isometry h).dist_eq, hzh]
    exact placement_dist_le hu hb (hx y hy)
  have hv : volume (placement h '' S) = ENNReal.ofReal (r ^ 2) := by
    rw [volume_placement, volume_square _ hr.le]
  have hv' : volume (placement h '' S') = ENNReal.ofReal ((r + 2 * d) ^ 2) := by
    rw [volume_placement, volume_square _ (by dsimp [d]; positivity)]
  have hmeas : MeasurableSet (placement h '' S) :=
    (placement h).measurableSet_image.mpr (measurableSet_square _ _)
  have hdiff := measureReal_sdiff (μ := (volume : Measure ℂ))
    (image_mono (f := placement h) hS) hmeas (by simp [hv'])
  have hvol : volume.real (E ∩ placement g '' S) ≤
      volume.real (E ∩ placement h '' S) + ((r + 2 * d) ^ 2 - r ^ 2) := by
    have hsub : E ∩ placement g '' S ⊆
        (E ∩ placement h '' S) ∪ (placement h '' S' \ placement h '' S) := by
      intro y hy
      by_cases hm : y ∈ placement h '' S
      · exact Or.inl ⟨hy.1, hm⟩
      · exact Or.inr ⟨hmaps hy.2, hm⟩
    have hfin : volume ((E ∩ placement h '' S) ∪ (placement h '' S' \ placement h '' S)) ≠ ⊤ :=
      measure_ne_top_of_subset (union_subset (inter_subset_right.trans (image_mono hS))
        sdiff_subset) (by simp [hv'])
    refine (measureReal_mono hsub hfin).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [hdiff]
    simp only [Measure.real, hv, hv', ENNReal.toReal_ofReal (sq_nonneg _)]
  unfold density
  have hmul : 16 * δ / r = (16 * δ * r) / r ^ 2 := by
    field_simp
  rw [hmul, ← add_div, div_le_div_iff_of_pos_right (by positivity : 0 < r ^ 2)]
  dsimp [S, d] at hvol
  nlinarith [mul_nonneg hδ (show 0 ≤ r - 2 * δ by linarith)]

/-- A choice of one of the equal subsquares of a square. -/
private abbrev Cell := Fin 64 × Fin 64

/-- Lower left corner of a subsquare of side length `s`. -/
private noncomputable def subsquare (x : ℂ) (s : ℝ) (j : Cell) : ℂ :=
  x + ⟨(j.1 : ℝ) * s, (j.2 : ℝ) * s⟩

private theorem index_interval {a z s : ℝ} (hs : 0 < s) :
    z ∈ Ico a (a + 64 * s) ↔ ∃ j : Fin 64,
      z ∈ Ico (a + (j : ℝ) * s) (a + (j : ℝ) * s + s) := by
  constructor
  · intro hz
    let q := (z - a) / s
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hz.1) hs.le
    have hq' : q < 64 := (div_lt_iff₀ hs).2 (by linarith [hz.2])
    let j : Fin 64 := ⟨⌊q⌋₊, (Nat.floor_lt hq).2 hq'⟩
    refine ⟨j, ?_, ?_⟩
    · have h := Nat.floor_le hq
      change a + (⌊q⌋₊ : ℝ) * s ≤ z
      linarith [(le_div_iff₀ hs).1 h]
    · have h := Nat.lt_floor_add_one q
      change z < a + (⌊q⌋₊ : ℝ) * s + s
      linarith [(div_lt_iff₀ hs).1 h]
  · rintro ⟨j, hj⟩
    have hj₁ : (0 : ℝ) ≤ j.val := by positivity
    have hj₂ : (j.val : ℝ) + 1 ≤ 64 := by exact_mod_cast j.isLt
    exact ⟨by linarith [hj.1, mul_nonneg hj₁ hs.le],
      by nlinarith [hj.2, mul_le_mul_of_nonneg_right hj₂ hs.le]⟩

private theorem iUnion_subsquare (x : ℂ) {s : ℝ} (hs : 0 < s) :
    (⋃ j : Cell, square (subsquare x s j) s) = square x (64 * s) := by
  ext z
  simp only [mem_iUnion, square, subsquare, Complex.add_re, Complex.add_im, mem_ofPred_eq]
  rw [index_interval hs, index_interval hs]
  constructor
  · rintro ⟨j, h, h'⟩
    exact ⟨⟨j.1, h⟩, ⟨j.2, h'⟩⟩
  · rintro ⟨⟨j, h⟩, ⟨k, h'⟩⟩
    exact ⟨(j, k), h, h'⟩

private theorem disjoint_subsquare (x : ℂ) {s : ℝ} (hs : 0 < s) :
    Pairwise (Disjoint on fun j : Cell => square (subsquare x s j) s) := by
  have hcoord (a z : ℝ) (i j : Fin 64)
      (hi : z ∈ Ico (a + (i : ℝ) * s) (a + (i : ℝ) * s + s))
      (hj : z ∈ Ico (a + (j : ℝ) * s) (a + (j : ℝ) * s + s)) : i = j := by
    have hnot (i j : Fin 64) (hij : i < j)
        (hi : z ∈ Ico (a + (i : ℝ) * s) (a + (i : ℝ) * s + s))
        (hj : z ∈ Ico (a + (j : ℝ) * s) (a + (j : ℝ) * s + s)) : False := by
      have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
      nlinarith [hi.2, hj.1, mul_le_mul_of_nonneg_right h hs.le]
    exact le_antisymm (le_of_not_gt fun h => hnot _ _ h hj hi)
      (le_of_not_gt fun h => hnot _ _ h hi hj)
  intro i j hij
  refine Set.disjoint_left.mpr fun z hi hj => hij ?_
  exact Prod.ext (hcoord _ _ _ _ hi.1 hj.1) (hcoord _ _ _ _ hi.2 hj.2)

private theorem average_density {E : Set ℂ} (hE : MeasurableSet E) (g : Frame)
    (x : ℂ) {s : ℝ} (hs : 0 < s) :
    (∑ j : Cell, density E g (subsquare x s j) s) / Fintype.card Cell =
      density E g x (64 * s) := by
  let A : Cell → Set ℂ := fun j => E ∩ placement g '' square (subsquare x s j) s
  have hA j : MeasurableSet (A j) :=
    hE.inter ((placement g).measurableSet_image.mpr (measurableSet_square _ _))
  have hd : Pairwise (Disjoint on A) := fun i j hij =>
    (disjoint_image_of_injective (placement g).injective (disjoint_subsquare x hs hij)).mono
      inter_subset_right inter_subset_right
  have hunion : (⋃ j, A j) = E ∩ placement g '' square x (64 * s) := by
    simp only [A, ← inter_iUnion, ← image_iUnion, iUnion_subsquare x hs]
  have hfin (j) : volume (A j) ≠ ⊤ := by
    apply measure_ne_top_of_subset inter_subset_right
    simp [volume_placement, volume_square _ hs.le]
  have hm := measure_iUnion (μ := (volume : Measure ℂ)) hd hA
  rw [tsum_fintype, hunion] at hm
  simp only [density, ← Finset.sum_div, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat]
  have hreal := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_sum (fun j _ => hfin j)] at hreal
  change volume.real (E ∩ placement g '' square x (64 * s)) =
    ∑ j : Cell, volume.real (A j) at hreal
  change (∑ j : Cell, volume.real (A j)) / s ^ 2 / (64 * 64) = _
  rw [← hreal]
  field_simp

/-- The coordinate of a grid box meeting the interval `[-1, 1]`. -/
private noncomputable def gridIndex (M : ℕ) (hM : 0 < M) (x : ℝ) (hx : |x| ≤ 1) :
    Fin (4 * M) := by
  have h : (x + 2) * M < (4 * M : ℕ) := by
    push_cast
    nlinarith [(abs_le.mp hx).2, show (0 : ℝ) < M by exact_mod_cast hM]
  have hx' : 0 ≤ x + 2 := by linarith [(abs_le.mp hx).1]
  exact ⟨⌊(x + 2) * M⌋₊, (Nat.floor_lt (mul_nonneg hx' (Nat.cast_nonneg M))).2 h⟩

private theorem abs_sub_le_of_gridIndex_eq {M : ℕ} (hM : 0 < M) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : gridIndex M hM x hx = gridIndex M hM y hy) : |x - y| ≤ 1 / (M : ℝ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have he : ⌊(x + 2) * M⌋₊ = ⌊(y + 2) * M⌋₊ := congrArg Fin.val h
  have h₁ := Nat.floor_le (show 0 ≤ (x + 2) * M by nlinarith [(abs_le.mp hx).1])
  have h₂ := Nat.floor_le (show 0 ≤ (y + 2) * M by nlinarith [(abs_le.mp hy).1])
  have h₃ := Nat.lt_floor_add_one ((x + 2) * M)
  have h₄ := Nat.lt_floor_add_one ((y + 2) * M)
  rw [he] at h₁ h₃
  apply (le_div_iff₀ hm).2
  calc
    |x - y| * M = |(x - y) * M| := by rw [abs_mul, abs_of_nonneg hm.le]
    _ ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem frame_coordinates (g : Frame) :
    |g.val.1.re| ≤ 1 ∧ |g.val.1.im| ≤ 1 ∧ |g.val.2.re| ≤ 1 ∧ |g.val.2.im| ≤ 1 := by
  refine ⟨(Complex.abs_re_le_norm _).trans g.property.1.le,
    (Complex.abs_im_le_norm _).trans g.property.1.le, ?_, ?_⟩
  · rw [abs_of_nonneg g.property.2.1.1]
    exact g.property.2.1.2.le
  · rw [abs_of_nonneg g.property.2.2.1]
    exact g.property.2.2.2.le

private theorem frame_net (M : ℕ) (hM : 0 < M) :
    ∃ (A : Finset Frame), A.card ≤ (4 * M) ^ 4 ∧ ∀ g : Frame, ∃ h ∈ A,
      dist g.val.1 h.val.1 ≤ 2 / (M : ℝ) ∧ dist g.val.2 h.val.2 ≤ 2 / (M : ℝ) := by
  classical
  let code (g : Frame) : Fin (4 * M) × Fin (4 * M) × Fin (4 * M) × Fin (4 * M) :=
    (gridIndex M hM g.val.1.re (frame_coordinates g).1,
      gridIndex M hM g.val.1.im (frame_coordinates g).2.1,
      gridIndex M hM g.val.2.re (frame_coordinates g).2.2.1,
      gridIndex M hM g.val.2.im (frame_coordinates g).2.2.2)
  let σ := (range code).toFinite.toFinset
  have hex (a : σ) : ∃ g : Frame, code g = a.val := by
    simpa [σ] using a.property
  choose rep hrep using hex
  let A := Finset.univ.image rep
  refine ⟨A, Finset.card_image_le.trans ?_, ?_⟩
  · simpa [pow_succ, mul_assoc] using Finset.card_le_univ σ
  · intro g
    let a : σ := ⟨code g, (range code).toFinite.mem_toFinset.mpr (mem_range_self g)⟩
    let h := rep a
    have hh : code g = code h := (hrep a).symm
    have h₁ := abs_sub_le_of_gridIndex_eq hM (frame_coordinates g).1 (frame_coordinates h).1
      (congrArg Prod.fst hh)
    have h₂ := abs_sub_le_of_gridIndex_eq hM (frame_coordinates g).2.1
      (frame_coordinates h).2.1 (congrArg (fun x => x.2.1) hh)
    have h₃ := abs_sub_le_of_gridIndex_eq hM (frame_coordinates g).2.2.1
      (frame_coordinates h).2.2.1 (congrArg (fun x => x.2.2.1) hh)
    have h₄ := abs_sub_le_of_gridIndex_eq hM (frame_coordinates g).2.2.2
      (frame_coordinates h).2.2.2 (congrArg (fun x => x.2.2.2) hh)
    refine ⟨h, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · rw [dist_eq_norm, ← mul_one_div 2]
      exact norm_sub_le_of_coordinates (by simpa using h₁) (by simpa using h₂)
    · rw [dist_eq_norm, ← mul_one_div 2]
      exact norm_sub_le_of_coordinates (by simpa using h₃) (by simpa using h₄)

private theorem exists_choice_of_small_tail {ι J A : Type*} [Fintype ι] [Nonempty ι]
    [Fintype J] [Nonempty J] [Fintype A] (F : A → ι → J → ℝ)
    (hF : ∀ a i j, F a i j ∈ Icc 0 1) {c ε : ℝ} (hε : 0 < ε)
    (hc : ∀ a, (∑ i, (∑ j, F a i j) / Fintype.card J) ≤ Fintype.card ι * c)
    (hcard : (Fintype.card A : ℝ) * Real.exp (-2 * Fintype.card ι * ε ^ 2) < 1) :
    ∃ u : ι → J, ∀ a, (∑ i, F a i (u i)) / Fintype.card ι ≤ c + ε := by
  classical
  let _ : MeasurableSpace J := ⊤
  let _ : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  have hj : (Fintype.card J : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  let μ : Measure J := (Fintype.card J : ℝ≥0∞)⁻¹ • Measure.count
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, hj, ENNReal.inv_mul_cancel]⟩
  let P : Measure (ι → J) := Measure.pi fun _ => μ
  let m (a : A) (i : ι) : ℝ := (∑ j, F a i j) / Fintype.card J
  have hm (a : A) (i : ι) : ∫ j, F a i j ∂μ = m a i := by
    simp [μ, m, integral_smul_measure, div_eq_inv_mul]
  let B (a : A) : Set (ι → J) := {u | c + ε < (∑ i, F a i (u i)) / Fintype.card ι}
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hB (a : A) : P.real (B a) ≤ Real.exp (-2 * Fintype.card ι * ε ^ 2) := by
    let X (i : ι) (j : J) := F a i j - m a i
    have hX (i : ι) : HasSubgaussianMGF (X i) (1 / 4) μ := by
      have h := hasSubgaussianMGF_of_mem_Icc (μ := μ)
        (X := F a i) Measurable.of_discrete.aemeasurable (ae_of_all μ (hF a i))
      rw [hm] at h
      convert h using 1
      norm_num
    have hindep : iIndepFun (fun i (u : ι → J) => X i (u i)) P :=
      iIndepFun_pi fun _ => Measurable.of_discrete.aemeasurable
    have hG (i : ι) : HasSubgaussianMGF (fun u : ι → J => X i (u i)) (1 / 4) P := by
      have hp := measurePreserving_eval (fun _ : ι => μ) i
      exact HasSubgaussianMGF.of_map hp.aemeasurable (hp.map_eq.symm ▸ hX i)
    have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (s := Finset.univ) (c := fun _ => 1 / 4) (fun i _ => hG i)
      (ε := Fintype.card ι * ε) (by positivity)
    have he : -((Fintype.card ι : ℝ) * ε) ^ 2 /
        (2 * ∑ i : ι, ((1 / 4 : ℝ≥0) : ℝ)) = -2 * Fintype.card ι * ε ^ 2 := by
      simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    rw [NNReal.coe_sum, he] at htail
    refine (measureReal_mono (μ := P) ?_).trans htail
    intro u hu
    change c + ε < (∑ i, F a i (u i)) / Fintype.card ι at hu
    change (Fintype.card ι : ℝ) * ε ≤ ∑ i, X i (u i)
    simp only [X, Finset.sum_sub_distrib]
    have hh := (lt_div_iff₀ hι).1 hu
    linarith [hc a]
  have hbad : P.real (⋃ a, B a) < 1 := by
    refine (measureReal_iUnion_fintype_le B).trans_lt ?_
    calc
      (∑ a, P.real (B a)) ≤ ∑ _ : A, Real.exp (-2 * Fintype.card ι * ε ^ 2) :=
        Finset.sum_le_sum fun a _ => hB a
      _ < 1 := by simpa using hcard
  by_contra! h
  have he : (⋃ a, B a) = Set.univ := by
    ext u
    simpa [B, mem_iUnion] using h u
  rw [he] at hbad
  simp [P] at hbad

/-- The set of words of length `n` in sixteen letters. -/
private abbrev Words (n : ℕ) := Fin n → Fin 16

/-- The prefix obtained by dropping the last letter of a word. -/
private abbrev parent {n : ℕ} (i : Words (n + 1)) : Words n := Fin.init i

private theorem card_words (n : ℕ) : Fintype.card (Words n) = 16 ^ n := by
  simp [Words]

private theorem sum_parent {n : ℕ} (f : Words n → ℝ) :
    ∑ i : Words (n + 1), f (parent i) = 16 * ∑ j : Words n, f j := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin 16)).sum_comp
    (fun i => f (parent i))]
  simp [Fintype.sum_prod_type]

/-- Side length of the squares at depth `n`. -/
private noncomputable def side (n : ℕ) : ℝ := (1 / 64) ^ (n + 2)

private theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

private theorem side_succ (n : ℕ) : 64 * side (n + 1) = side n := by
  rw [side, side, pow_succ]
  ring

private theorem side_le (n : ℕ) : side n ≤ 1 / 4096 := by
  unfold side
  calc
    (1 / 64 : ℝ) ^ (n + 2) ≤ (1 / 64 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num

/-- Allowed increase in the average density due to sampling, before the grid estimate. -/
private noncomputable def allowance (n : ℕ) : ℝ := (1 / 2) ^ (n + 4)

/-- Upper bound on the average density at depth `n`. -/
private noncomputable def threshold (n : ℕ) : ℝ := 1 / 2 - 4 * allowance n

private theorem threshold_succ (n : ℕ) : threshold (n + 1) =
    threshold n + 2 * allowance n := by
  simp only [threshold, allowance]
  rw [pow_succ (1 / 2 : ℝ) (n + 4)]
  ring

private theorem frame_grid_estimates (n : ℕ) (hn : 16 ≤ n) :
    let M : ℕ := 2 ^ (7 * n + 30)
    let δ : ℝ := 2 / (M : ℝ)
    0 < M ∧ 0 ≤ δ ∧ δ ≤ side (n + 1) / 2 ∧
      16 * δ / side (n + 1) ≤ allowance n ∧
      (((4 * M) ^ 4 : ℕ) : ℝ) *
        Real.exp (-2 * Fintype.card (Words (n + 1)) * allowance n ^ 2) < 1 := by
  dsimp only
  have hM : (0 : ℝ) < (2 : ℝ) ^ (7 * n + 30) := by positivity
  have hε : 0 < allowance n := by unfold allowance; positivity
  have hδ : 0 ≤ (2 : ℝ) / ((2 ^ (7 * n + 30) : ℕ) : ℝ) := by positivity
  have hproduct : (((2 ^ (7 * n + 30) : ℕ) : ℝ)) * side (n + 1) =
      (2 : ℝ) ^ (n + 12) := by
    unfold side
    push_cast
    rw [show (1 / 64 : ℝ) = (2 ^ 6)⁻¹ by norm_num, inv_pow, ← pow_mul]
    rw [show 7 * n + 30 = (n + 12) + 6 * (n + 1 + 2) by omega, pow_add]
    field_simp
  have herror : 16 * (2 / (((2 ^ (7 * n + 30) : ℕ) : ℝ))) / side (n + 1) =
      allowance n / 8 := by
    rw [mul_div_assoc, div_div, hproduct, allowance, one_div, inv_pow]
    rw [show n + 12 = (n + 4) + 8 by omega, pow_add]
    norm_num
    ring
  have hsmall : allowance n ≤ 1 := by
    unfold allowance
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδr : (2 : ℝ) / ((2 ^ (7 * n + 30) : ℕ) : ℝ) ≤ side (n + 1) / 2 := by
    have h := (div_le_iff₀ (side_pos (n + 1))).1
      (show 16 * (2 / (((2 ^ (7 * n + 30) : ℕ) : ℝ))) / side (n + 1) ≤ 1 by linarith)
    linarith [side_pos (n + 1)]
  refine ⟨by positivity, hδ, hδr, by rw [herror]; linarith, ?_⟩
  have hpow : ∀ m : ℕ, 32768 * (m + 1) ≤ 4 ^ (m + 16) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show m + 1 + 16 = (m + 16) + 1 by omega, pow_succ]
      omega
  have hlarge : (32 * (28 * n + 128) : ℕ) < 4 ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := hpow m
    have h' : 32768 * (m + 1) ≤ 4 ^ (16 + m) := by simpa [add_comm] using h
    omega
  have hexp : 2 * (Fintype.card (Words (n + 1)) : ℝ) * allowance n ^ 2 =
      (4 : ℝ) ^ n / 8 := by
    rw [card_words, allowance]
    push_cast
    rw [← pow_mul, show (n + 4) * 2 = 2 * (n + 4) by omega, pow_mul]
    rw [show (1 / 2 : ℝ) ^ 2 = 4⁻¹ by norm_num, pow_succ, pow_add _ n 4,
      inv_pow, inv_pow, show (16 : ℝ) = 4 * 4 by norm_num, mul_pow]
    field_simp
    ring
  rw [show -2 * (Fintype.card (Words (n + 1)) : ℝ) * allowance n ^ 2 =
    -(2 * Fintype.card (Words (n + 1)) * allowance n ^ 2) by ring, hexp, Real.exp_neg]
  have hcard : (((4 * 2 ^ (7 * n + 30)) ^ 4 : ℕ) : ℝ) = (2 : ℝ) ^ (28 * n + 128) := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_mul]
    congr 1
    omega
  rw [hcard, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
  calc
    (2 : ℝ) ^ (28 * n + 128) ≤ Real.exp 1 ^ (28 * n + 128) :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    _ = Real.exp (↑(28 * n + 128)) := by rw [← Real.exp_nat_mul, mul_one]
    _ < Real.exp ((4 : ℝ) ^ n / 8) := by
      apply Real.exp_lt_exp.mpr
      have h : (32 : ℝ) * (↑(28 * n + 128) : ℝ) < (4 : ℝ) ^ n := by exact_mod_cast hlarge
      have hnonneg : (0 : ℝ) ≤ (↑(28 * n + 128) : ℝ) := by positivity
      linarith

private theorem refine_squares {E : Set ℂ} (hE : MeasurableSet E) {n : ℕ} (hn : 16 ≤ n)
    (x : Words n → ℂ) (hx : ∀ i, square (x i) (side n) ⊆ square 0 (side 0))
    (havg : ∀ g : Frame,
      (∑ i, density E g (x i) (side n)) / Fintype.card (Words n) ≤ threshold n) :
    ∃ y : Words (n + 1) → ℂ,
      (∀ i, square (y i) (side (n + 1)) ⊆ square (x (parent i)) (side n)) ∧
      ∀ g : Frame, (∑ i, density E g (y i) (side (n + 1))) /
        Fintype.card (Words (n + 1)) ≤ threshold (n + 1) := by
  classical
  let M : ℕ := 2 ^ (7 * n + 30)
  let s := side (n + 1)
  obtain ⟨hM, hδ, hδr, herr, hsmall⟩ := frame_grid_estimates n hn
  obtain ⟨A, hcard, hnet⟩ := frame_net M hM
  let F (a : A) (i : Words (n + 1)) (j : Cell) :=
    density E a.val (subsquare (x (parent i)) s j) s
  have hm (a : A) : (∑ i : Words (n + 1), (∑ j : Cell, F a i j) / Fintype.card Cell) ≤
      Fintype.card (Words (n + 1)) * threshold n := by
    simp only [F, average_density hE _ _ (side_pos _), s, side_succ]
    rw [sum_parent (fun i => density E a.val (x i) (side n))]
    have hncard : (0 : ℝ) < Fintype.card (Words n) := by
      rw [card_words]
      positivity
    have h := (div_le_iff₀ hncard).1 (havg a.val)
    rw [card_words, pow_succ', Nat.cast_mul, Nat.cast_ofNat, ← card_words]
    calc
      _ ≤ 16 * (threshold n * Fintype.card (Words n)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by ring
  have hA : (Fintype.card (↥A) : ℝ) ≤ (((4 * M) ^ 4 : ℕ) : ℝ) := by
    exact_mod_cast (by simpa using hcard : Fintype.card (↥A) ≤ (4 * M) ^ 4)
  obtain ⟨u, hu⟩ := exists_choice_of_small_tail F
    (fun a i j => density_mem E a.val _ (side_pos _))
    (show 0 < allowance n by unfold allowance; positivity) hm
    ((mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans_lt hsmall)
  let y (i : Words (n + 1)) := subsquare (x (parent i)) s (u i)
  have hy (i : Words (n + 1)) :
      square (y i) s ⊆ square (x (parent i)) (side n) := by
    rw [← side_succ n, ← iUnion_subsquare _ (side_pos _)]
    exact subset_iUnion (fun j => square (subsquare (x (parent i)) s j) s) (u i)
  refine ⟨y, hy, fun g => ?_⟩
  obtain ⟨h, hh, h₁, h₂⟩ := hnet g
  have hnorm (i : Words (n + 1)) (z : ℂ) (hz : z ∈ square (y i) s) : ‖z‖ ≤ 1 := by
    have ht := dist_le_of_mem_square (hx _ (hy i hz))
    rw [dist_zero_right] at ht
    linarith [side_le 0]
  have hp (i : Words (n + 1)) : density E g (y i) s ≤
      density E h (y i) s + allowance n :=
    (density_le_of_dist (side_pos _) hδ hδr h₁ h₂ (hnorm i)).trans (add_le_add_right herr _)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos : (0 : ℝ) < Fintype.card (Words (n + 1)) := by exact_mod_cast Fintype.card_pos
  have hold := (div_le_iff₀ hpos).1 (hu ⟨h, hh⟩)
  apply (div_le_iff₀ hpos).2
  rw [threshold_succ]
  change ∑ i, density E h (y i) s ≤ (threshold n + allowance n) *
    Fintype.card (Words (n + 1)) at hold
  linarith

private theorem dist_le_of_mem_closure_square {x z : ℂ} {r : ℝ}
    (hz : z ∈ closure (square x r)) : dist z x ≤ 2 * r :=
  (closure_minimal (fun _ => dist_le_of_mem_square)
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)) hz

private theorem exists_branch_points (x : ∀ n, Words n → ℂ)
    (hx : ∀ n i, square (x (n + 1) i) (side (n + 1)) ⊆ square (x n (parent i)) (side n)) :
    ∃ z : (ℕ → Fin 16) → ℂ, ∀ a n, z a ∈ closure (square (x n (fun i => a i)) (side n)) := by
  classical
  have h (a : ℕ → Fin 16) : ∃ z : ℂ,
      ∀ n, z ∈ closure (square (x n (fun i => a i)) (side n)) := by
    let T (n : ℕ) := closure (square (x n (fun i => a i)) (side n))
    have hcomp : IsCompact (T 0) := by
      apply (isCompact_closedBall (x 0 (fun i => a i)) (2 * side 0)).of_isClosed_subset
        isClosed_closure
      exact fun _ hz => dist_le_of_mem_closure_square hz
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
      (fun n => closure_mono (hx n (fun i => a i)))
      (fun n => ⟨x n (fun i => a i), subset_closure
        ⟨⟨le_rfl, lt_add_of_pos_right _ (side_pos n)⟩,
          ⟨le_rfl, lt_add_of_pos_right _ (side_pos n)⟩⟩⟩) hcomp (fun _ => isClosed_closure)
    exact ⟨z, mem_iInter.mp hz⟩
  choose z hz using h
  exact ⟨z, hz⟩

/-- The time of a branch in the closed unit interval, using only even base-32 digits. -/
private noncomputable def branchTime (a : ℕ → Fin 16) : ℝ :=
  Real.ofDigits (fun n => (⟨2 * (a n).val, by have := (a n).isLt; omega⟩ : Fin 32))

private theorem branchTime_mem (a : ℕ → Fin 16) : branchTime a ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private theorem time_separation {a b : ℕ → Fin 16} {n : ℕ}
    (hpre : ∀ i < n, a i = b i) (hne : a n ≠ b n) :
    ((32 : ℝ) ^ (n + 1))⁻¹ ≤ dist (branchTime a) (branchTime b) := by
  wlog hab : b n < a n generalizing a b
  · rw [dist_comm]
    exact this (fun i hi => (hpre i hi).symm) hne.symm (lt_of_le_of_ne (le_of_not_gt hab) hne)
  let digits (v : ℕ → Fin 16) (i : ℕ) : Fin 32 := ⟨2 * (v i).val, by have := (v i).isLt; omega⟩
  change _ ≤ dist (Real.ofDigits (digits a)) (Real.ofDigits (digits b))
  rw [Real.ofDigits_eq_sum_add_ofDigits (digits a) (n + 1),
    Real.ofDigits_eq_sum_add_ofDigits (digits b) (n + 1)]
  simp only [Finset.sum_range_succ]
  have hsum : (∑ i ∈ Finset.range n, Real.ofDigitsTerm (digits a) i) =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (digits b) i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Real.ofDigitsTerm, digits, hpre i (Finset.mem_range.mp hi)]
  rw [hsum, Real.dist_eq]
  refine le_trans ?_ (le_abs_self _)
  let q := ((32 : ℝ) ^ (n + 1))⁻¹
  have hq : 0 ≤ q := by positivity
  have ht (v : ℕ → Fin 16) : Real.ofDigitsTerm (digits v) n = 2 * (v n).val * q := by
    simp [Real.ofDigitsTerm, digits, q]
  rw [ht, ht]
  have ha := mul_nonneg hq (Real.ofDigits_nonneg (fun i => digits a (i + (n + 1))))
  have hb := mul_le_mul_of_nonneg_left (Real.ofDigits_le_one (fun i => digits b (i + (n + 1)))) hq
  have hab' : ((b n).val : ℝ) + 1 ≤ (a n).val := by exact_mod_cast hab
  change q ≤ _ + _ + q * _ - (_ + _ + q * _)
  linarith [mul_le_mul_of_nonneg_right hab' hq]

private theorem branch_dist_le {x : ∀ n, Words n → ℂ} {z : (ℕ → Fin 16) → ℂ}
    (hz : ∀ a n, z a ∈ closure (square (x n (fun i => a i)) (side n)))
    (a b : ℕ → Fin 16) : dist (z a) (z b) ≤ (1 / 16) * dist (branchTime a) (branchTime b) := by
  classical
  by_cases h : a = b
  · subst b
    simp
  have hex : ∃ n, a n ≠ b n := by
    by_contra! hh
    exact h (funext hh)
  let n := Nat.find hex
  have hp (i : ℕ) (hi : i < n) : a i = b i := not_not.mp (Nat.find_min hex hi)
  have he : (fun i : Fin n => a i) = (fun i : Fin n => b i) := funext fun i => hp i i.isLt
  have hdist := dist_triangle (z a) (x n (fun i => a i)) (z b)
  have ha := dist_le_of_mem_closure_square (hz a n)
  have hb := dist_le_of_mem_closure_square (hz b n)
  rw [← he, dist_comm (z b)] at hb
  calc
    dist (z a) (z b) ≤ 4 * side n := by linarith
    _ ≤ (1 / 16) * ((32 : ℝ) ^ (n + 1))⁻¹ := by
      rw [side, pow_succ (1 / 64 : ℝ) (n + 1), ← inv_pow]
      have hle : (1 / 64 : ℝ) ^ (n + 1) ≤ (32⁻¹ : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
    _ ≤ _ := by gcongr; exact time_separation hp (Nat.find_spec hex)

private theorem exists_curve_through_branches {x : ∀ n, Words n → ℂ}
    (hx : ∀ n i, square (x (n + 1) i) (side (n + 1)) ⊆ square (x n (parent i)) (side n)) :
    ∃ f : ℝ → ℂ, LipschitzWith (1 / 8) f ∧
      ∀ n (i : Words n), ∃ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ square (x n i) (side n),
        dist z (f t) ≤ 4 * side n := by
  classical
  obtain ⟨z, hz⟩ := exists_branch_points x hx
  have hinj : Injective branchTime := by
    intro a b hab
    by_contra h
    have hex : ∃ n, a n ≠ b n := by
      by_contra! hh
      exact h (funext hh)
    have ht := time_separation (fun i hi => not_not.mp (Nat.find_min hex hi)) (Nat.find_spec hex)
    rw [hab, dist_self] at ht
    exact (not_le_of_gt (by positivity)) ht
  let f₀ := z ∘ invFun branchTime
  have hval (a : ℕ → Fin 16) : f₀ (branchTime a) = z a := by
    simp [f₀, leftInverse_invFun hinj a]
  have hf₀ : LipschitzOnWith (1 / 16) f₀ (range branchTime) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hval, hval]
    simpa using branch_dist_le hz a b
  have hre : LipschitzOnWith (1 / 16) (fun y => (f₀ y).re) (range branchTime) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    refine le_trans ?_ (hf₀.dist_le_mul a ha b hb)
    simpa [Real.dist_eq, dist_eq_norm] using Complex.abs_re_le_norm (f₀ a - f₀ b)
  have him : LipschitzOnWith (1 / 16) (fun y => (f₀ y).im) (range branchTime) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    refine le_trans ?_ (hf₀.dist_le_mul a ha b hb)
    simpa [Real.dist_eq, dist_eq_norm] using Complex.abs_im_le_norm (f₀ a - f₀ b)
  obtain ⟨fr, hfr, hr⟩ := hre.extend_real
  obtain ⟨fi, hfi, hi⟩ := him.extend_real
  let f (y : ℝ) : ℂ := ⟨fr y, fi y⟩
  refine ⟨f, LipschitzWith.of_dist_le_mul fun a b => ?_, fun n i => ?_⟩
  · rw [dist_eq_norm]
    have h := Complex.norm_le_abs_re_add_abs_im (f a - f b)
    simp only [f, Complex.sub_re, Complex.sub_im] at h
    have h₁ := hfr.dist_le_mul a b
    have h₂ := hfi.dist_le_mul a b
    rw [Real.dist_eq] at h₁
    rw [Real.dist_eq] at h₂
    norm_num [NNReal.coe_div] at h₁ h₂ ⊢
    linarith
  · let a (k : ℕ) : Fin 16 := if h : k < n then i ⟨k, h⟩ else 0
    have hpre : (fun k : Fin n => a k) = i := by ext k; simp [a, k.isLt]
    have hfit : f (branchTime a) = z a := by
      apply Complex.ext
      · exact (hr (mem_range_self a)).symm.trans (congrArg Complex.re (hval a))
      · exact (hi (mem_range_self a)).symm.trans (congrArg Complex.im (hval a))
    refine ⟨branchTime a, branchTime_mem _, fun w hw => ?_⟩
    rw [hfit]
    have hza := dist_le_of_mem_closure_square (hpre ▸ hz a n)
    linarith [dist_le_of_mem_square hw, dist_triangle_right w (z a) (x n i)]

private theorem exists_unitArc_extending {f : ℝ → ℂ} (hf : LipschitzWith (1 / 8) f) :
    ∃ arc : UnitArc, ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ range arc.path := by
  classical
  let L := eVariationOn f (Icc (0 : ℝ) 1)
  have hL : L ≤ (1 / 8 : ℝ≥0∞) := by
    have h := hf.lipschitzOnWith.comp_eVariationOn_le (g := id)
      (s := Icc (0 : ℝ) 1) (t := Set.univ) (mapsTo_univ _ _)
    simpa [L, eVariationOn_id_Icc] using h
  have hfin : L ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hL
  let d := 1 - L.toReal
  have hd : 0 ≤ d := by
    have hh := ENNReal.toReal_mono (by norm_num : (1 / 8 : ℝ≥0∞) ≠ ⊤) hL
    norm_num at hh
    dsimp [d]
    linarith
  let line (t : ℝ) : ℂ := f 1 + ((d * (t - 1) : ℝ) : ℂ)
  have hline (t s : ℝ) : dist (line t) (line s) = d * dist t s := by
    simp only [line, dist_add_left, Complex.isometry_ofReal.dist_eq, Real.dist_eq,
      ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hd]
  have hlength : eVariationOn line (Icc (1 : ℝ) 2) = ENNReal.ofReal d := by
    apply le_antisymm
    · let D : ℝ≥0 := ⟨d, hd⟩
      have hlip : LipschitzWith D line := LipschitzWith.of_dist_le_mul fun t s => (hline t s).le
      have h := hlip.lipschitzOnWith.comp_eVariationOn_le (g := id)
        (s := Icc (1 : ℝ) 2) (t := Set.univ) (mapsTo_univ _ _)
      change eVariationOn line (Icc (1 : ℝ) 2) ≤ ENNReal.ofReal (D : ℝ)
      rw [ENNReal.ofReal_coe_nnreal]
      simpa [D, eVariationOn_id_Icc, show (2 : ℝ) - 1 = 1 by norm_num] using h
    · have h := eVariationOn.edist_le line (s := Icc (1 : ℝ) 2)
        (x := 1) (y := 2) (by norm_num) (by norm_num)
      rw [edist_dist, hline, Real.dist_eq] at h
      norm_num at h
      exact h
  let g := (Iic (1 : ℝ)).piecewise f line
  have hgc : Continuous g :=
    hf.continuous.piecewise (fun t ht => by
      obtain rfl := mem_singleton_iff.mp (frontier_Iic_subset _ ht)
      simp [line]) (by fun_prop)
  have h₁ : EqOn g f (Icc (0 : ℝ) 1) := fun t ht => by
    simp [g, ht.2]
  have h₂ : EqOn g line (Icc (1 : ℝ) 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · simp [g, line]
    · simp [g, not_le_of_gt h]
  have hglen : eVariationOn g (Icc (0 : ℝ) 2) = 1 := by
    have h := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := (0 : ℝ)) (b := 1) (c := 2)
      (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at h
    rw [← h, eVariationOn.congr h₁, eVariationOn.congr h₂, hlength]
    change L + ENNReal.ofReal d = 1
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hd]
    simp [d]
  let φ (t : ArcParameter) : ℝ := 2 * (t : ℝ)
  have hφ : φ '' Set.univ = Icc (0 : ℝ) 2 := by
    ext t
    constructor
    · rintro ⟨s, _, rfl⟩
      exact ⟨by linarith [s.property.1], by linarith [s.property.2]⟩
    · intro ht
      refine ⟨⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, mem_univ _, ?_⟩
      change 2 * (t / 2) = t
      ring
  have hmon : Monotone φ := fun a b h => mul_le_mul_of_nonneg_left h (by norm_num)
  let arc : UnitArc := ⟨⟨g ∘ φ, hgc.comp (continuous_const.mul continuous_subtype_val)⟩, by
    change eVariationOn (g ∘ φ) Set.univ = 1
    rw [eVariationOn.comp_eq_of_monotoneOn g φ (hmon.monotoneOn _), hφ, hglen]⟩
  refine ⟨arc, fun t ht => ⟨⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩⟩
  change g (2 * (t / 2)) = f t
  rw [show 2 * (t / 2) = t by ring]
  exact h₁ ht

private theorem volume_periodic_window {U : Set ℂ} (hU : MeasurableSet U) :
    volume (periodic U ∩ square ⟨-1, -1⟩ 3) ≤ 9 * volume U := by
  classical
  let I : Finset ℤ := Finset.Icc (-1) 1
  let A := I ×ˢ I
  let T (m : ℤ × ℤ) := (· - lattice m) ⁻¹' (periodic U ∩ tile)
  have ht (m : ℤ × ℤ) : volume (T m) ≤ volume U := by
    change volume ((fun z => z - lattice m) ⁻¹' (periodic U ∩ tile)) ≤ volume U
    simpa only [sub_eq_add_neg, measure_preimage_add_right] using volume_periodic_tile hU
  have hsub : periodic U ∩ square ⟨-1, -1⟩ 3 ⊆ ⋃ m ∈ A, T m := by
    intro z hz
    let m := (⌊z.re⌋, ⌊z.im⌋)
    have hre : z.re ∈ Ico (-1 : ℝ) 2 := by
      norm_num [square] at hz
      exact ⟨hz.2.1.1, by linarith [hz.2.1.2]⟩
    have him : z.im ∈ Ico (-1 : ℝ) 2 := by
      norm_num [square] at hz
      exact ⟨hz.2.2.1, by linarith [hz.2.2.2]⟩
    have hm (x : ℝ) (hx : x ∈ Ico (-1 : ℝ) 2) : ⌊x⌋ ∈ I := by
      simp only [I, Finset.mem_Icc]
      refine ⟨Int.le_floor.mpr (by simpa using hx.1), ?_⟩
      have h := Int.floor_lt.mpr (by simpa using hx.2 : x < ((2 : ℤ) : ℝ))
      omega
    refine mem_iUnion₂.mpr ⟨m, Finset.mem_product.mpr ⟨hm _ hre, hm _ him⟩, ?_⟩
    refine ⟨?_, sub_lattice_mem_tile z⟩
    have hp := add_mem_periodic hz.1 (-m)
    have hneg : lattice (-m) = -lattice m := by
      apply Complex.ext <;> simp [lattice]
    simpa [T, sub_eq_add_neg, hneg] using hp
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le A T).trans ?_)
  calc
    (∑ m ∈ A, volume (T m)) ≤ ∑ _ ∈ A, volume U := Finset.sum_le_sum fun m _ => ht m
    _ = _ := by
      have hI : I.card = 3 := by decide
      simp [A, Finset.card_product, hI, nsmul_eq_mul]

private theorem root_square_placement_subset (g : Frame) {r : ℝ} (hr : r ≤ side 0) :
    placement g '' square 0 r ⊆ square ⟨-1, -1⟩ 3 := by
  rintro _ ⟨z, hz, rfl⟩
  have hn := dist_le_of_mem_square hz
  rw [dist_zero_right] at hn
  have hp : ‖g.val.1 * z‖ ≤ 1 := by
    rw [norm_mul, g.property.1, one_mul]
    linarith [side_le 0]
  have h₁ := abs_le.mp ((Complex.abs_re_le_norm _).trans hp)
  have h₂ := abs_le.mp ((Complex.abs_im_le_norm _).trans hp)
  have hb₁ := g.property.2.1
  have hb₂ := g.property.2.2
  change g.val.2.re ∈ Ico 0 1 at hb₁
  change g.val.2.im ∈ Ico 0 1 at hb₂
  unfold square
  simp only [mem_ofPred_eq, placement_apply, Complex.add_re, Complex.add_im]
  exact ⟨⟨by linarith [h₁.1, hb₁.1], by linarith [h₁.2, hb₁.2]⟩,
    ⟨by linarith [h₂.1, hb₂.1], by linarith [h₂.2, hb₂.2]⟩⟩

/-- The area threshold used to start the nested construction. -/
private noncomputable def areaThreshold : ℝ≥0∞ := ENNReal.ofReal (side 16 ^ 2 / 36)

private theorem initial_density {U : Set ℂ} (hm : MeasurableSet U)
    (hU : volume U < areaThreshold) (g : Frame) :
    density (periodic U) g 0 (side 16) ≤ 1 / 4 := by
  have hV := volume_periodic_window hm
  have hfin : volume U ≠ ⊤ := ne_top_of_lt hU
  have hW : volume (periodic U ∩ square ⟨-1, -1⟩ 3) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) hV
  have hs : side 16 ≤ side 0 := by
    unfold side
    exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num) (by omega)
  have hsub := root_square_placement_subset g hs
  have hreal := measureReal_mono (inter_subset_inter_right (periodic U) hsub) hW
  have hreal' := ENNReal.toReal_mono (by finiteness : (9 * volume U) ≠ ⊤) hV
  rw [ENNReal.toReal_mul] at hreal'
  have hsmall := ENNReal.toReal_strict_mono (by unfold areaThreshold; simp) hU
  rw [areaThreshold, ENNReal.toReal_ofReal (by positivity)] at hsmall
  unfold density
  apply (div_le_iff₀ (pow_pos (side_pos 16) 2)).2
  norm_num at hreal'
  change volume.real (periodic U ∩ square ⟨-1, -1⟩ 3) ≤ 9 * (volume U).toReal at hreal'
  linarith

/-- A generation of the construction, with small average density in every frame after depth 16. -/
private def Generation (E : Set ℂ) (n : ℕ) :=
  {x : Words n → ℂ // (∀ i, n ≤ 16 → x i = 0) ∧
    (∀ i, square (x i) (side n) ⊆ square 0 (side 0)) ∧
    (16 ≤ n → ∀ g : Frame,
      (∑ i, density E g (x i) (side n)) / Fintype.card (Words n) ≤ threshold n)}

private theorem initial_generation {U : Set ℂ} (hm : MeasurableSet U)
    (hU : volume U < areaThreshold) {n : ℕ} (hn : n ≤ 16) :
    Nonempty (Generation (periodic U) n) := by
  refine ⟨⟨fun _ => 0, fun _ _ => rfl, fun _ => ?_, ?_⟩⟩
  · have hside : side n ≤ side 0 := by
      unfold side
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact fun _ hz => ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 (by linarith)⟩,
      ⟨hz.2.1, lt_of_lt_of_le hz.2.2 (by linarith)⟩⟩
  · intro hn' g
    have he : n = 16 := le_antisymm hn hn'
    subst n
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    exact (initial_density hm hU g).trans (by norm_num [threshold, allowance])

private theorem extend_generation {U : Set ℂ} (hUo : IsOpen U) (hU : volume U < areaThreshold)
    (n : ℕ) (x : Generation (periodic U) n) :
    ∃ y : Generation (periodic U) (n + 1), ∀ i,
      square (y.val i) (side (n + 1)) ⊆ square (x.val (parent i)) (side n) := by
  classical
  by_cases hn : 16 ≤ n
  · obtain ⟨y, hy, hyavg⟩ := refine_squares (isOpen_periodic hUo).measurableSet hn x.val
      x.property.2.1 (x.property.2.2 hn)
    exact ⟨⟨y, fun _ h => by omega, fun i => (hy i).trans (x.property.2.1 _),
      fun _ => hyavg⟩, hy⟩
  · obtain ⟨y⟩ := initial_generation hUo.measurableSet hU (n := n + 1) (by omega)
    refine ⟨y, fun i z hz => ?_⟩
    rw [y.property.1 i (by omega)] at hz
    rw [x.property.1 (parent i) (by omega)]
    have hside : side (n + 1) ≤ side n := by
      rw [← side_succ n]
      linarith [side_pos (n + 1)]
    exact ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 (by linarith)⟩,
      ⟨hz.2.1, lt_of_lt_of_le hz.2.2 (by linarith)⟩⟩

private theorem not_covers_of_small_open {U : Set ℂ} (hUo : IsOpen U)
    (hU : volume U < areaThreshold) : ¬ CoversEveryUnitArc U := by
  classical
  intro hcover
  let x : ∀ n, Generation (periodic U) n := Nat.rec
    (Classical.choice (initial_generation hUo.measurableSet hU (by norm_num)))
    (fun n x => Classical.choose (extend_generation hUo hU n x))
  have hx (n : ℕ) (i : Words (n + 1)) :
      square ((x (n + 1)).val i) (side (n + 1)) ⊆
        square ((x n).val (parent i)) (side n) :=
    Classical.choose_spec (extend_generation hUo hU n (x n)) i
  obtain ⟨f, hf, hpoints⟩ := exists_curve_through_branches (x := fun n => (x n).val) hx
  obtain ⟨arc, harc⟩ := exists_unitArc_extending hf
  obtain ⟨angle, b, hcover⟩ := hcover arc
  let m := (⌊b.re⌋, ⌊b.im⌋)
  let g : Frame := ⟨(Complex.exp (angle * Complex.I), b - lattice m),
    by simp [Complex.norm_exp_ofReal_mul_I], sub_lattice_mem_tile b⟩
  have hfit : placement g '' f '' Icc (0 : ℝ) 1 ⊆ periodic U := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := harc t ht
    refine mem_iUnion.mpr ⟨m, ?_⟩
    change placement g (f t) + lattice m ∈ U
    rw [placement_apply, ← hu]
    change Complex.exp (angle * Complex.I) * arc.path u + (b - lattice m) + lattice m ∈ U
    rw [add_assoc, sub_add_cancel]
    exact hcover u
  have hcomp : IsCompact (placement g '' f '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hf.continuous).image (placement_isometry g).continuous
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open (isOpen_periodic hUo) hfit
  have hzero : Tendsto (fun n => 4 * side n) atTop (𝓝 0) := by
    unfold side
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 64)
        (by norm_num)).comp (tendsto_add_atTop_nat 2)).const_mul 4
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hzero.eventually_lt_const hδ)
  let n := max N 16
  have hn₁ : 16 ≤ n := le_max_right _ _
  have hn₂ : 4 * side n < δ := hN n (le_max_left _ _)
  have hfull (i : Words n) : density (periodic U) g ((x n).val i) (side n) = 1 := by
    obtain ⟨t, ht, ht'⟩ := hpoints n i
    have hsub : placement g '' square ((x n).val i) (side n) ⊆ periodic U := by
      rintro _ ⟨z, hz, rfl⟩
      apply hthick
      exact mem_thickening_iff.mpr ⟨placement g (f t), ⟨_, ⟨_, ht, rfl⟩, rfl⟩,
        by rw [(placement_isometry g).dist_eq]; exact (ht' z hz).trans_lt hn₂⟩
    rw [density, inter_eq_right.mpr hsub, Measure.real, volume_placement,
      volume_square _ (side_pos n).le, ENNReal.toReal_ofReal (sq_nonneg _),
      div_self (pow_ne_zero 2 (side_pos n).ne')]
  have h := (x n).property.2.2 hn₁ g
  simp only [hfull, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    div_self (by positivity : (Fintype.card (Words n) : ℝ) ≠ 0)] at h
  have hp : 0 < allowance n := by unfold allowance; positivity
  unfold threshold at h
  linarith

@[expose] public section

/-- **The positivity claim for the nonconvex worm cover constant.** Call a nonempty set
$\Omega \subseteq \mathbb{C}$ a universal cover if every continuous curve
$\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$ can be moved into $\Omega$ by some rotation
followed by a translation, and let the nonconvex worm cover constant be the infimum of the areas
(Lebesgue outer measures) of all universal covers, which is a finite real number. This is the
proposition that the nonconvex worm cover constant is strictly positive.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def nonconvexStrictPositivity : Prop := 0 < nonconvexWormCoverConstant


/-- **The nonconvex worm cover constant is positive.** Call a nonempty set
$\Omega \subseteq \mathbb{C}$ a universal cover if every continuous curve
$\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$ can be moved into $\Omega$ by some rotation
followed by a translation, and let the nonconvex worm cover constant be the infimum of the areas
(Lebesgue outer measures) of all universal covers, which is a finite real number. Then the
nonconvex worm cover constant is strictly positive.

Source: Optimization Problems, constant 13a, closed claim `nonconvexStrictPositivity`.
-/
public theorem nonconvexStrictPositivity_holds : nonconvexStrictPositivity := by
  change 0 < coverAreaInfimum.toReal
  apply ENNReal.toReal_pos ?_ coverAreaInfimum_ne_top
  have hpos : 0 < areaThreshold :=
    ENNReal.ofReal_pos.mpr (div_pos (pow_pos (side_pos 16) 2) (by norm_num))
  refine ne_of_gt (hpos.trans_le (le_sInf ?_))
  rintro a ⟨Ω, hΩ, rfl⟩
  by_contra! hsmall
  obtain ⟨U, hΩU, hUo, hU⟩ := Ω.exists_isOpen_lt_of_lt _ hsmall
  exact not_covers_of_small_open hUo hU fun arc => by
    obtain ⟨θ, b, h⟩ := hΩ.2 arc
    exact ⟨θ, b, fun t => hΩU (h t)⟩

end

end MoserConvexWormCoverConstant
