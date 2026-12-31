/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Line arrangements without Gallai triangles

Following J. García Escudero, [*Gallai triangles in configurations of lines in the projective
plane*](https://doi.org/10.1016/j.crma.2016.03.003), Lemma 1 and Theorem 1 (pp. 552–554),
we use a coset of the complex roots of unity to parametrize real affine lines. A point lies on
a line precisely when its parameter is a root of a cubic. An ordinary intersection forces one
parameter to be the inverse square of the other. The choice of coset rules out a three-cycle.
-/

@[expose] public section

namespace MathlibExt.Geometry.GallaiTriangleLineArrangementErdosProblem209Wanted

/-- `L` is a line: an affine subspace of `ℝ²` with one-dimensional direction. -/
def IsLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Module.finrank ℝ L.direction = 1

open Classical in
/-- The number of lines of `A` through `p`. -/
noncomputable def lineMultiplicity (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (A.filter (fun L => p ∈ L)).card

/-- `A` has a Gallai triangle: three distinct lines of `A` meeting pairwise in three distinct
points, each of which lies on exactly two lines of `A`. -/
def HasGallaiTriangle (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  ∃ L₁ ∈ A, ∃ L₂ ∈ A, ∃ L₃ ∈ A, L₁ ≠ L₂ ∧ L₂ ≠ L₃ ∧ L₁ ≠ L₃ ∧
    ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2), p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
      p₁ ∈ L₂ ∧ p₁ ∈ L₃ ∧ p₂ ∈ L₁ ∧ p₂ ∈ L₃ ∧ p₃ ∈ L₁ ∧ p₃ ∈ L₂ ∧
      lineMultiplicity A p₁ = 2 ∧ lineMultiplicity A p₂ = 2 ∧ lineMultiplicity A p₃ = 2

/-- Erdős Problem 209, stated for some `d ≥ 4`: every family of `d` pairwise non-parallel lines in
`ℝ²` with no point on four or more of them has a Gallai triangle. -/
def lineArrangementHasGallaiTriangle : Prop :=
  ∃ d : ℕ, 4 ≤ d ∧ ∀ A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), A.card = d →
    (∀ L ∈ A, IsLine L) → (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ¬ L₁.Parallel L₂) →
    (∀ p, lineMultiplicity A p ≤ 3) → HasGallaiTriangle A

open Complex Polynomial
open scoped ComplexConjugate

-- The twist is needed precisely when the untwisted coset contains primitive ninth roots.
private noncomputable def twist (d : ℕ) : ℂ :=
  if 9 ∣ d then exp (2 * Real.pi * I / 3) else 1

private lemma twist_cube (d : ℕ) : twist d ^ 3 = 1 := by
  unfold twist
  split
  · exact (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one
  · exact one_pow _

private lemma twist_ne_zero (d : ℕ) : twist d ≠ 0 := by
  intro h
  simpa [h] using twist_cube d

private noncomputable def labels (d : ℕ) := nthRootsFinset d (twist d)

private lemma card_labels {d : ℕ} (hd : 0 < d) : (labels d).card = d := by
  classical
  have h := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [labels, nthRootsFinset_def,
    Multiset.toFinset_card_of_nodup (h.nthRoots_nodup (twist_ne_zero d)), h.card_nthRoots,
    ite_eq_left (IsAlgClosed.exists_pow_nat_eq _ hd)]

private lemma norm_label {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ∈ labels d) : ‖r‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := d * 3) _ (by positivity)
  rw [pow_mul, (mem_nthRootsFinset hd _).mp hr, twist_cube]

private lemma third_mem {d : ℕ} (hd : 0 < d) {r s : ℂ} (hr : r ∈ labels d)
    (hs : s ∈ labels d) : (r * s)⁻¹ ∈ labels d := by
  apply (mem_nthRootsFinset hd _).mpr
  rw [inv_pow, mul_pow, (mem_nthRootsFinset hd _).mp hr, (mem_nthRootsFinset hd _).mp hs]
  field_simp [twist_ne_zero]
  linear_combination -twist_cube d

private lemma ninth_root_fixed {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ∈ labels d)
    (h9 : r ^ 9 = 1) : r ^ 3 = 1 := by
  have h := (mem_nthRootsFinset hd _).mp hr
  by_contra h3
  have ho : orderOf r = 9 := orderOf_eq_prime_pow (p := 3) (n := 1) h3 h9
  by_cases hdiv : 9 ∣ d
  · rw [twist, ite_eq_left hdiv, orderOf_dvd_iff_pow_eq_one.mp (ho ▸ hdiv)] at h
    exact (Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide) h.symm
  · rw [twist, ite_eq_right hdiv] at h
    exact hdiv (ho ▸ orderOf_dvd_of_pow_eq_one h)

private noncomputable def nextLabel (r : ℂ) : ℂ := (r ^ 2)⁻¹

private lemma norm_one_ne {r : ℂ} (hr : ‖r‖ = 1) : r ≠ 0 := by
  intro h; simp [h] at hr

private lemma no_cycle {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ∈ labels d)
    (hcycle : nextLabel (nextLabel (nextLabel r)) = r) : nextLabel r = r := by
  have hr0 := norm_one_ne (norm_label hd hr)
  have h9 : r ^ 9 = 1 := by
    simp only [nextLabel, ← inv_pow, inv_inv, ← pow_mul] at hcycle
    change (r⁻¹) ^ 8 = r at hcycle
    rw [inv_pow, inv_eq_one_div] at hcycle
    field_simp [hr0] at hcycle
    linear_combination -hcycle
  have h3 := ninth_root_fixed hd hr h9
  unfold nextLabel
  field_simp [hr0]
  linear_combination -h3

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev planeEquiv := Complex.orthonormalBasisOneI.repr

/-- For a complex number `r` of norm one, the equation `w = r * conj w` has a nonzero solution. -/
private lemma exists_lineDir {r : ℂ} (hr : ‖r‖ = 1) : ∃ w ≠ 0, w = r * conj w := by
  by_cases h : r = -1
  · exact ⟨I, I_ne_zero, by simp [h]⟩
  · refine ⟨1 + r, fun e ↦ h (by linear_combination e), ?_⟩
    rw [map_add, map_one, ← Complex.inv_eq_conj hr, mul_add, mul_inv_cancel₀ (norm_one_ne hr)]
    ring

/-- The real subspace of the plane formed by the solutions `v` of `v = r * conj v`, for any complex
number `r`. -/
private noncomputable def lineDir (r : ℂ) : Submodule ℝ Plane :=
  (LinearMap.eqLocus LinearMap.id (LinearMap.mulLeft ℝ r ∘ₗ conjAe.toLinearMap)).comap
    planeEquiv.symm.toLinearMap

private noncomputable def planeLine (r : ℂ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' (planeEquiv r⁻¹) (lineDir r)

/-- For all complex numbers `r` and `v`, the point of the plane given by `v` lies in `lineDir r`
exactly when `v = r * conj v`. -/
private lemma mem_lineDir {r v : ℂ} : planeEquiv v ∈ lineDir r ↔ v = r * conj v := by
  simp [lineDir]

private lemma line_rank {r : ℂ} (hr : ‖r‖ = 1) : IsLine (planeLine r) := by
  rw [IsLine, planeLine, AffineSubspace.direction_mk']
  obtain ⟨w, hw, e⟩ := exists_lineDir hr
  refine finrank_eq_one_iff'.mpr ⟨⟨planeEquiv w, mem_lineDir.mpr e⟩, by simpa using hw, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨v, rfl⟩ := planeEquiv.surjective p
  have hreal : conj (v / w) = v / w := by
    rw [map_div₀, ← mul_div_mul_left _ _ (norm_one_ne hr), ← mem_lineDir.mp hp, ← e]
  obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.mp hreal
  refine ⟨a, Subtype.ext ?_⟩
  change a • planeEquiv w = planeEquiv v
  rw [← map_smul, Complex.real_smul, ← ha, div_mul_cancel₀ _ hw]

private lemma mem_line_iff {r : ℂ} (hr : ‖r‖ = 1) (z : ℂ) :
    planeEquiv z ∈ planeLine r ↔ z - r * conj z = r⁻¹ - r ^ 2 := by
  rw [planeLine, AffineSubspace.mem_mk', vsub_eq_sub, ← map_sub, mem_lineDir, map_sub, map_inv₀,
    ← Complex.inv_eq_conj hr, inv_inv]
  constructor <;> intro h <;> linear_combination h

private lemma parameter_eq_of_parallel {r s : ℂ} (hr : ‖r‖ = 1)
    (h : (planeLine r).Parallel (planeLine s)) : r = s := by
  obtain ⟨w, hw, e⟩ := exists_lineDir hr
  have he : lineDir r = lineDir s := by simpa [planeLine] using h.direction_eq
  exact mul_right_cancel₀ (by simpa using hw)
    (e.symm.trans (mem_lineDir.mp (he ▸ mem_lineDir.mpr e)))

-- Subtracting the two line equations fixes the conjugate of their common point.
private lemma intersection_sum {r s z : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hrs : r ≠ s)
    (h₁ : planeEquiv z ∈ planeLine r) (h₂ : planeEquiv z ∈ planeLine s) :
    conj z = r + s + (r * s)⁻¹ := by
  have e₁ := (mem_line_iff hr z).mp h₁
  have e₂ := (mem_line_iff hs z).mp h₂
  apply mul_left_cancel₀ (sub_ne_zero.mpr hrs : r - s ≠ 0)
  have hinv : (r - s) * (r * s)⁻¹ = s⁻¹ - r⁻¹ := by
    field_simp [norm_one_ne hr, norm_one_ne hs]
  rw [mul_add, hinv]
  linear_combination e₂ - e₁

private lemma intersection_value {r s z : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hrs : r ≠ s)
    (h₁ : planeEquiv z ∈ planeLine r) (h₂ : planeEquiv z ∈ planeLine s) :
    z = r⁻¹ + s⁻¹ + r * s := by
  have e := congrArg (conj : ℂ → ℂ) (intersection_sum hr hs hrs h₁ h₂)
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_add, map_inv₀, map_mul,
    ← Complex.inv_eq_conj hr, ← Complex.inv_eq_conj hs, ← mul_inv, inv_inv] using e

-- At the intersection of r and s, the only possible labels are r, s and (rs)⁻¹.
private lemma incident_iff {r s t z : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    (hrs : r ≠ s) (h₁ : planeEquiv z ∈ planeLine r) (h₂ : planeEquiv z ∈ planeLine s) :
    planeEquiv z ∈ planeLine t ↔ t = r ∨ t = s ∨ t = (r * s)⁻¹ := by
  have cubic : planeEquiv z ∈ planeLine t ↔
      t ^ 3 - conj z * t ^ 2 + z * t - 1 = 0 := by
    rw [mem_line_iff ht]
    field_simp [norm_one_ne ht]
    constructor <;> intro h <;> linear_combination h
  have factor : t ^ 3 - conj z * t ^ 2 + z * t - 1 =
      (t - r) * (t - s) * (t - (r * s)⁻¹) := by
    rw [intersection_sum hr hs hrs h₁ h₂, intersection_value hr hs hrs h₁ h₂]
    field_simp [norm_one_ne hr, norm_one_ne hs]
    ring
  rw [cubic, factor]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

open Classical in
private noncomputable def arrangement (d : ℕ) := (labels d).image planeLine

private lemma label_inj {d : ℕ} (hd : 0 < d) : Set.InjOn planeLine (labels d : Set ℂ) :=
  fun r hr s _ e ↦ parameter_eq_of_parallel (norm_label hd hr) (by rw [e])

/-- For `d > 0`, if a point `p` lies on the lines of two distinct labels `r` and `s`, then the
number of lines of the arrangement through `p` is the number of distinct values among `r`, `s` and
`(r * s)⁻¹`. -/
private lemma multiplicity_eq {d : ℕ} (hd : 0 < d) {r s : ℂ} (hr : r ∈ labels d)
    (hs : s ∈ labels d) (hrs : r ≠ s) {p : Plane} (hp₁ : p ∈ planeLine r)
    (hp₂ : p ∈ planeLine s) :
    lineMultiplicity (arrangement d) p = ({r, s, (r * s)⁻¹} : Finset ℂ).card := by
  classical
  rw [lineMultiplicity, arrangement, Finset.filter_image, Finset.card_image_of_injOn
    ((label_inj hd).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  congr 1
  ext t
  rw [← planeEquiv.apply_symm_apply p] at hp₁ hp₂ ⊢
  have key (ht : t ∈ labels d) := incident_iff (norm_label hd hr) (norm_label hd hs)
    (norm_label hd ht) hrs hp₁ hp₂
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ (key h.1).mp h.2, fun h ↦ ?_⟩
  have ht : t ∈ labels d := by
    rcases h with rfl | rfl | rfl
    exacts [hr, hs, third_mem hd hr hs]
  exact ⟨ht, (key ht).mpr h⟩

private lemma multiplicity_bound {d : ℕ} (hd : 0 < d) (p : Plane) :
    lineMultiplicity (arrangement d) p ≤ 3 := by
  classical
  by_contra! h
  obtain ⟨L, hL, M, hM, hLM⟩ := Finset.one_lt_card.mp
    (by omega : 1 < lineMultiplicity (arrangement d) p)
  obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
  obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hLA
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hMA
  rw [multiplicity_eq hd hr hs (ne_of_apply_ne _ hLM) hpL hpM] at h
  exact h.not_ge Finset.card_le_three

private lemma ordinary_pair {d : ℕ} (hd : 0 < d) {r s : ℂ} (hr : r ∈ labels d)
    (hs : s ∈ labels d) (hrs : r ≠ s) {p : Plane} (hp₁ : p ∈ planeLine r)
    (hp₂ : p ∈ planeLine s) (hc : lineMultiplicity (arrangement d) p = 2) :
    nextLabel r = s ∨ nextLabel s = r := by
  have hpr := norm_one_ne (norm_label hd hr)
  have hps := norm_one_ne (norm_label hd hs)
  have he : r = (r * s)⁻¹ ∨ s = (r * s)⁻¹ := by
    by_contra! hn
    rw [multiplicity_eq hd hr hs hrs hp₁ hp₂, Finset.card_eq_three.mpr
      ⟨r, s, _, hrs, hn.1, hn.2, rfl⟩] at hc
    omega
  unfold nextLabel
  refine he.imp (fun e ↦ ?_) (fun e ↦ ?_) <;> field_simp at e ⊢ <;> linear_combination -e

private theorem no_gallai {d : ℕ} (hd : 0 < d) : ¬ HasGallaiTriangle (arrangement d) := by
  classical
  rintro ⟨L, hL, M, hM, N, hN, hLM, hMN, hLN, p, q, v, -, -, -, hpM, hpN, hqL, hqN,
    hvL, hvM, hcp, hcq, hcv⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hN
  have hab : a ≠ b := fun e ↦ hLM (congrArg planeLine e)
  have hbc : b ≠ c := fun e ↦ hMN (congrArg planeLine e)
  have hac : a ≠ c := fun e ↦ hLN (congrArg planeLine e)
  have ab := ordinary_pair hd ha hb hab hvL hvM hcv
  have bc := ordinary_pair hd hb hc hbc hpM hpN hcp
  have ca := ordinary_pair hd hc ha hac.symm hqN hqL hcq
  have cycle (x y z : ℂ) (hx : x ∈ labels d) (hxy : x ≠ y) (e : nextLabel x = y)
      (f : nextLabel y = z) (g : nextLabel z = x) : False := by
    have h3 : nextLabel (nextLabel (nextLabel x)) = x := by rw [e, f, g]
    exact hxy ((no_cycle hd hx h3).symm.trans e)
  rcases ab with ab | ba <;> rcases bc with bc | cb <;> rcases ca with ca | ac
  · exact cycle a b c ha hab ab bc ca
  all_goals first
    | exact hbc (ab.symm.trans ac)
    | exact hab (ca.symm.trans cb)
    | exact hac (ba.symm.trans bc)
    | exact cycle a c b ha hac ac cb ba

/--
For every natural number `d ≥ 4`, there are exactly `d` pairwise nonparallel lines in the real
plane, with at most three through any point and no Gallai triangle.

Source: J. García Escudero, Gallai triangles in configurations of lines in the projective plane,
C. R. Math. Acad. Sci. Paris 354 (2016), 551-554, Lemma 1 and Theorem 1,
https://doi.org/10.1016/j.crma.2016.03.003.
-/
theorem lineArrangementHasGallaiTriangle_refuted : ¬ lineArrangementHasGallaiTriangle := by
  classical
  rintro ⟨d, hd, hall⟩
  have hd₀ : 0 < d := by omega
  apply no_gallai hd₀
  apply hall (arrangement d)
  · rw [arrangement, (Finset.card_image_iff.mpr (label_inj hd₀)), card_labels hd₀]
  · exact Finset.forall_mem_image.mpr fun r hr ↦ line_rank (norm_label hd₀ hr)
  · refine Finset.forall_mem_image.mpr fun r hr ↦ Finset.forall_mem_image.mpr fun s _ hne hp ↦ ?_
    exact hne (congrArg planeLine (parameter_eq_of_parallel (norm_label hd₀ hr) hp))
  · exact multiplicity_bound hd₀

end MathlibExt.Geometry.GallaiTriangleLineArrangementErdosProblem209Wanted
