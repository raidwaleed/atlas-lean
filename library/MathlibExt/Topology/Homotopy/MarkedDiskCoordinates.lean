/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Tactic

/-! # Coordinates adapted to two marks on the boundary of a disk -/
public noncomputable section
open Set Function Topology Metric
namespace PinchedDisk
local notation "Disk" => (closedBall (0 : ℂ) 1)

/-- The point $p$ of the closed unit disk has norm one. -/
@[expose]
def onRim (p : Disk) :=
  ‖p.val‖ = 1

/-- A point $z$ of the unit circle, viewed as a point of the closed unit disk. -/
@[expose]
def rimPoint (z : Circle) : Disk :=
  Set.inclusion sphere_subset_closedBall z

/-- The point $-1$ of the closed unit disk. -/
@[expose]
def left : Disk :=
  ⟨-1, by simp⟩

/-- The point $1$ of the closed unit disk. -/
@[expose]
def right : Disk :=
  ⟨1, by simp⟩

private lemma squares (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma bound (p : Disk) : p.val.re ^ 2 + p.val.im ^ 2 ≤ 1 :=
  squares p.val ▸ pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp p.property)

/-- If $x^2+y^2\le1$, the complex number $x+iy$ lies in the closed unit ball. -/
lemma memDisk {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : (⟨x, y⟩ : ℂ) ∈ closedBall 0 1 := by
  rw [mem_closedBall, dist_zero_right]; have e := squares (⟨x, y⟩ : ℂ)
  change x ^ 2 + y ^ 2 = _ at e; nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

private lemma denPos {c : ℝ} (hc : |c| < 1) (p : Disk) : 0 < 1 + c * p.val.im := by
  have h := (Complex.abs_im_le_norm p.val).trans (mem_closedBall_zero_iff.mp p.property)
  have t := (mul_le_of_le_one_right (abs_nonneg c) h).trans_lt hc
  rw [← abs_mul] at t
  linarith [neg_lt_of_abs_lt t]

private lemma deficit {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (x y : ℝ) :
    (l * x) ^ 2 + (y + c) ^ 2 - (1 + c * y) ^ 2 = l ^ 2 * (x ^ 2 + y ^ 2 - 1) := by
  linear_combination (1 - y ^ 2) * h

private def boost {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) (p : Disk) : Disk := by
  refine
    ⟨⟨l * p.val.re / (1 + c * p.val.im), (p.val.im + c) / (1 + c * p.val.im)⟩,
      memDisk ?_⟩
  rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos (denPos hc p)), ← sub_nonpos,
    deficit h]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) (sub_nonpos.mpr (bound p))

private lemma boostC {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) :
    Continuous (boost h hc) := by
  have d (p : Disk) := (denPos hc p).ne'
  exact .subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop (disch := assumption) : Continuous fun p : Disk ↦
      (l * p.val.re / (1 + c * p.val.im), (p.val.im + c) / (1 + c * p.val.im)))) _

private lemma undo {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) (hl : l ≠ 0)
    (p : Disk) :
    boost (l := l) (c := -c) (by nlinarith) (by simpa using hc) (boost h hc p) = p := by
  have hd := (denPos hc p).ne'
  have f : 1 + -c * ((p.val.im + c) / (1 + c * p.val.im)) = l ^ 2 / (1 + c * p.val.im) := by
    field_simp; linear_combination -h
  apply Subtype.ext; apply Complex.ext <;> simp only [boost, f]
  · field_simp
  · rw [div_add' _ _ _ hd, div_div_div_cancel_right₀ hd, div_eq_iff (pow_ne_zero _ hl)]
    linear_combination -p.val.im * h

private def bend {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) (hl : l ≠ 0) :
    Disk ≃ₜ Disk where
  toFun := boost h hc
  invFun := boost (l := l) (c := -c) (by nlinarith) (by simpa using hc)
  left_inv := undo h hc hl
  right_inv p := by
    simpa only [neg_neg] using undo (l := l) (c := -c) (by nlinarith) (by simpa using hc) hl p
  continuous_toFun := boostC ..
  continuous_invFun := boostC ..

private def rotate (r : Circle) : Disk ≃ₜ Disk :=
  Homeomorph.smul (show sphere (0 : ℂ) 1 from r)

private lemma rotate_rim (r : Circle) (p : Disk) : onRim (rotate r p) ↔ onRim p := by
  change ‖r.val * p.val‖ = 1 ↔ _; rw [norm_mul, Circle.norm_coe, one_mul]; rfl

private lemma boost_rim {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) (hl : l ≠ 0)
    (p : Disk) : onRim (boost h hc p) ↔ onRim p := by
  have test (z : Disk) : onRim z ↔ z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
    rw [squares, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, onRim]
  simp only [test, boost]
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ (denPos hc p).ne'),
    ← sub_eq_zero, deficit h, mul_eq_zero_iff_left (pow_ne_zero _ hl), sub_eq_zero]

/-- The point $2t-1$ of the real diameter of the closed unit disk. -/
@[expose]
def diameter (t : unitInterval) : Disk :=
  ⟨⟨2 * t.val - 1, 0⟩,
    memDisk
      (by have w := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2); nlinarith)⟩

/-- **Straightening two marked boundary points and their chord in the closed disk.**

For any two distinct ordered points $u,v$ of the unit circle, a homeomorphism of the closed
disk carries $-1,1$ to $u,v$. It preserves the boundary in both directions and sends the
diameter at parameter $t$ to the straight chord point $(1-t)u+tv$.

Source: Derived here for the non-retraction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition
(not read; unverified), cited without a locator because that edition could not be dated. -/
lemma exists_chart (u v : Circle) (ne : u ≠ v) :
    ∃ e : Disk ≃ₜ Disk,
      e left = rimPoint u ∧
        e right = rimPoint v ∧
          (∀ x, onRim (e x) ↔ onRim x) ∧
            ∀ t : unitInterval,
              (e (diameter t)).val = (1 - (t.val : ℂ)) * u.val + (t.val : ℂ) * v.val := by
  let z := v.val - u.val
  have nz : z ≠ 0 := sub_ne_zero.mpr (fun h ↦ ne (Subtype.ext h.symm))
  let r : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [nz])⟩
  let p := (rotate r).symm (rimPoint u); let q := (rotate r).symm (rimPoint v)
  have hu : r.val * p.val = u.val := congrArg Subtype.val ((rotate r).apply_symm_apply _)
  have hv : r.val * q.val = v.val := congrArg Subtype.val ((rotate r).apply_symm_apply _)
  have diff : q.val - p.val = (‖z‖ : ℂ) := mul_left_cancel₀ r.coe_ne_zero <| by
    rw [mul_sub, hu, hv]; exact (div_mul_cancel₀ z (by simpa using nz)).symm
  have hy : q.val.im = p.val.im := by simpa [sub_eq_zero] using congrArg Complex.im diff
  have hx : p.val.re < q.val.re := by
    have h := congrArg Complex.re diff
    simp only [Complex.sub_re, Complex.ofReal_re] at h; linarith [norm_pos_iff.mpr nz]
  have normed (w : Circle) : onRim ((rotate r).symm (rimPoint w)) :=
    (rotate_rim _ _).mp (by rw [(rotate r).apply_symm_apply]; exact Circle.norm_coe w)
  have hp := squares p.val; rw [show ‖p.val‖ = 1 from normed u, one_pow] at hp
  have hq := squares q.val; rw [show ‖q.val‖ = 1 from normed v, one_pow, hy] at hq
  have neg : p.val.re = -q.val.re :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)).resolve_left hx.ne
  have hl : 0 < q.val.re := by linarith
  have hc : |p.val.im| < 1 := (sq_lt_one_iff_abs_lt_one _).mp (by linarith [pow_pos hl 2])
  let b := bend hq hc hl.ne'
  have el : b left = p := by
    apply Subtype.ext; apply Complex.ext <;> simp [b, bend, boost, left, neg]
  have er : b right = q := by
    apply Subtype.ext; apply Complex.ext <;> simp [b, bend, boost, right, hy]
  refine ⟨b.trans (rotate r), (congrArg (rotate r) el).trans ((rotate r).apply_symm_apply _),
    (congrArg (rotate r) er).trans ((rotate r).apply_symm_apply _),
    fun x ↦ (rotate_rim r _).trans (boost_rim hq hc hl.ne' x), fun t ↦ ?_⟩
  have e : (b (diameter t)).val = (1 - (t.val : ℂ)) * p.val + (t.val : ℂ) * q.val := by
    apply Complex.ext <;> simp [b, bend, boost, diameter, neg, hy] <;> ring
  change r.val * (b (diameter t)).val = _
  rw [e, ← hu, ← hv]; ring

end PinchedDisk
