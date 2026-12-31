/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Signed sums of exponentials of coordinatewise maxima
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MathlibExt

variable {W : Type*} [Fintype W]

-- For finitely many coordinates the sum is the volume of a union of boxes.
private theorem finite_exp_max_nonneg (w : ℕ → ℝ) (D : ℕ → W → ℝ) (hw : ∀ j, 0 < w j)
    (J : Finset ℕ) :
    let T := {s : Finset W // s.Nonempty}
    let M := fun j (s : T) => s.val.sup' s.property (D j)
    0 ≤ ∑ s : T, (-1 : ℝ) ^ (s.val.card - 1) * Real.exp (-(∑ j ∈ J, w j * M j s)) := by
  classical
  intro T M
  let B (x : W) := Icc (0 : J → ℝ) (fun j => Real.exp (-(w j * D j x)))
  have hvol (s : T) : volume.real (⋂ x ∈ s.val, B x) = Real.exp (-(∑ j ∈ J, w j * M j s)) := by
    let u (j : J) := Real.exp (-(w j * M j s))
    have hbox : (⋂ x ∈ s.val, B x) = Icc 0 u := by
      ext y
      rw [mem_iInter₂]
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := s.property
        refine ⟨(hy x hx).1, fun j => ?_⟩
        -- A different member of the subset may attain each coordinate maximum.
        obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' s.property (D j)
        change y j ≤ Real.exp (-(w j * s.val.sup' s.property (D j)))
        rw [hmax]
        exact (hy a ha).2 j
      · intro hy x hx
        refine ⟨hy.1, fun j => (hy.2 j).trans (Real.exp_le_exp.mpr ?_)⟩
        exact neg_le_neg (mul_le_mul_of_nonneg_left (Finset.le_sup' (D j) hx) (hw j).le)
    have hu : 0 ≤ u := fun j => (Real.exp_pos _).le
    rw [hbox, measureReal_def, Real.volume_Icc_pi_toReal hu, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    simp only [Pi.zero_apply, sub_zero, u]
    exact Finset.prod_coe_sort J (fun j => Real.exp (-(w j * M j s)))
  have hie := measureReal_biUnion_eq_sum_powerset (μ := volume) (t := Finset.univ) (s := B)
    (fun _ _ => measurableSet_Icc) (fun _ _ => isCompact_Icc.measure_ne_top)
  rw [Finset.sum_subtype _ (p := Finset.Nonempty) (by intro s; simp)] at hie
  refine measureReal_nonneg.trans_eq (hie.trans (Finset.sum_congr rfl fun s _ => ?_))
  have hpos := s.property.card_pos
  rw [hvol s, show s.val.card + 1 = s.val.card - 1 + 2 by omega, pow_add, neg_one_sq, mul_one]

/-- Let `W` be finite, with positive real weights `w j` and nonnegative coordinates `D j x`.
If every weighted coordinate series for `x ∈ W` is summable, then so is the series of weighted
maxima over each nonempty subset `s`. The exponentials of their negative sums, taken with sign
`(-1)^(s.card - 1)`, have nonnegative sum. For empty `W` the sum is empty and equals zero. -/
public theorem alternating_exp_coordinate_max_nonneg (w : ℕ → ℝ) (D : ℕ → W → ℝ)
    (hw : ∀ j, 0 < w j) (hD : ∀ j x, 0 ≤ D j x)
    (hs : ∀ x, Summable (fun j => w j * D j x)) :
    let T := {s : Finset W // s.Nonempty}
    let M := fun j (s : T) => s.val.sup' s.property (D j)
    (∀ s, Summable (fun j => w j * M j s)) ∧
      0 ≤ ∑ s : T, (-1 : ℝ) ^ (s.val.card - 1) * Real.exp (-(∑' j, w j * M j s)) := by
  intro T M
  have hsum : Summable (fun j => ∑ x : W, w j * D j x) :=
    summable_sum (f := fun x j => w j * D j x) (fun x _ => hs x)
  have hmax (s : T) : Summable (fun j => w j * M j s) := by
    have hb (j : ℕ) : 0 ≤ w j * M j s ∧ w j * M j s ≤ ∑ x : W, w j * D j x := by
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' s.property (D j)
      have hnn (a : W) := mul_nonneg (hw j).le (hD j a)
      unfold M
      rw [hx]
      exact ⟨hnn x, Finset.single_le_sum (f := fun a => w j * D j a)
        (fun a _ => hnn a) (Finset.mem_univ x)⟩
    exact Summable.of_nonneg_of_le (fun j => (hb j).1) (fun j => (hb j).2) hsum
  refine ⟨hmax, ?_⟩
  have hlim (s : T) : Tendsto (fun J : Finset ℕ => ∑ j ∈ J, w j * M j s) atTop
      (𝓝 (∑' j, w j * M j s)) := (hmax s).hasSum
  refine ge_of_tendsto' (tendsto_finsetSum Finset.univ fun s _ =>
    (hlim s).neg.rexp.const_mul ((-1 : ℝ) ^ (s.val.card - 1))) ?_
  exact fun J => finite_exp_max_nonneg w D hw J

end MathlibExt
