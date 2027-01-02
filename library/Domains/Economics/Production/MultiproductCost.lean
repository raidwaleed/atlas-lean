/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Multiproduct costs at fixed input prices

A `Model` separates the fixed charge from the variable cost. Output comparisons concern
nonnegative vectors. The variable cost is extended to the ambient space for derivatives,
including at the boundary of the output cone.

`Model.baumol_subadditivity` combines convexity on a common output plane with a strict
comparison along each relevant ray. Strict splitting gives economies of scope exactly
when both groups produce something. The scale degree uses a positive marginal payment.

## References

* Panzar and Willig (1977), Economies of scale in multi-output production, Quarterly Journal
  of Economics 91(3), 481-493: [doi:10.2307/1885979](https://doi.org/10.2307/1885979)
  (not read; unverified)
* Chambers, Chung and Fare (1998), Profit, directional distance functions, and Nerlovian
  efficiency, Journal of Optimization Theory and Applications 98(2), 351-364 (related duality
  background): [doi:10.1023/a:1022637501082](https://doi.org/10.1023/a:1022637501082)
  (not read; unverified)
* Baumol (1977), On the proper cost tests for natural monopoly in a multiproduct industry,
  American Economic Review 67(5), 809-822 (not read; unverified)
-/

noncomputable section

namespace Domains.Economics.MultiproductCost

open Set

/-- A multiproduct cost at fixed input prices. A nonnegative fixed charge is paid only for
nonzero output. Taking it to be zero allows any nonnegative cost vanishing at zero. -/
structure Model (I : Type*) where
  /-- Charge for operating the firm. -/
  fixed : ℝ
  /-- The operating charge is nonnegative. -/
  fixed_nonneg : 0 ≤ fixed
  /-- Variable cost extended to real vectors for differentiation. -/
  variableCost : (I → ℝ) → ℝ
  /-- Variable cost vanishes at zero output. -/
  zero : variableCost 0 = 0
  /-- An operating firm has nonnegative total cost on the output cone. -/
  nonneg : ∀ x, 0 ≤ x → x ≠ 0 → 0 ≤ fixed + variableCost x

variable {I : Type*}

namespace Model

variable (C : Model I)

open scoped Classical in
/-- Total cost, including the fixed charge precisely when the output vector is nonzero. -/
def cost (y : I → ℝ) : ℝ := (if y = 0 then 0 else C.fixed) + C.variableCost y

/-- At zero output neither part of the cost is paid. -/
@[simp] theorem cost_zero : C.cost 0 = 0 := by simp [cost, C.zero]

/-- Total cost is nonnegative for nonnegative output. -/
theorem cost_nonneg {y : I → ℝ} (hy : 0 ≤ y) : 0 ≤ C.cost y := by
  by_cases h : y = 0
  · simp [h]
  · simpa [cost, h] using C.nonneg y hy h

/-- **Strict subadditivity at an output.** Every split of the nonnegative output `y` among
at least two firms, each producing a nonnegative nonzero vector, costs more than joint supply. -/
def SubadditiveAt (y : I → ℝ) : Prop :=
  0 ≤ y ∧ ∀ (k : ℕ) (x : Fin k → I → ℝ), 2 ≤ k → (∀ j, 0 ≤ x j ∧ x j ≠ 0) →
    ∑ j, x j = y → C.cost y < ∑ j, C.cost (x j)

/-- **Economies of scope.** At nonnegative output `y`, producing the two nonempty groups
of products `S` and `Sᶜ` separately costs strictly more than joint production. -/
def Scope (y : I → ℝ) (S : Set I) : Prop :=
  0 ≤ y ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
    C.cost y < C.cost (S.indicator y) + C.cost (Sᶜ.indicator y)

/-- With strict subadditivity, a partition gives strict economies of scope exactly when
both masked output vectors are nonzero. Nonempty sets of product labels alone do not suffice. -/
theorem SubadditiveAt.scope_iff {C : Model I} {y : I → ℝ} (h : C.SubadditiveAt y) (S : Set I) :
    C.Scope y S ↔ S.indicator y ≠ 0 ∧ Sᶜ.indicator y ≠ 0 := by
  have hsum := S.indicator_self_add_compl y
  constructor
  · rintro ⟨_, _, _, hlt⟩
    constructor
    · intro hz
      rw [hz, zero_add] at hsum
      simp [hz, hsum] at hlt
    · intro hz
      rw [hz, add_zero] at hsum
      simp [hz, hsum] at hlt
  · rintro ⟨hs, ht⟩
    have active {T : Set I} (hne : T.indicator y ≠ 0) : T.Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      rintro rfl
      exact hne (indicator_empty y)
    refine ⟨h.1, active hs, active ht, ?_⟩
    let x : Fin 2 → I → ℝ := ![S.indicator y, Sᶜ.indicator y]
    have hx : ∀ j, 0 ≤ x j ∧ x j ≠ 0 := by
      rw [Fin.forall_fin_two]
      exact ⟨⟨indicator_nonneg (fun i _ => h.1 i), hs⟩,
        ⟨indicator_nonneg (fun i _ => h.1 i), ht⟩⟩
    simpa only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one] using
      h.2 2 x le_rfl hx (by rw [Fin.sum_univ_two]; exact hsum)

/-- Ray average cost at positive scale `t` on the ray of a nonzero nonnegative output `y`.
The quotient is total, but its economic interpretation is only for `t > 0`. -/
def ray (y : I → ℝ) (t : ℝ) : ℝ := C.cost (t • y) / t

/-- Declining ray average cost means weak decrease on all positive scales along a nonzero
nonnegative direction. -/
def Declining (y : I → ℝ) : Prop :=
  0 ≤ y ∧ y ≠ 0 ∧ AntitoneOn (C.ray y) (Ioi 0)

end Model

variable [Fintype I]

/-- Nonnegative outputs with weighted total `b` at weights `w`. -/
def plane (w : I → ℝ) (b : ℝ) : Set (I → ℝ) := {x | 0 ≤ x ∧ w ⬝ᵥ x = b}

/-- **Transray convexity.** For nonnegative weights and a positive level, total cost is
convex on the corresponding output plane. -/
def Model.Transray (C : Model I) (w : I → ℝ) (b : ℝ) : Prop :=
  0 ≤ w ∧ 0 < b ∧ ConvexOn ℝ (plane w b) C.cost

/-- For strictly positive weights, split `y` into at least two nonnegative nonzero outputs.
Their weight shares lie in `(0,1)` and sum to one. Dividing each output by its share places
it on the aggregate plane. The share-weighted mean is the original total. -/
theorem normalized_split {w y : I → ℝ} {k : ℕ} (x : Fin k → I → ℝ) (hw : ∀ i, 0 < w i)
    (hk : 2 ≤ k) (hx : ∀ j, 0 ≤ x j ∧ x j ≠ 0) (hsum : ∑ j, x j = y) :
    let t := fun j => (w ⬝ᵥ x j) / (w ⬝ᵥ y)
    let z := fun j => (t j)⁻¹ • x j
    (∀ j, t j ∈ Ioo (0 : ℝ) 1) ∧ ∑ j, t j = 1 ∧ (∀ j, z j ∈ plane w (w ⬝ᵥ y)) ∧
      (∀ j, t j • z j = x j) ∧ ∑ j, t j • z j = y := by
  intro t z
  let _ := Fin.nontrivial_iff_two_le.mpr hk
  have hwx (j) : 0 < w ⬝ᵥ x j := by
    obtain ⟨i, hi⟩ := (Pi.lt_def.mp (lt_of_le_of_ne (hx j).1 (hx j).2.symm)).2
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hw l).le ((hx j).1 l))
      ⟨i, Finset.mem_univ i, mul_pos (hw i) hi⟩
  have hy : 0 < w ⬝ᵥ y := by
    rw [← hsum, dotProduct_sum]
    exact Finset.sum_pos (fun j _ => hwx j) Finset.univ_nonempty
  have ht (j) : 0 < t j := div_pos (hwx j) hy
  have htotal : ∑ j, t j = 1 := by
    simp only [t, div_eq_mul_inv, ← Finset.sum_mul, ← dotProduct_sum, hsum, mul_inv_cancel₀ hy.ne']
  have hback (j) : t j • z j = x j := smul_inv_smul₀ (ht j).ne' _
  refine ⟨fun j => ⟨ht j, ?_⟩, htotal, fun j => ?_, hback, by simpa only [hback] using hsum⟩
  · obtain ⟨l, hl⟩ := exists_ne j
    rw [← htotal]
    exact Finset.single_lt_sum hl (Finset.mem_univ _) (Finset.mem_univ _) (ht l)
      (fun i _ _ => (ht i).le)
  · refine ⟨smul_nonneg (inv_pos.mpr (ht j)).le (hx j).1, ?_⟩
    change w ⬝ᵥ (t j)⁻¹ • x j = _
    rw [dotProduct_smul, smul_eq_mul, show w ⬝ᵥ x j = t j * (w ⬝ᵥ y) from
      (div_mul_cancel₀ _ hy.ne').symm, inv_mul_cancel_left₀ (ht j).ne']

/-- **Baumol's test for natural monopoly.** At a nonzero nonnegative output `y`, suppose
total cost is convex on the plane through `y` with strictly positive weights. For every point
`z` of that plane and `0 < t < 1` with `t • z ≤ y`, suppose ray average cost at `t` is strictly
above the cost of `z`. Then every split into at least two active firms costs strictly more.
Nonzero output specifies the setting but also follows from any such split. -/
theorem Model.baumol_subadditivity (C : Model I) {w y : I → ℝ} (hy : 0 ≤ y) (_hne : y ≠ 0)
    (hw : ∀ i, 0 < w i) (hc : ConvexOn ℝ (plane w (w ⬝ᵥ y)) C.cost)
    (hr : ∀ z ∈ plane w (w ⬝ᵥ y), ∀ t ∈ Ioo (0 : ℝ) 1, t • z ≤ y → C.cost z < C.ray z t) :
    C.SubadditiveAt y := by
  refine ⟨hy, ?_⟩
  intro k x hk hx hsum
  let t := fun j => (w ⬝ᵥ x j) / (w ⬝ᵥ y)
  let z := fun j => (t j)⁻¹ • x j
  obtain ⟨ht, ht1, hz, hback, hmean⟩ := normalized_split x hw hk hx hsum
  have hj := hc.map_sum_le (w := t) (p := z) (fun j _ => (ht j).1.le) ht1
    (fun j _ => hz j)
  rw [hmean] at hj
  let _ := Fin.nontrivial_iff_two_le.mpr hk
  refine hj.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_)
  intro j _
  have hle : t j • z j ≤ y := by
    rw [hback, ← hsum]
    exact Finset.single_le_sum (fun i _ => (hx i).1) (Finset.mem_univ j)
  have hlt := hr (z j) (hz j) (t j) (ht j) hle
  unfold Model.ray at hlt
  rw [hback, lt_div_iff₀ (ht j).1, mul_comm] at hlt
  exact hlt

namespace Model

variable [DecidableEq I] (C : Model I)

/-- **Weak cost complementarity.** On the box from zero to a nonnegative output `y`, the
variable cost is twice differentiable and all off-diagonal second partials are nonpositive.
Derivatives use the ambient extension of variable cost, not the jump in total cost at zero. -/
def Complementary (y : I → ℝ) : Prop :=
  0 ≤ y ∧ ∀ x ∈ Icc 0 y,
    DifferentiableAt ℝ C.variableCost x ∧ DifferentiableAt ℝ (fderiv ℝ C.variableCost) x ∧
    ∀ i j : I, i ≠ j →
      fderiv ℝ (fderiv ℝ C.variableCost) x (Pi.single i 1) (Pi.single j 1) ≤ 0

/-- Partial derivatives of variable cost in the coordinate directions, interpreted as
marginal costs at points of differentiability. -/
def marginalCost (y : I → ℝ) (i : I) : ℝ :=
  fderiv ℝ C.variableCost y (Pi.single i 1)

/-- **Degree of scale economies.** At nonnegative nonzero output `y`, variable cost must be
differentiable and the marginal-cost value of output must be positive. The degree `s` is
total cost divided by this value. -/
def ScaleAt (y : I → ℝ) (s : ℝ) : Prop :=
  0 ≤ y ∧ y ≠ 0 ∧ DifferentiableAt ℝ C.variableCost y ∧
    0 < y ⬝ᵥ C.marginalCost y ∧ s = C.cost y / (y ⬝ᵥ C.marginalCost y)

variable {C} {y : I → ℝ} {s : ℝ}

omit [Fintype I] [DecidableEq I] in
/-- Away from zero output with finitely many products, differentiability of variable cost gives
the same derivative for total cost even in the presence of a fixed charge. -/
theorem hasFDerivAt_cost [Finite I] (hne : y ≠ 0) (hd : DifferentiableAt ℝ C.variableCost y) :
    HasFDerivAt C.cost (fderiv ℝ C.variableCost y) y := by
  let _ := Fintype.ofFinite I
  apply (hd.hasFDerivAt.const_add C.fixed).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hne] with x hx
  simp [cost, hx]

/-- At a nonzero output where variable cost is differentiable, the derivative at scale one
of total cost along the ray equals the dot product of quantities with marginal costs. The
coordinate expansion uses `LinearMap.pi_apply_eq_sum_univ`. -/
theorem hasDerivAt_cost_smul (hne : y ≠ 0) (hd : DifferentiableAt ℝ C.variableCost y) :
    HasDerivAt (fun t : ℝ => C.cost (t • y)) (y ⬝ᵥ C.marginalCost y) 1 := by
  have hline : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const y
  have hexp : fderiv ℝ C.variableCost y y = y ⬝ᵥ C.marginalCost y := by
    have hb (i : I) : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    simpa only [hb, smul_eq_mul] using!
      (fderiv ℝ C.variableCost y).toLinearMap.pi_apply_eq_sum_univ y
  rw [← hexp]
  exact (hasFDerivAt_cost hne hd).comp_hasDerivAt_of_eq 1 hline (one_smul ℝ y).symm

/-- At a nonzero output where variable cost is differentiable, the derivative of ray
average cost at one is the marginal-cost value of output minus total cost. -/
theorem hasDerivAt_ray (hne : y ≠ 0) (hd : DifferentiableAt ℝ C.variableCost y) :
    HasDerivAt (C.ray y) (y ⬝ᵥ C.marginalCost y - C.cost y) 1 := by
  have h := (hasDerivAt_cost_smul hne hd).div (hasDerivAt_id' (1 : ℝ)) one_ne_zero
  simp only [one_smul, mul_one, one_pow, div_one] at h
  exact h

/-- Where the scale degree is defined, it exceeds one exactly when the derivative of ray
average cost at one is negative. -/
theorem ScaleAt.one_lt_iff_deriv_neg (h : C.ScaleAt y s) : 1 < s ↔ deriv (C.ray y) 1 < 0 := by
  obtain ⟨_, hne, hd, hp, rfl⟩ := h
  rw [(hasDerivAt_ray hne hd).deriv, one_lt_div hp, sub_neg]

/-- With positive total cost, the scale degree is the reciprocal of one plus the elasticity
of ray average cost at scale one. -/
theorem ScaleAt.scale_eq_inv (h : C.ScaleAt y s) (hc : 0 < C.cost y) :
    s = 1 / (1 + deriv (C.ray y) 1 / C.ray y 1) := by
  obtain ⟨_, hne, hd, _, rfl⟩ := h
  rw [(hasDerivAt_ray hne hd).deriv, show C.ray y 1 = C.cost y by simp [ray], sub_div,
    div_self hc.ne', add_sub_cancel, one_div, inv_div]

variable (C y)

/-- Incremental cost of the products in `S`: the cost avoided by dropping them. -/
def incrementalCost (S : Set I) : ℝ := C.cost y - C.cost (Sᶜ.indicator y)

/-- Degree of scope economies, the saving from joint production relative to joint cost.
The ratio is interpreted at positive joint cost. -/
def scopeDegree (S : Set I) : ℝ :=
  (C.cost (S.indicator y) + C.cost (Sᶜ.indicator y) - C.cost y) / C.cost y

omit [Fintype I] [DecidableEq I] in
/-- For a nontrivial partition at nonnegative output with positive total cost, the scope
degree is positive exactly when there are strict economies of scope, by
`div_pos_iff_of_pos_right` and `sub_pos`. -/
theorem scope_iff_pos (S : Set I) (hy : 0 ≤ y) (hS : S.Nonempty) (hT : Sᶜ.Nonempty)
    (hc : 0 < C.cost y) : C.Scope y S ↔ 0 < C.scopeDegree y S := by
  simp only [Scope, hy, hS, hT, true_and, scopeDegree, div_pos_iff_of_pos_right hc, sub_pos]

/-- The marginal-cost value of the products in `S`, at the marginal costs of the joint output. -/
def groupPayment (S : Set I) : ℝ := S.indicator y ⬝ᵥ C.marginalCost y

/-- The two groups' marginal payments add to the total, by `add_dotProduct` and
`Set.indicator_self_add_compl`. -/
theorem groupPayment_add_compl (S : Set I) :
    C.groupPayment y S + C.groupPayment y Sᶜ = y ⬝ᵥ C.marginalCost y := by
  rw [groupPayment, groupPayment, ← add_dotProduct, indicator_self_add_compl]

/-- Product-specific scale degree, interpreted when the group's marginal payment is positive
and the variable cost is differentiable at the joint output. -/
def productScale (S : Set I) : ℝ := C.incrementalCost y S / C.groupPayment y S

/-- If the scale degree is defined, joint cost and both groups' marginal payments are
positive, and the scope degree is not one, the payment-share weighted average of the two
product-specific scale degrees divided by one minus the scope degree is the scale degree. -/
theorem ScaleAt.scale_scope_identity {C : Model I} {y : I → ℝ} (h : C.ScaleAt y s) (S : Set I)
    (hc : 0 < C.cost y) (hs : 0 < C.groupPayment y S) (ht : 0 < C.groupPayment y Sᶜ)
    (hden : 1 - C.scopeDegree y S ≠ 0) :
    let a := C.groupPayment y S / (y ⬝ᵥ C.marginalCost y)
    s = (a * C.productScale y S + (1 - a) * C.productScale y Sᶜ) / (1 - C.scopeDegree y S) := by
  intro a
  obtain ⟨_, _, _, hp, rfl⟩ := h
  have ha : 1 - a = C.groupPayment y Sᶜ / (y ⬝ᵥ C.marginalCost y) := by
    apply sub_eq_iff_eq_add.mpr
    unfold a
    rw [← add_div, add_comm, C.groupPayment_add_compl, div_self hp.ne']
  rw [ha, eq_div_iff hden]
  unfold a productScale incrementalCost scopeDegree
  rw [compl_compl]
  field_simp
  ring

end Model

end Domains.Economics.MultiproductCost
