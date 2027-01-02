/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.IndependentConeSupport
public import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.FiniteConditioning
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Field

/-!
# Sparsifying finite couplings

We work on finite sample spaces, so forming a new coupling need not enumerate a fresh
matrix. Index each retained edge by its original sample. The row, class and cost coordinates
are linear; an independent set of edges has at most one edge per active row apart from
at most the number of classes and costs. Disintegrating within classes then restores the
original second marginal.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Dynamics.Ornstein

open Finset MathlibExt.Probability.FiniteProbability

variable {I J K R C : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype C]

/-- Weights of the finitely many outcomes of a block experiment. -/
structure Weights (I : Type*) [Fintype I] where
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Weights

variable (p : Weights I)

abbrev avg (f : I → ℝ) : ℝ := expectation p.w f

lemma mono {f g : I → ℝ} (h : ∀ i, 0 < p.w i → f i ≤ g i) : p.avg f ≤ p.avg g := by
  refine sum_le_sum fun i _ => ?_
  rcases (p.nn i).eq_or_lt with hi | hi
  · simp [← hi]
  exact mul_le_mul_of_nonneg_left (h i hi) hi.le

lemma congr {f g : I → ℝ} (h : ∀ i, 0 < p.w i → f i = g i) : p.avg f = p.avg g :=
  le_antisymm (p.mono fun i hi => (h i hi).le) (p.mono fun i hi => (h i hi).ge)

-- Mass of a fiber and integration by fibers.
open Classical in
def mass {X : Type*} (r : I → X) (x : X) : ℝ := p.avg fun i => if r i = x then 1 else 0

lemma mass_nn {X : Type*} (r : I → X) (x : X) : 0 ≤ p.mass r x := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (p.nn i) (by dsimp; split <;> simp)

lemma le_mass {X : Type*} (r : I → X) (i : I) : p.w i ≤ p.mass r (r i) := by
  classical
  simpa [mass, avg, expectation] using single_le_sum
    (f := fun j => p.w j * (if r j = r i then (1 : ℝ) else 0))
    (fun j _ => mul_nonneg (p.nn j) (by split <;> simp)) (mem_univ i)

open MathlibExt.Probability.FiniteConditioning in
private lemma by_mass (r : I → R) (f : R → ℝ) :
    p.avg (fun i => f (r i)) = ∑ x, p.mass r x * f x := by
  classical
  simpa [avg, mass, expectation, cellMass, sum_filter] using
    sum_mul_comp_eq_sum_cellMass_mul p.w r f

omit [Fintype R] in
lemma transport [Finite R] (q : Weights J) (r : I → R) (s : J → R)
    (h : ∀ x, p.mass r x = q.mass s x) (f : R → ℝ) :
    p.avg (fun i => f (r i)) = q.avg (fun j => f (s j)) := by
  let _ := Fintype.ofFinite R
  rw [p.by_mass r f, q.by_mass s f]; simp_rw [h]

omit [Fintype C] in
/-- Couple experiments with the same distribution of a class label, using the independent
product of the two conditional laws within each class. -/
theorem glue (q : Weights J) (r : I → C) (s : J → C)
    (h : ∀ x, p.mass r x = q.mass s x) :
    ∃ v : Weights (I × J), (∀ z, 0 < v.w z → r z.1 = s z.2) ∧
      (∀ f, v.avg (fun z => f z.1) = p.avg f) ∧ (∀ g, v.avg (fun z => g z.2) = q.avg g) := by
  classical
  let u (z : I × J) := if r z.1 = s z.2 then p.w z.1 * q.w z.2 / p.mass r (r z.1) else 0
  have hu (z) : 0 ≤ u z := by
    unfold u; split
    · exact div_nonneg (mul_nonneg (p.nn _) (q.nn _)) (p.mass_nn _ _)
    · exact le_rfl
  have row (i : I) : ∑ j, u (i, j) = p.w i := by
    have he : ∑ j, u (i, j) = p.w i * q.mass s (r i) / p.mass r (r i) := by
      simp only [mass, avg, expectation, mul_sum, sum_div]
      exact sum_congr rfl fun j _ => by
        by_cases hj : r i = s j
        · simp [u, hj, mass, avg, expectation]
        · simp [u, hj, Ne.symm hj]
    rw [he, ← h]
    rcases (p.nn i).eq_or_lt with hi | hi
    · simp [← hi]
    exact mul_div_cancel_right₀ _ (hi.trans_le (p.le_mass r i)).ne'
  have col (j : J) : ∑ i, u (i, j) = q.w j := by
    have he : ∑ i, u (i, j) = p.mass r (s j) * q.w j / p.mass r (s j) := by
      simp only [mass, avg, expectation, sum_mul, sum_div]
      exact sum_congr rfl fun i _ => by
        by_cases hi : r i = s j <;> simp [u, hi, mass, avg, expectation]
    rw [he, h]
    rcases (q.nn j).eq_or_lt with hj | hj
    · simp [← hj]
    exact mul_div_cancel_left₀ _ (hj.trans_le (q.le_mass s j)).ne'
  have ht : ∑ z, u z = 1 := by rw [Fintype.sum_prod_type]; simp_rw [row, p.total]
  refine ⟨⟨u, hu, ht⟩, fun z hz => ?_, fun f => ?_, fun g => ?_⟩
  · by_contra hn
    change 0 < u z at hz
    simp [u, hn] at hz
  · change ∑ z, u z * f z.1 = _
    rw [Fintype.sum_prod_type]; simp_rw [← sum_mul, row]; rfl
  · change ∑ z, u z * g z.2 = _
    rw [Fintype.sum_prod_type, sum_comm]; simp_rw [← sum_mul, col]; rfl

-- Each retained edge keeps its original sample index. Only the row *labels* of
-- positive-mass samples count towards the dimension of the incidence space.
omit [Fintype R] in
theorem sparse (r : I → R) (s : I → C) (cost : K → I → ℝ) :
    ∃ (J : Finset I) (v : Weights J) (g : R → I) (E : Finset J),
      (∀ a, v.mass (fun j => r j) a = p.mass r a) ∧
      (∀ b, v.mass (fun j => s j) b = p.mass s b) ∧
      (∀ k, v.avg (fun j => cost k j) = p.avg (cost k)) ∧
      E.card ≤ Fintype.card C + Fintype.card K ∧ ∀ j : J, j ∉ E → g (r j) = j := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun i _ => p.nn i)).mp
    (by rw [p.total]; exact one_pos)
  let S := (univ.filter fun i => 0 < p.w i).image r
  have mem (i) (hi : 0 < p.w i) : r i ∈ S :=
    mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  let t (i : I) : S := if h : 0 < p.w i then ⟨r i, mem i h⟩ else ⟨r i₀, mem i₀ hi₀⟩
  have ht (i) (hi : 0 < p.w i) : (t i).val = r i := by simp [t, hi]
  let a (i : I) : S ⊕ C ⊕ K → ℝ := Sum.elim (fun x => if t i = x then 1 else 0)
    (Sum.elim (fun y => if s i = y then 1 else 0) (fun k => cost k i))
  obtain ⟨J, hJ, hl, -, u, hu, he, -⟩ :=
    Analysis.Convex.LPBasic.exists_independent_positive_support a (x := p.w) p.nn rfl
  have hc := hl.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_sum] at hc
  have coord (z : S ⊕ C ⊕ K) : ∑ j, u j * a j.val z = ∑ i, p.w i * a i z := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun he z
  have row (x : S) : ∑ j, u j * (if t j.val = x then 1 else 0) = p.mass t x := by
    simpa [mass, avg, expectation, a] using coord (.inl x)
  have total : ∑ j, u j = 1 := by
    have hh := sum_congr (s₁ := univ) rfl (fun x _ => row x)
    rw [sum_comm] at hh
    have hh' : ∑ x, p.mass t x = 1 := by
      simpa [avg, expectation_const p.total] using (p.by_mass t (fun _ => 1)).symm
    rw [hh'] at hh
    simpa [← mul_sum] using hh
  let v : Weights J := ⟨u, fun j => (hu j).le, total⟩
  have hrow := v.transport p (fun j => t j) t
    (fun x => by simpa [v, mass, avg, expectation] using row x)
  have hr (x : R) : v.mass (fun j => r j) x = p.mass r x := by
    refine (v.congr (g := fun j => if (t j.val).val = x then 1 else 0)
      (fun j _ => by rw [ht _ (hJ _ j.property)])).trans ?_
    rw [hrow (fun z => if z.val = x then 1 else 0)]
    exact p.congr fun i hi => by rw [ht i hi]
  have hs : Function.Surjective (fun j : J => t j) := by
    intro x
    obtain ⟨i, hi, hi'⟩ := mem_image.mp x.property
    have hi0 := (mem_filter.mp hi).2
    have hix : t i = x := Subtype.ext ((ht i hi0).trans hi')
    have hx : 0 < p.mass t x := hix ▸ hi0.trans_le (p.le_mass t i)
    by_contra! h
    rw [← row x] at hx
    simp [h] at hx
  let f := Function.surjInv hs
  have hf : Function.RightInverse f (fun j : J => t j) := Function.rightInverse_surjInv hs
  let g (x : R) := if h : x ∈ S then (f ⟨x, h⟩).val else i₀
  refine ⟨J, v, g, (univ.image f)ᶜ, hr, fun b => coord (.inr (.inl b)),
    fun k => coord (.inr (.inr k)), ?_, ?_⟩
  · rw [card_compl, card_image_of_injective _ hf.injective, card_univ]
    omega
  · intro j hj
    obtain ⟨x, -, rfl⟩ := mem_image.mp (notMem_compl.mp hj)
    have hx : r (f x) = x.val :=
      (ht _ (hJ _ (f x).property)).symm.trans (congrArg Subtype.val (hf x))
    simp [g, hx]

def prod (q : Weights J) : Weights (I × J) where
  w z := p.w z.1 * q.w z.2
  nn z := mul_nonneg (p.nn z.1) (q.nn z.2)
  total := sum_prod_weight_eq_one p.total q.total

lemma avg_prod (q : Weights J) (f : I × J → ℝ) :
    (p.prod q).avg f = p.avg (fun i => q.avg fun j => f (i, j)) := by
  simp [avg, expectation, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

end Weights

open Classical in
/-- Numerical indicator of an event, independent of the decidability instance. -/
def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_yes {P : Prop} (h : P) : bit P = 1 := ite_eq_left h
@[simp] lemma bit_no {P : Prop} (h : ¬P) : bit P = 0 := ite_eq_right h
lemma bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> simp
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> simp

omit [Fintype R] in
lemma Weights.bad (p : Weights I) (r : I → R) (S : Finset R) :
    p.avg (fun i => bit (r i ∉ S)) = 1 - ∑ x ∈ S, p.mass r x := by
  classical
  have he (i : I) : bit (r i ∉ S) = 1 - ∑ x ∈ S, bit (r i = x) := by
    by_cases h : r i ∈ S <;> simp [bit, h]
  simp_rw [he]
  rw [Weights.avg, expectation_sub, expectation_const p.total,
    expectation_sum p.w S (fun x i => bit (r i = x))]
  rfl

lemma Weights.small (p : Weights I) (S : Finset I) (P : I → Prop) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, P i → i ∈ S ∧ p.w i ≤ d) : p.avg (fun i => bit (P i)) ≤ S.card * d := by
  classical
  calc
    _ ≤ ∑ i, if i ∈ S then d else 0 := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : P i
      · simpa [hi, (h _ hi).1] using (h _ hi).2
      · simp [hi]; split <;> simp [hd]
    _ = _ := by simp

end MathlibExt.Dynamics.Ornstein
